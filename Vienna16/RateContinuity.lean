module

public import Vienna16.SmallRayTransport
public import Vienna16.RateTransport

@[expose] public section
namespace Vienna16

open scoped BigOperators
open Filter Topology

theorem prepCost_sameRay {m : ℕ} {u v : State m} (h : sameRay u v) :
    prepCost u = prepCost v := by
  obtain ⟨z, hz, hh⟩ := h
  rw [show u = fun b => z * v b from funext hh]
  exact prepCost_multiply_phase v z hz

theorem sameRay_castState {m n : ℕ} (h : m = n) {u v : State m} (hs : sameRay u v) :
    sameRay (castState h u) (castState h v) := by
  subst n
  exact hs

theorem sameRay_copies {m : ℕ} {u v : State m} (hs : sameRay u v) (n : ℕ) :
    sameRay (copies u n) (copies v n) := by
  induction n with
  | zero => exact ⟨1, complex_norm_one, by simp [copies]⟩
  | succ n ih => exact sameRay_castState _ (sameRay_tensor ih hs)

theorem stateCopyRate_sameRay {m : ℕ} {u v : State m} (h : sameRay u v) :
    stateCopyRate u = stateCopyRate v := by
  unfold stateCopyRate
  congr 1
  funext n
  exact prepCost_sameRay (sameRay_copies h n)

noncomputable def rayDistanceBound {m : ℕ} (u w : State m) : ℝ :=
  Real.arccos ‖star u ⬝ᵥ w‖ * Real.sqrt (2 * (2 : ℝ)^m)

theorem prepCost_and_rate_bounded_by_rayDistance {m : ℕ} (u w : State m)
    (hu : energy u = 1) (hw : energy w = 1) :
    |prepCost w - prepCost u| ≤ rayDistanceBound u w ∧
      |stateCopyRate w - stateCopyRate u| ≤ rayDistanceBound u w := by
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨c, hc, hcost⟩ := exists_small_ray_transport u w hu hw ε hε
    rw [← prepCost_sameRay hc]
    exact (prepCost_run_abs_diff c u hu).trans hcost.le
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨c, hc, hcost⟩ := exists_small_ray_transport u w hu hw ε hε
    rw [← stateCopyRate_sameRay hc]
    exact (abs_stateCopyRate_run_sub_le u hu c).trans hcost.le

abbrev NormOneState (m : ℕ) := {v : State m // energy v = 1}

theorem continuous_rayDistance_fixed {m : ℕ} (u : State m) :
    Continuous (rayDistanceBound u) := by
  have hh : Continuous (fun w : State m => star u ⬝ᵥ w) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)
  exact (Real.continuous_arccos.comp hh.norm).mul continuous_const

theorem rayDistance_self {m : ℕ} (u : State m) (hu : energy u = 1) : rayDistanceBound u u = 0 := by
  rw [rayDistanceBound, state_normSq_dot, hu]
  simp [Real.arccos_one]

theorem continuous_of_rayDistance_bound {m : ℕ} (f : NormOneState m → ℝ)
    (h : ∀ u w : NormOneState m, |f w - f u| ≤ rayDistanceBound u.val w.val) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hg : Tendsto (fun w : NormOneState m => rayDistanceBound u.val w.val) (𝓝 u) (𝓝 0) := by
    have ht := ((continuous_rayDistance_fixed u.val).comp continuous_subtype_val).continuousAt (x := u)
    simpa [ContinuousAt, Function.comp_def, rayDistance_self u.val u.property] using ht
  apply squeeze_zero (fun w => dist_nonneg) _ hg
  intro w
  simpa only [Real.dist_eq] using h u w

theorem continuous_prepCost_normOneState {m : ℕ} :
    Continuous (fun w : NormOneState m => prepCost w.val) :=
  continuous_of_rayDistance_bound _ fun u w =>
    (prepCost_and_rate_bounded_by_rayDistance u.val w.val u.property w.property).1

theorem continuous_copyRate_normOneState {m : ℕ} :
    Continuous (fun w : NormOneState m => stateCopyRate w.val) :=
  continuous_of_rayDistance_bound _ fun u w =>
    (prepCost_and_rate_bounded_by_rayDistance u.val w.val u.property w.property).2

end Vienna16

#print axioms Vienna16.continuous_prepCost_normOneState
#print axioms Vienna16.continuous_copyRate_normOneState

