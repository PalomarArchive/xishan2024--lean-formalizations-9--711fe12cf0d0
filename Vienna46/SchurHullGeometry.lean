module
public import Vienna46.SchurConvexZeroWork
public import Mathlib.Analysis.Convex.Topology
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
variable {I : Type} [Fintype I]

theorem schur_generator_norm_le_one (F : I × I → ℂ)
    (h : F ∈ schurTracialGenerators I) : ‖F‖ ≤ 1 := by
  obtain ⟨d,hd,U,hU,hF⟩ := h
  rw [← dist_zero_right, dist_pi_le_iff zero_le_one]
  intro ik
  change dist (F ik) (0 : ℂ) ≤ 1
  rw [dist_zero_right]
  rw [hF,schurBlockCorrelation, norm_div, Fintype.card_fin]
  have hden : (0 : ℝ) < ‖(d : ℂ)‖ := by
    apply norm_pos_iff.mpr
    exact_mod_cast hd.ne'
  apply (div_le_iff₀ hden).mpr
  simp only [one_mul, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
      schur_unitary_column_correlation_norm_le _ _ (hU ik.1) (hU ik.2) a
    _ = _ := by simp

theorem schur_correlation_hull_norm_le_one (F : I × I → ℂ)
    (h : F ∈ schurCorrelationHull I) : ‖F‖ ≤ 1 := by
  have hg : schurTracialGenerators I ⊆ Metric.closedBall 0 1 :=
    fun f hf => by simpa [Metric.mem_closedBall,dist_zero_right] using schur_generator_norm_le_one f hf
  have hh : F ∈ Metric.closedBall (0 : I × I → ℂ) 1 :=
    closure_minimal (convexHull_min hg (convex_closedBall 0 1)) Metric.isClosed_closedBall h
  simpa [Metric.mem_closedBall,dist_zero_right] using hh

theorem schur_correlation_hull_compact : IsCompact (schurCorrelationHull I) := by
  apply (isCompact_closedBall (0 : I × I → ℂ) 1).of_isClosed_subset isClosed_closure
  intro F hf
  simpa [Metric.mem_closedBall,dist_zero_right] using schur_correlation_hull_norm_le_one F hf

/-- A ball about an interior reference witness transports to an inward point
of the closed hull, after scaling its radius by the mixing weight. -/
theorem schur_inward_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (hS : Convex ℝ S) {c x : X} {r δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hc : Metric.ball c r ⊆ S) (hx : x ∈ closure S) :
    Metric.ball ((1-δ) • x + δ • c) (δ * r) ⊆ interior S := by
  intro y hy
  let u := c + δ⁻¹ • (y - ((1-δ) • x + δ • c))
  have hu : u ∈ Metric.ball c r := by
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖c + δ⁻¹ • (y - ((1-δ) • x + δ • c)) - c‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hδ).mpr (by
      simpa [Metric.mem_ball,dist_eq_norm,mul_comm r δ] using hy)
  have hui : u ∈ interior S := interior_maximal hc Metric.isOpen_ball hu
  have hcomb : (1-δ) • x + δ • u = y := by
    dsimp [u]
    rw [smul_add,smul_smul, mul_inv_cancel₀ hδ.ne',one_smul]
    abel
  rw [← hcomb]
  exact hS.combo_closure_interior_mem_interior hx hui (sub_nonneg.mpr hδ') hδ (by ring)

#print axioms Vienna46.schur_correlation_hull_compact
#print axioms Vienna46.schur_inward_ball
end Vienna46

