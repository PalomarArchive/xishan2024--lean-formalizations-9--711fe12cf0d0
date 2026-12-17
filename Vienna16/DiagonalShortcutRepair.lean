module
public import Vienna16.RateIntervalLowConditional
public import Vienna16.ShortCircuitNet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section
namespace Vienna16
open scoped Matrix

theorem rayDistanceBound_le_L2 {m : ℕ} (u v : State m) (hu : energy u = 1) (hv : energy v = 1) :
    rayDistanceBound u v ≤ ‖stateAsL2 u-stateAsL2 v‖ * (Real.pi/2*Real.sqrt (2*(2:ℝ)^m)) := by
  let x := stateAsL2 u
  let y := stateAsL2 v
  let r := ‖star u ⬝ᵥ v‖
  let θ := Real.arccos r
  have hx : ‖x‖ = 1 := by simp [x,stateAsL2_norm,hu]
  have hy : ‖y‖ = 1 := by simp [y,stateAsL2_norm,hv]
  have hI : inner ℂ x y = star u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change v ⬝ᵥ star u = _
    exact dotProduct_comm _ _
  have hr : r ≤ 1 := by
    change ‖star u ⬝ᵥ v‖ ≤ _
    rw [← hI]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hx,hy,one_mul])
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = r := Real.cos_arccos (by dsimp [r]; linarith [norm_nonneg (star u ⬝ᵥ v)]) hr
  have hθcos := Real.cos_le_one_sub_mul_cos_sq (show |θ| ≤ Real.pi by rwa [abs_of_nonneg hθ0])
  have hn := norm_sub_sq (𝕜 := ℂ) x y
  rw [hx,hy] at hn
  have hre : (inner ℂ x y).re ≤ r := by rw [hI]; exact Complex.re_le_norm _
  have hθsq : θ^2 ≤ ((Real.pi/2)*‖x-y‖)^2 := by
    rw [hcos] at hθcos
    have hpp : 0 < Real.pi^2 := by positivity
    have h' := (div_le_iff₀ hpp).1 (show 2*θ^2/Real.pi^2 ≤ 1-r by
      calc
        _ = 2/Real.pi^2*θ^2 := by ring
        _ ≤ _ := by linarith)
    have h'' : 2*(1-r) ≤ ‖x-y‖^2 := by
      change ‖x-y‖^2 = (1:ℝ)^2-2*(inner ℂ x y).re+(1:ℝ)^2 at hn
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h'' hpp.le]
  have hh : θ ≤ Real.pi/2*‖x-y‖ := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) hθsq
  change θ*Real.sqrt (2*(2:ℝ)^m) ≤ _
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

/-- A finite ray repair consumes at most a universal constant times the
Euclidean endpoint error, up to arbitrarily small slack. -/
theorem exists_repair_cost_le_L2 {m : ℕ} (u v : State m) (hu : energy u = 1) (hv : energy v = 1)
    (ε : ℝ) (he : 0 < ε) :
    ∃ c : Circuit m, sameRay (run c u) v ∧
      circuitCost c < ‖stateAsL2 u-stateAsL2 v‖*(Real.pi/2*Real.sqrt (2*(2:ℝ)^m))+ε := by
  obtain ⟨c,hc,hd⟩ := exists_small_ray_transport u v hu hv ε he
  exact ⟨c,hc,hd.trans_le (add_le_add (rayDistanceBound_le_L2 u v hu hv) le_rfl)⟩

theorem prepCost_le_approximate_pulse_length {m : ℕ} (c : Circuit m) {v : State m}
    (hv : energy v = 1) :
    prepCost v ≤ circuitCost c +
      ‖stateAsL2 (run c (zeroKet m))-stateAsL2 v‖*(Real.pi/2*Real.sqrt (2*(2:ℝ)^m)) := by
  apply le_of_forall_pos_le_add
  intro e he
  have hu : energy (run c (zeroKet m)) = 1 := by simp [energy_run,zeroKet,energy_basis]
  obtain ⟨repair,hr,hl⟩ := exists_repair_cost_le_L2 _ _ hu hv e he
  have hh := prepCost_le (c++repair) (by rwa [run_append])
  rw [circuitCost_append] at hh
  linarith

/-- A ninth-order preparation deficit survives a tenth-order endpoint error.
The final ray is reached exactly; no inverse-function step for the candidate
trajectory is needed beyond the already proved ray chart. -/
theorem diagonal_seed_of_polynomial_approximation {a B δ : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hd : 0 < δ)
    (H : ∀ l : ℝ, 0 < l → l < δ → ∃ c : Circuit 2,
      circuitCost c ≤ 2*Real.sqrt 2*l^2-a*l^9 ∧
      ‖stateAsL2 (run c (zeroKet 2))-stateAsL2 (tensor (diagonalHead (l^2)) (diagonalHead (l^2)))‖ ≤ B*l^10) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ l : ℝ, 0 < l → l < δ' →
      prepCost (copies (diagonalHead (l^2)) 2) < 2*Real.sqrt 2*l^2 := by
  let K := Real.pi/2*Real.sqrt (2*(2:ℝ)^2)
  have hK : 0 < K := by dsimp [K]; positivity
  let δ' := min δ (a/(B*K+1))
  have hδ' : 0 < δ' := lt_min hd (div_pos ha (by positivity))
  refine ⟨δ',hδ',fun l hl hl' => ?_⟩
  obtain ⟨c,hc,he⟩ := H l hl (hl'.trans_le (min_le_left _ _))
  rw [prepCost_copies_two_eq]
  have huv : energy (tensor (diagonalHead (l^2)) (diagonalHead (l^2))) = 1 := by
    rw [energy_tensor,norm_diagonalHead,one_mul]
  have hh := prepCost_le_approximate_pulse_length c huv
  have hsmall : l*(B*K+1) < a := (lt_div_iff₀ (show 0 < B*K+1 by positivity)).mp
    (hl'.trans_le (min_le_right _ _))
  have hdef : B*l^10*K < a*l^9 := by
    have hh' : l*(B*K) < a := by linarith
    have hprod := mul_lt_mul_of_pos_right hh' (show 0 < l^9 by positivity)
    nlinarith
  apply hh.trans_lt
  change circuitCost c + ‖_‖*K < _
  exact (add_le_add hc (mul_le_mul_of_nonneg_right he hK.le)).trans_lt (by linarith)

/-- Transport a known strict two-copy saving along a one-copy optimal branch.
It is enough to have exact finite transport circuits approaching the
difference of single-copy infima. -/
theorem strict_two_copy_saving_propagates {m : ℕ} (u v : State m)
    (hu : energy u=1)
    (hs : prepCost (copies u 2) < 2*prepCost u)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : Circuit m,
      sameRay (run c u) v ∧ circuitCost c < prepCost v-prepCost u+ε) :
    prepCost (copies v 2) < 2*prepCost v := by
  let e := (2*prepCost u-prepCost (copies u 2))/4
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨c,hc,hl⟩ := h e he
  have hh := abs_copyCost_run_sub_le u hu c 2
  rw [prepCost_sameRay (sameRay_copies hc 2)] at hh
  have hupp := (le_abs_self _).trans hh
  dsimp [e] at hl
  norm_num at hupp
  linarith

end Vienna16



