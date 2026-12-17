module

public import Vienna16.LowerEnvelopeExact

@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix Matrix.Norms.L2Operator

theorem star_dot_star_comm {m : ℕ} (u v : State m) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  unfold dotProduct
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro b _
  change star (star (u b) * v b) = star (v b) * u b
  rw [star_mul, star_star]

theorem energy_zero_imp_state_zero {m : ℕ} (u : State m) (hu : energy u = 0) : u = 0 := by
  ext b
  have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun a => Complex.normSq (u a)) (fun _ _ => Complex.normSq_nonneg _)).1 hu
    b (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.1 h

theorem energy_coeff_wedge_l1 {m : ℕ} (u v : State m) (hu : energy u = 1) (hv : energy v = 1)
    (horth : star u ⬝ᵥ v = 0) :
    ∑ P : PauliWord m, |pauliDecode m (wedgeGenerator u v) P| ≤ Real.sqrt (2 * (2 : ℝ)^m) := by
  let A := wedgeGenerator u v
  let cf (P : PauliWord m) := pauliDecode m A P
  have hs : star A = -A := wedgeGenerator_star _ _
  have huu : star u ⬝ᵥ u = 1 := by simp [state_normSq_dot, hu]
  have hrv : star v ⬝ᵥ u = 0 := by rw [← star_dot_star_comm, horth, star_zero]
  have hvv : star v ⬝ᵥ v = 1 := by simp [state_normSq_dot, hv]
  have hparse := pauliDecode_parseval A hs
  rw [show Matrix.trace (star A * A) = (2 : ℂ) by
    rw [wedgeGenerator_trace_star_mul u v huu horth hrv, hvv, mul_one]] at hparse
  simp only [Complex.re_ofNat] at hparse
  have hcard : (Fintype.card (PauliWord m) : ℝ) = (2 : ℝ)^m * (2 : ℝ)^m := by
    norm_num [← mul_pow]
  have hsq : (∑ P : PauliWord m, |cf P|)^2 ≤ 2 * (2 : ℝ)^m := by
    calc
      _ ≤ (Fintype.card (PauliWord m) : ℝ) * (∑ P : PauliWord m, (cf P)^2) := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PauliWord m))
          (fun _ => (1 : ℝ)) (fun P => |cf P|)
      _ = _ := by
        rw [hcard, mul_assoc, ← hparse, mul_comm]
  have hsqrt : Real.sqrt (2 * (2 : ℝ)^m)^2 = 2 * (2 : ℝ)^m :=
    Real.sq_sqrt (by positivity)
  have hz : 0 ≤ ∑ P : PauliWord m, |cf P| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  nlinarith [Real.sqrt_nonneg (2 * (2 : ℝ)^m)]

theorem energy_residual {m : ℕ} (u y : State m) (p : ℝ) (hu : energy u = 1)
    (hy : energy y = 1) (huy : star u ⬝ᵥ y = (p : ℂ)) :
    let w := y - (p : ℂ) • u
    star u ⬝ᵥ w = 0 ∧ energy w = 1 - p^2 := by
  let w := y - (p : ℂ) • u
  have huu : star u ⬝ᵥ u = 1 := by simp [state_normSq_dot, hu]
  have hyy : star y ⬝ᵥ y = 1 := by simp [state_normSq_dot, hy]
  have hyu : star y ⬝ᵥ u = (p : ℂ) := by rw [← star_dot_star_comm, huy, Complex.star_def, Complex.conj_ofReal]
  have hw : star u ⬝ᵥ w = 0 := by
    dsimp only [w]
    simp [dotProduct_sub, dotProduct_smul, huu, huy]
  refine ⟨hw, Complex.ofReal_inj.mp ?_⟩
  rw [← state_normSq_dot]
  rw [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, sub_dotProduct, smul_dotProduct]
  rw [show star u ⬝ᵥ (y - (p : ℂ) • u) = 0 from hw]
  simp [dotProduct_sub, dotProduct_smul, hyy, hyu, smul_eq_mul, Complex.ofReal_sub, pow_two]

theorem energy_complex_smul {m : ℕ} (a : ℂ) (v : State m) :
    energy (a • v) = Complex.normSq a * energy v := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

/-- Quantitative preparation of one normalized ray from another, in fixed
register dimension. The angle bound goes to zero as the overlap tends to one. -/
theorem exists_small_ray_transport {m : ℕ} (u w : State m) (hu : energy u = 1)
    (hw : energy w = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : Circuit m, sameRay (run c u) w ∧
      circuitCost c < Real.arccos ‖star u ⬝ᵥ w‖ * Real.sqrt (2 * (2 : ℝ)^m) + ε := by
  let α := star u ⬝ᵥ w
  let z := Complex.exp (((-Complex.arg α : ℝ) : ℂ) * Complex.I)
  let y := z • w
  let p := ‖α‖
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hy : energy y = 1 := energy_multiply_phase w z hz |>.trans hw
  have huy : star u ⬝ᵥ y = (p : ℂ) := by
    change star u ⬝ᵥ z • w = _
    rw [dotProduct_smul]
    exact phase_correct_scalar α
  let r := y - (p : ℂ) • u
  obtain ⟨hrO, hrE⟩ := energy_residual u y p hu hy huy
  have hp0 : 0 ≤ p := norm_nonneg _
  have hrnonneg : 0 ≤ energy r := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hp1 : p ≤ 1 := by
    change energy r = _ at hrE
    rw [hrE] at hrnonneg
    nlinarith
  have hray : sameRay y w := ⟨z, hz, fun _ => rfl⟩
  by_cases hpEq : p = 1
  · have hr0 : r = 0 := energy_zero_imp_state_zero r (by
      change energy r = 1 - p^2 at hrE
      rw [hrE, hpEq]; norm_num)
    have hyu : y = u := by
      apply sub_eq_zero.mp
      simpa [r, hpEq] using hr0
    refine ⟨[], ?_, ?_⟩
    · simpa [run, hyu] using hray
    · simpa [circuitCost, show ‖star u ⬝ᵥ w‖ = 1 from hpEq, Real.arccos_one] using hε
  let θ := Real.arccos p
  let q := Real.sin θ
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hcos : Real.cos θ = p := Real.cos_arccos (by linarith) hp1
  have hqPos : 0 < 1 - p^2 := by have := lt_of_le_of_ne hp1 hpEq; nlinarith
  have hq0 : 0 < q := by change 0 < Real.sin (Real.arccos p); rw [Real.sin_arccos]; positivity
  have hq2 : q^2 = 1 - p^2 := by change Real.sin (Real.arccos p)^2 = _; rw [Real.sin_arccos, Real.sq_sqrt hqPos.le]
  have hqnz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  let v := (q : ℂ)⁻¹ • r
  have hv : energy v = 1 := by
    change energy r = 1 - p^2 at hrE
    change energy ((q : ℂ)⁻¹ • r) = 1
    rw [energy_complex_smul, map_inv₀, Complex.normSq_ofReal, ← pow_two, hq2, hrE]
    exact inv_mul_cancel₀ hqPos.ne'
  have huv : star u ⬝ᵥ v = 0 := by
    change star u ⬝ᵥ r = 0 at hrO
    change star u ⬝ᵥ (q : ℂ)⁻¹ • r = 0
    rw [dotProduct_smul, hrO, smul_zero]
  have hvu : star v ⬝ᵥ u = 0 := by rw [← star_dot_star_comm, huv, star_zero]
  have huu : star u ⬝ᵥ u = 1 := by simp [state_normSq_dot, hu]
  have hvv : star v ⬝ᵥ v = 1 := by simp [state_normSq_dot, hv]
  let A := wedgeGenerator u v
  let h := pauliDecode m A
  have hs : star A = -A := wedgeGenerator_star _ _
  obtain ⟨c, hc, he⟩ := exists_exact_cubicRotation_circuit h A (pauliDecode_expands_skew A hs)
    (wedgeGenerator_cube u v huu hvv huv hvu) hs θ ε hε
  have hrun : run c u = y := by
    rw [he u, show cubicRotation A θ *ᵥ u = Real.cos θ • u + Real.sin θ • v from
      wedgeRotation_mulVec u v huu hvv huv hvu θ, hcos]
    change (p : ℂ) • u + (q : ℂ) • ((q : ℂ)⁻¹ • r) = y
    rw [smul_smul, mul_inv_cancel₀ hqnz, one_smul]
    dsimp [r]
    abel
  refine ⟨c, hrun ▸ hray, ?_⟩
  have hbound := mul_le_mul_of_nonneg_left (energy_coeff_wedge_l1 u v hu hv huv) hθ
  rw [abs_of_nonneg hθ] at hc
  exact hc.trans_le (add_le_add hbound le_rfl)

end Vienna16

#print axioms Vienna16.energy_coeff_wedge_l1
#print axioms Vienna16.energy_residual

#print axioms Vienna16.exists_small_ray_transport

