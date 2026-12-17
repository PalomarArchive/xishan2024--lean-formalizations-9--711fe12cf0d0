module
public import Vienna46.SchurGamePhaseDefect
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic
public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D : Type} [Fintype D]

theorem schurGame_frobenius_sq_trace (A : Matrix D D ℂ) :
    ‖A‖^2 = (Aᴴ*A).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem schurGame_frobenius_unitary_left [DecidableEq D] (U A : Matrix D D ℂ)
    (hu : Uᴴ*U=1) : ‖U*A‖=‖A‖ := by
  have h : (U*A)ᴴ*(U*A) = Aᴴ*A := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Aᴴ*(Uᴴ*U)*A := by noncomm_ring
      _ = _ := by rw [hu, mul_one]
  have he := schurGame_frobenius_sq_trace (U*A)
  rw [h, ← schurGame_frobenius_sq_trace] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem schurGame_frobenius_projection_left [DecidableEq D] (P A : Matrix D D ℂ)
    (hs : Pᴴ=P) (hi : P*P=P) : ‖P*A‖≤‖A‖ := by
  have hc : (1-P)ᴴ*(1-P) = 1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hs,sub_mul,mul_sub,mul_sub,
      one_mul,mul_one,hi,sub_self,sub_zero,one_mul]
  have h : ‖P*A‖^2 + ‖(1-P)*A‖^2 = ‖A‖^2 := by
    simp only [schurGame_frobenius_sq_trace, Matrix.conjTranspose_mul, hs]
    rw [show Aᴴ*P*(P*A) = Aᴴ*P*A by
      calc
        _ = Aᴴ*(P*P)*A := by noncomm_ring
        _ = _ := by rw [hi]]
    rw [show Aᴴ*(1-P)ᴴ*((1-P)*A) = Aᴴ*(1-P)*A by
      calc
        _ = Aᴴ*((1-P)ᴴ*(1-P))*A := by noncomm_ring
        _ = _ := by rw [hc]]
    rw [← Complex.add_re, ← Matrix.trace_add]
    congr 2
    noncomm_ring
  nlinarith [norm_nonneg (P*A), norm_nonneg A, sq_nonneg ‖(1-P)*A‖]

theorem schurGame_frobenius_projection_right [DecidableEq D] (P A : Matrix D D ℂ)
    (hs : Pᴴ=P) (hi : P*P=P) : ‖A*P‖≤‖A‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose (A*P), Matrix.conjTranspose_mul, hs,
    ← Matrix.frobenius_norm_conjTranspose A]
  exact schurGame_frobenius_projection_left P Aᴴ hs hi

theorem schurGame_frobenius_unitary_right [DecidableEq D] (U A : Matrix D D ℂ)
    (hu : U*Uᴴ=1) : ‖A*U‖=‖A‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose (A*U), Matrix.conjTranspose_mul,
    ← Matrix.frobenius_norm_conjTranspose A]
  exact schurGame_frobenius_unitary_left Uᴴ Aᴴ
    (by rw [Matrix.conjTranspose_conjTranspose, hu])
theorem schurGame_phase_defect_frobenius [DecidableEq D] (U V : Matrix D D ℂ)
    (hu : Uᴴ*U=1) (hv : V*Vᴴ=1) (hv' : Vᴴ*V=1) :
    let W : Matrix D D ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + Complex.I • U)
    ‖U-Uᴴ‖ ≤ 6*‖W-V‖ := by
  dsimp only
  let W : Matrix D D ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + Complex.I • U)
  let E := W-V
  change ‖U-Uᴴ‖ ≤ 6*‖E‖
  have he := schurGame_phase_star_defect U V hu hv'
  change ((2 : ℂ)⁻¹ * Complex.I) • (U-Uᴴ) = Wᴴ*E + Eᴴ*V at he
  have h1 : ‖Wᴴ*E‖ ≤ 2*‖E‖ := by
    rw [show Wᴴ*E = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (E + (-Complex.I) • (Uᴴ*E)) by
      simp only [W, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Complex.conj_I, Matrix.smul_mul, add_mul, one_mul]]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hs : (Real.sqrt 2)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    apply (mul_le_of_le_one_left (norm_nonneg _) hs).trans
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    rw [show ‖Uᴴ*E‖ = ‖E‖ by
      have h' : U*Uᴴ=1 := (mul_eq_one_comm.mp hu)
      exact schurGame_frobenius_unitary_left Uᴴ E (by simpa using h')]
    linarith
  have h2 : ‖Eᴴ*V‖=‖E‖ := by
    rw [schurGame_frobenius_unitary_right V Eᴴ hv, Matrix.frobenius_norm_conjTranspose]
  have hh := (norm_add_le (Wᴴ*E) (Eᴴ*V)).trans (add_le_add h1 (le_of_eq h2))
  rw [← he, norm_smul, norm_mul, norm_inv, Complex.norm_I, mul_one] at hh
  rw [show ‖(2:ℂ)‖=2 by simp] at hh
  norm_num at hh
  linarith

end Vienna46
