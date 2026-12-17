module
public import Vienna46.SchurThermalCorrelation
@[expose] public section
namespace Vienna46
open scoped Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

/-- A projection is encoded by the two unitary labels used in the
manuscript's synchronous-game Gram constraints. -/
theorem schur_projection_unitary_labels
    (P : Matrix D D ℂ) (hs : star P = P) (hp : P * P = P) :
    let U := 1 - (2 : ℂ) • P
    let V := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + Complex.I • U)
    star U * U = 1 ∧ star V * V = 1 ∧ ((2 : ℂ)⁻¹) • (1 - U) = P := by
  dsimp only
  let U : Matrix D D ℂ := 1 - (2 : ℂ) • P
  change star U * U = 1 ∧ star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • U)) *
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • U)) = 1 ∧
    (2 : ℂ)⁻¹ • (1 - U) = P
  have hU : star U = U := by simp [U, hs, star_smul]
  have hu2 : U * U = 1 := by
    simp only [U, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hp,
      smul_smul]
    module
  refine ⟨by rw [hU, hu2],?_,?_⟩
  · rw [star_smul, star_add, star_one, star_smul,hU]
    simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num]
    have h : (1 + -Complex.I • U) * (1 + Complex.I • U) = (2 : ℂ) • 1 := by
      simp only [add_mul,mul_add, one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hu2]
      rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]]
      module
    rw [h,smul_smul]
    norm_num
  · dsimp [U]
    module

#print axioms Vienna46.schur_projection_unitary_labels
end Vienna46

