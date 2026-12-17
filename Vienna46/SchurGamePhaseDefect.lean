module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
@[expose] public section
namespace Vienna46
open scoped Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

theorem schurGame_phase_star_defect (U V : Matrix D D ℂ)
    (hu : star U * U = 1) (hv : star V * V = 1) :
    let W := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + Complex.I • U)
    let E := W-V
    ((2 : ℂ)⁻¹ * Complex.I) • (U-star U) = star W*E + star E*V := by
  dsimp only
  let W : Matrix D D ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + Complex.I • U)
  change _ = star W*(W-V) + star (W-V)*V
  have hs : star W*W - 1 = ((2 : ℂ)⁻¹ * Complex.I) • (U-star U) := by
    dsimp [W]
    rw [star_smul, star_add, star_one, star_smul]
    simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num]
    change (2 : ℂ)⁻¹ • ((1 + -Complex.I • star U) * (1 + Complex.I • U)) - 1 = _
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hu]
    rw [show (Complex.I * -Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]]
    simp only [one_smul]
    module
  rw [← hs, star_sub, mul_sub, sub_mul, hv]
  abel

end Vienna46
