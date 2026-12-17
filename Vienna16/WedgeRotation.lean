module

public import Vienna16.CubicRotation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section
namespace Vienna16

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def wedgeGenerator (j v : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec v (star j) - Matrix.vecMulVec j (star v)

omit [Fintype n] [DecidableEq n] in
theorem wedgeGenerator_star (j v : n → ℂ) :
    star (wedgeGenerator j v) = -wedgeGenerator j v := by
  change (wedgeGenerator j v)ᴴ = _
  simp [wedgeGenerator, neg_sub]

omit [DecidableEq n] in
theorem wedgeGenerator_sq (j v : n → ℂ)
    (hjj : star j ⬝ᵥ j = 1) (hvv : star v ⬝ᵥ v = 1)
    (hjv : star j ⬝ᵥ v = 0) (hvj : star v ⬝ᵥ j = 0) :
    wedgeGenerator j v * wedgeGenerator j v =
      -(Matrix.vecMulVec j (star j) + Matrix.vecMulVec v (star v)) := by
  simp only [wedgeGenerator, sub_mul, mul_sub, Matrix.vecMulVec_mul_vecMulVec,
    hjj, hvv, hjv, hvj, one_smul, zero_smul, Matrix.vecMulVec_zero]
  abel

theorem wedgeGenerator_cube (j v : n → ℂ)
    (hjj : star j ⬝ᵥ j = 1) (hvv : star v ⬝ᵥ v = 1)
    (hjv : star j ⬝ᵥ v = 0) (hvj : star v ⬝ᵥ j = 0) :
    wedgeGenerator j v * wedgeGenerator j v * wedgeGenerator j v =
      -wedgeGenerator j v := by
  rw [wedgeGenerator_sq j v hjj hvv hjv hvj]
  simp only [wedgeGenerator, neg_mul, add_mul, mul_sub, Matrix.vecMulVec_mul_vecMulVec,
    hjj, hvv, hjv, hvj, one_smul, zero_smul, Matrix.vecMulVec_zero]
  abel

theorem wedgeRotation_mulVec (j v : n → ℂ)
    (hjj : star j ⬝ᵥ j = 1) (hvv : star v ⬝ᵥ v = 1)
    (hjv : star j ⬝ᵥ v = 0) (hvj : star v ⬝ᵥ j = 0) (t : ℝ) :
    cubicRotation (wedgeGenerator j v) t *ᵥ j = Real.cos t • j + Real.sin t • v := by
  rw [cubicRotation, wedgeGenerator_sq j v hjj hvv hjv hvj]
  simp only [wedgeGenerator, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    hjj, hvj, MulOpposite.op_one, MulOpposite.op_zero, one_smul, zero_smul, add_zero, sub_zero,
    smul_neg, sub_smul]
  abel

theorem wedgeRotation_unitary (j v : n → ℂ)
    (hjj : star j ⬝ᵥ j = 1) (hvv : star v ⬝ᵥ v = 1)
    (hjv : star j ⬝ᵥ v = 0) (hvj : star v ⬝ᵥ j = 0) (t : ℝ) :
    star (cubicRotation (wedgeGenerator j v) t) * cubicRotation (wedgeGenerator j v) t = 1 ∧
      cubicRotation (wedgeGenerator j v) t * star (cubicRotation (wedgeGenerator j v) t) = 1 :=
    cubicRotation_unitary _ (wedgeGenerator_cube j v hjj hvv hjv hvj) (wedgeGenerator_star j v) t

end Vienna16

#print axioms Vienna16.wedgeGenerator_cube
#print axioms Vienna16.wedgeRotation_mulVec
#print axioms Vienna16.wedgeRotation_unitary

