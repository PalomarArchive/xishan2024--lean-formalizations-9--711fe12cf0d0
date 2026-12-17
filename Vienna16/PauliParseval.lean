module

public import Vienna16.PauliDecoder
public import Vienna16.WedgeRotation

@[expose] public section
namespace Vienna16

open scoped BigOperators Matrix Matrix.Norms.L2Operator

theorem pauliTraceCoeff_mul_dim {m : ℕ} (P : PauliWord m) (U : MatrixState m) :
    (2 : ℂ) ^ m * pauliTraceCoeff P U = Matrix.trace (pauliMatrix P * U) := by
  simp [pauliTraceCoeff, pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0)]

theorem pauliTraceCoeff_parseval {m : ℕ} (U : MatrixState m) :
    Matrix.trace (star U * U) =
      (2 : ℂ) ^ m * (∑ P : PauliWord m, (Complex.normSq (pauliTraceCoeff P U) : ℂ)) := by
  have hexp : ∑ P, pauliTraceCoeff P U • pauliMatrix P = U := by
    simp only [pauliTraceCoeff_repr, ← pauliMatrixBasis_apply]
    exact (pauliMatrixBasis m).sum_repr U
  have htr := congrArg (fun V : MatrixState m => Matrix.trace (star V * U)) hexp
  rw [← htr]
  simp only [star_sum, star_smul, pauliMatrix_star, Finset.sum_mul, Matrix.trace_sum,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← pauliTraceCoeff_mul_dim,
    Complex.normSq_eq_conj_mul_self, Finset.mul_sum]
  exact Finset.sum_congr rfl fun P _ => by rw [mul_left_comm]; rfl

theorem pauliDecode_expands_skew {m : ℕ} (A : MatrixState m) (hs : star A = -A) :
    ∑ P : PauliWord m, pauliDecode m A P • pauliGenerator P = A := by
  have hu (P : PauliWord m) :
      (pauliDecode m A P : ℂ) = pauliTraceCoeff P (skewHermLinear m A) := by
    have hh := Complex.conj_eq_iff_im.mp (skewTrace_coeff_real P _ (skewHermLinear_star A))
    exact Complex.ext rfl (by simpa using hh.symm)
  have he : ∑ P, pauliTraceCoeff P (skewHermLinear m A) • pauliMatrix P = skewHermLinear m A := by
    simp only [pauliTraceCoeff_repr, ← pauliMatrixBasis_apply]
    exact (pauliMatrixBasis m).sum_repr _
  have hh := congrArg (fun U : MatrixState m => Complex.I • U) he
  simp only [Finset.smul_sum, smul_smul] at hh
  have hr : Complex.I • skewHermLinear m A = A := by
    change Complex.I • ((-Complex.I / 2) • (A - star A)) = _
    rw [hs, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
    have hi : Complex.I * (-Complex.I / 2) * 2 = 1 := by
      linear_combination -(Complex.I_mul_I)
    rw [hi, one_smul]
  rw [hr] at hh
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro P _
  change ((pauliDecode m A P : ℂ) • (Complex.I • pauliMatrix P)) = _
  rw [hu, smul_smul, mul_comm]

theorem pauliDecode_parseval {m : ℕ} (A : MatrixState m) (hs : star A = -A) :
    (Matrix.trace (star A * A)).re = (2 : ℝ)^m * ∑ P, (pauliDecode m A P)^2 := by
  have hA : skewHermLinear m A = -Complex.I • A := by
    change (-Complex.I / 2) • (A - star A) = _
    rw [hs, sub_neg_eq_add, ← two_smul ℂ, smul_smul, div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  have h := pauliTraceCoeff_parseval (skewHermLinear m A)
  have he : star (skewHermLinear m A) * skewHermLinear m A = star A * A := by
    rw [hA, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have hi : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [hi, one_smul]
  rw [he] at h
  have hh := congrArg Complex.re h
  rw [← Complex.ofReal_ofNat (n := 2)] at hh
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hh
  rw [hh]
  congr 1
  apply Finset.sum_congr rfl
  intro P _
  rw [pauliDecode_apply, Complex.normSq_apply,
    Complex.conj_eq_iff_im.mp (skewTrace_coeff_real P _ (skewHermLinear_star A))]
  ring

def Axis.tag : Axis → Bool
  | .id | .x => false
  | .y | .z => true

theorem Axis.eq_of_flip_tag (P Q : Axis) (b : Bool) (hf : P.flip b = Q.flip b)
    (ht : P.tag = Q.tag) : P = Q := by
  cases P <;> cases Q <;> cases b <;> simp_all [Axis.flip, Axis.tag]

/-- At a given entry at most 2^m Pauli words are nonzero, since each local
axis is determined by its required flip and one additional bit. -/
theorem pauliEntry_support_card_le {m : ℕ} (a b : Bits m) :
    (Finset.univ.filter (fun P : PauliWord m => flipWord P a = b)).card ≤ 2^m := by
  classical
  let S := Finset.univ.filter (fun P : PauliWord m => flipWord P a = b)
  let tag (P : S) : Bits m := fun i => (P.val i).tag
  have hi : Function.Injective tag := by
    intro P Q h
    apply Subtype.ext
    funext i
    apply Axis.eq_of_flip_tag _ _ (a i) ?_ (congrFun h i)
    have hP := (Finset.mem_filter.1 P.property).2
    have hQ := (Finset.mem_filter.1 Q.property).2
    exact congrFun (hP.trans hQ.symm) i
  have hh := Fintype.card_le_of_injective tag hi
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hh

theorem wedgeGenerator_trace_star_mul {n : Type*} [Fintype n] [DecidableEq n]
    (j v : n → ℂ) (hjj : star j ⬝ᵥ j = 1) (hjv : star j ⬝ᵥ v = 0)
    (hvj : star v ⬝ᵥ j = 0) :
    Matrix.trace (star (wedgeGenerator j v) * wedgeGenerator j v) = 2 * (star v ⬝ᵥ v) := by
  rw [wedgeGenerator_star]
  simp only [wedgeGenerator, neg_mul, sub_mul, mul_sub, Matrix.vecMulVec_mul_vecMulVec,
    hjj, hjv, hvj, one_smul, zero_smul, Matrix.vecMulVec_zero, Matrix.trace_neg, Matrix.trace_sub,
    Matrix.trace_vecMulVec]
  rw [dotProduct_smul, dotProduct_comm j, hjj, dotProduct_comm v]
  simp only [Matrix.trace_zero, smul_eq_mul, mul_one]
  ring

end Vienna16

#print axioms Vienna16.pauliTraceCoeff_parseval
#print axioms Vienna16.pauliDecode_expands_skew

#print axioms Vienna16.pauliDecode_parseval

#print axioms Vienna16.pauliEntry_support_card_le

#print axioms Vienna16.wedgeGenerator_trace_star_mul

