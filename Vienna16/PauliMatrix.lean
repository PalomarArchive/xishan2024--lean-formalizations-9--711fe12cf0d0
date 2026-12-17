module

public import Vienna16.Pulse
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Vienna16

open scoped BigOperators Matrix

noncomputable def Axis.entry (P : Axis) (b a : Bool) : ℂ :=
  if b = P.flip a then P.phase a else 0

noncomputable def pauliMatrix {m : ℕ} (P : PauliWord m) : Matrix (Bits m) (Bits m) ℂ :=
  fun b a => ∏ i, (P i).entry (b i) (a i)

theorem pauliMatrix_apply {m : ℕ} (P : PauliWord m) (b a : Bits m) :
    pauliMatrix P b a = if b = flipWord P a then wordPhase P a else 0 := by
  classical
  by_cases h : b = flipWord P a
  · subst b
    simp [pauliMatrix, Axis.entry, wordPhase, flipWord]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ (P i).flip (a i) := by
      by_contra! hh
      exact h (funext hh)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Axis.entry, hi]

theorem Axis.entry_hermitian (P : Axis) (b a : Bool) :
    star (P.entry a b) = P.entry b a := by
  cases P <;> cases b <;> cases a <;> simp [Axis.entry, Axis.flip, Axis.phase]

theorem pauliMatrix_star {m : ℕ} (P : PauliWord m) : star (pauliMatrix P) = pauliMatrix P := by
  ext b a
  change star (pauliMatrix P a b) = pauliMatrix P b a
  simp [pauliMatrix, Axis.entry_hermitian]

theorem pauliMatrix_mulVec {m : ℕ} (P : PauliWord m) (v : State m) :
    pauliMatrix P *ᵥ v = pauli P v := by
  classical
  funext b
  change (∑ a, pauliMatrix P b a * v a) = _
  rw [Finset.sum_eq_single (flipWord P b)]
  · simp [pauliMatrix_apply, flipWord_twice, pauli]
  · intro a _ ha
    have hab : b ≠ flipWord P a := fun h => ha (by rw [h, flipWord_twice])
    simp [pauliMatrix_apply, hab]
  · simp

theorem pauliMatrix_sq {m : ℕ} (P : PauliWord m) :
    pauliMatrix P * pauliMatrix P = 1 := by
  apply Matrix.ext fun b a => ?_
  have ha : (pauliMatrix P * pauliMatrix P) *ᵥ basis a = (1 : Matrix (Bits m) (Bits m) ℂ) *ᵥ basis a := by
    rw [← Matrix.mulVec_mulVec, pauliMatrix_mulVec, pauliMatrix_mulVec, pauli_sq, Matrix.one_mulVec]
  have hb (M : Matrix (Bits m) (Bits m) ℂ) : (M *ᵥ basis a) b = M b a := by
    change (∑ x, M b x * (if a = x then (1 : ℂ) else 0)) = _
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  simpa only [hb] using congrFun ha b

theorem Axis.entry_trace_pair (P Q : Axis) :
    (∑ a : Bool, ∑ b : Bool, P.entry a b * Q.entry b a) = if P = Q then 2 else 0 := by
  cases P <;> cases Q <;>
    simp [Axis.entry, Axis.flip, Axis.phase, Complex.I_mul_I] <;> norm_num

theorem pauliMatrix_trace_pair {m : ℕ} (P Q : PauliWord m) :
    Matrix.trace (pauliMatrix P * pauliMatrix Q) = if P = Q then (2 : ℂ) ^ m else 0 := by
  classical
  change (∑ a : Bits m, ∑ b : Bits m, (∏ i, (P i).entry (a i) (b i)) *
    (∏ i, (Q i).entry (b i) (a i))) = _
  simp_rw [← Finset.prod_mul_distrib]
  have hb (a : Bits m) : ∑ b : Bits m, ∏ i, (P i).entry (a i) (b i) *
      (Q i).entry (b i) (a i) = ∏ i, ∑ b : Bool, (P i).entry (a i) b * (Q i).entry b (a i) :=
    (Fintype.prod_sum (fun i b => (P i).entry (a i) b * (Q i).entry b (a i))).symm
  simp_rw [hb]
  rw [← Fintype.prod_sum (fun i (a : Bool) => ∑ b : Bool, (P i).entry a b * (Q i).entry b a)]
  simp_rw [Axis.entry_trace_pair]
  by_cases h : P = Q
  · subst Q
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, P i ≠ Q i := by
      by_contra! hh
      exact h (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def axisEquiv : Axis ≃ Fin 4 where
  toFun
    | .id => 0
    | .x => 1
    | .y => 2
    | .z => 3
  invFun i :=
    if i = 0 then .id else if i = 1 then .x else if i = 2 then .y else .z
  left_inv
    | .id => by decide
    | .x => by decide
    | .y => by decide
    | .z => by decide
  right_inv := by intro i; fin_cases i <;> decide

instance : Fintype Axis := Fintype.ofEquiv (Fin 4) axisEquiv.symm

@[simp] theorem card_axis : Fintype.card Axis = 4 := by
  simp [Fintype.card_congr axisEquiv]

theorem pauliMatrix_independent (m : ℕ) :
    LinearIndependent ℂ (fun P : PauliWord m => pauliMatrix P) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg P
  have h := congrArg (fun M : Matrix (Bits m) (Bits m) ℂ =>
    Matrix.trace (pauliMatrix P * M)) hg
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    pauliMatrix_trace_pair, smul_eq_mul, mul_ite, mul_zero,
    Matrix.trace_zero] at h
  rw [Finset.sum_eq_single P] at h
  · simp only [ite_true] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero m (by norm_num))
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

noncomputable def pauliMatrixBasis (m : ℕ) : Module.Basis (PauliWord m) ℂ
    (Matrix (Bits m) (Bits m) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (pauliMatrix_independent m) (by
    simp [Module.finrank_matrix, ← mul_pow])

theorem pauliMatrixBasis_apply {m : ℕ} (P : PauliWord m) :
    pauliMatrixBasis m P = pauliMatrix P :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) P

end Vienna16

#print axioms Vienna16.pauliMatrix_sq
#print axioms Vienna16.pauliMatrix_trace_pair

#print axioms Vienna16.pauliMatrix_independent
#print axioms Vienna16.pauliMatrixBasis

