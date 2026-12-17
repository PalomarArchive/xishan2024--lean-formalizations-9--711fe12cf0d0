module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial
variable {K P A : Type} [Field K] [Fintype A] [DecidableEq A]

/-- The generator-degree argument after a pivot minor and its adjugate
coordinates have been chosen. The hypothesis records those coordinates
and the cleared Cramer identities, not any assumed generation. -/
theorem polynomial_kernel_degree_span (L : ℕ) (S : Submodule K[X] ((P ⊕ A) → K[X]))
    (δ : K[X]) (hδ : δ ≠ 0) (hδL : δ.natDegree≤L)
    (B : A → (P ⊕ A) → K[X]) (hBS : ∀ a, B a ∈ S)
    (hBL : ∀ a i, (B a i).natDegree≤L)
    (hFree : ∀ a b, B a (Sum.inr b) = if a=b then δ else 0)
    (Cram : P → A → K[X]) (hCL : ∀ i a, (Cram i a).natDegree≤L)
    (hPivot : ∀ v ∈ S, ∀ i, δ * v (Sum.inl i) = ∑ a, Cram i a * v (Sum.inr a)) :
    S = Submodule.span K[X] {v | v∈S ∧ ∀ i, (v i).natDegree≤L} := by
  classical
  let U : Set ((P ⊕ A) → K[X]) := {v | v∈S ∧ ∀ i, (v i).natDegree≤L}
  apply le_antisymm _ (Submodule.span_le.2 fun _ h => h.1)
  intro v hv
  let w : (P ⊕ A) → K[X] := ∑ a, (v (Sum.inr a)/δ) • B a
  have hw : w ∈ S := S.sum_mem fun a _ => S.smul_mem _ (hBS a)
  have hwU : w ∈ Submodule.span K[X] U :=
    (Submodule.span K[X] U).sum_mem fun a _ =>
      (Submodule.span K[X] U).smul_mem _ (Submodule.subset_span ⟨hBS a,hBL a⟩)
  let r := v-w
  have hr : r ∈ S := S.sub_mem hv hw
  have hrFree (a : A) : r (Sum.inr a)=v (Sum.inr a)%δ := by
    simp only [r, w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hFree, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ a),mul_comm]
    have H := EuclideanDomain.div_add_mod (v (Sum.inr a)) δ
    exact (sub_eq_iff_eq_add).2 (by simpa [add_comm] using H.symm)
  have hrD (a : A) : (r (Sum.inr a)).natDegree≤δ.natDegree := by
    rw [hrFree]
    by_cases h : δ.natDegree = 0
    · apply natDegree_le_of_degree_le
      rw [h, Nat.cast_zero]
      apply le_of_lt
      have H : δ.degree=0 := by
        rw [Polynomial.degree_eq_natDegree hδ,h,Nat.cast_zero]
      simpa [H] using Polynomial.degree_mod_lt (v (Sum.inr a)) hδ
    · exact (Polynomial.natDegree_mod_lt _ h).le
  have hrB (i : Sum P A) : (r i).natDegree≤L := by
    cases i with
    | inr a => exact (hrD a).trans hδL
    | inl i =>
      by_cases hri : r (Sum.inl i) = 0
      · simp [hri]
      have HP := hPivot r hr i
      have H : ((δ * r (Sum.inl i)).natDegree) ≤ L+δ.natDegree := by
        rw [HP]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro a _
        exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hCL i a) (hrD a))
      rw [Polynomial.natDegree_mul hδ hri] at H
      omega
  have hrU : r ∈ Submodule.span K[X] U := Submodule.subset_span ⟨hr,hrB⟩
  change v ∈ Submodule.span K[X] U
  rw [show v=r+w by exact (sub_add_cancel v w).symm]
  exact (Submodule.span K[X] U).add_mem hrU hwU

#print axioms Vienna46.polynomial_kernel_degree_span
end Vienna46

