module
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
namespace Vienna46
open scoped BigOperators
open MvPolynomial

def polyaDescWeight {I : Type*} [Fintype I] (m a : I →₀ ℕ) : ℕ :=
  ∏ i, (m i).descFactorial (a i)

theorem polyaDescWeight_of_not_le {I : Type*} [Fintype I] (m a : I →₀ ℕ)
    (h : ¬ a ≤ m) : polyaDescWeight m a=0 := by
  classical
  have H : ¬∀ i, a i ≤ m i := h
  push Not at H
  obtain ⟨i,hi⟩ := H
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_of_lt hi)

theorem polyaDescWeight_multinomial {I : Type*} [Fintype I] (m a : I →₀ ℕ)
    (h : a ≤ m) (N : ℕ) (hN : (m-a).degree = N) :
    (∏ i, (m i).factorial) * (m-a).multinomial = N.factorial * polyaDescWeight m a := by
  classical
  have H : ∏ i, (m i).factorial = (∏ i, ((m-a) i).factorial)*polyaDescWeight m a := by
    rw [polyaDescWeight,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact (Nat.factorial_mul_descFactorial (h i)).symm
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),H]
  rw [mul_right_comm,Nat.multinomial_spec,← Finsupp.degree_eq_sum,hN]

theorem polya_scaled_coeff {I : Type*} [Fintype I] (P : MvPolynomial I ℝ)
    (d N : ℕ) (hP : P.IsHomogeneous d) (m : I →₀ ℕ) (hm : m.degree=N+d) :
    ((∏ i, (m i).factorial : ℕ) : ℝ) * (((∑ i, X i)^N)*P).coeff m =
    (N.factorial : ℝ) * ∑ a ∈ P.support, P.coeff a * (polyaDescWeight m a : ℝ) := by
  classical
  let S : MvPolynomial I ℝ := ∑ i, X i
  have H : S^N * P = ∑ a ∈ P.support, S^N * monomial a (P.coeff a) := by
    rw [← Finset.mul_sum,← P.as_sum]
  change _ * (S^N * P).coeff m = _
  rw [H,coeff_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [coeff_mul_monomial']
  by_cases h : a ≤ m
  · rw [ite_eq_left h]
    have hdeg : (m-a).degree = N := by
      have H := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
      have Hd : a.degree=d := (hP.degree_eq_sum_deg_support ha).symm
      rw [map_add,hm,Hd] at H
      exact Nat.add_right_cancel H
    dsimp [S]
    rw [coeff_sum_X_pow_of_fintype]
    have hsum : (m-a).sum (fun _ m => m)=N := hdeg
    rw [ite_eq_left hsum,← mul_assoc]
    have h' := polyaDescWeight_multinomial m a h N hdeg
    have hR : ((∏ i, (m i).factorial : ℕ) : ℝ) * ((m-a).multinomial : ℝ) =
      (N.factorial : ℝ) * (polyaDescWeight m a : ℝ) := by exact_mod_cast h'
    rw [hR]
    ring
  · rw [ite_eq_right h,polyaDescWeight_of_not_le m a h]
    simp

#print axioms polya_scaled_coeff
end Vienna46
