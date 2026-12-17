module
public import Vienna46.ClockRootSyntax
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section
namespace Vienna46
open Polynomial

theorem clockRootPolynomialOf_surjective :
    Function.Surjective ClockRootListCode.polynomialOf := by
  have h (n : ℕ) (p : ℤ[X]) (hp : p.natDegree ≤ n) :
      ∃ l : List ℤ, ClockRootListCode.polynomialOf l = p := by
    induction n generalizing p with
    | zero =>
      refine ⟨[p.coeff 0],?_⟩
      simp only [ClockRootListCode.polynomialOf,mul_zero,add_zero]
      exact (eq_C_of_natDegree_le_zero hp).symm
    | succ n ih =>
      have hd : p.divX.natDegree ≤ n := by
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega
      obtain ⟨l,hl⟩ := ih p.divX hd
      refine ⟨p.coeff 0 :: l,?_⟩
      simpa [ClockRootListCode.polynomialOf,hl,add_comm] using X_mul_divX_add p
  intro p
  exact h p.natDegree p le_rfl

theorem clockRootListCode_exists {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ d : ClockRootListCode, ∀ y, d.meaning.Accepts y ↔ y = x := by
  obtain ⟨a,ha⟩ := exists_integer_root_code hx
  obtain ⟨l,hl⟩ := clockRootPolynomialOf_surjective a.polynomial
  exact ⟨⟨l,a.lo,a.hi⟩,fun y => by
    simpa [ClockRootListCode.meaning,AlgebraicRootCode.Accepts,hl] using ha y⟩

#print axioms clockRootListCode_exists
end Vienna46
