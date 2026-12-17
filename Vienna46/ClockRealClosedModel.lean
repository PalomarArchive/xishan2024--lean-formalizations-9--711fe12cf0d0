module
public import Vienna46.ClockOrderedRingLanguage
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Analysis.Polynomial.Order

@[expose] public section
namespace Vienna46
open Polynomial

theorem clockRealClosureScheme_iff_isRealClosed {R : Type} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] :
    (∀ n, (clockRealClosureScheme n).HoldsIn (Fin.elim0 : Fin 0 → R)) ↔ IsRealClosed R := by
  rw [clockRealClosureScheme_holdsIn]
  constructor
  · rintro ⟨hs,ho⟩
    exact IsRealClosed.of_linearOrderedField
      (fun h => (hs _ h).imp (fun _ he => he.symm)) (fun {p} hp => ho p hp)
  · intro h
    let := h
    exact ⟨fun a ha => (IsSquare.of_nonneg ha).imp (fun _ he => he.symm),
      fun p hp => IsRealClosed.exists_isRoot_of_odd_natDegree hp⟩

theorem clockReal_isRoot_of_odd_natDegree (p : ℝ[X]) (hd : Odd p.natDegree) :
    ∃ x : ℝ, p.IsRoot x := by
  by_contra hn
  have hleft (x : ℝ) (hx : p.IsRoot x) : x < 0 := False.elim (hn ⟨x,hx⟩)
  have hright (x : ℝ) (hx : p.IsRoot x) : 0 < x := False.elim (hn ⟨x,hx⟩)
  have hd' : Odd (p.natDegree : ℤ) := by exact_mod_cast hd
  rcases le_total 0 p.leadingCoeff with hp|hp
  · have a := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hleft hp
    have b := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hright hp
    rw [Int.negOnePow_odd _ hd'] at b
    push_cast at b
    linarith
  · have a := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hleft hp
    have b := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos hright hp
    rw [Int.negOnePow_odd _ hd'] at b
    push_cast at b
    linarith

theorem clockReal_isRealClosed : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField
    (fun hx => ⟨Real.sqrt _, by simpa [pow_two] using (Real.sq_sqrt hx).symm⟩)
    (fun {p} hp => clockReal_isRoot_of_odd_natDegree p hp)

theorem clockReal_holdsRealClosureScheme (n : ℕ) :
    (clockRealClosureScheme n).Holds Fin.elim0 :=
  (ClockRingFormula.holdsInReal_eq _ _).mp
    ((clockRealClosureScheme_iff_isRealClosed.mpr clockReal_isRealClosed) n)

#print axioms clockRealClosureScheme_iff_isRealClosed
#print axioms clockReal_isRealClosed
end Vienna46
