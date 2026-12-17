/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Algebra.Polynomial.Eval.Infinity
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine

/-!
# Realizability of a sign condition on the whole line

Let `R` be an ordered real closed field and `Q : J → R[X]` a finite family of polynomials. Put
`C = TauCeti.SignDetermination.sampleProduct Q`, the product of the nonzero members of the family.
A sign condition `τ : J → SignType` is realized at some point of `R` if and only if it is realized
at a root of `C * C'`, or it is the sign condition of the family at `+∞`
(`sign (Q j).leadingCoeff`), or at `-∞` (`sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree)`).
This is Lemma 2.75 of Basu–Pollack–Roy. The root clause is decided by the Ben-Or–Kozen–Reif
inversion of the Tarski queries of `C * C'` against the products `∏ j, Q j ^ e j`,
`e : J → Fin 3`, so that realizability is expressed by finitely many Tarski queries and the signs
of finitely many leading coefficients. No topology and no Archimedean hypothesis is used.

The proof reuses TauCeti's whole-line sampling: every realized sign condition is realized at a
point of `Polynomial.signSamples C` (`TauCeti.SignDetermination.exists_mem_signSamples_sign_eq`),
that is at a root of `C`, a root of `C'`, or one of two outer points beyond all roots of `C`.
Beyond all roots of `C` every nonzero member has constant sign, which is its sign at infinity
(`Polynomial.exists_sign_atTop`, `Polynomial.exists_sign_atBot`, `Polynomial.sign_eval_const`).

## Main results

* `POLY.SignDetermination.sign_eval_eq_sign_leadingCoeff_of_forall_lt`,
  `POLY.SignDetermination.sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt`: signs beyond all
  roots of `C` are the signs at `±∞`.
* `POLY.SignDetermination.exists_sign_eval_eq_iff`: **BPR Lemma 2.75**.
* `POLY.SignDetermination.exists_sign_eval_eq_iff_tarskiQuery`: the same with the root clause
  expressed by Tarski queries (BPR Corollary 2.73).

## TauCeti declarations used

`TauCeti.SignDetermination.sampleProduct`, `TauCeti.SignDetermination.dvd_sampleProduct`,
`TauCeti.SignDetermination.sampleProduct_ne_zero`,
`TauCeti.SignDetermination.exists_mem_signSamples_sign_eq`,
`TauCeti.SignDetermination.fullInverse`, `Polynomial.fullInverse_mulVec_tarskiQuery`,
`Finset.signCount_pos`, `Polynomial.mem_signSamples`, `Polynomial.sign_eval_const`,
`Polynomial.exists_sign_atTop`, `Polynomial.exists_sign_atBot`, `List.exists_signs_atTop`,
`List.exists_signs_atBot`.

## References

* S. Basu, R. Pollack, and M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 2.4, Corollary 2.73 and Lemma 2.75 (pp. 66–67).
-/

public section

namespace POLY.SignDetermination

open Polynomial Finset SignType TauCeti.SignDetermination
open scoped Matrix

variable {R J : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [Fintype J]

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- A zero of a nonzero member of the family is a root of its sampling polynomial. -/
private theorem mem_roots_sampleProduct (Q : J → R[X]) {j : J} (hj : Q j ≠ 0) {z : R}
    (hz : (Q j).eval z = 0) : z ∈ (sampleProduct Q).roots.toFinset :=
  Multiset.mem_toFinset.mpr ((mem_roots (sampleProduct_ne_zero Q)).mpr
    (eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Q hj) hz))

/-- To the right of every root of the sampling polynomial `sampleProduct Q`, every member of the
family has the sign of its leading coefficient, its sign at `+∞`. -/
theorem sign_eval_eq_sign_leadingCoeff_of_forall_lt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, r < b) (j : J) :
    sign ((Q j).eval b) = sign (Q j).leadingCoeff := by
  by_cases hj : Q j = 0
  · simp [hj]
  obtain ⟨B, hB⟩ := (Q j).exists_sign_atTop
  have hx : B < max B b + 1 := (le_max_left B b).trans_lt (lt_add_one _)
  rw [← hB _ hx]
  exact (Q j).sign_eval_const ((le_max_right B b).trans (le_add_of_nonneg_right zero_le_one))
    fun z hz hz0 => (hb z (mem_roots_sampleProduct Q hj hz0)).not_ge hz.1

/-- To the left of every root of the sampling polynomial `sampleProduct Q`, every member `Q j` of
the family has the sign of `(Q j).leadingCoeff * (-1) ^ (Q j).natDegree`, its sign at `-∞`. -/
theorem sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt (Q : J → R[X]) {b : R}
    (hb : ∀ r ∈ (sampleProduct Q).roots.toFinset, b < r) (j : J) :
    sign ((Q j).eval b) = sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) := by
  by_cases hj : Q j = 0
  · simp [hj]
  obtain ⟨B, hB⟩ := (Q j).exists_sign_atBot
  have hx : min B b - 1 < B := (sub_one_lt _).trans_le (min_le_left B b)
  rw [← hB _ hx]
  exact ((Q j).sign_eval_const ((sub_le_self _ zero_le_one).trans (min_le_right B b))
    fun z hz hz0 => (hb z (mem_roots_sampleProduct Q hj hz0)).not_ge hz.2).symm

omit [IsRealClosed R] in
/-- A root of a nonzero polynomial or of its derivative is a root of `p * p'`. -/
private theorem mem_roots_mul_derivative {p : R[X]} (hp : p ≠ 0) {y : R}
    (hy : y ∈ p.roots.toFinset ∨ y ∈ (derivative p).roots.toFinset) :
    y ∈ (p * derivative p).roots.toFinset := by
  simp only [Multiset.mem_toFinset, mem_roots'] at hy ⊢
  have hd : derivative p ≠ 0 := by
    rcases hy with ⟨-, hy⟩ | ⟨hd, -⟩
    · rw [Ne, derivative_eq_zero]
      intro h0
      rw [IsRoot.def, eq_C_of_natDegree_eq_zero h0, eval_C] at hy
      exact hp (by rw [eq_C_of_natDegree_eq_zero h0, hy, C_0])
    · exact hd
  exact ⟨mul_ne_zero hp hd, root_mul.mpr (hy.imp And.right And.right)⟩

/-- **BPR Lemma 2.75.** A sign condition `τ` on a finite family `Q` of polynomials over an
ordered real closed field is realized at some point if and only if it is realized at a root of
`C * C'`, where `C = sampleProduct Q` is the product of the nonzero members, or it is the sign
condition of the family at `+∞`, or at `-∞`. -/
theorem exists_sign_eval_eq_iff (Q : J → R[X]) (τ : J → SignType) :
    (∃ x : R, ∀ j, sign ((Q j).eval x) = τ j) ↔
      (∃ r ∈ (sampleProduct Q * derivative (sampleProduct Q)).roots.toFinset,
          ∀ j, sign ((Q j).eval r) = τ j) ∨
        (∀ j, sign (Q j).leadingCoeff = τ j) ∨
        (∀ j, sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hsign⟩ := exists_mem_signSamples_sign_eq Q x
    have hτ (j : J) : sign ((Q j).eval y) = τ j := (hsign j).trans (hx j)
    set C := sampleProduct Q
    set S := ∑ z ∈ C.roots.toFinset, |z|
    have hS (r : R) (hr : r ∈ C.roots.toFinset) : |r| ≤ S :=
      single_le_sum (fun z _ => abs_nonneg z) hr
    rw [mem_signSamples] at hy
    rcases hy with hy | hy | rfl | rfl
    · exact Or.inl ⟨y, mem_roots_mul_derivative (sampleProduct_ne_zero Q) (Or.inl hy), hτ⟩
    · exact Or.inl ⟨y, mem_roots_mul_derivative (sampleProduct_ne_zero Q) (Or.inr hy), hτ⟩
    · refine Or.inr (Or.inr fun j => ?_)
      rw [← hτ j, sign_eval_eq_sign_leadingCoeff_mul_of_forall_gt Q (fun r hr => ?_)]
      linarith [neg_abs_le r, hS r hr]
    · refine Or.inr (Or.inl fun j => ?_)
      rw [← hτ j, sign_eval_eq_sign_leadingCoeff_of_forall_lt Q (fun r hr => ?_)]
      linarith [le_abs_self r, hS r hr]
  · rintro (⟨r, -, hr⟩ | htop | hbot)
    · exact ⟨r, hr⟩
    · obtain ⟨B, hB⟩ := List.exists_signs_atTop (univ.toList.map Q)
      exact ⟨B + 1, fun j => (hB (Q j) (by simp) _ (lt_add_one B)).trans (htop j)⟩
    · obtain ⟨B, hB⟩ := List.exists_signs_atBot (univ.toList.map Q)
      exact ⟨B - 1, fun j => (hB (Q j) (by simp) _ (sub_one_lt B)).trans (hbot j)⟩

/-- **BPR Lemma 2.75, Tarski-query form.** A sign condition `τ` on a finite family `Q` is
realized at some point if and only if the `τ`-entry of the Ben-Or–Kozen–Reif inverse applied to
the Tarski queries of `C * C'` (`C = sampleProduct Q`) against the products `∏ j, Q j ^ e j` is
positive, or `τ` is the sign condition of the family at `+∞` or at `-∞`. -/
theorem exists_sign_eval_eq_iff_tarskiQuery [DecidableEq J] (Q : J → R[X]) (τ : J → SignType) :
    (∃ x : R, ∀ j, sign ((Q j).eval x) = τ j) ↔
      0 < (fullInverse J *ᵥ fun e : J → Fin 3 =>
          (tarskiQuery (sampleProduct Q * derivative (sampleProduct Q))
            (∏ j, Q j ^ (e j).val) : ℚ)) τ ∨
        (∀ j, sign (Q j).leadingCoeff = τ j) ∨
        (∀ j, sign ((Q j).leadingCoeff * (-1) ^ (Q j).natDegree) = τ j) := by
  rw [exists_sign_eval_eq_iff, fullInverse_mulVec_tarskiQuery, Nat.cast_pos, signCount_pos]

end POLY.SignDetermination
