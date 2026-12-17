/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import POLY.Semialgebraic.TarskiCompat435

public import POLY.Semialgebraic.Uniform
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs
public import TauCeti.RingTheory.Polynomial.Reductum
public import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex
import TauCeti.Algebra.Polynomial.Eval.Sign

/-!
# Tarski queries of integer polynomial families are uniformly semialgebraic

Let `P` and `Q` be polynomials in one variable whose coefficients are integer polynomials in the
parameters `x`. In every ordered real closed field `R` the Tarski query of the specializations of
`P` and `Q` at `x : σ → R` is a fixed function of the signs of finitely many fixed integer
polynomials in `x`, the same for every `R`. Consequently any condition on finitely many such
queries is uniformly semialgebraic.

The proof follows TauCeti's field-wise statement
`TauCeti.isSemialgebraic_setOf_tarskiQuery_map_eval`
(`TauCeti.Geometry.RealAlgebraic.Semialgebraic.Thom`) and observes that every polynomial it
constructs is built from `P` and `Q` by ring operations that commute with every coefficient
specialization: in the monic case the query is read off signed principal subresultant
coefficients of a remainder by `P`; in general the parameter space is stratified by the
specialized degree `d` of `P`, and on each stratum `P` is replaced by the integral normalization
of its reductum below `d + 1`.

## Main results

* `POLY.isUniformlySemialgebraic_tarskiQuery_map_eq`: one Tarski-query fiber is uniformly
  semialgebraic.
* `POLY.isUniformlySemialgebraic_tarskiQuery_map`: any condition on finitely many Tarski queries
  of an integer polynomial family is uniformly semialgebraic.

## TauCeti declarations used

`Polynomial.tarskiQuery`, `Polynomial.tarskiQuery_integralNormalization`,
`Polynomial.tarskiQuery_mem_Icc_natDegree`,
`Polynomial.tarskiQuery_eq_permanencesMinusVariations_signedPsc`, `Polynomial.signedPsc_map_map`,
`Polynomial.sign_eval₂_C_pow_mul_scaleRoots`, `Polynomial.map_reductum_natDegree_map_add_one`,
`Polynomial.natDegree_reductum_natDegree_map_add_one`.

## References

* S. Basu, R. Pollack, and M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  second edition, Chapters 2 and 4.
-/

public section

universe u

namespace POLY

open Polynomial hiding aeval
open MvPolynomial (aeval)
open TauCeti

variable {σ : Type*}

/-- On the coefficient specializations `f` where `P` maps to a nonzero polynomial of degree `d`,
the Tarski queries are those of the monic family obtained by clearing the leading coefficient of
the reductum of `P` below `d + 1`. -/
private theorem tarskiQuery_map_eq_integralNormalization {A R : Type*} [CommRing A] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] (f : A →+* R) {P : A[X]} (Q : A[X]) {d : ℕ}
    (hx : P.map f ≠ 0) (hd : (P.map f).natDegree = d) :
    tarskiQuery (P.map f) (Q.map f) =
      tarskiQuery ((P.reductum (d + 1)).integralNormalization.map f)
        ((C ((P.reductum (d + 1)).leadingCoeff ^ Q.natDegree) *
          Q.scaleRoots (P.reductum (d + 1)).leadingCoeff).map f) := by
  set a := (P.reductum (d + 1)).leadingCoeff
  have hmap : (P.reductum (d + 1)).map f = P.map f := by
    simpa only [hd] using map_reductum_natDegree_map_add_one f P
  have hdeg : ((P.reductum (d + 1)).map f).natDegree = (P.reductum (d + 1)).natDegree := by
    have h := natDegree_reductum_natDegree_map_add_one f P
    rw [hd] at h
    rw [h, hmap, hd]
  have hlc : (P.map f).leadingCoeff = f a := by
    simp only [← hmap, a, Polynomial.leadingCoeff, Polynomial.coeff_map, hdeg]
  have ha : f a ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr hx
  rw [← integralNormalization_map _ _ ha, hmap,
    tarskiQuery_integralNormalization fun z _ => ?_]
  rw [hlc, eval_map, sign_eval₂_C_pow_mul_scaleRoots _ _ ha, eval_map]

/-- For a monic root family `P`, the Tarski query of the specializations of `P` and `Q` is the
permanences minus variations of specialized signed principal subresultant coefficients, on each
stratum of the specialized degree of the remainder `(P' * Q) %ₘ P`. -/
private theorem tarskiQuery_map_eq_of_monic {A R : Type*} [CommRing A] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (f : A →+* R) {P : A[X]}
    (hP : P.Monic) (Q : A[X]) {e : ℕ}
    (he : (((derivative P * Q) %ₘ P).map f).natDegree = e) :
    tarskiQuery (P.map f) (Q.map f) =
      (((List.range (P.natDegree + 1)).reverse.map
        (signedPsc P (((derivative P * Q) %ₘ P).reductum (e + 1)) P.natDegree e)).map
          f).permanencesMinusVariations := by
  set H := (derivative P * Q) %ₘ P
  have hH : H.map f = (derivative (P.map f) * Q.map f) % P.map f := by
    rw [map_modByMonic _ hP, modByMonic_eq_mod _ (hP.map f), Polynomial.map_mul,
      derivative_map]
  rw [tarskiQuery_eq_permanencesMinusVariations_signedPsc, hP.natDegree_map, ← hH, he]
  have hred := map_reductum_natDegree_map_add_one f H
  rw [he] at hred
  rw [← hred, List.map_map]
  congr 2
  funext j
  exact signedPsc_map_map _ _ _ _ _ _

/-- The parameters at which a Tarski query of two specializations of integer polynomial families
has a prescribed value, provided the root family is monic. -/
private theorem isUniformlySemialgebraic_tarskiQuery_map_eq_of_monic
    (P Q : (MvPolynomial σ ℤ)[X]) (hP : P.Monic) (c : ℤ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      tarskiQuery (P.map (aeval x).toRingHom) (Q.map (aeval x).toRingHom) = c := by
  set H := (derivative P * Q) %ₘ P
  refine (IsUniformlySemialgebraic.iUnion (ι := Fin (H.natDegree + 1)) fun e =>
    (isUniformlySemialgebraic_natDegree_map_eq H e).and
      (isUniformlySemialgebraic_permanencesMinusVariations
        ((List.range (P.natDegree + 1)).reverse.map
          (signedPsc P (H.reductum (e + 1)) P.natDegree e)) c)).congr fun _ _ _ _ _ x => ?_
  constructor
  · rintro ⟨e, he, h⟩
    rwa [tarskiQuery_map_eq_of_monic _ hP Q he]
  · intro h
    exact ⟨⟨_, Nat.lt_succ_of_le natDegree_map_le⟩, rfl,
      (tarskiQuery_map_eq_of_monic _ hP Q rfl).symm.trans h⟩

/-- The parameters at which a Tarski query of two specializations of integer polynomial families
has a prescribed value form a uniformly semialgebraic family. The root family need not be monic:
its specialized degree may drop, and it may specialize to zero. -/
theorem isUniformlySemialgebraic_tarskiQuery_map_eq (P Q : (MvPolynomial σ ℤ)[X]) (c : ℤ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      tarskiQuery (P.map (aeval x).toRingHom) (Q.map (aeval x).toRingHom) = c := by
  -- On the stratum of specialized degree `d`, reduce to a monic family.
  have hpiece (d : ℕ) : IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      P.map (aeval x).toRingHom ≠ 0 ∧ (P.map (aeval x).toRingHom).natDegree = d ∧
        tarskiQuery (P.map (aeval x).toRingHom) (Q.map (aeval x).toRingHom) = c := by
    by_cases hPd : P.reductum (d + 1) = 0
    · refine (isUniformlySemialgebraic_const False).congr fun _ _ _ _ _ x =>
        ⟨False.elim, fun ⟨hx, hd, _⟩ => hx ?_⟩
      rw [← map_reductum_natDegree_map_add_one, hd, hPd, Polynomial.map_zero]
    set a := (P.reductum (d + 1)).leadingCoeff
    refine ((isUniformlySemialgebraic_map_eq_zero P).not.and
      ((isUniformlySemialgebraic_natDegree_map_eq P d).and
        (isUniformlySemialgebraic_tarskiQuery_map_eq_of_monic
          (P.reductum (d + 1)).integralNormalization (C (a ^ Q.natDegree) * Q.scaleRoots a)
          (monic_integralNormalization hPd) c))).congr fun _ _ _ _ _ x => ?_
    exact and_congr_right fun hx => and_congr_right fun hd => by
      rw [tarskiQuery_map_eq_integralNormalization _ Q hx hd]
  refine (((isUniformlySemialgebraic_map_eq_zero P).and
    (isUniformlySemialgebraic_const (c = 0))).or
      (IsUniformlySemialgebraic.iUnion (ι := Fin (P.natDegree + 1)) fun d =>
        hpiece d)).congr fun _ _ _ _ _ x => ?_
  by_cases hx : P.map (aeval x).toRingHom = 0
  · rw [hx]
    simp [tarskiQuery_zero_left, eq_comm]
  · simp only [hx, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨⟨_, Nat.lt_succ_of_le natDegree_map_le⟩, rfl, h⟩⟩

/-- Any condition on finitely many Tarski queries of an integer polynomial family is uniformly
semialgebraic. The queries have a common finite range bounded by the formal degree of the root
polynomial, so the condition is a finite disjunction of conjunctions of query fibers. -/
theorem isUniformlySemialgebraic_tarskiQuery_map {ι : Type*} [Finite ι]
    (P : (MvPolynomial σ ℤ)[X]) (Q : ι → (MvPolynomial σ ℤ)[X]) (Φ : (ι → ℤ) → Prop) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      Φ fun i => tarskiQuery (P.map (aeval x).toRingHom) ((Q i).map (aeval x).toRingHom) := by
  let V := Set.Icc (-(P.natDegree : ℤ)) (P.natDegree : ℤ)
  have : Finite V := (Set.finite_Icc _ _).to_subtype
  refine (IsUniformlySemialgebraic.iUnion (ι := ι → V) fun v =>
    (isUniformlySemialgebraic_const (Φ fun i => (v i : ℤ))).and
      (IsUniformlySemialgebraic.iInter fun i =>
        isUniformlySemialgebraic_tarskiQuery_map_eq P (Q i) (v i))).congr
    fun R _ _ _ _ x => ?_
  have hmem (i : ι) :
      tarskiQuery (P.map (aeval x).toRingHom) ((Q i).map (aeval x).toRingHom) ∈ V := by
    have h := tarskiQuery_mem_Icc_natDegree (P.map (aeval x).toRingHom)
      ((Q i).map (aeval x).toRingHom)
    have hle : ((P.map (aeval x).toRingHom).natDegree : ℤ) ≤ P.natDegree := by
      exact_mod_cast natDegree_map_le
    exact ⟨by grind, by grind⟩
  constructor
  · rintro ⟨v, hv, heq⟩
    convert hv using 1
    funext i
    exact heq i
  · intro h
    exact ⟨fun i => ⟨_, hmem i⟩, h, fun _ => rfl⟩

end POLY
