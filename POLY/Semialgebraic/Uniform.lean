/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finite.Sigma
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Uniformly semialgebraic families

A property of points `x : σ → R`, given for every ordered real closed field `R` (in a fixed
universe), is *uniformly semialgebraic* if it is one fixed condition on the signs of the values
of finitely many fixed polynomials with integer coefficients, the same for every field. This is
the semantic form of a quantifier-free formula of ordered rings without parameters
(`FirstOrder.Language.BoundedFormula.IsQF.exists_realize_iff_sign`), and quantifier elimination
for the theory of real closed fields says that the uniformly semialgebraic families are closed
under projection (Bochnak–Coste–Roy, Theorem 1.4.2 and Proposition 1.4.6; Basu–Pollack–Roy,
Theorem 2.77).

This file sets up the notion and its Boolean closure properties, and shows that the basic
coefficient conditions on a polynomial family with integer coefficients are uniformly
semialgebraic: the vanishing of the specialized family, its specialized degree, the sign of its
specialized leading coefficient, and the permanences minus variations of a list of values.

## Main definitions

* `POLY.RealClosedPred σ`: a property of points of `σ → R`, given for every ordered real closed
  field `R` of a fixed universe.
* `POLY.IsUniformlySemialgebraic`: such a property is a fixed sign condition on finitely many
  fixed integer polynomials.

## Main results

* `POLY.isUniformlySemialgebraic_sign`: sign conditions on integer polynomials.
* `POLY.IsUniformlySemialgebraic.combine`: closure under finite Boolean combinations, with the
  special cases `not`, `and`, `or`, `iInter`, `iUnion`.
* `POLY.IsUniformlySemialgebraic.comp`: closure under renaming of the variables.
* `POLY.IsUniformlySemialgebraic.isSemialgebraic`: the realization in a fixed field is
  semialgebraic.
* `POLY.isUniformlySemialgebraic_map_eq_zero`,
  `POLY.isUniformlySemialgebraic_natDegree_map_eq`,
  `POLY.isUniformlySemialgebraic_sign_leadingCoeff_map`,
  `POLY.isUniformlySemialgebraic_sign_leadingCoeff_mul_neg_one_pow_map`: coefficient conditions on
  the specialization of a polynomial family with integer coefficients.

## TauCeti declarations used

`TauCeti.IsSemialgebraic`, `TauCeti.isSemialgebraic_setOf_sign_eval`,
`List.permanencesMinusVariations_map_sign`.

## References

* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), Section 1.4
  (pp. 17–20).
* S. Basu, R. Pollack, and M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 2.4.
-/

public section

universe u

namespace POLY

open MvPolynomial Polynomial

variable {σ τ : Type*}

/-- A property of points `x : σ → R`, given for every ordered real closed field `R` in the
universe `u`. -/
abbrev RealClosedPred (σ : Type*) : Type _ :=
  ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
    (σ → R) → Prop

/-- A property `S` of points, given for every ordered real closed field, is *uniformly
semialgebraic* if there are finitely many polynomials `p i` with integer coefficients and a
condition `Φ` on their signs such that, in every ordered real closed field `R`, `S R x` holds
exactly when `Φ` holds of the signs of the values `p i (x)`. -/
@[expose] def IsUniformlySemialgebraic (S : RealClosedPred.{u} σ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → MvPolynomial σ ℤ) (Φ : (Fin m → SignType) → Prop),
    ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (x : σ → R), S R x ↔ Φ fun i => SignType.sign (aeval x (p i))

/-- A condition on the signs of finitely many integer polynomials is uniformly semialgebraic. -/
theorem isUniformlySemialgebraic_sign {ι : Type*} [Finite ι] (p : ι → MvPolynomial σ ℤ)
    (Φ : (ι → SignType) → Prop) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x => Φ fun i => SignType.sign (aeval x (p i)) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨m, fun j => p (e.symm j), fun s => Φ fun i => s (e i), fun R _ _ _ _ x => ?_⟩
  simp only [Equiv.symm_apply_apply]

/-- A property that agrees pointwise in every field with a uniformly semialgebraic one is
uniformly semialgebraic. -/
theorem IsUniformlySemialgebraic.congr {S T : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S)
    (h : ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      (x : σ → R), S R x ↔ T R x) :
    IsUniformlySemialgebraic T := by
  obtain ⟨m, p, Φ, hS⟩ := hS
  exact ⟨m, p, Φ, fun R _ _ _ _ x => (h R x).symm.trans (hS R x)⟩

/-- **Boolean combinations.** A fixed condition `F` on finitely many uniformly semialgebraic
properties is uniformly semialgebraic. -/
theorem IsUniformlySemialgebraic.combine {ι : Type*} [Finite ι] {S : ι → RealClosedPred.{u} σ}
    (hS : ∀ i, IsUniformlySemialgebraic (S i)) (F : (ι → Prop) → Prop) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => F fun i => S i R x := by
  choose m p Φ h using hS
  refine (isUniformlySemialgebraic_sign (fun k : Σ i, Fin (m i) => p k.1 k.2)
    fun s => F fun i => Φ i fun j => s ⟨i, j⟩).congr fun R _ _ _ _ x => ?_
  have hfun : (fun i => S i R x) = fun i => Φ i fun j => SignType.sign (aeval x (p i j)) :=
    funext fun i => propext (h i R x)
  rw [hfun]

/-- A constant property is uniformly semialgebraic. -/
theorem isUniformlySemialgebraic_const (P : Prop) :
    IsUniformlySemialgebraic.{u} (σ := σ) fun _ _ _ _ _ _ => P :=
  isUniformlySemialgebraic_sign (ι := Empty) (fun e => e.elim) fun _ => P

/-- The negation of a uniformly semialgebraic property is uniformly semialgebraic. -/
theorem IsUniformlySemialgebraic.not {S : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ¬ S R x :=
  (IsUniformlySemialgebraic.combine (ι := Unit) (fun _ => hS) fun g => ¬ g ()).congr
    fun _ _ _ _ _ _ => Iff.rfl

/-- A binary Boolean combination of uniformly semialgebraic properties is uniformly
semialgebraic. -/
theorem IsUniformlySemialgebraic.combine₂ {S T : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (hT : IsUniformlySemialgebraic T) (F : Prop → Prop → Prop) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => F (S R x) (T R x) :=
  (IsUniformlySemialgebraic.combine (S := fun b => cond b S T) (fun b => by cases b <;> assumption)
    fun g => F (g true) (g false)).congr fun _ _ _ _ _ _ => Iff.rfl

/-- The conjunction of uniformly semialgebraic properties is uniformly semialgebraic. -/
theorem IsUniformlySemialgebraic.and {S T : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (hT : IsUniformlySemialgebraic T) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => S R x ∧ T R x :=
  hS.combine₂ hT (· ∧ ·)

/-- The disjunction of uniformly semialgebraic properties is uniformly semialgebraic. -/
theorem IsUniformlySemialgebraic.or {S T : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (hT : IsUniformlySemialgebraic T) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => S R x ∨ T R x :=
  hS.combine₂ hT (· ∨ ·)

/-- A finite conjunction of uniformly semialgebraic properties is uniformly semialgebraic. -/
theorem IsUniformlySemialgebraic.iInter {ι : Type*} [Finite ι] {S : ι → RealClosedPred.{u} σ}
    (hS : ∀ i, IsUniformlySemialgebraic (S i)) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ∀ i, S i R x :=
  IsUniformlySemialgebraic.combine hS fun g => ∀ i, g i

/-- A finite disjunction of uniformly semialgebraic properties is uniformly semialgebraic. -/
theorem IsUniformlySemialgebraic.iUnion {ι : Type*} [Finite ι] {S : ι → RealClosedPred.{u} σ}
    (hS : ∀ i, IsUniformlySemialgebraic (S i)) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ∃ i, S i R x :=
  IsUniformlySemialgebraic.combine hS fun g => ∃ i, g i

/-- Renaming the variables preserves uniform semialgebraicity: if `S` is uniformly
semialgebraic on `σ → R`, so is `y ↦ S (y ∘ f)` on `τ → R`. -/
theorem IsUniformlySemialgebraic.comp {S : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (f : σ → τ) :
    IsUniformlySemialgebraic fun R _ _ _ _ (y : τ → R) => S R (y ∘ f) := by
  obtain ⟨m, p, Φ, hS⟩ := hS
  exact ⟨m, fun i => rename f (p i), Φ, fun R _ _ _ _ y => by simp only [hS R, aeval_rename]⟩

/-- In a fixed ordered real closed field, a uniformly semialgebraic property defines a
semialgebraic set. -/
theorem IsUniformlySemialgebraic.isSemialgebraic {S : RealClosedPred.{u} σ}
    (hS : IsUniformlySemialgebraic S) (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] :
    TauCeti.IsSemialgebraic {x : σ → R | S R x} := by
  obtain ⟨m, p, Φ, hS⟩ := hS
  convert TauCeti.isSemialgebraic_setOf_sign_eval (fun i => (p i).map (Int.castRingHom R)) Φ
    using 3 with x
  simp only [hS R, aeval_def, algebraMap_int_eq, MvPolynomial.eval_map]

/-- The set where an integer polynomial has a prescribed sign is uniformly semialgebraic. -/
theorem isUniformlySemialgebraic_sign_eq (p : MvPolynomial σ ℤ) (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x => SignType.sign (aeval x p) = ε :=
  (isUniformlySemialgebraic_sign (ι := Unit) (fun _ => p) fun s => s () = ε).congr
    fun _ _ _ _ _ _ => Iff.rfl

/-- A condition on the permanences minus variations of the values of finitely many integer
polynomials is uniformly semialgebraic, since the statistic depends only on the signs of the
values. -/
theorem isUniformlySemialgebraic_permanencesMinusVariations (l : List (MvPolynomial σ ℤ))
    (c : ℤ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      (l.map (aeval x).toRingHom).permanencesMinusVariations = c := by
  refine (isUniformlySemialgebraic_sign (fun i : Fin l.length => l[i])
    fun ε => (List.ofFn ε).permanencesMinusVariations = c).congr fun R _ _ _ _ x => ?_
  rw [← List.permanencesMinusVariations_map_sign (l.map _), List.map_map,
    ← List.ofFn_getElem_eq_map l]
  rfl

/-! ### Coefficient conditions on integer polynomial families -/

/-- The parameters at which the coefficients of an integer polynomial family of index in `s`
vanish form a uniformly semialgebraic family. -/
theorem isUniformlySemialgebraic_forall_coeff_eq_zero (P : (MvPolynomial σ ℤ)[X])
    (s : Set ℕ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x => ∀ n ∈ s, aeval x (P.coeff n) = 0 := by
  refine (IsUniformlySemialgebraic.combine (ι := P.support)
    (fun n => isUniformlySemialgebraic_sign_eq (P.coeff n) 0)
      fun g => ∀ n : P.support, (n : ℕ) ∈ s → g n).congr fun R _ _ _ _ x => ?_
  simp only [sign_eq_zero_iff]
  refine ⟨fun h n hn => ?_, fun h n hn => h n.1 hn⟩
  by_cases hP : n ∈ P.support
  · exact h ⟨n, hP⟩ hn
  · rw [Polynomial.notMem_support_iff.mp hP, map_zero]

/-- The parameters at which an integer polynomial family specializes to zero. -/
theorem isUniformlySemialgebraic_map_eq_zero (P : (MvPolynomial σ ℤ)[X]) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      P.map (aeval x).toRingHom = 0 :=
  (isUniformlySemialgebraic_forall_coeff_eq_zero P Set.univ).congr fun _ _ _ _ _ _ =>
    ⟨fun h => by ext n; simp [h], fun h n _ => by simpa using congrArg (·.coeff n) h⟩

/-- The parameters at which the specialization of an integer polynomial family has degree at most
`d`. -/
theorem isUniformlySemialgebraic_natDegree_map_le (P : (MvPolynomial σ ℤ)[X]) (d : ℕ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      (P.map (aeval x).toRingHom).natDegree ≤ d :=
  (isUniformlySemialgebraic_forall_coeff_eq_zero P (Set.Ioi d)).congr fun _ _ _ _ _ _ => by
    simp [Polynomial.natDegree_le_iff_coeff_eq_zero]

/-- The parameters at which the specialization of an integer polynomial family has degree exactly
`d`. The zero specializations have degree `0`. -/
theorem isUniformlySemialgebraic_natDegree_map_eq (P : (MvPolynomial σ ℤ)[X]) (d : ℕ) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      (P.map (aeval x).toRingHom).natDegree = d := by
  cases d with
  | zero =>
    exact (isUniformlySemialgebraic_natDegree_map_le P 0).congr fun _ _ _ _ _ _ => by simp
  | succ d =>
    exact ((isUniformlySemialgebraic_natDegree_map_le P (d + 1)).and
      (isUniformlySemialgebraic_natDegree_map_le P d).not).congr fun _ _ _ _ _ _ => by omega

/-- The sign of an integer polynomial `c d`, with `d` the degree of the specialization of an
integer polynomial family, is uniformly semialgebraic. -/
private theorem isUniformlySemialgebraic_sign_natDegree_map (P : (MvPolynomial σ ℤ)[X])
    (c : ℕ → MvPolynomial σ ℤ) (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      SignType.sign (aeval x (c (P.map (aeval x).toRingHom).natDegree)) = ε := by
  refine (IsUniformlySemialgebraic.iUnion (ι := Fin (P.natDegree + 1)) fun d =>
    (isUniformlySemialgebraic_natDegree_map_eq P d).and
      (isUniformlySemialgebraic_sign_eq (c d) ε)).congr fun R _ _ _ _ x => ?_
  constructor
  · rintro ⟨d, hd, h⟩
    rwa [hd]
  · intro h
    exact ⟨⟨_, Nat.lt_succ_of_le Polynomial.natDegree_map_le⟩, rfl, h⟩

/-- The sign of the leading coefficient of the specialization of an integer polynomial family,
its sign at `+∞`, is uniformly semialgebraic. -/
theorem isUniformlySemialgebraic_sign_leadingCoeff_map (P : (MvPolynomial σ ℤ)[X])
    (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      SignType.sign (P.map (aeval x).toRingHom).leadingCoeff = ε :=
  (isUniformlySemialgebraic_sign_natDegree_map P P.coeff ε).congr fun _ _ _ _ _ _ => by
    rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
    rfl

/-- The sign of `p.leadingCoeff * (-1) ^ p.natDegree` for the specialization `p` of an integer
polynomial family, its sign at `-∞`, is uniformly semialgebraic. -/
theorem isUniformlySemialgebraic_sign_leadingCoeff_mul_neg_one_pow_map
    (P : (MvPolynomial σ ℤ)[X]) (ε : SignType) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      SignType.sign ((P.map (aeval x).toRingHom).leadingCoeff *
        (-1) ^ (P.map (aeval x).toRingHom).natDegree) = ε :=
  (isUniformlySemialgebraic_sign_natDegree_map P (fun d => P.coeff d * (-1) ^ d) ε).congr
    fun _ _ _ _ _ _ => by
      rw [Polynomial.leadingCoeff, Polynomial.coeff_map, map_mul, map_pow, map_neg, map_one]
      rfl

end POLY
