/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import POLY.Semialgebraic.Realizable
public import POLY.Semialgebraic.UniformTarskiQuery

/-!
# The Tarski–Seidenberg projection theorem, uniformly in the real closed field

Let `S` be a uniformly semialgebraic property of points of `R ^ (n + 1)`: one fixed sign
condition on finitely many fixed integer polynomials, read in every ordered real closed field
`R`. Then its projection `x ↦ ∃ t, S (t, x)` is again uniformly semialgebraic. This is the
Tarski–Seidenberg theorem in its uniform form, equivalently quantifier elimination for the theory
of real closed fields (Bochnak–Coste–Roy, Theorem 1.4.2 and Proposition 1.4.6; Basu–Pollack–Roy,
Theorems 2.76 and 2.77). Over a fixed field it gives the projection theorem for semialgebraic sets
with arbitrary coefficients in the field, and so the instance
`TauCeti.HasSemialgebraicProjections R`.

The proof is algebraic; no topology is used. A sign condition on finitely many polynomials is a
finite disjunction of the conditions that the univariate family `t ↦ Q i (x, t)` realizes a sign
condition `τ`. By BPR Lemma 2.75 (`POLY.SignDetermination.exists_sign_eval_eq_iff_tarskiQuery`)
realizability is decided by finitely many Tarski queries and the signs of the members at `±∞`.
The parameter space is stratified by the set `B` of members that do not specialize to zero; on
the stratum of `B`, the sampling polynomial of the specialized family is the specialization of the
fixed product `∏ i ∈ B, Q i`. Tarski queries of specialized integer polynomial families are
uniformly semialgebraic (`POLY.isUniformlySemialgebraic_tarskiQuery_map`), and so are the signs
of the leading coefficients. The descriptions are built from the integer polynomials `Q i` by
ring operations that commute with every specialization, so they do not depend on the field.

Polynomials with coefficients in a fixed field `R` are specializations of integer polynomials in
additional variables indexed by `R`, so the field-wise projection theorem is a corollary.

## Main results

* `POLY.isUniformlySemialgebraic_exists_sign_eval_map_eq`: **uniform parametric
  realizability**. The parameters at which a sign condition is realized by a specialized integer
  polynomial family form a uniformly semialgebraic family.
* `POLY.IsUniformlySemialgebraic.exists_optionElim`,
  `POLY.IsUniformlySemialgebraic.forall_optionElim`: **uniform Tarski–Seidenberg**. Existential
  and universal quantification over one coordinate preserve uniform semialgebraicity.
* `POLY.exists_map_aeval_sumElim_eq`: polynomials with coefficients in a field are
  specializations of integer polynomials.
* `POLY.isSemialgebraic_setOf_exists_sign_eval_map_eq`: parametric realizability over a fixed
  ordered real closed field, for polynomial families with coefficients in the field.
* `POLY.isSemialgebraic_image_tail_of_isRealClosed`: **Tarski–Seidenberg** over every ordered real
  closed field.
* `POLY.hasSemialgebraicProjections_of_isRealClosed`: the instance
  `TauCeti.HasSemialgebraicProjections R`.

## TauCeti declarations used

`TauCeti.IsSemialgebraic`, `TauCeti.HasSemialgebraicProjections`,
`TauCeti.IsSemialgebraic.exists_eq_setOf_sign_eval`, `TauCeti.IsSemialgebraic.biUnion`,
`TauCeti.IsSemialgebraic.preimage_eval`, `TauCeti.SignDetermination.sampleProduct_def`,
`TauCeti.SignDetermination.fullInverse`.

## References

* S. Basu, R. Pollack, and M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  second edition, Section 2.4, Lemma 2.75 and Theorems 2.76–2.77 (pp. 67–69).
* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer (1998),
  Theorem 1.4.2, Proposition 1.4.6 (pp. 17–20) and Theorem 2.2.1.
-/

public section

universe u

namespace POLY

open Polynomial hiding aeval
open MvPolynomial (aeval)
open Set TauCeti TauCeti.SignDetermination
open scoped Matrix

variable {σ ι : Type*}

section Specialization

variable {A R : Type*} [CommRing A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- On the stratum of coefficient specializations `f` where exactly the members indexed by `B`
are nonzero, the sampling polynomial of the specialized family is the specialization of
`∏ i ∈ B, Q i`. -/
private theorem sampleProduct_map [Fintype ι] (f : A →+* R) {Q : ι → A[X]} {B : Finset ι}
    (hB : ∀ i, (Q i).map f ≠ 0 ↔ i ∈ B) :
    sampleProduct (fun i => (Q i).map f) = (∏ i ∈ B, Q i).map f := by
  classical
  rw [sampleProduct_def, Polynomial.map_prod]
  congr 1
  ext i
  simp [hB]

/-- On the stratum where exactly the members indexed by `B` are nonzero, realizability of a sign
condition by a specialized family is decided by Tarski queries of fixed polynomial families,
specialized, and by the signs of the specialized members at `±∞` (BPR Lemma 2.75 with
parameters). -/
private theorem exists_sign_eval_map_eq_iff [Fintype ι] [DecidableEq ι] (f : A →+* R)
    (Q : ι → A[X]) (τ : ι → SignType) {B : Finset ι} (hB : ∀ i, (Q i).map f ≠ 0 ↔ i ∈ B) :
    (∃ t : R, ∀ i, SignType.sign (((Q i).map f).eval t) = τ i) ↔
      0 < (fullInverse ι *ᵥ fun e : ι → Fin 3 => (tarskiQuery
          (((∏ i ∈ B, Q i) * derivative (∏ i ∈ B, Q i)).map f)
          ((∏ j, Q j ^ (e j).val).map f) : ℚ)) τ ∨
        (∀ j, SignType.sign ((Q j).map f).leadingCoeff = τ j) ∨
        (∀ j, SignType.sign (((Q j).map f).leadingCoeff * (-1) ^ ((Q j).map f).natDegree) =
          τ j) := by
  rw [SignDetermination.exists_sign_eval_eq_iff_tarskiQuery, sampleProduct_map f hB,
    Polynomial.map_mul, ← Polynomial.derivative_map]
  simp only [Polynomial.map_prod, Polynomial.map_pow]

end Specialization

/-- The parameters at which exactly the members indexed by `B` of a finite integer polynomial
family have nonzero specializations. -/
private theorem isUniformlySemialgebraic_map_ne_zero_iff_mem [Finite ι]
    (Q : ι → (MvPolynomial σ ℤ)[X]) (B : Set ι) :
    IsUniformlySemialgebraic.{u} fun _ _ _ _ _ x =>
      ∀ i, (Q i).map (aeval x).toRingHom ≠ 0 ↔ i ∈ B :=
  (IsUniformlySemialgebraic.iInter fun i =>
    ((isUniformlySemialgebraic_map_eq_zero (Q i)).not.and
      (isUniformlySemialgebraic_const (i ∈ B))).or
      ((isUniformlySemialgebraic_map_eq_zero (Q i)).and
        (isUniformlySemialgebraic_const (i ∉ B)))).congr fun _ _ _ _ _ _ =>
    forall_congr' fun _ => by tauto

/-- **Uniform parametric realizability** (BPR Theorem 2.76, main step). For a finite family `Q`
of polynomials in one variable `t` whose coefficients are integer polynomials in the parameters
`x`, and a sign condition `τ`, the parameters `x` for which some `t` realizes `τ` form a uniformly
semialgebraic family: one fixed sign condition on fixed integer polynomials in `x` decides
realizability in every ordered real closed field. -/
theorem isUniformlySemialgebraic_exists_sign_eval_map_eq [Finite ι]
    (Q : ι → (MvPolynomial σ ℤ)[X]) (τ : ι → SignType) :
    IsUniformlySemialgebraic.{u} fun R _ _ _ _ x =>
      ∃ t : R, ∀ i, SignType.sign (((Q i).map (aeval x).toRingHom).eval t) = τ i := by
  classical
  have := Fintype.ofFinite ι
  let G (B : Finset ι) : (MvPolynomial σ ℤ)[X] := (∏ i ∈ B, Q i) * derivative (∏ i ∈ B, Q i)
  let H (e : ι → Fin 3) : (MvPolynomial σ ℤ)[X] := ∏ j, Q j ^ (e j).val
  let Φ : ((ι → Fin 3) → ℤ) → Prop := fun v => 0 < (fullInverse ι *ᵥ fun e => (v e : ℚ)) τ
  refine (IsUniformlySemialgebraic.iUnion (ι := Finset ι) fun B =>
    (isUniformlySemialgebraic_map_ne_zero_iff_mem Q (B : Set ι)).and
      ((isUniformlySemialgebraic_tarskiQuery_map (G B) H Φ).or
        ((IsUniformlySemialgebraic.iInter fun j =>
          isUniformlySemialgebraic_sign_leadingCoeff_map (Q j) (τ j)).or
        (IsUniformlySemialgebraic.iInter fun j =>
          isUniformlySemialgebraic_sign_leadingCoeff_mul_neg_one_pow_map (Q j) (τ j))))).congr
    fun _ _ _ _ _ x => ?_
  simp only [Finset.mem_coe, G, H, Φ]
  constructor
  · rintro ⟨B, hB, h⟩
    exact (exists_sign_eval_map_eq_iff _ Q τ hB).mpr h
  · intro h
    have hB (i : ι) : (Q i).map (aeval x).toRingHom ≠ 0 ↔
        i ∈ Finset.univ.filter fun i => (Q i).map (aeval x).toRingHom ≠ 0 := by
      rw [Finset.mem_filter]
      simp
    exact ⟨_, hB, (exists_sign_eval_map_eq_iff _ Q τ hB).mp h⟩

/-- Evaluating an integer polynomial in the variables `Option σ` at the point with coordinate `t`
at `none` and `x` elsewhere is evaluating at `t` the univariate polynomial
`MvPolynomial.optionEquivLeft` specialized at `x`. -/
theorem aeval_optionElim_eq_eval_map_optionEquivLeft {R : Type*} [CommRing R]
    (p : MvPolynomial (Option σ) ℤ) (t : R) (x : σ → R) :
    aeval (fun o => o.elim t x) p =
      ((MvPolynomial.optionEquivLeft ℤ σ p).map (aeval x).toRingHom).eval t := by
  have h : (aeval (fun o : Option σ => o.elim t x)).toRingHom =
      (evalRingHom t).comp ((mapRingHom (aeval x).toRingHom).comp
        (MvPolynomial.optionEquivLeft ℤ σ).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) fun o => ?_
    cases o <;> simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]
  exact congrArg (· p) h

/-- **Uniform Tarski–Seidenberg theorem** (BCR Theorem 1.4.2, BPR Theorem 2.77). If `S` is a
uniformly semialgebraic property of points of `Option σ → R`, then so is its projection
`x ↦ ∃ t, S (t, x)` forgetting the coordinate `none`. -/
theorem IsUniformlySemialgebraic.exists_optionElim {S : RealClosedPred.{u} (Option σ)}
    (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ∃ t : R, S R fun o => o.elim t x := by
  obtain ⟨m, p, Φ, hS⟩ := hS
  refine (IsUniformlySemialgebraic.iUnion (ι := Fin m → SignType) fun τ =>
    (isUniformlySemialgebraic_const (Φ τ)).and
      (isUniformlySemialgebraic_exists_sign_eval_map_eq
        (fun i => MvPolynomial.optionEquivLeft ℤ σ (p i)) τ)).congr fun R _ _ _ _ x => ?_
  simp only [hS R, aeval_optionElim_eq_eval_map_optionEquivLeft]
  constructor
  · rintro ⟨τ, hτ, t, ht⟩
    exact ⟨t, funext ht ▸ hτ⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ht, t, fun _ => rfl⟩

/-- Universal quantification over one coordinate preserves uniform semialgebraicity. -/
theorem IsUniformlySemialgebraic.forall_optionElim {S : RealClosedPred.{u} (Option σ)}
    (hS : IsUniformlySemialgebraic S) :
    IsUniformlySemialgebraic fun R _ _ _ _ x => ∀ t : R, S R fun o => o.elim t x :=
  hS.not.exists_optionElim.not.congr fun _ _ _ _ _ _ => not_exists_not

/-! ### Polynomials with coefficients in a fixed field -/

section Field

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- Every polynomial family over `MvPolynomial σ R` is the specialization of an integer
polynomial family in the variables `σ ⊕ R`, at the points `Sum.elim x id`: the variable
`Sum.inr r` stands for the coefficient `r`. -/
theorem exists_map_aeval_sumElim_eq (P : (MvPolynomial σ R)[X]) :
    ∃ P₀ : (MvPolynomial (σ ⊕ R) ℤ)[X], ∀ x : σ → R,
      P.map (MvPolynomial.eval x) = P₀.map (aeval (Sum.elim x id)).toRingHom := by
  let ψ := (aeval (Sum.elim MvPolynomial.X MvPolynomial.C) :
    MvPolynomial (σ ⊕ R) ℤ →ₐ[ℤ] MvPolynomial σ R).toRingHom
  have hψ : Function.Surjective ψ := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r => exact ⟨MvPolynomial.X (Sum.inr r), by simp [ψ]⟩
    | add p q hp hq =>
      obtain ⟨p₀, rfl⟩ := hp
      obtain ⟨q₀, rfl⟩ := hq
      exact ⟨p₀ + q₀, map_add _ _ _⟩
    | mul_X p i hp =>
      obtain ⟨p₀, rfl⟩ := hp
      exact ⟨p₀ * MvPolynomial.X (Sum.inl i), by simp [ψ]⟩
  obtain ⟨P₀, rfl⟩ := Polynomial.map_surjective ψ hψ P
  refine ⟨P₀, fun x => ?_⟩
  rw [Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => by simp [ψ]) fun j => ?_
  cases j <;> simp [ψ]

/-- **Parametric realizability** over a fixed ordered real closed field (BPR Theorem 2.76, main
step). For a finite family `Q` of polynomials in one variable `t` whose coefficients are
polynomials in the parameters `x` with coefficients in `R`, and a sign condition `τ`, the
parameters `x` for which some `t` realizes `τ` form a semialgebraic set. -/
theorem isSemialgebraic_setOf_exists_sign_eval_map_eq [Finite ι]
    (Q : ι → (MvPolynomial σ R)[X]) (τ : ι → SignType) :
    IsSemialgebraic {x : σ → R |
      ∃ t : R, ∀ i, SignType.sign (((Q i).map (MvPolynomial.eval x)).eval t) = τ i} := by
  choose Q₀ hQ₀ using fun i => exists_map_aeval_sumElim_eq (Q i)
  have h := ((isUniformlySemialgebraic_exists_sign_eval_map_eq.{u} Q₀ τ).isSemialgebraic
    R).preimage_eval (Sum.elim MvPolynomial.X MvPolynomial.C : σ ⊕ R → MvPolynomial σ R)
  have hf : (fun (x : σ → R) (j : σ ⊕ R) =>
      MvPolynomial.eval x (Sum.elim MvPolynomial.X MvPolynomial.C j)) = fun x => Sum.elim x id := by
    ext x (i | r) <;> simp
  rw [hf] at h
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, hQ₀]

/-- **The Tarski–Seidenberg theorem** over every ordered real closed field (BPR Theorem 2.76,
BCR Theorem 2.2.1). The projection of a semialgebraic subset of `R ^ (n + 1)` forgetting the
coordinate `0` is semialgebraic. -/
theorem isSemialgebraic_image_tail_of_isRealClosed {n : ℕ} {s : Set (Fin (n + 1) → R)}
    (hs : IsSemialgebraic s) : IsSemialgebraic (Fin.tail '' s) := by
  obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
  have hset : Fin.tail '' {y | Φ fun i => SignType.sign (MvPolynomial.eval y (p i))} =
      ⋃ τ ∈ {τ : Fin m → SignType | Φ τ}, {x : Fin n → R | ∃ t : R, ∀ i,
        SignType.sign (((MvPolynomial.finSuccEquiv R n (p i)).map
          (MvPolynomial.eval x)).eval t) = τ i} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_iUnion, exists_prop,
      ← MvPolynomial.eval_eq_eval_mv_eval']
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, y 0, fun i => by rw [Fin.cons_self_tail]⟩
    · rintro ⟨τ, hτ, t, ht⟩
      exact ⟨Fin.cons t x, funext ht ▸ hτ, Fin.tail_cons _ _⟩
  rw [hset]
  exact .biUnion (toFinite _) fun τ _ => isSemialgebraic_setOf_exists_sign_eval_map_eq _ τ

/-- Semialgebraic sets over an ordered real closed field are closed under projection, by the
Tarski–Seidenberg theorem `POLY.isSemialgebraic_image_tail_of_isRealClosed`. -/
instance hasSemialgebraicProjections_of_isRealClosed : HasSemialgebraicProjections R :=
  ⟨isSemialgebraic_image_tail_of_isRealClosed⟩

end Field

end POLY
