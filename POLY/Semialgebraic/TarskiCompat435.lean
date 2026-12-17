/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Authors of the upstream excerpts are credited in their source headers.
Released under Apache 2.0 license as described in the file LICENSE.

Lean 4.35 backport of four lemmas from Tau Ceti commit
86885649a529526980f8da397934c376a52125e0:
* RingTheory/Polynomial/Monic/Normalization.lean (roots_integralNormalization)
* Geometry/RealAlgebraic/SignDetermination/Defs.lean (Kim Morrison; two Tarski-query lemmas)
* Algebra/Polynomial/Eval/Sign.lean (sign of the rescaled evaluation)
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Basic.Sign.Basic

public section
open scoped Polynomial
open Finset SignType

namespace Polynomial

section Basic
variable {R : Type*} [CommRing R] [IsDomain R] [LinearOrder R]
/-- A Tarski query lies between minus the degree of its root polynomial and its degree. -/
theorem tarskiQuery_mem_Icc_natDegree (p q : R[X]) :
    tarskiQuery p q ∈ Set.Icc (-(p.natDegree : ℤ)) (p.natDegree : ℤ) := by
  rw [tarskiQuery_eq_card_sub_card]
  have hroots : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
  have hpos := Finset.card_filter_le p.roots.toFinset (fun x => 0 < q.eval x)
  have hneg := Finset.card_filter_le p.roots.toFinset (fun x => q.eval x < 0)
  constructor <;> omega

end Basic

section Field

variable {F : Type*} [Field F]

/-- Over a field, the roots of `p.integralNormalization` are those of `p` multiplied by the
leading coefficient of `p`, with multiplicities. -/
theorem roots_integralNormalization (p : F[X]) :
    p.integralNormalization.roots = p.roots.map (p.leadingCoeff * ·) := by
  obtain rfl | hp := eq_or_ne p 0
  · simp
  have ha := leadingCoeff_ne_zero.2 hp
  rw [← roots_C_mul _ ha, mul_comm, integralNormalization_mul_C_leadingCoeff,
    roots_scaleRoots _ (isUnit_iff_ne_zero.mpr ha)]

variable {R : Type*} [Field R] [LinearOrder R]

/-- **Clearing the leading coefficient of the root polynomial.** For `p ≠ 0`, the distinct roots of
the monic polynomial `p.integralNormalization` are those of `p` multiplied by the leading
coefficient `a` of `p`. Hence a Tarski query of `p` equals one of `p.integralNormalization` against
any `r` whose sign at `a * x` agrees with the sign of `q` at each root `x` of `p`. For `p = 0` there
are no roots to compare: `p.integralNormalization` is again `0`, and both queries vanish. -/
theorem tarskiQuery_integralNormalization {p q r : R[X]}
    (h : ∀ x, p.eval x = 0 → sign (r.eval (p.leadingCoeff * x)) = sign (q.eval x)) :
    tarskiQuery p.integralNormalization r = tarskiQuery p q := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp [tarskiQuery_zero_left]
  have ha : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [tarskiQuery_eq_sum, tarskiQuery_eq_sum, roots_integralNormalization, Multiset.toFinset_map,
    Finset.sum_image fun x _ y _ hxy => mul_left_cancel₀ ha hxy]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h x (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)).eq_zero]

end Field

/-- **Rescaling preserves signs.** Evaluating `C (a ^ q.natDegree) * q.scaleRoots a` at `f a * z`
multiplies the value of `q` at `z` by the positive square `(f a * f a) ^ q.natDegree`. -/
theorem sign_eval₂_C_pow_mul_scaleRoots {R S : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Semiring S] (f : S →+* R) (q : S[X]) {a : S} (ha : f a ≠ 0)
    (z : R) :
    SignType.sign ((C (a ^ q.natDegree) * q.scaleRoots a).eval₂ f (f a * z)) =
      SignType.sign (q.eval₂ f z) := by
  simp [eval₂_pow, scaleRoots_eval₂_mul, ← mul_assoc, ← mul_pow, sign_mul, mul_self_pos, ha]

end Polynomial
