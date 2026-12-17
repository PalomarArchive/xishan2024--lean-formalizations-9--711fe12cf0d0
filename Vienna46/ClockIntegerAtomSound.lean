module
public import Vienna46.ClockIntegerAtoms

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix

variable {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq ι]

def clockRealPart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

def factoredClockValuation {e : ι → ℝ} {a : L → ℝ} {J : Matrix (ι × ι) (ι × ι) ℂ}
    (F : FactoredSelectorClockSDP e a J) : ClockSymbol ι L → ℝ
  | .energy i => e i
  | .level l => a l
  | .population l => F.p l
  | .popTag k => F.popTag.tag k
  | .popInv k => F.popTag.inv k
  | .gramTag k => F.gramTag.tag k
  | .gramInv k => F.gramTag.inv k
  | .gram im l i j => clockRealPart im (F.gram l i j)
  | .factor im l i k => clockRealPart im (F.factor l i k)
  | .choi im x y => clockRealPart im (J x y)

def clockAtomRelation (z : ClockAtom ι L) (r : ℝ) : Prop :=
  match z with
  | .nonnegativePopulation _ => 0 ≤ r
  | _ => r = 0

omit [Fintype ι] [Fintype L] [DecidableEq ι] in
theorem clockEnvExpr_real (e : ι → ℝ) (a : L → ℝ) :
    clockEnvExpr e a = clockEnvLabelEnergy e a := rfl

omit [Fintype ι] [Fintype L] [DecidableEq ι] in
theorem clockTimeExpr_real (e : ι → ℝ) (a : L → ℝ) :
    clockTimeExpr e a = clockTimeLabelEnergy e a := rfl

theorem factoredClockValuation_valid {e : ι → ℝ} {a : L → ℝ} {J : Matrix (ι × ι) (ι × ι) ℂ}
    (F : FactoredSelectorClockSDP e a J) (z : ClockAtom ι L) :
    clockAtomRelation z (MvPolynomial.eval₂ (Int.castRingHom ℝ)
      (factoredClockValuation F) (clockAtomPolynomial z)) := by
  rw [clockAtomPolynomial_eval]
  cases z with
  | nonnegativePopulation l => exact F.pop_nonneg l
  | normalization => exact sub_eq_zero.mpr F.pop_norm
  | popGuard b k =>
    cases b
    · exact F.popTag.vanishes k
    · exact sub_eq_zero.mpr (F.popTag.inverse_eq k)
  | gramGuard b k =>
    cases b
    · exact F.gramTag.vanishes k
    · exact sub_eq_zero.mpr (F.gramTag.inverse_eq k)
  | factorization b l i j =>
    have h := congrFun (congrFun (F.gram_eq l) i) j
    cases b
    · have h := congrArg Complex.re h
      rw [factor_gram_re] at h
      exact sub_eq_zero.mpr h
    · have h := congrArg Complex.im h
      rw [factor_gram_im] at h
      exact sub_eq_zero.mpr h
  | isometry b s u w =>
    have h := F.isometry s u w
    cases b
    · have h := congrArg Complex.re h
      by_cases hw : u.1 = w.1 <;>
        simpa [clockAtomRelation,clockAtomExpr,factoredClockValuation,clockRealPart,hw,
          Complex.re_sum, Complex.mul_re,sub_eq_zero] using h
    · have h := congrArg Complex.im h
      by_cases hw : u.1 = w.1 <;>
        simpa [clockAtomRelation,clockAtomExpr,factoredClockValuation,clockRealPart,hw,
          Complex.im_sum, Complex.mul_im,sub_eq_zero] using h
  | channel b x y =>
    have h := F.channel x y
    cases b
    · exact sub_eq_zero.mpr (by simpa [Complex.re_sum,factoredClockValuation,clockRealPart] using congrArg Complex.re h)
    · exact sub_eq_zero.mpr (by simpa [Complex.im_sum,factoredClockValuation,clockRealPart] using congrArg Complex.im h)

#print axioms Vienna46.factoredClockValuation_valid
end Vienna46
