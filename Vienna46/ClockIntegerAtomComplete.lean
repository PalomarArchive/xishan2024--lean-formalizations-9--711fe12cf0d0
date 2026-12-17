module
public import Vienna46.ClockIntegerAtomSound

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix

variable {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq ι]

def ClockPinnedInputs (e : ι → ℝ) (a : L → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (v : ClockSymbol ι L → ℝ) : Prop :=
  (∀ i, v (.energy i) = e i) ∧ (∀ l, v (.level l) = a l) ∧
    (∀ b x y, v (.choi b x y) = clockRealPart b (J x y))

theorem factoredClockSDP_iff_integerAtoms (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    Nonempty (FactoredSelectorClockSDP e a J) ↔
      ∃ v : ClockSymbol ι L → ℝ, ClockPinnedInputs e a J v ∧ ∀ z,
        clockAtomRelation z (MvPolynomial.eval₂ (Int.castRingHom ℝ) v (clockAtomPolynomial z)) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨factoredClockValuation F,⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩,
      factoredClockValuation_valid F⟩
  · rintro ⟨v,⟨he,ha,hJ⟩,H⟩
    simp_rw [clockAtomPolynomial_eval] at H
    let G (l : ClockEnvLabel ι L) : Matrix (ClockRow ι) (ClockRow ι) ℂ := fun i j =>
      ⟨v (.gram false l i j),v (.gram true l i j)⟩
    let B (l : ClockEnvLabel ι L) : Matrix (ClockRow ι) (FactorColumn ι) ℂ := fun i k =>
      ⟨v (.factor false l i k),v (.factor true l i k)⟩
    have hp (b : Bool) (k : PopComparison ι L) :=
      H (.popGuard b k)
    have hg (b : Bool) (k : GramComparison ι L) :=
      H (.gramGuard b k)
    simp only [clockAtomRelation,clockAtomExpr,he,ha,clockTimeExpr_real,clockEnvExpr_real] at hp hg
    let P : ClockPopSelectors e a :=
      ⟨fun k => v (.popTag k),fun k => v (.popInv k),
        fun k => hp false k,fun k => sub_eq_zero.mp (hp true k)⟩
    let Q : ClockGramSelectors e a :=
      ⟨fun k => v (.gramTag k),fun k => v (.gramInv k),
        fun k => hg false k,fun k => sub_eq_zero.mp (hg true k)⟩
    refine ⟨⟨fun l => v (.population l),G,B,P,Q,fun l => H (.nonnegativePopulation l),
      sub_eq_zero.mp (H .normalization),?_,?_,?_⟩⟩
    · intro l
      ext i j
      apply Complex.ext
      · rw [factor_gram_re]
        exact sub_eq_zero.mp (H (.factorization false l i j))
      · rw [factor_gram_im]
        exact sub_eq_zero.mp (H (.factorization true l i j))
    · intro s b b'
      apply Complex.ext
      · have h := sub_eq_zero.mp (H (.isometry false s b b'))
        by_cases hi : b.1 = b'.1 <;>
          simpa [clockAtomExpr, G, Q, P, hi, Complex.re_sum, Complex.mul_re] using h
      · have h := sub_eq_zero.mp (H (.isometry true s b b'))
        by_cases hi : b.1 = b'.1 <;>
          simpa [clockAtomExpr, G, Q, P, hi, Complex.im_sum, Complex.mul_im] using h
    · intro x y
      apply Complex.ext
      · have h := sub_eq_zero.mp (H (.channel false x y))
        simpa [clockAtomExpr,hJ,clockRealPart,G,Complex.re_sum] using h
      · have h := sub_eq_zero.mp (H (.channel true x y))
        simpa [clockAtomExpr,hJ,clockRealPart,G,Complex.im_sum] using h

theorem fixedClockSDP_iff_integerAtoms (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    Nonempty (FixedClockSDP e (labelImage a) J) ↔
      ∃ v : ClockSymbol ι L → ℝ, ClockPinnedInputs e a J v ∧ ∀ z,
        clockAtomRelation z (MvPolynomial.eval₂ (Int.castRingHom ℝ) v (clockAtomPolynomial z)) := by
  rw [← factoredSelectorClockSDP_iff_fixed]
  exact factoredClockSDP_iff_integerAtoms e a J

#print axioms Vienna46.fixedClockSDP_iff_integerAtoms
end Vienna46
