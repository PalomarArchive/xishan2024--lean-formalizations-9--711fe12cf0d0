module
public import Vienna46.ClockSelectorSDP
public import Vienna46.Factorization

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder Classical
variable {ι L : Type} [Fintype ι] [Fintype L]

/-- Keep the Gram entries as separate variables rather than expanding
their products inside the energy-selector equations. This preserves
the quadratic form of both sets of constraints. -/
structure FactoredSelectorClockSDP (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) where
  p : L → ℝ
  gram : ClockEnvLabel ι L → Matrix (ClockRow ι) (ClockRow ι) ℂ
  factor : ClockEnvLabel ι L → Matrix (ClockRow ι) (Fin (Fintype.card (ClockRow ι))) ℂ
  popTag : ClockPopSelectors e a
  gramTag : ClockGramSelectors e a
  pop_nonneg : ∀ l, 0 ≤ p l
  pop_norm : (∑ l, p l) = 1
  gram_eq : ∀ l, factor l * (factor l)ᴴ = gram l
  isometry : ∀ s : ClockTimeLabel ι L, ∀ b b' : Branch ι Unit Unit,
    (∑ j, ∑ l, (gramTag.tag (s,j,l) : ℂ) * gram l (b,j) (b',j)) =
      if b.1 = b'.1 then ((∑ l, popTag.tag (s,b.1,l) * p l : ℝ) : ℂ) else 0
  channel : ∀ x y : ι × ι,
    (∑ l, gram l (row x.1 () () x.2) (row y.1 () () y.2)) = J x y

theorem factoredSelectorClockSDP_iff_fixed (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    Nonempty (FactoredSelectorClockSDP e a J) ↔ Nonempty (FixedClockSDP e (labelImage a) J) := by
  rw [← selectorClockSDP_iff_fixed]
  constructor
  · rintro ⟨F⟩
    refine ⟨⟨F.p,F.gram,F.popTag,F.gramTag,F.pop_nonneg,F.pop_norm,?_,F.isometry,F.channel⟩⟩
    intro l
    rw [← F.gram_eq l]
    exact Matrix.posSemidef_self_mul_conjTranspose (F.factor l)
  · rintro ⟨F⟩
    choose B hB using fun l => exists_gram_factor_width (F.gram l) (F.positive l)
      (Fintype.card (ClockRow ι)) (Matrix.rank_le_card_width _)
    exact ⟨⟨F.p,F.gram,B,F.popTag,F.gramTag,F.pop_nonneg,F.pop_norm,hB,F.isometry,F.channel⟩⟩

theorem factor_gram_re {I K : Type*} [Fintype K] (B : Matrix I K ℂ) (i j : I) :
    ((B * Bᴴ) i j).re = ∑ k, ((B i k).re * (B j k).re + (B i k).im * (B j k).im) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re]

theorem factor_gram_im {I K : Type*} [Fintype K] (B : Matrix I K ℂ) (i j : I) :
    ((B * Bᴴ) i j).im = ∑ k, ((B i k).im * (B j k).re - (B i k).re * (B j k).im) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.im_sum,Complex.mul_im,sub_eq_add_neg,add_comm]

#print axioms factoredSelectorClockSDP_iff_fixed
#print axioms factor_gram_im

end Vienna46
