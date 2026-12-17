module
public import Vienna46.LabeledClockSDP
public import Vienna46.EnergyEqualitySelector

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder Classical

variable {ι L : Type} [Fintype ι] [Fintype L]

/-- An exact equation-only test for an arbitrary finite table of energy comparisons. -/
structure EnergySelectorTable {K : Type*} (x y : K → ℝ) where
  tag : K → ℝ
  inv : K → ℝ
  vanishes : ∀ k, (x k-y k)*tag k = 0
  inverse_eq : ∀ k, (x k-y k)*inv k = 1-tag k

theorem EnergySelectorTable.tag_eq {K : Type*} {x y : K → ℝ}
    (S : EnergySelectorTable x y) (k : K) :
    S.tag k = if x k = y k then 1 else 0 :=
  (energy_selector_iff (x k) (y k) (S.tag k)).mp ⟨S.inv k,S.vanishes k,S.inverse_eq k⟩

theorem EnergySelectorTable.exists_table {K : Type*} (x y : K → ℝ) :
    Nonempty (EnergySelectorTable x y) := by
  obtain ⟨b,u,h⟩ := energy_selectors_exist x y
  exact ⟨⟨b,u,fun k => (h k).1,fun k => (h k).2⟩⟩

abbrev PopComparison (ι L : Type) := ClockTimeLabel ι L × ι × L
abbrev GramComparison (ι L : Type) := ClockTimeLabel ι L × ι × ClockEnvLabel ι L

def clockTestGap (e : ι → ℝ) (a : L → ℝ) (s : ClockTimeLabel ι L) (i : ι) :=
  clockTimeLabelEnergy e a s - e i

abbrev ClockPopSelectors (e : ι → ℝ) (a : L → ℝ) :=
  EnergySelectorTable (fun k : PopComparison ι L => clockTestGap e a k.1 k.2.1)
    (fun k => a k.2.2)

abbrev ClockGramSelectors (e : ι → ℝ) (a : L → ℝ) :=
  EnergySelectorTable (fun k : GramComparison ι L => clockTestGap e a k.1 k.2.1)
    (fun k => clockEnvLabelEnergy e a k.2.2)

theorem clockPopSelectors_eval (e : ι → ℝ) (a : L → ℝ) (S : ClockPopSelectors e a)
    (s : ClockTimeLabel ι L) (i : ι) (p : L → ℝ) :
    (∑ l, S.tag (s,i,l) * p l) = labelPush a p (clockTestGap e a s i) := by
  rw [labelPush_eq_sum_ite]
  apply Finset.sum_congr rfl
  intro l _
  rw [S.tag_eq]
  simp [eq_comm]

theorem clockGramSelectors_eval (e : ι → ℝ) (a : L → ℝ) (S : ClockGramSelectors e a)
    (s : ClockTimeLabel ι L) (i : ι)
    (G : ClockEnvLabel ι L → Matrix (ClockRow ι) (ClockRow ι) ℂ) (r r' : ClockRow ι) :
    (∑ l, (S.tag (s,i,l) : ℂ) * G l r r') =
      labelPush (clockEnvLabelEnergy e a) G (clockTestGap e a s i) r r' := by
  rw [labelPush_matrix_apply, labelPush_eq_sum_ite]
  apply Finset.sum_congr rfl
  intro l _
  rw [S.tag_eq]
  by_cases h : clockEnvLabelEnergy e a l = clockTestGap e a s i <;> simp [h, eq_comm] at *

/-- The equality guards in the energy sums occur only as polynomial
unknowns. The only conditional is equality of basis *indices*, not real
energies. This is syntax-ready except for the PSD factor substitution. -/
structure SelectorClockSDP (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) where
  p : L → ℝ
  gram : ClockEnvLabel ι L → Matrix (ClockRow ι) (ClockRow ι) ℂ
  popTag : ClockPopSelectors e a
  gramTag : ClockGramSelectors e a
  pop_nonneg : ∀ l, 0 ≤ p l
  pop_norm : (∑ l, p l) = 1
  positive : ∀ l, (gram l).PosSemidef
  isometry : ∀ s : ClockTimeLabel ι L, ∀ b b' : Branch ι Unit Unit,
    (∑ j, ∑ l, (gramTag.tag (s,j,l) : ℂ) * gram l (b,j) (b',j)) =
      if b.1 = b'.1 then ((∑ l, popTag.tag (s,b.1,l) * p l : ℝ) : ℂ) else 0
  channel : ∀ x y : ι × ι,
    (∑ l, gram l (row x.1 () () x.2) (row y.1 () () y.2)) = J x y

theorem selector_isometry_iff (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (p : L → ℝ)
    (G : ClockEnvLabel ι L → Matrix (ClockRow ι) (ClockRow ι) ℂ)
    (P : ClockPopSelectors e a) (Q : ClockGramSelectors e a)
    (s : ClockTimeLabel ι L) (b b' : Branch ι Unit Unit) :
    ((∑ j, ∑ l, (Q.tag (s,j,l) : ℂ) * G l (b,j) (b',j)) =
      if b.1 = b'.1 then ((∑ l, P.tag (s,b.1,l) * p l : ℝ) : ℂ) else 0) ↔
    ((∑ j, labelPush (clockEnvLabelEnergy e a) G (clockTimeLabelEnergy e a s-e j)
      (b,j) (b',j)) =
      projectedInputGram (oneLevelClock e (labelPush a p) J) (clockTimeLabelEnergy e a s) b b') := by
  simp_rw [clockGramSelectors_eval e a Q,clockPopSelectors_eval e a P]
  obtain ⟨i,⟨⟩,⟨⟩⟩ := b
  obtain ⟨i',⟨⟩,⟨⟩⟩ := b'
  simp [projectedInputGram,oneLevelClock,clockTestGap]

theorem selectorClockSDP_iff_fixed (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    Nonempty (SelectorClockSDP e a J) ↔ Nonempty (FixedClockSDP e (labelImage a) J) := by
  rw [← labeledClockSDP_iff_fixed]
  constructor
  · rintro ⟨F⟩
    exact ⟨⟨F.p,F.gram,F.pop_nonneg,F.pop_norm,F.positive,
      fun s b b' => (selector_isometry_iff e a J F.p F.gram F.popTag F.gramTag s b b').mp
        (F.isometry s b b'),F.channel⟩⟩
  · rintro ⟨F⟩
    obtain ⟨P : ClockPopSelectors e a⟩ := EnergySelectorTable.exists_table _ _
    obtain ⟨Q : ClockGramSelectors e a⟩ := EnergySelectorTable.exists_table _ _
    exact ⟨⟨F.p,F.gram,P,Q,F.pop_nonneg,F.pop_norm,F.positive,
      fun s b b' => (selector_isometry_iff e a J F.p F.gram P Q s b b').mpr
        (F.isometry s b b'),F.channel⟩⟩

#print axioms selectorClockSDP_iff_fixed

end Vienna46
