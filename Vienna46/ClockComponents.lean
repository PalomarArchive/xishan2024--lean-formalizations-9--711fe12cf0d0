module
public import Vienna46.ClockGapGroup

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq L]

def gapDifferenceSet (e : ι → ℝ) : Set ℝ := {z | ∃ x y, z = bohrGap e x - bohrGap e y}

def componentLocal (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L) : Prop :=
  ∀ a b, p a ≠ 0 → p b ≠ 0 → b-a ∈ gapDifferenceSet e → tag a = tag b

noncomputable def maskedClockBlock (e : ι → ℝ) (tag : ℝ → L)
    (l : L) (G : GramFamily ι Unit Unit) : GramFamily ι Unit Unit :=
  fun z r r' => if tag (z-bohrGap e (dropClockRow r)) = l ∧
      tag (z-bohrGap e (dropClockRow r')) = l then G z r r' else 0

omit [Fintype L] in
theorem maskedClockBlock_psd (e : ι → ℝ) (tag : ℝ → L)
    (l : L) (G : GramFamily ι Unit Unit) (hG : ∀ z, (G z).PosSemidef) (z : ℝ) :
    (maskedClockBlock e tag l G z).PosSemidef := by
  classical
  obtain ⟨A,hA⟩ := exists_gram_factor_width (G z) (hG z) (G z).rank (le_refl _)
  let B : Matrix (ClockRow ι) (Fin (G z).rank) ℂ :=
    fun r k => if tag (z-bohrGap e (dropClockRow r)) = l then A r k else 0
  have hB : maskedClockBlock e tag l G z = B * Bᴴ := by
    ext r r'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    by_cases h : tag (z-bohrGap e (dropClockRow r)) = l <;>
      by_cases h' : tag (z-bohrGap e (dropClockRow r')) = l
    · rw [maskedClockBlock, ite_eq_left ⟨h,h'⟩, ← congrFun (congrFun hA r) r']
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, B, h, h']
    all_goals simp [B, maskedClockBlock, h,h']
  rw [hB]
  exact Matrix.posSemidef_self_mul_conjTranspose _

omit [Fintype L] [DecidableEq L] in
theorem nonzeroClockGram_same_component (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (hlocal : componentLocal e p tag) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e p J) G)
    (z : ℝ) (r r' : ClockRow ι) (h : G z r r' ≠ 0) :
    tag (z-bohrGap e (dropClockRow r)) = tag (z-bohrGap e (dropClockRow r')) := by
  rcases r with ⟨⟨i,u,v⟩,j⟩
  rcases r' with ⟨⟨i',u',v'⟩,j'⟩
  cases u; cases v; cases u'; cases v'
  apply hlocal
  · exact fun hp => h (forbiddenClockRow e p J G hG hiso z i j _ hp).1
  · exact fun hp => h (forbiddenClockRow e p J G hG hiso z i' j' _ hp).2
  · exact ⟨(i,j),(i',j'),by simp only [dropClockRow, bohrGap]; ring⟩

omit [Fintype L] in
theorem maskedClockBlock_apply_left (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (hlocal : componentLocal e p tag) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e p J) G)
    (l : L) (z : ℝ) (r r' : ClockRow ι) :
    maskedClockBlock e tag l G z r r' =
      if tag (z-bohrGap e (dropClockRow r)) = l then G z r r' else 0 := by
  by_cases h : G z r r' = 0
  · simp [maskedClockBlock,h]
  · have hl := nonzeroClockGram_same_component e p tag hlocal J G hG hiso z r r' h
    simp only [maskedClockBlock, ← hl, and_self]

theorem maskedClockBlock_split (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (hlocal : componentLocal e p tag) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e p J) G) (z : ℝ) :
    (∑ l, maskedClockBlock e tag l G z) = G z := by
  classical
  ext r r'
  simp only [Matrix.sum_apply, maskedClockBlock_apply_left e p tag hlocal J G hG hiso]
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype L] in
theorem maskedClockBlock_isometry (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (hlocal : componentLocal e p tag) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e p J) G) (l : L) :
    IsometryEquation (oneLevelClock e (fun a => if tag a = l then p a else 0) J)
      (maskedClockBlock e tag l G) := by
  classical
  rintro g ⟨i,u,v⟩ ⟨i',u',v'⟩
  cases u; cases v; cases u'; cases v'
  simp only [oneLevelClock, maskedClockBlock_apply_left e p tag hlocal J G hG hiso,
    dropClockRow, bohrGap]
  have h (j : ι) : g-e j-(e i-e j) = g-e i := by ring
  simp_rw [h]
  have H := hiso g (i,(),()) (i',(),())
  by_cases htag : tag (g-e i) = l
  · simpa [htag, projectedInputGram, oneLevelClock] using H
  · simp [htag, projectedInputGram]

#print axioms Vienna46.maskedClockBlock_split
#print axioms Vienna46.maskedClockBlock_isometry
#print axioms Vienna46.maskedClockBlock_psd
end Vienna46

