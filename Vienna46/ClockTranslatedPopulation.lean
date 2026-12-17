module
public import Vienna46.ClockComponentTranslation

@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {L : Type} [Fintype L] [DecidableEq L]

noncomputable def translatedPopulationSupport (A : Finset ℝ) (tag : ℝ → L) (shift : L → ℝ) :
    Finset ℝ := by
  classical
  exact A.image (fun z => z - shift (tag z))

omit [Fintype L] [DecidableEq L] in
theorem translatedPopulationSupport_card (A : Finset ℝ) (tag : ℝ → L) (shift : L → ℝ) :
    (translatedPopulationSupport A tag shift).card ≤ A.card := by
  classical
  exact Finset.card_image_le

theorem translatedPopulation_nonneg (p : ℝ → ℝ) (tag : ℝ → L) (shift : L → ℝ)
    (hp : ∀ z, 0 ≤ p z) (z : ℝ) :
    0 ≤ componentTranslatePop p tag shift z := by
  unfold componentTranslatePop
  apply Finset.sum_nonneg
  intro l _
  split
  · exact hp _
  · exact le_rfl

theorem translatedPopulation_offSupport (A : Finset ℝ) (p : ℝ → ℝ) (tag : ℝ → L) (shift : L → ℝ)
    (hp : ∀ z ∉ A, p z = 0) (z : ℝ) (hz : z ∉ translatedPopulationSupport A tag shift) :
    componentTranslatePop p tag shift z = 0 := by
  classical
  unfold componentTranslatePop
  apply Finset.sum_eq_zero
  intro l _
  split
  · rename_i he
    apply hp
    intro H
    apply hz
    exact Finset.mem_image.mpr ⟨z+shift l,H,by rw [he, add_sub_cancel_right]⟩
  · rfl

theorem translatedPopulation_normalized (A : Finset ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (shift : L → ℝ) (hp : ∀ z ∉ A, p z = 0) :
    (∑ z ∈ translatedPopulationSupport A tag shift, componentTranslatePop p tag shift z) =
      ∑ z ∈ A, p z := by
  classical
  unfold componentTranslatePop
  rw [Finset.sum_comm]
  have H (l : L) :
      (∑ z ∈ translatedPopulationSupport A tag shift,
        if tag (z+shift l) = l then p (z+shift l) else 0) =
      ∑ z ∈ A, if tag z = l then p z else 0 := by
    let Al := A.filter (fun z => tag z=l)
    calc
      _ = ∑ z ∈ Al.image (· - shift l), if tag (z+shift l)=l then p (z+shift l) else 0 := by
        symm
        apply Finset.sum_subset
        · intro z hz
          obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨ha',ha''⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_image.mpr ⟨a,ha',by rw [ha'']⟩
        · intro z _ hz
          split
          · rename_i he
            apply hp
            intro H
            exact hz (Finset.mem_image.mpr
              ⟨z+shift l, Finset.mem_filter.mpr ⟨H,he⟩, add_sub_cancel_right _ _⟩)
          · rfl
      _ = _ := by
        rw [Finset.sum_image (by intro x _ y _ he; linarith)]
        simp only [sub_add_cancel]
        calc
          _ = ∑ z ∈ Al, p z := Finset.sum_congr rfl fun z hz =>
            ite_eq_left (Finset.mem_filter.mp hz).2
          _ = _ := Finset.sum_filter _ _
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp

#print axioms Vienna46.translatedPopulation_normalized
#print axioms Vienna46.translatedPopulationSupport_card
end Vienna46

