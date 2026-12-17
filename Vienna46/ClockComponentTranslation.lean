module
public import Vienna46.ClockComponents

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq L]

noncomputable def componentTranslatePop (p : ℝ → ℝ) (tag : ℝ → L)
    (shift : L → ℝ) (z : ℝ) : ℝ :=
  ∑ l, if tag (z+shift l) = l then p (z+shift l) else 0

noncomputable def componentTranslateGram (e : ι → ℝ) (tag : ℝ → L)
    (shift : L → ℝ) (G : GramFamily ι Unit Unit) : GramFamily ι Unit Unit :=
  fun z => ∑ l, maskedClockBlock e tag l G (z+shift l)

noncomputable def componentTranslateSupport (shift : L → ℝ) (S : Finset ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion fun l => S.image (· - shift l)

theorem componentTranslateGram_isometry (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (hlocal : componentLocal e p tag) (shift : L → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e p J) G) :
    IsometryEquation (oneLevelClock e (componentTranslatePop p tag shift) J)
      (componentTranslateGram e tag shift G) := by
  classical
  rintro g ⟨i,u,v⟩ ⟨i',u',v'⟩
  cases u; cases v; cases u'; cases v'
  simp only [componentTranslateGram, Matrix.sum_apply, oneLevelClock]
  rw [Finset.sum_comm]
  have H (l : L) :
      (∑ j, maskedClockBlock e tag l G (g-e j+shift l) ((i,(),()),j) ((i',(),()),j)) =
        projectedInputGram (oneLevelClock e (fun a => if tag a = l then p a else 0) J)
          (g+shift l) (i,(),()) (i',(),()) := by
    have HH (j : ι) : g-e j+shift l = g+shift l-e j := by ring
    simp_rw [HH]
    exact maskedClockBlock_isometry e p tag hlocal J G hG hiso l (g+shift l) (i,(),()) (i',(),())
  simp_rw [H]
  by_cases hi : i=i'
  · subst i'
    have h (l : L) : g+shift l-e i = g-e i+shift l := by ring
    simp only [projectedInputGram, oneLevelClock, eq_self, and_true, ite_true, sub_zero, h,
      componentTranslatePop, Complex.ofReal_sum]
  · simp [projectedInputGram, hi]

omit [Fintype ι] in
theorem componentTranslateGram_choi (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (shift : L → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) (G : GramFamily ι Unit Unit)
    (S : Finset ℝ) (hS : ∀ z ∉ S, G z = 0)
    (hsplit : ∀ z, (∑ l, maskedClockBlock e tag l G z) = G z) :
    outputChoi (oneLevelClock e (componentTranslatePop p tag shift) J)
      (componentTranslateSupport shift S) (componentTranslateGram e tag shift G) =
      outputChoi (oneLevelClock e p J) S G := by
  classical
  ext x y
  simp only [outputChoi, oneLevelClock, Fintype.sum_unique, mul_one, Complex.ofReal_one, one_mul,
    componentTranslateGram, Matrix.sum_apply]
  rw [Finset.sum_comm]
  have H (l : L) :
      (∑ z ∈ componentTranslateSupport shift S,
        maskedClockBlock e tag l G (z+shift l) (row x.1 () () x.2) (row y.1 () () y.2)) =
      ∑ z ∈ S, maskedClockBlock e tag l G z (row x.1 () () x.2) (row y.1 () () y.2) := by
    calc
      _ = ∑ z ∈ S.image (· - shift l),
          maskedClockBlock e tag l G (z+shift l) (row x.1 () () x.2) (row y.1 () () y.2) := by
        symm
        apply Finset.sum_subset
        · intro z hz
          exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hz⟩
        · intro z _ hz
          have hh : z + shift l ∉ S := fun h =>
            hz (Finset.mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
          simp [maskedClockBlock, hS _ hh]
      _ = _ := by
        rw [Finset.sum_image (by intro x _ y _ he; linarith)]
        simp
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Matrix.sum_apply, hsplit]

/-- Translate all components independently, adding their probabilities and
Gram matrices when energies coincide. The physical channel is unchanged. -/
noncomputable def componentTranslateCertificate (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (hlocal : componentLocal e p tag) (shift : L → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    {S : Finset ℝ} {dim : ℝ → ℕ} (G : GramCertificate (oneLevelClock e p J) S dim) :
    GramCertificate (oneLevelClock e (componentTranslatePop p tag shift) J)
      (componentTranslateSupport shift S)
      (fun z => (componentTranslateGram e tag shift G.family z).rank) where
  family := componentTranslateGram e tag shift G.family
  offSupport z hz := by
    classical
    unfold componentTranslateGram
    apply Finset.sum_eq_zero
    intro l _
    have H : z + shift l ∉ S := fun hh =>
      hz (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,hh,add_sub_cancel_right _ _⟩⟩)
    ext r r'
    simp [maskedClockBlock,G.offSupport _ H]
  positive z := by
    classical
    unfold componentTranslateGram
    generalize (Finset.univ : Finset L) = s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert l s hl ih =>
      rw [Finset.sum_insert hl]
      exact (maskedClockBlock_psd e tag l G.family G.positive _).add ih
  rank_le := fun z => le_rfl
  isometry := componentTranslateGram_isometry e p tag hlocal shift J G.family G.positive G.isometry
  channel := (componentTranslateGram_choi e p tag shift J G.family S G.offSupport
    (maskedClockBlock_split e p tag hlocal J G.family G.positive G.isometry)).trans G.channel

#print axioms Vienna46.componentTranslateCertificate
end Vienna46

