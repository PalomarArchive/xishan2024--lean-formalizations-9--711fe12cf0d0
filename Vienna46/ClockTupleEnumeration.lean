module
public import Vienna46.ClockSelectorFactors
public import Vienna46.ClockDimensionTest

@[expose] public section
namespace Vienna46
variable {ι : Type} [Fintype ι]

abbrev GapDifferenceLabel (ι : Type) := (ι × ι) × (ι × ι)

def ClockWord (ι : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Unit ⊕ (GapDifferenceLabel ι × ClockWord ι n)

instance clockWordFintype (n : ℕ) : Fintype (ClockWord ι n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI := clockWordFintype n
    exact inferInstanceAs (Fintype (Unit ⊕ (GapDifferenceLabel ι × ClockWord ι n)))

/-- Only finite words over basis labels, including the zero word.
There is no quotient by equality of energy values in the index type. -/
def evalClockWord (e : ι → ℝ) : (n : ℕ) → ClockWord ι n → ℝ
  | 0, _ => 0
  | n+1, .inl _ => 0
  | n+1, .inr (x,w) => bohrGap e x.1 - bohrGap e x.2 + evalClockWord e n w

theorem labelImage_clockWords (e : ι → ℝ) (n : ℕ) :
    labelImage (evalClockWord e n) = boundedClockSums e n := by
  classical
  induction n with
  | zero =>
    ext z
    rw [mem_labelImage,boundedClockSums,Finset.mem_singleton]
    change (∃ _ : Unit, (0 : ℝ) = z) ↔ z = 0
    simp [eq_comm]
  | succ n ih =>
    ext z
    rw [mem_labelImage,boundedClockSums,Finset.mem_insert]
    constructor
    · rintro ⟨w,rfl⟩
      cases w with
      | inl _ => exact Or.inl rfl
      | inr v =>
        obtain ⟨x,b⟩ := v
        right
        apply Finset.mem_biUnion.mpr
        refine ⟨_,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,Finset.mem_image.mpr ⟨_,?_,rfl⟩⟩
        rw [← ih]
        exact (mem_labelImage (evalClockWord e n) _).mpr ⟨b,rfl⟩
    · rintro (rfl | hz)
      · exact ⟨.inl (),rfl⟩
      · obtain ⟨g,hg,hz'⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz'
        rw [← ih,mem_labelImage] at hv
        obtain ⟨w,rfl⟩ := hv
        exact ⟨.inr (x,w),rfl⟩

theorem clockCandidate_iff_word_tuple (e : ι → ℝ) (r : ℕ) (A : Finset ℝ) :
    A ∈ clockDimensionCandidates e r ↔
      ∃ m ≤ r, ∃ w : Fin m → ClockWord ι (r-1),
        labelImage (fun l => evalClockWord e (r-1) (w l)) = A := by
  classical
  rw [clockDimensionCandidates,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨hA,hr⟩
    let f : Fin A.card ≃ ↥A :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    have h (l : Fin A.card) : ∃ w, evalClockWord e (r-1) w = (f l).val := by
      apply (mem_labelImage _ _).mp
      rw [labelImage_clockWords]
      exact hA (f l).property
    choose w hw using h
    refine ⟨A.card,hr,w,?_⟩
    ext z
    rw [mem_labelImage]
    constructor
    · rintro ⟨l,hl⟩
      rw [hw l] at hl
      exact hl ▸ (f l).property
    · intro hz
      obtain ⟨l,hl⟩ := f.surjective ⟨z,hz⟩
      exact ⟨l,(hw l).trans (congrArg Subtype.val hl)⟩
  · rintro ⟨m,hm,w,rfl⟩
    refine ⟨?_, (labelImage_card_le _).trans (by simpa using hm)⟩
    intro z hz
    rw [mem_labelImage] at hz
    rw [← labelImage_clockWords,mem_labelImage]
    obtain ⟨l,hl⟩ := hz
    exact ⟨w l,hl⟩

theorem dimension_sdp_iff_factored_word_union (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (r : ℕ) :
    (∃ A ∈ clockDimensionCandidates e r, Nonempty (FixedClockSDP e A J)) ↔
      ∃ m ≤ r, ∃ w : Fin m → ClockWord ι (r-1),
        Nonempty (FactoredSelectorClockSDP e (fun l => evalClockWord e (r-1) (w l)) J) := by
  classical
  constructor
  · rintro ⟨A,hA,hF⟩
    obtain ⟨m,hm,w,rfl⟩ := (clockCandidate_iff_word_tuple e r A).mp hA
    exact ⟨m,hm,w,(factoredSelectorClockSDP_iff_fixed e _ J).mpr hF⟩
  · rintro ⟨m,hm,w,hF⟩
    refine ⟨_,(clockCandidate_iff_word_tuple e r _).mpr ⟨m,hm,w,rfl⟩,?_⟩
    exact (factoredSelectorClockSDP_iff_fixed e _ J).mp hF

#print axioms dimension_sdp_iff_factored_word_union
end Vienna46
