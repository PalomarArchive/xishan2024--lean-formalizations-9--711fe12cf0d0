module
public import Vienna46.ClockAverage

@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {κ ε : Type} [Fintype κ] [Fintype ε]

noncomputable def spectrum (a : ε → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image a

noncomputable def energyPopulation (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ)
    (z : ℝ) : ℝ := by
  classical
  exact ∑ l, q l * ∑ x, if a x = z then Complex.normSq (u l x) else 0

omit [Fintype κ] in
theorem spectralOverlap_diag (a : ε → ℝ) (u : κ → ε → ℂ) (z : ℝ) (l : κ) :
    spectralOverlap a u z l l = by
      classical
      exact ((∑ x, if a x=z then Complex.normSq (u l x) else 0 : ℝ) : ℂ) := by
  classical
  unfold spectralOverlap
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : a x=z <;> simp [hx, Complex.mul_conj]

theorem energyPopulation_nonneg (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ)
    (hq : ∀ l, 0 ≤ q l) (z : ℝ) : 0 ≤ energyPopulation a u q z := by
  classical
  unfold energyPopulation
  apply Finset.sum_nonneg
  intro l _
  refine mul_nonneg (hq l) (Finset.sum_nonneg fun x _ => ?_)
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem energyPopulation_zero (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ)
    (z : ℝ) (hz : z ∉ spectrum a) : energyPopulation a u q z = 0 := by
  classical
  have H (x : ε) : a x ≠ z :=
    fun h => hz (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,h⟩)
  simp [energyPopulation,H]

theorem energyPopulation_normalized (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ)
    (hq : (∑ l, q l) = 1) (hu : ∀ l, (∑ x, Complex.normSq (u l x)) = 1) :
    (∑ z ∈ spectrum a, energyPopulation a u q z) = 1 := by
  classical
  unfold energyPopulation
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, l]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have H (x : ε) : a x ∈ spectrum a := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  simp_rw [Finset.sum_ite_eq, H, ite_true, hu, mul_one]
  exact hq

/-- One pure basis component for each distinct physical clock energy. -/
noncomputable def squeezedClock (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ) :
    Unit → {z // z ∈ spectrum a} → ℂ :=
  fun _ z => (Real.sqrt (energyPopulation a u q z.val) : ℝ)

theorem squeezedClock_overlap (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ)
    (hq : ∀ l, 0 ≤ q l) (z : ℝ) :
    spectralOverlap (fun x : {z // z ∈ spectrum a} => x.val)
      (squeezedClock a u q) z () () = (energyPopulation a u q z : ℂ) := by
  classical
  rw [spectralOverlap_diag]
  simp only [squeezedClock, Complex.normSq_ofReal,
    Real.mul_self_sqrt (energyPopulation_nonneg a u q hq _)]
  congr 1
  by_cases hz : z ∈ spectrum a
  · rw [Finset.sum_eq_single ⟨z,hz⟩]
    · simp
    · intro x _ hx
      rw [ite_eq_right (fun h => hx (Subtype.ext h))]
    · simp
  · rw [energyPopulation_zero a u q z hz]
    apply Finset.sum_eq_zero
    intro x _
    have H : x.val ≠ z := fun h => hz (h ▸ x.property)
    simp [H]

omit [Fintype κ] in
theorem spectrum_card_le (a : ε → ℝ) :
    (spectrum a).card ≤ Fintype.card ε := by
  classical
  exact Finset.card_image_le.trans (by rw [Finset.card_univ])


noncomputable def activeSpectrum (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ) : Finset ℝ := by
  classical
  exact (spectrum a).filter (fun z => 0 < energyPopulation a u q z)

noncomputable def activeClock (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ) :
    Unit → {z // z ∈ activeSpectrum a u q} → ℂ :=
  fun _ z => (Real.sqrt (energyPopulation a u q z.val) : ℝ)

theorem activeClock_overlap (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ)
    (hq : ∀ l, 0 ≤ q l) (z : ℝ) :
    spectralOverlap (fun x : {z // z ∈ activeSpectrum a u q} => x.val)
      (activeClock a u q) z () () = (energyPopulation a u q z : ℂ) := by
  classical
  rw [spectralOverlap_diag]
  simp only [activeClock, Complex.normSq_ofReal,
    Real.mul_self_sqrt (energyPopulation_nonneg a u q hq _)]
  congr 1
  by_cases hz : z ∈ activeSpectrum a u q
  · rw [Finset.sum_eq_single ⟨z,hz⟩]
    · simp
    · intro x _ hx
      rw [ite_eq_right (fun h => hx (Subtype.ext h))]
    · simp
  · have H0 : energyPopulation a u q z = 0 := by
      by_cases h : z ∈ spectrum a
      · apply le_antisymm _ (energyPopulation_nonneg a u q hq z)
        exact le_of_not_gt (fun H => hz (Finset.mem_filter.mpr ⟨h,H⟩))
      · exact energyPopulation_zero a u q z h
    rw [H0]
    apply Finset.sum_eq_zero
    intro x _
    have H : x.val ≠ z := fun h => hz (h ▸ x.property)
    simp [H]

theorem activeSpectrum_card_le (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ) :
    (activeSpectrum a u q).card ≤ Fintype.card ε := by
  classical
  exact (Finset.card_filter_le _ _).trans (spectrum_card_le a)

theorem activeSpectrum_nonempty (a : ε → ℝ) (u : κ → ε → ℂ) (q : κ → ℝ)
    (hq : ∀ l, 0 ≤ q l) (hsum : (∑ l, q l) = 1)
    (hu : ∀ l, (∑ x, Complex.normSq (u l x)) = 1) :
    (activeSpectrum a u q).Nonempty := by
  classical
  by_contra hn
  have H := energyPopulation_normalized a u q hsum hu
  have H0 : ∀ z ∈ spectrum a, energyPopulation a u q z = 0 := by
    intro z hz
    exact le_antisymm (le_of_not_gt fun h => hn ⟨z,Finset.mem_filter.mpr ⟨hz,h⟩⟩)
      (energyPopulation_nonneg a u q hq z)
  rw [Finset.sum_eq_zero H0] at H
  exact zero_ne_one H


theorem clockAveragePop_eq_spectral {ι : Type} (d : GramData ι κ Unit)
    (a : ε → ℝ) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u) :
    clockAveragePop d = energyPopulation a u d.clockWeight := by
  classical
  funext z
  simp only [clockAveragePop, energyPopulation, hclock, spectralOverlap_diag,
    Complex.ofReal_re]

/-- Mixed clock Gram data reduce to a pure clock on only its positive
occupied energy levels, preserving the channel and not increasing the
clock dimension. This is a finite-work statement, not a fixed-budget one. -/
theorem pureClockCertificate {ι : Type} [Fintype ι] (d : GramData ι κ Unit)
    {S : Finset ℝ} {dim : ℝ → ℕ} (G : GramCertificate d S dim)
    (a : ε → ℝ) (u : κ → ε → ℂ) (hclock : d.clockOverlap = spectralOverlap a u)
    (hp : ∀ l, 0 ≤ d.clockWeight l) (hq : (∑ l, d.clockWeight l) = 1)
    (hu : ∀ l, (∑ x, Complex.normSq (u l x)) = 1)
    (haux : d.auxiliaryEnergy () = 0) (haq : d.auxiliaryWeight () = 1) :
    let p := energyPopulation a u d.clockWeight
    let d' := oneLevelClock d.systemEnergy p d.choi
    let C := {z // z ∈ activeSpectrum a u d.clockWeight}
    (by classical exact Fintype.card C ≤ Fintype.card ε) ∧
    (activeSpectrum a u d.clockWeight).Nonempty ∧
    d'.clockOverlap = spectralOverlap (fun x : C => x.val)
      (activeClock a u d.clockWeight) ∧
    ∃ rank, Nonempty (GramCertificate d' S rank) := by
  classical
  dsimp only
  refine ⟨by rw [Fintype.card_coe]; exact activeSpectrum_card_le _ _ _,
    activeSpectrum_nonempty a u _ hp hq hu, ?_, ?_⟩
  · funext z l l'
    cases l; cases l'
    exact (activeClock_overlap a u d.clockWeight hp z).symm
  · have hr (z : ℝ) (l : κ) : ((d.clockOverlap z l l).re : ℂ) = d.clockOverlap z l l := by
      rw [hclock, spectralOverlap_diag, Complex.ofReal_re]
    refine ⟨fun z => (clockAverageGram d G.family z).rank, ⟨?_⟩⟩
    rw [← clockAveragePop_eq_spectral d a u hclock]
    exact clockAverageCertificate d G hp haux haq hr

#print axioms Vienna46.pureClockCertificate
#print axioms Vienna46.activeSpectrum_nonempty
#print axioms Vienna46.activeClock_overlap
#print axioms Vienna46.squeezedClock_overlap
#print axioms Vienna46.energyPopulation_normalized
end Vienna46

