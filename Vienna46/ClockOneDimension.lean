module
public import Vienna46.ClockDimensionPhysicalIff

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type} [Fintype ι]

theorem boundedPhysicalClock_one_iff_zeroClock (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    BoundedPhysicalClock e J 1 ↔
      ∃ S dim, Nonempty (GramCertificate (oneLevelClock e zeroClockPop J) S dim) := by
  classical
  rw [boundedPhysicalClock_iff_sdp]
  constructor
  · rintro ⟨A,ha,⟨F⟩⟩
    have hsub : A ⊆ {0} := by
      have h := Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1
      simpa [boundedClockSums] using h
    have h0 : 0 ∈ A := by
      by_contra hn
      have he : A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hn ((Finset.mem_singleton.mp (hsub hx)) ▸ hx)
      simpa [he] using F.pop_norm
    have hA : A = {0} := le_antisymm hsub (Finset.singleton_subset_iff.mpr h0)
    have hp : F.p = zeroClockPop := by
      funext a
      by_cases h : a=0
      · subst a
        simpa [hA,zeroClockPop] using F.pop_norm
      · simp [zeroClockPop,h,F.pop_support a (by simpa [hA] using h)]
    have hG := F.toGram
    rw [hp] at hG
    exact ⟨_,_,⟨hG⟩⟩
  · rintro ⟨S,dim,⟨G⟩⟩
    apply (clockDimension_sdp_iff e J 1).mp
    exact ⟨{0},zeroClockPop,by simp,fun a => by simp [zeroClockPop]; positivity,
      fun a ha => by simp [zeroClockPop,show a ≠ 0 by simpa using ha],by simp [zeroClockPop],S,dim,⟨G⟩⟩

#print axioms boundedPhysicalClock_one_iff_zeroClock
end Vienna46
