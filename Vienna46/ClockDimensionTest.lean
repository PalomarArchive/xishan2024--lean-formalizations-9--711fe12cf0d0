module
public import Vienna46.ClockSDP
public import Vienna46.FiniteClockSupport

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type} [Fintype ι]

noncomputable def clockDimensionCandidates (e : ι → ℝ) (r : ℕ) : Finset (Finset ℝ) := by
  classical
  exact ((boundedClockSums e (r-1)).powerset).filter fun A => A.card ≤ r

/-- The bounded-dimension test enumerates finitely many candidate supports
and solves one PSD system for each. This does not assert that searching
over all dimensions terminates when no finite clock works. -/
theorem clockDimension_sdp_iff (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) (r : ℕ) :
    (∃ A : Finset ℝ, ∃ p : ℝ → ℝ,
      A.card ≤ r ∧ (∀ a, 0 ≤ p a) ∧ (∀ a ∉ A, p a = 0) ∧ (∑ a ∈ A, p a)=1 ∧
      ∃ S dim, Nonempty (GramCertificate (oneLevelClock e p J) S dim)) ↔
    ∃ A ∈ clockDimensionCandidates e r, Nonempty (FixedClockSDP e A J) := by
  classical
  constructor
  · rintro ⟨A,p,hr,hp,hA,hn,S,dim,⟨G⟩⟩
    obtain ⟨A',p',hr',hE,hp',hA',hn',S',dim',⟨G'⟩⟩ :=
      finite_clock_support_reduction e p A r hr hp hA hn J G
    refine ⟨A', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE, hr'⟩,
      ⟨FixedClockSDP.ofGram e A' p' J hA' (fun a _ => hp' a) hn' G'⟩⟩
  · rintro ⟨A,hA,⟨F⟩⟩
    refine ⟨A,F.p,(Finset.mem_filter.mp hA).2,?_,F.pop_support,F.pop_norm,_,_,⟨F.toGram⟩⟩
    intro a
    by_cases h : a ∈ A
    · exact F.pop_nonneg a h
    · rw [F.pop_support a h]

#print axioms Vienna46.clockDimension_sdp_iff
end Vienna46

