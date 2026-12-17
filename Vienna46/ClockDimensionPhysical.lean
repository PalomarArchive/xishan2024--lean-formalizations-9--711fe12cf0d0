module
public import Vienna46.ClockDimensionTest

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder InnerProductSpace
variable {ι κ η ε D : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype ε] [Fintype D]

/-- Arbitrary finite mixed-clock dynamics with physical dimension at most r
give a feasible member of the finite SDP family. -/
theorem finiteClockDynamics_sdp (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ) (r : ℕ)
    (hsize : Fintype.card ε ≤ r)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (hp : ∀ l, 0 ≤ d.clockWeight l) (hq : (∑ l, d.clockWeight l) = 1)
    (hu : ∀ l, (∑ x, Complex.normSq (u l x)) = 1)
    (ha : ∀ h, 0 ≤ d.auxiliaryWeight h) (hn : (∑ h, d.auxiliaryWeight h) = 1)
    (U : PhysicalJoint d a b ≃ₗ[ℂ] PhysicalJoint d a b)
    (hcomm : ∀ x, U (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
          fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • U x g)
    (hpres : ∀ x y : PhysicalJoint d a b,
          (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
          ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ)
    (hJ : physicalReducedChoi d a b (readGlobalOutput d a b occ u U.toLinearMap) = d.choi) :
    ∃ A ∈ clockDimensionCandidates d.systemEnergy r,
      Nonempty (FixedClockSDP d.systemEnergy A d.choi) := by
  classical
  obtain ⟨G⟩ := (global_dynamics_iff_gram d a b occ u hclock hocc).mp ⟨U,hcomm,hpres,hJ⟩
  let G₁ := collapseAuxCertificate d G hn ha
  obtain ⟨_,_,_,dim,⟨G₂⟩⟩ :=
    pureClockCertificate (collapseAuxData d) G₁ a u hclock hp hq hu rfl rfl
  apply (clockDimension_sdp_iff d.systemEnergy d.choi r).mp
  refine ⟨spectrum a, energyPopulation a u d.clockWeight, (spectrum_card_le a).trans hsize,
    energyPopulation_nonneg a u _ hp, energyPopulation_zero a u _,
    energyPopulation_normalized a u _ hq hu, _,dim,⟨G₂⟩⟩

#print axioms Vienna46.finiteClockDynamics_sdp
end Vienna46

