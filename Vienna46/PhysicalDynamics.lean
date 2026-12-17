module
public import Vienna46.PhysicalChannel
public import Vienna46.Factorization

@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace
variable {ι κ η ε D : Type} [Fintype ε] [Fintype D] [Fintype κ] [Fintype η]

/-- The finite set of total energies in the physical product eigenbasis. -/
noncomputable def physicalTotalSupport (d : GramData ι κ η) [Fintype ι]
    (a : ε → ℝ) (b : D → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun x : ι × ε × D => d.systemEnergy x.1 + a x.2.1 + b x.2.2)

/-- The joint finite energy representation. Energy is multiplication by
the sector label; the global dynamics act on all sectors at once. -/
abbrev PhysicalJoint [Fintype ι] (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) :=
  ∀ g : (physicalTotalSupport d a b : Set ℝ), SectorSpace d (jointEnvDim a b) g.val

theorem physical_dynamics_and_channel_of_gram [Fintype ι]
    (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D)
    (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (G : GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) :
    ∃ A : Amplitudes ι κ η (jointEnvDim a b),
      ∃ V : PhysicalJoint d a b ≃ₗ[ℂ] PhysicalJoint d a b,
      (∀ x y : PhysicalJoint d a b,
        (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪V x g, V y g⟫_ℂ) =
        ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ) ∧
      (∀ x : PhysicalJoint d a b, V (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
        fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • V x g) ∧
      (∀ r, V (fun g : (physicalTotalSupport d a b : Set ℝ) => physicalProjectedInput d a b occ u g.val r) =
        fun g : (physicalTotalSupport d a b : Set ℝ) => assembleOutput d (jointEnvDim a b) A g.val r) ∧
      amplitudeGram A = G.family ∧
      physicalReducedChoi d a b A = d.choi := by
  classical
  obtain ⟨C, hC⟩ := G.exists_amplitudes
  obtain ⟨⟨U, hU⟩, hQ⟩ := physical_dynamics_and_channel_of_amplitudes d a b occ u hclock hocc C
  let W : ∀ g : (physicalTotalSupport d a b : Set ℝ),
      SectorSpace d (jointEnvDim a b) g.val ≃ₗᵢ[ℂ]
        SectorSpace d (jointEnvDim a b) g.val := fun g => U g.val
  refine ⟨C.amplitude, sectorDirectSum W, sectorDirectSum_inner W,
    sectorDirectSum_commutes_energy W Subtype.val, ?_, hC, hQ⟩
  intro r
  funext g
  exact hU g.val r

#print axioms Vienna46.physical_dynamics_and_channel_of_gram
end Vienna46

