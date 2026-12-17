module
public import Vienna46.PhysicalDynamics

@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace
variable {ι κ η ε D : Type}
  [Fintype ι] [Fintype ε] [Fintype D] [Fintype κ] [Fintype η]

/-- Output columns of a family of physical sector unitaries, without
assuming that a Gram certificate has already been supplied. -/
noncomputable def readPhysicalOutput (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (U : ∀ g, SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ]
      SectorSpace d (jointEnvDim a b) g) :
    Amplitudes ι κ η (jointEnvDim a b) :=
  fun z r k =>
    U (z + d.systemEnergy r.2)
      (physicalProjectedInput d a b occ u (z + d.systemEnergy r.2) r.1)
      ⟨r.2, Fin.cast (congrArg (jointEnvDim a b) (add_sub_cancel_right z _).symm) k⟩

omit [Fintype κ] [Fintype η] in
theorem assemble_readPhysicalOutput (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (U : ∀ g, SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ]
      SectorSpace d (jointEnvDim a b) g) (g : ℝ) (r : Branch ι κ η) :
    assembleOutput d (jointEnvDim a b) (readPhysicalOutput d a b occ u U) g r =
      U g (physicalProjectedInput d a b occ u g r) := by
  apply (WithLp.ofLp_injective 2)
  funext x
  obtain ⟨j,k⟩ := x
  change U ((g - d.systemEnergy j) + d.systemEnergy j)
    (physicalProjectedInput d a b occ u _ r)
    ⟨j,Fin.cast _ k⟩ = U g (physicalProjectedInput d a b occ u g r) ⟨j,k⟩
  have H (t : ℝ) (h : t = g) :
      U t (physicalProjectedInput d a b occ u t r)
        ⟨j,Fin.cast (congrArg (fun v => jointEnvDim a b (v - d.systemEnergy j)) h.symm) k⟩ =
      U g (physicalProjectedInput d a b occ u g r) ⟨j,k⟩ := by
    subst t
    rfl
  exact H _ (sub_add_cancel _ _)

/-- A physical sector-unitary implementation with the requested channel yields
the manuscript's positive rank-constrained Gram family. -/
noncomputable def gramOfPhysicalSector (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (U : ∀ g, SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ]
      SectorSpace d (jointEnvDim a b) g)
    (hQ : physicalReducedChoi d a b (readPhysicalOutput d a b occ u U) = d.choi) :
    GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b) where
  family := amplitudeGram (readPhysicalOutput d a b occ u U)
  offSupport z hz := by
    have hz' : IsEmpty {x : ε × D // a x.1 + b x.2 = z} := by
      constructor
      intro x
      apply hz
      classical exact Finset.mem_image.mpr ⟨x.val, Finset.mem_univ _, x.property⟩
    let := hz'
    have hdim : jointEnvDim a b z = 0 := Fintype.card_of_isEmpty
    ext r r'
    rw [amplitudeGram_apply]
    have : IsEmpty (Fin (jointEnvDim a b z)) := by rw [hdim]; infer_instance
    exact Fintype.sum_empty _
  positive := amplitudeGram_posSemidef _
  rank_le := amplitudeGram_rank_le _
  isometry g r r' := by
    rw [← assembleOutput_inner, assemble_readPhysicalOutput,
      assemble_readPhysicalOutput, (U g).inner_map_map]
    exact physicalProjectedInput_inner d a b occ u hclock hocc g r r'
  channel := (physicalReducedChoi_eq_outputChoi d a b _).symm.trans hQ

theorem physicalSector_iff_gram (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h) :
    (∃ U : ∀ g, SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ]
      SectorSpace d (jointEnvDim a b) g,
      physicalReducedChoi d a b (readPhysicalOutput d a b occ u U) = d.choi) ↔
    Nonempty (GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) := by
  constructor
  · rintro ⟨U,hU⟩
    exact ⟨gramOfPhysicalSector d a b occ u hclock hocc U hU⟩
  · rintro ⟨G⟩
    obtain ⟨C, _⟩ := G.exists_amplitudes
    obtain ⟨⟨U,hU⟩,hQ⟩ := physical_dynamics_and_channel_of_amplitudes d a b occ u hclock hocc C
    refine ⟨U, ?_⟩
    have hA : readPhysicalOutput d a b occ u U = C.amplitude := by
      funext z r k
      obtain ⟨r,j⟩ := r
      change (U (z + d.systemEnergy j) (physicalProjectedInput d a b occ u _ r))
        ⟨j, Fin.cast (congrArg (jointEnvDim a b) (add_sub_cancel_right z _).symm) k⟩ = _
      rw [hU]
      change C.amplitude (z + d.systemEnergy j - d.systemEnergy j) (r,j) (Fin.cast (congrArg (jointEnvDim a b) (add_sub_cancel_right z _).symm) k) = _
      have H (t : ℝ) (ht : t = z) :
          C.amplitude t (r,j) (Fin.cast (congrArg (jointEnvDim a b) ht.symm) k) =
            C.amplitude z (r,j) k := by subst t; rfl
      exact H _ (add_sub_cancel_right _ _)
    simpa only [hA] using hQ

#print axioms Vienna46.gramOfPhysicalSector
#print axioms Vienna46.physicalSector_iff_gram
end Vienna46
