module
public import Vienna46.SchurPhysicalSupport
public import Vienna46.PhysicalDynamics
@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace
variable {I D H E : Type} [Fintype I] [Fintype D] [Fintype H] [Fintype E]

omit [Fintype H] in
theorem schur_sector_environment_gram
    (d : GramData I Unit H) (a : E → ℝ) (b : D → ℝ)
    (occ : H ↪ D) (u : Unit → E → ℂ)
    (hc : d.clockOverlap = spectralOverlap a u)
    (ho : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (A : Amplitudes I Unit H (jointEnvDim a b))
    (hoff : ∀ (z : ℝ) (i j : I) (h : H) (k : Fin (jointEnvDim a b z)),
      j ≠ i → A z ((i,(),h),j) k = 0)
    (U : ∀ g, SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ] SectorSpace d (jointEnvDim a b) g)
    (hU : ∀ g r, U g (physicalProjectedInput d a b occ u g r) =
      assembleOutput d (jointEnvDim a b) A g r)
    (i : I) (g : ℝ) (h h' : H) :
    amplitudeGram A (g - d.systemEnergy i) ((i,(),h),i) ((i,(),h'),i) =
      projectedInputGram d g (i,(),h) (i,(),h') := by
  classical
  have hg := physicalProjectedInput_inner d a b occ u hc ho g (i,(),h) (i,(),h')
  rw [← (U g).inner_map_map, hU, hU, assembleOutput_inner] at hg
  rw [Finset.sum_eq_single i] at hg
  · exact hg
  · intro j _ hj
    simp [amplitudeGram_apply, hoff _ i j h _ hj]
  · simp

omit [Fintype I] in
theorem schur_sector_amplitude_supported
    (d : GramData I Unit H) (a : E → ℝ) (b : D → ℝ)
    (A : Amplitudes I Unit H (jointEnvDim a b))
    (hc : d.clockWeight () = 1) (hp : ∀ h, 0 < d.auxiliaryWeight h)
    (hchoi : physicalReducedChoi d a b A = d.choi)
    (hfix : ∀ i j : I, j ≠ i → d.choi (i,j) (i,j) = 0)
    (z : ℝ) (i j : I) (h : H) (k : Fin (jointEnvDim a b z)) (hji : j ≠ i) :
    A z ((i,(),h),j) k = 0 := by
  classical
  have hz : z ∈ physicalEnvSupport a b := by
    by_contra h
    have hnone : IsEmpty {x : E × D // a x.1 + b x.2 = z} := ⟨fun x =>
      h (by
        simp only [physicalEnvSupport, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨x.val,x.property⟩)⟩
    have hzero : jointEnvDim a b z = 0 := by
      unfold jointEnvDim
      exact Fintype.card_eq_zero
    exact Fin.elim0 (Fin.cast hzero k)
  obtain ⟨x,hx⟩ := (physicalEnvEquiv a b).surjective ⟨⟨z,hz⟩,k⟩
  have hk := schur_physical_amplitude_supported d a b A hc hp hchoi hfix i j hji h x
  unfold physicalAmplitude at hk
  rwa [hx] at hk

#print axioms Vienna46.schur_sector_environment_gram
#print axioms Vienna46.schur_sector_amplitude_supported
end Vienna46

