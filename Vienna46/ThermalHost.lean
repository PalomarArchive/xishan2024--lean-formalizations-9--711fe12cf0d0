module
public import Vienna46.ThermalCopyRanks

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η L ε : Type} [Fintype ι] [Fintype κ] [Fintype η]
  [DecidableEq η] [Fintype L] [Fintype ε]

/-- Realize a thermally reweighted Gram family in any integral auxiliary
table containing the occupied levels and all required output ranks. -/
theorem layeredPhysical_host (d : GramData ι κ η) (G : GramFamily ι κ η)
    (β : ℝ) (hβ : β ≠ 0) (θ : ℝ)
    (C : ThermalLayers (L := L) (fun h =>
      d.auxiliaryWeight h * Real.exp (β*d.auxiliaryEnergy h)) θ)
    (S : Finset ℝ) (hS : ∀ z ∉ S, G z = 0)
    (hG : ∀ z, (G z).PosSemidef) (hiso : IsometryEquation d G)
    (hJ : outputChoi d S G = d.choi)
    (a : ε → ℝ) (D : RationalEnergyTable)
    (hD : ∀ z, ∃ u : ℕ, D.coeff z = u)
    (hocc : ∀ z, (eigenbasisTable (refinedEnergy β d.auxiliaryEnergy C)).coeff z ≤
      (rationalCastTable D).coeff z)
    (hr : ∀ z, ((layeredGram G β C z).rank : ℝ) ≤
      (eigenbasisTable a * rationalCastTable D).coeff z) :
    let d' := layeredData d β C
    let b := integralLabelEnergy (D := D)
    ∃ occ : RefinedOccupied C ↪ IntegralEigenlabels D,
      (∀ h, b (occ h) = d'.auxiliaryEnergy h) ∧
      Nonempty (GramCertificate d' (physicalEnvSupport a b) (jointEnvDim a b)) := by
  classical
  dsimp only
  let d' := layeredData d β C
  let b := integralLabelEnergy (D := D)
  obtain ⟨occ,hocc'⟩ := exists_occupied_embedding (refinedEnergy β d.auxiliaryEnergy C) D hD hocc
  have he := eigenbasisTable_integralLabels D hD
  have hcap (z : ℝ) : (layeredGram G β C z).rank ≤ jointEnvDim a b z := by
    have hh := hr z
    rw [← he, ← jointEnvDim_eq_convolution] at hh
    exact_mod_cast hh
  have hzero (z : ℝ) (hz : z ∉ physicalEnvSupport a b) : layeredGram G β C z = 0 := by
    have he' : jointEnvDim a b z = 0 := by
      have hE : IsEmpty {x : ε × IntegralEigenlabels D // a x.1 + b x.2 = z} := by
        constructor
        intro x
        exact hz (Finset.mem_image.mpr ⟨x.val,Finset.mem_univ _,x.property⟩)
      exact Fintype.card_of_isEmpty
    have hrr := hcap z
    rw [he'] at hrr
    obtain ⟨M,hM⟩ := exists_gram_factor_width _ (layeredGram_positive G β C hG z) 0 hrr
    rw [← hM]
    ext x y
    simp [Matrix.mul_apply]
  refine ⟨occ,hocc',⟨⟨layeredGram G β C, hzero,
    layeredGram_positive G β C hG, hcap, layeredGram_isometry d G β C hiso, ?_⟩⟩⟩
  have h₂ := layeredGram_channel d G β hβ θ C S hS
  rw [hJ] at h₂
  change outputChoi (layeredData d β C) _ _ = d.choi
  rw [← h₂]
  ext x y
  unfold outputChoi
  let f (z : ℝ) := ∑ l : κ, ∑ h : RefinedOccupied C,
    (((layeredData d β C).clockWeight l * (layeredData d β C).auxiliaryWeight h : ℝ) : ℂ) *
      layeredGram G β C z (row x.1 l h x.2) (row y.1 l h y.2)
  change (∑ z ∈ physicalEnvSupport a b, f z) = ∑ z ∈ layeredSupport β C S, f z
  calc
    _ = ∑ z ∈ physicalEnvSupport a b ∪ layeredSupport β C S, f z := by
      apply Finset.sum_subset Finset.subset_union_left
      intro z _ hz
      simp [f,hzero z hz]
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro z _ hz
      simp [f,layeredGram_offSupport G β C S hS z hz]

#print axioms Vienna46.layeredPhysical_host
end Vienna46
