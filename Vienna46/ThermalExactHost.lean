module
public import Vienna46.ThermalInfimum

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η ε D : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype ε]
  [Nonempty η] [Nonempty ε] [Fintype D] [Nonempty D]

omit [Nonempty ε] in
/-- Any full table with sufficient environment dimensions realizes the
thermal Gram family at its exact Gibbs partition ratio. -/
theorem physicalBudget_of_thermal_exact_host
    (T : ThermalTarget ι κ) (a : ε → ℝ) (β c : ℝ)
    (d : GramData ι κ η) (G : GramFamily ι κ η) (S : Finset ℝ)
    (b : D → ℝ) (occ : η ↪ D)
    (hm : T.matches d) (he : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (hw : d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy)
    (hs : ∀ z ∉ S, G z = 0) (hp : ∀ z, (G z).PosSemidef)
    (hi : IsometryEquation d G) (hj : outputChoi d S G = d.choi)
    (hcap : ∀ z, (G z).rank ≤ jointEnvDim a b z)
    (hb : partition β (eigenbasisTable b) /
      partition β (eigenbasisTable d.auxiliaryEnergy) ≤ c) :
    PhysicalBudget T a β c := by
  classical
  have hnorm : 0 < partition β (eigenbasisTable d.auxiliaryEnergy) := by
    rw [partition_eigenbasisTable]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hfull : 0 < partition β (eigenbasisTable b) := by
    rw [partition_eigenbasisTable]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have h0 : 0 ≤ c := (div_nonneg hfull.le hnorm.le).trans hb
  have hz (z : ℝ) (h : z ∉ physicalEnvSupport a b) : G z = 0 := by
    have he' : jointEnvDim a b z = 0 := by
      have : IsEmpty {x : ε × D // a x.1 + b x.2 = z} :=
        ⟨fun x => h (Finset.mem_image.mpr ⟨x.val,Finset.mem_univ _,x.property⟩)⟩
      exact Fintype.card_of_isEmpty
    have hrr := hcap z
    rw [he'] at hrr
    obtain ⟨M,hM⟩ := exists_gram_factor_width _ (hp z) 0 hrr
    rw [← hM]
    ext x y
    simp [Matrix.mul_apply]
  refine ⟨η,D,inferInstance,inferInstance,inferInstance,inferInstance,d,b,occ,hm,he,
    ?_,?_,?_,⟨⟨G,hz,hp,hcap,hi,?_⟩⟩⟩
  · rw [hw]; exact gibbsPopulation_pos _ _
  · rw [hw]; exact gibbsPopulation_normalized _ _
  · apply (charge_bound_iff_occupied β c h0 b occ d.auxiliaryWeight).2
    intro h
    rw [he,hw]
    change Real.exp (-β*d.auxiliaryEnergy h) / partition β (eigenbasisTable d.auxiliaryEnergy) *
      Real.exp (β*d.auxiliaryEnergy h) * partition β (eigenbasisTable b) ≤ c
    rw [thermalWeight_boltzmann_cancel β _ hnorm d.auxiliaryEnergy h,
      mul_comm, ← div_eq_mul_inv]
    exact hb
  · rw [← hj]
    ext x y
    unfold outputChoi
    let f (z : ℝ) := ∑ l : κ, ∑ h : η,
      (((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ)) *
        G z (row x.1 l h x.2) (row y.1 l h y.2)
    change (∑ z ∈ physicalEnvSupport a b, f z) = ∑ z ∈ S, f z
    calc
      _ = ∑ z ∈ physicalEnvSupport a b ∪ S, f z := by
        apply Finset.sum_subset Finset.subset_union_left
        intro z _ h
        simp [f,hz z h]
      _ = _ := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro z _ h
        simp [f,hs z h]

#print axioms Vienna46.physicalBudget_of_thermal_exact_host
end Vienna46
