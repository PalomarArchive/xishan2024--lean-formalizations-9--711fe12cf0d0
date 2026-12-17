module
public import Vienna46.ThermalExactHost

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]

omit [Nonempty ε] in
/-- At charge 1, all auxiliary levels are occupied and the output rank
bound is precisely convolution against the occupied energy table. -/
theorem physicalBudget_one_iff (T : ThermalTarget ι κ) (a : ε → ℝ) (β : ℝ) :
    PhysicalBudget T a β 1 ↔
    ∃ (η : Type) (_ : Fintype η) (_ : Nonempty η) (d : GramData ι κ η)
      (G : GramFamily ι κ η) (S : Finset ℝ),
      T.matches d ∧ d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy ∧
      (∀ z ∉ S, G z = 0) ∧ (∀ z, (G z).PosSemidef) ∧
      IsometryEquation d G ∧ outputChoi d S G = d.choi ∧
      ∀ z, (G z).rank ≤ jointEnvDim a d.auxiliaryEnergy z := by
  classical
  constructor
  · rintro ⟨η,D,fη,fD,nη,nD,d,b,occ,hm,he,hp,hs,hc,⟨G⟩⟩
    obtain ⟨heq,hsurj⟩ := zero_charge_forces_full_thermal β b occ d.auxiliaryWeight hs
      (by simpa only [one_mul] using hc)
    let e : η ≃ D := Equiv.ofBijective occ ⟨occ.injective,hsurj⟩
    have ht : eigenbasisTable b = eigenbasisTable d.auxiliaryEnergy := by
      unfold eigenbasisTable
      simp only [← he]
      exact (Equiv.sum_comp e (fun j =>
        AddMonoidAlgebra.single (b j) (1 : ℝ))).symm
    have hw : d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy := by
      funext h
      have h' := congrFun heq (occ h)
      rw [occupiedPopulation_apply] at h'
      simpa only [gibbsPopulation,he,ht] using h'
    refine ⟨η,fη,nη,d,G.family,physicalEnvSupport a b,hm,hw,G.offSupport,
      G.positive,G.isometry,G.channel,fun z => ?_⟩
    have hens : (jointEnvDim a b z : ℝ) = jointEnvDim a d.auxiliaryEnergy z := by
      rw [jointEnvDim_eq_convolution,jointEnvDim_eq_convolution,ht]
    exact (G.rank_le z).trans (by exact_mod_cast hens.le)
  · rintro ⟨η,fη,nη,d,G,S,hm,hw,hS,hG,hi,hJ,hcap⟩
    have hp : 0 < partition β (eigenbasisTable d.auxiliaryEnergy) := by
      rw [partition_eigenbasisTable]
      exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    exact physicalBudget_of_thermal_exact_host T a β 1 d G S d.auxiliaryEnergy
      (Function.Embedding.refl η) hm (fun _ => rfl) hw hS hG hi hJ hcap
      (by rw [div_self hp.ne'])

/-- A thermal-weight certificate saturating each environment energy bin
at exactly the requested partition ratio. -/
def ThermalSaturated (T : ThermalTarget ι κ) (a : ε → ℝ) (β c : ℝ) : Prop :=
  ∃ (η D : Type) (_ : Fintype η) (_ : Fintype D) (_ : Nonempty η) (_ : Nonempty D)
    (d : GramData ι κ η) (G : GramFamily ι κ η) (S : Finset ℝ) (b : D → ℝ) (occ : η ↪ D),
    T.matches d ∧ (∀ h, b (occ h) = d.auxiliaryEnergy h) ∧
    d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy ∧
    (∀ z ∉ S, G z = 0) ∧ (∀ z, (G z).PosSemidef) ∧
    IsometryEquation d G ∧ outputChoi d S G = d.choi ∧
    (∀ z, (G z).rank = jointEnvDim a b z) ∧
    gramRankPartition β G S =
      partition β (eigenbasisTable a)*partition β (eigenbasisTable d.auxiliaryEnergy)*c

theorem physicalBudget_of_saturated {T : ThermalTarget ι κ} {a : ε → ℝ} {β c : ℝ}
    (h : ThermalSaturated T a β c) : PhysicalBudget T a β c := by
  classical
  obtain ⟨η,D,fη,fD,nη,nD,d,G,S,b,occ,hm,he,hw,hS,hG,hi,hJ,hcap,hr⟩ := h
  have hR : 0 < partition β (eigenbasisTable a) := by
    rw [partition_eigenbasisTable]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hB : 0 < partition β (eigenbasisTable d.auxiliaryEnergy) := by
    rw [partition_eigenbasisTable]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hphys (z : ℝ) (hz : z ∉ physicalEnvSupport a b) : G z = 0 := by
    have : IsEmpty {x : ε × D // a x.1 + b x.2 = z} :=
      ⟨fun x => hz (Finset.mem_image.mpr ⟨x.val,Finset.mem_univ _,x.property⟩)⟩
    have hc : (G z).rank ≤ 0 := by rw [hcap]; exact Nat.le_of_eq Fintype.card_of_isEmpty
    obtain ⟨M,hM⟩ := exists_gram_factor_width _ (hG z) 0 hc
    rw [← hM]
    ext x y
    simp [Matrix.mul_apply]
  have heq : gramRankPartition β G S = gramRankPartition β G (physicalEnvSupport a b) := by
    unfold gramRankPartition
    calc
      _ = ∑ z ∈ S ∪ physicalEnvSupport a b, ((G z).rank : ℝ) * Real.exp (-β*z) := by
        apply Finset.sum_subset Finset.subset_union_left
        intro z _ hz
        simp [hS z hz]
      _ = _ := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro z _ hz
        simp [hphys z hz]
  have hcap' : partition β (eigenbasisTable b) = partition β (eigenbasisTable d.auxiliaryEnergy)*c := by
    rw [heq,gramRankPartition] at hr
    simp_rw [hcap] at hr
    rw [physicalEnvDim_partition,mul_assoc] at hr
    exact mul_left_cancel₀ hR.ne' hr
  exact physicalBudget_of_thermal_exact_host T a β c d G S b occ hm he hw hS hG hi hJ
    (fun z => (hcap z).le) (by rw [div_le_iff₀ hB, hcap', mul_comm])

#print axioms Vienna46.physicalBudget_one_iff
#print axioms Vienna46.physicalBudget_of_saturated

/-- At any strictly positive optimal work, every slot of a thermalized
optimal realization is saturated. Conversely that saturated certificate
gives an implementation at the optimum. -/
theorem physical_optimal_budget_iff_saturated {T : ThermalTarget ι κ} {a : ε → ℝ}
    (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    {β c : ℝ} (hβ : β ≠ 0)
    (ht : {t | ThermalRatio T a β t}.Nonempty)
    (hc : c = sInf {b | PhysicalBudget T a β b}) (hc1 : 1 < c) :
    PhysicalBudget T a β c ↔ ThermalSaturated T a β c := by
  classical
  refine ⟨?_,physicalBudget_of_saturated⟩
  rintro ⟨η,D,fη,fD,nη,nD,d,b,occ,hm,ho,hp,hsum,hcharge,⟨G⟩⟩
  obtain ⟨k,C,_,hn,hc',hr⟩ :=
    physical_thermalization d a b occ ho β c hβ (by linarith) hp hsum hcharge G
  let d' := layeredData d β C
  let b' := copiedAuxEnergy b β C
  let h' := layeredOccupied occ C
  let G' := layerPhysicalCertificate d a b β hβ
    (stationaryTheta β d.auxiliaryEnergy d.auxiliaryWeight) C G
  let S := physicalEnvSupport a b'
  have : Nonempty (RefinedOccupied C) := by
    by_contra hj
    have : IsEmpty (RefinedOccupied C) := not_nonempty_iff.mp hj
    rw [partition_eigenbasisTable,Fintype.sum_empty] at hn
    norm_num at hn
  have : Nonempty (Fin k × D) := ⟨h' (Classical.choice ‹Nonempty (RefinedOccupied C)›)⟩
  have hhw : d'.auxiliaryWeight = gibbsPopulation β d'.auxiliaryEnergy := by
    funext j
    change Real.exp (-β*d'.auxiliaryEnergy j) = _
    rw [gibbsPopulation,show partition β (eigenbasisTable d'.auxiliaryEnergy) = 1 from hn,div_one]
  have hho (h : RefinedOccupied C) : b' (h' h) = d'.auxiliaryEnergy h :=
    layeredOccupied_energy d b occ β C ho h
  let Rβ := partition β (eigenbasisTable a)
  have hR : 0 < Rβ := by
    dsimp [Rβ]
    rw [partition_eigenbasisTable]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let t := gramRankPartition β G'.family S / Rβ
  have ht' : ThermalRatio T a β t := by
    refine ⟨RefinedOccupied C,inferInstance,inferInstance,d',G'.family,S,
      hm,hhw,G'.offSupport,G'.positive,G'.isometry,G'.channel,?_⟩
    dsimp [t,Rβ,d']
    rw [hn,mul_one]
  have htc : t ≤ c := (div_le_iff₀ hR).mpr (by
    change gramRankPartition β (layeredGram G.family β C) (physicalEnvSupport a b') ≤ c * Rβ
    rw [mul_comm]
    exact hr)
  have hY : BddBelow {t | ThermalRatio T a β t} := ⟨0,fun t h => thermalRatio_nonneg h⟩
  have hinf := physicalBudget_infimum u hu hβ ht
  have hmc : max 1 (sInf {t | ThermalRatio T a β t}) = c := hinf.symm.trans hc.symm
  have hyc : sInf {t | ThermalRatio T a β t} = c := by
    rcases le_total 1 (sInf {t | ThermalRatio T a β t}) with h|h
    · simpa only [max_eq_right h] using hmc
    · rw [max_eq_left h] at hmc
      linarith
  have hct : c ≤ t := hyc ▸ csInf_le hY ht'
  have hrank : gramRankPartition β G'.family S = Rβ*c := by
    have th := (div_eq_iff hR.ne').mp (le_antisymm htc hct)
    exact th.trans (mul_comm _ _)
  have hD : partition β (eigenbasisTable b') ≤ c := by
    have H := (charge_bound_iff_occupied β c (by linarith) b' h' d'.auxiliaryWeight).mp hc'
      (Classical.choice ‹Nonempty (RefinedOccupied C)›)
    let j := Classical.choice ‹Nonempty (RefinedOccupied C)›
    change d'.auxiliaryWeight j * Real.exp (β*b' (h' j)) * _ ≤ c at H
    rw [hho,hhw] at H
    change Real.exp (-β*d'.auxiliaryEnergy j) / partition β (eigenbasisTable d'.auxiliaryEnergy) *
      Real.exp (β*d'.auxiliaryEnergy j) * _ ≤ c at H
    rw [thermalWeight_boltzmann_cancel β _ (by dsimp [d']; rw [hn]; norm_num),
      show partition β (eigenbasisTable d'.auxiliaryEnergy) = 1 from hn,inv_one,one_mul] at H
    exact H
  have hRankLe : gramRankPartition β G'.family S ≤ Rβ * partition β (eigenbasisTable b') := by
    change _ ≤ partition β (eigenbasisTable a) * partition β (eigenbasisTable b')
    rw [← physicalEnvDim_partition]
    unfold gramRankPartition
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast G'.rank_le z) (Real.exp_pos _).le
  have hEq : gramRankPartition β G'.family S = Rβ * partition β (eigenbasisTable b') :=
    le_antisymm hRankLe (hrank ▸ mul_le_mul_of_nonneg_left hD hR.le)
  have hsat := physical_capacity_saturation d' a b' β G' hEq
  exact ⟨RefinedOccupied C, Fin k × D, inferInstance,inferInstance,inferInstance,inferInstance,
    d',G'.family,S,b',h',hm,hho,hhw,G'.offSupport,G'.positive,G'.isometry,G'.channel,hsat,
    by dsimp [d']; rw [hn,mul_one]; exact hrank⟩

#print axioms Vienna46.physical_optimal_budget_iff_saturated
end Vienna46
