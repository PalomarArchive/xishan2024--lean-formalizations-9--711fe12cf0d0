module
public import Vienna46.ExtremeEndpointTables

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
variable {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]

/-- A nonzero nonnegative integral multiplier is represented by one
finite nonempty list of energy levels, with repeated levels allowed. -/
def HasEnergyTableMultiplier (X Y : EnergyTable) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (ξ : I → ℝ),
    ∀ z, (X * eigenbasisTable ξ).coeff z ≤ (Y * eigenbasisTable ξ).coeff z

omit [Nonempty ε] in
theorem extreme_zero_budget_iff_multiplier (T : ThermalTarget ι κ) (a : ε → ℝ) (β : ℝ)
    (hExt : ClockChoiExtreme T.choi) (hκ : ∀ h, 0<T.clockWeight h)
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀) :
    PhysicalBudget T a β 1 ↔
      HasEnergyTableMultiplier (extremeRankEnergyTable G₀.family S₀) (eigenbasisTable a) := by
  classical
  rw [physicalBudget_one_iff]
  constructor
  · rintro ⟨η,iη,nη,d,G,S,hm,hw,hs,hp,hi,hc,hcap⟩
    let C : GramCertificate d S (fun z=>(G z).rank) := ⟨G,hs,hp,fun _=>le_rfl,hi,hc⟩
    have H := intrinsic_extreme_rank_table T hExt hκ d hm
      (by rw [hw]; exact gibbsPopulation_pos _ _) (by rw [hw]; exact gibbsPopulation_normalized _ _)
      S₀ S dim₀ _ G₀ C
    change extremeRankEnergyTable G S = _ at H
    refine ⟨η,iη,nη,d.auxiliaryEnergy,fun z=>?_⟩
    rw [← H,extremeRankEnergyTable,rationalRankTable_coeff G S hs,← jointEnvDim_eq_convolution]
    exact_mod_cast hcap z
  · rintro ⟨I,ii,ni,ξ,h⟩
    obtain ⟨S,dim,G,HG⟩ := exact_clone_rank_table T β ξ S₀ dim₀ G₀
    let d := T.thermalAuxData β ξ
    refine ⟨I,ii,ni,d,G.family,S,⟨rfl,rfl,rfl,rfl⟩,rfl,G.offSupport,G.positive,G.isometry,G.channel,fun z=>?_⟩
    have H := h z
    rw [← HG,extremeRankEnergyTable,rationalRankTable_coeff _ _ G.offSupport,← jointEnvDim_eq_convolution] at H
    exact_mod_cast H

theorem extreme_positive_budget_iff_multiplier (T : ThermalTarget ι κ) (a : ε → ℝ)
    (u : κ → ε → ℂ) (hu : T.clockOverlap=spectralOverlap a u)
    (β : ℝ) (hβ : β≠0) (hExt : ClockChoiExtreme T.choi) (hκ : ∀ h, 0<T.clockWeight h)
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀)
    (hPos : 1<partition β (extremeRankEnergyTable G₀.family S₀) / partition β (eigenbasisTable a)) :
    PhysicalBudget T a β
      (partition β (extremeRankEnergyTable G₀.family S₀) / partition β (eigenbasisTable a)) ↔
      HasEnergyTableMultiplier (eigenbasisTable a) (extremeRankEnergyTable G₀.family S₀) := by
  classical
  let R := eigenbasisTable a
  let H := extremeRankEnergyTable G₀.family S₀
  let c := partition β H / partition β R
  have hc : c = sInf {b | PhysicalBudget T a β b} := by
    rw [intrinsic_extreme_work_infimum T a u hu hExt hκ β hβ S₀ dim₀ G₀,
      ← rank_partition_eq_rational]
    exact (max_eq_right hPos.le).symm
  have hRat : {t | ThermalRatio T a β t}.Nonempty := by
    apply (physicalBudget_nonempty_iff u hu hβ).mp
    exact (finite_work_iff_unit_certificate T a u hu β hβ).mpr ⟨S₀,dim₀,⟨G₀⟩⟩
  change PhysicalBudget T a β c ↔ HasEnergyTableMultiplier R H
  constructor
  · intro h
    obtain ⟨η,D,iη,iD,nη,nD,d,G,S,b,occ,hm,he,hw,hs,hp,hi,hch,hcap,_⟩ :=
      (physical_optimal_budget_iff_saturated u hu hβ hRat hc hPos).mp h
    let C : GramCertificate d S (fun z=>(G z).rank) := ⟨G,hs,hp,fun _=>le_rfl,hi,hch⟩
    have HG := intrinsic_extreme_rank_table T hExt hκ d hm
      (by rw [hw]; exact gibbsPopulation_pos _ _) (by rw [hw]; exact gibbsPopulation_normalized _ _)
      S₀ S dim₀ _ G₀ C
    change extremeRankEnergyTable G S = H * eigenbasisTable d.auxiliaryEnergy at HG
    refine ⟨η,iη,nη,d.auxiliaryEnergy,fun z=>?_⟩
    rw [← HG,extremeRankEnergyTable,rationalRankTable_coeff G S hs,hcap,← jointEnvDim_eq_convolution]
    exact_mod_cast jointEnvDim_le_of_embed a d.auxiliaryEnergy b occ he z
  · rintro ⟨I,iI,nI,ξ,hA⟩
    let D := ExtremeRankLabels G₀.family S₀ × I
    let Y (i : D) := extremeRankLabelEnergy i.1 + ξ i.2
    let X (i : ε×I) := a i.1 + ξ i.2
    have hX : eigenbasisTable X=R*eigenbasisTable ξ := eigenbasisTable_prod a ξ
    have hY : eigenbasisTable Y=H*eigenbasisTable ξ := by
      rw [eigenbasisTable_prod,← extremeRankEnergyTable_eq_basis]
    obtain ⟨o,ho⟩ := exists_energy_embedding_of_tables X Y (fun z=>by rw [hX,hY]; exact hA z)
    let : Nonempty D := ⟨o (Classical.choice inferInstance)⟩
    let d := T.thermalAuxData β X
    obtain ⟨S,dim,G,HG⟩ := exact_clone_rank_table T β X S₀ dim₀ G₀
    have hG (z : ℝ) : (G.family z).rank≤jointEnvDim a Y z := by
      have HZ := congrArg (fun t : EnergyTable=>t.coeff z) HG
      change (extremeRankEnergyTable G.family S).coeff z=(H*eigenbasisTable X).coeff z at HZ
      rw [extremeRankEnergyTable,rationalRankTable_coeff _ _ G.offSupport,hX,mul_left_comm H R] at HZ
      have Hcap : ((jointEnvDim a Y z : ℕ):ℝ)=(R*(H*eigenbasisTable ξ)).coeff z := by
        rw [jointEnvDim_eq_convolution,hY]
      exact_mod_cast (HZ.trans Hcap.symm).le
    have hPart (b : I → ℝ) : 0<partition β (eigenbasisTable b) := by
      rw [partition_eigenbasisTable]
      exact Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
    apply physicalBudget_of_thermal_exact_host T a β c d G.family S Y o
      ⟨rfl,rfl,rfl,rfl⟩ ho rfl G.offSupport G.positive G.isometry G.channel hG
    change partition β (eigenbasisTable Y)/partition β (eigenbasisTable X) ≤ c
    rw [hY,hX,map_mul,map_mul,mul_div_mul_right _ _ (hPart ξ).ne']
 
#print axioms Vienna46.extreme_zero_budget_iff_multiplier
#print axioms Vienna46.extreme_positive_budget_iff_multiplier

theorem hasEnergyTableMultiplier_iff_integral_nonneg (X Y : EnergyTable) :
    HasEnergyTableMultiplier X Y ↔
      ∃ A : RationalEnergyTable, A≠0 ∧ (∀ z, ∃ n : ℕ, A.coeff z=n) ∧
        Nonneg ((Y-X)*rationalCastTable A) := by
  classical
  constructor
  · rintro ⟨I,iI,nI,ξ,h⟩
    let A := rationalBasisTable ξ
    have hCast : rationalCastTable A=eigenbasisTable ξ := rationalBasisTable_cast ξ
    have ha (z : ℝ) : ∃ n : ℕ, A.coeff z=n := by
      refine ⟨Fintype.card {x // ξ x=z},?_⟩
      have H := congrArg (fun T : EnergyTable=>T.coeff z) hCast
      rw [coeff_rationalCastTable,eigenbasisTable_apply] at H
      exact_mod_cast H
    refine ⟨A,?_,ha,?_⟩
    · intro HA
      let i := Classical.choice nI
      have H := congrArg (fun T : EnergyTable => T.coeff (ξ i)) hCast
      rw [HA,map_zero,eigenbasisTable_apply] at H
      have hi : 0<Fintype.card {x // ξ x=ξ i} := Fintype.card_pos_iff.2 ⟨⟨i,rfl⟩⟩
      have hC : (0:ℝ)<Fintype.card {x // ξ x=ξ i} := by exact_mod_cast hi
      exact hC.ne' H.symm
    · intro z
      rw [sub_mul,hCast,AddMonoidAlgebra.coeff_sub]
      exact sub_nonneg.mpr (h z)
  · rintro ⟨A,hA,ha,h⟩
    let I := IntegralEigenlabels A
    let ξ : I → ℝ := integralLabelEnergy
    have hCast : eigenbasisTable ξ=rationalCastTable A := eigenbasisTable_integralLabels A ha
    have hI : Nonempty I := by
      by_contra H
      have : IsEmpty I := not_nonempty_iff.mp H
      apply hA
      ext z
      have hc : eigenbasisTable ξ=0 := by simp [eigenbasisTable]
      rw [hc] at hCast
      have H := congrArg (fun T : EnergyTable=>T.coeff z) hCast
      rw [coeff_rationalCastTable] at H
      change (0:ℝ) = ((A.coeff z:ℚ):ℝ) at H
      change A.coeff z = (0:ℚ)
      exact_mod_cast H.symm
    refine ⟨I,inferInstance,hI,ξ,fun z=>?_⟩
    have H := h z
    rw [sub_mul,AddMonoidAlgebra.coeff_sub,← hCast] at H
    exact sub_nonneg.mp H

#print axioms Vienna46.hasEnergyTableMultiplier_iff_integral_nonneg


/-- The signed table controlling attainment at the precise optimum.
At zero work the host must dominate the rank table; at positive optimal
work that comparison is reversed for the integral multiplier. -/
noncomputable def extremeEndpointSignedTable (β : ℝ) (R H : EnergyTable) : EnergyTable :=
  if partition β H / partition β R ≤ 1 then R-H else H-R

theorem intrinsic_extreme_endpoint_attainment_iff (T : ThermalTarget ι κ) (a : ε → ℝ)
    (u : κ → ε → ℂ) (hu : T.clockOverlap=spectralOverlap a u)
    (β : ℝ) (hβ : β≠0) (hExt : ClockChoiExtreme T.choi) (hκ : ∀ h, 0<T.clockWeight h)
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀) :
    PhysicalBudget T a β (sInf {c | PhysicalBudget T a β c}) ↔
      ∃ A : RationalEnergyTable, A≠0 ∧ (∀ z, ∃ n : ℕ, A.coeff z=n) ∧
        Nonneg (extremeEndpointSignedTable β (eigenbasisTable a)
          (extremeRankEnergyTable G₀.family S₀) * rationalCastTable A) := by
  classical
  rw [intrinsic_extreme_work_infimum T a u hu hExt hκ β hβ S₀ dim₀ G₀,← rank_partition_eq_rational]
  let R := eigenbasisTable a
  let H := extremeRankEnergyTable G₀.family S₀
  change PhysicalBudget T a β (max 1 (partition β H/partition β R)) ↔
    ∃ A : RationalEnergyTable, A≠0 ∧ (∀ z, ∃ n : ℕ, A.coeff z=n) ∧
      Nonneg (extremeEndpointSignedTable β R H * rationalCastTable A)
  unfold extremeEndpointSignedTable
  by_cases h : partition β H/partition β R≤1
  · rw [max_eq_left h,ite_eq_left h,extreme_zero_budget_iff_multiplier T a β hExt hκ S₀ dim₀ G₀]
    exact hasEnergyTableMultiplier_iff_integral_nonneg H R
  · have hp : 1<partition β H/partition β R := lt_of_not_ge h
    rw [max_eq_right hp.le,ite_eq_right h]
    exact (extreme_positive_budget_iff_multiplier T a u hu β hβ hExt hκ S₀ dim₀ G₀ hp).trans
      (hasEnergyTableMultiplier_iff_integral_nonneg R H)

#print axioms Vienna46.intrinsic_extreme_endpoint_attainment_iff
end Vienna46
