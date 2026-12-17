module
public import Vienna46.ExtremeClone
public import Vienna46.ThermalInfimum

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η ε q : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype ε]
  [Nonempty ε] [Fintype q] [DecidableEq q]

def ThermalTarget.unitData (T : ThermalTarget ι κ) : GramData ι κ Unit where
  systemEnergy := T.systemEnergy
  clockOverlap := T.clockOverlap
  clockWeight := T.clockWeight
  choi := T.choi
  auxiliaryEnergy := fun _ => 0
  auxiliaryWeight := fun _ => 1

omit [Fintype ι] [Fintype κ] [Fintype η] in
theorem collapseAuxData_eq_unitData (T : ThermalTarget ι κ) (d : GramData ι κ η)
    (hm : T.matches d) : collapseAuxData d = T.unitData := by
  obtain ⟨e,o,w,J⟩ := hm
  cases d
  cases T
  simp_all [collapseAuxData,ThermalTarget.unitData]

theorem extreme_rank_partition_fixed_family
    (T : ThermalTarget ι κ) (K : q → Matrix ι ι ℂ)
    (hV : Function.Injective (choiKrausColumns K).mulVec)
    (hJ : choiKrausColumns K * (choiKrausColumns K)ᴴ = T.choi)
    (hK : Function.Injective (krausMomentMatrix T.systemEnergy K 0).mulVec)
    (hκ : ∀ l, 0 < T.clockWeight l)
    (d : GramData ι κ η) (hm : T.matches d)
    (hη : ∀ h, 0 < d.auxiliaryWeight h) (hp : (∑ h, d.auxiliaryWeight h) = 1)
    (β : ℝ) (S₀ S : Finset ℝ) (dim₀ dim : ℝ → ℕ)
    (G₀ : GramCertificate T.unitData S₀ dim₀) (G : GramCertificate d S dim) :
    gramRankPartition β G.family S =
      gramRankPartition β G₀.family S₀ * partition β (eigenbasisTable d.auxiliaryEnergy) := by
  classical
  have hmatch := collapseAuxData_eq_unitData T d hm
  let C₀ : GramCertificate (collapseAuxData d) S₀ dim₀ := hmatch.symm ▸ G₀
  have heq : C₀.family = G₀.family := by
    have HH (e' : GramData ι κ Unit) (he : T.unitData = e') :
        (he ▸ G₀ : GramCertificate e' S₀ dim₀).family = G₀.family := by cases he; rfl
    exact HH _ hmatch.symm
  let CG := auxiliaryCloneCertificate d C₀ hp
  have he := extreme_gram_unique d K hV (hJ.trans hm.2.2.2.symm)
    (by rw [hm.1]; exact hK) (by rw [hm.2.2.1]; exact hκ) hη S _ dim _ G CG
  have htable :
     rationalCastTable (rationalRankTable G.family S) =
       rationalCastTable (rationalRankTable G₀.family S₀) * eigenbasisTable d.auxiliaryEnergy := by
    ext x
    rw [rationalRankTable_coeff G.family S G.offSupport, coeff_mul_eigenbasisTable]
    simp_rw [rationalRankTable_coeff G₀.family S₀ G₀.offSupport]
    rw [he]
    change ((auxiliaryCloneGram d C₀.family x).rank : ℝ) = _
    rw [auxiliaryCloneGram_rank d C₀.family C₀.positive, Nat.cast_sum, heq]
  have hh := congrArg (partition β) htable
  simpa only [map_mul,rank_partition_eq_rational] using hh

/-- The extreme-channel work formula, in terms of the one-occupied-level
certificate. Independence hypotheses are the finite-dimensional minimal
Kraus and Kraus-product tests. -/
theorem extreme_work_infimum (T : ThermalTarget ι κ)
    (a : ε → ℝ) (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    (K : q → Matrix ι ι ℂ) (hV : Function.Injective (choiKrausColumns K).mulVec)
    (hJ : choiKrausColumns K * (choiKrausColumns K)ᴴ = T.choi)
    (hK : Function.Injective (krausMomentMatrix T.systemEnergy K 0).mulVec)
    (hκ : ∀ l, 0 < T.clockWeight l) (β : ℝ) (hβ : β ≠ 0)
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀) :
    sInf {c | PhysicalBudget T a β c} =
      max 1 (gramRankPartition β G₀.family S₀ / partition β (eigenbasisTable a)) := by
  classical
  let t₀ := gramRankPartition β G₀.family S₀ / partition β (eigenbasisTable a)
  have h₀ : ThermalRatio T a β t₀ := by
    have hP : partition β (eigenbasisTable T.unitData.auxiliaryEnergy) = 1 := by
      simp [partition_eigenbasisTable,ThermalTarget.unitData]
    have hw : T.unitData.auxiliaryWeight = gibbsPopulation β T.unitData.auxiliaryEnergy := by
      funext h
      rw [gibbsPopulation,hP,div_one]
      simp [ThermalTarget.unitData]
    exact ⟨Unit,inferInstance,inferInstance,T.unitData,G₀.family,S₀,
      ⟨rfl,rfl,rfl,rfl⟩,hw,G₀.offSupport,G₀.positive,G₀.isometry,G₀.channel,
      by rw [hP,mul_one]⟩
  have heq : {t | ThermalRatio T a β t} = {t₀} := by
    ext t
    constructor
    · rintro ⟨η,fη,nη,d,G,S,hm,hw,hS,hP,hi,hc,rfl⟩
      let C : GramCertificate d S (fun z => (G z).rank) :=
        ⟨G,hS,hP,fun z => le_rfl,hi,hc⟩
      have hB : 0 < partition β (eigenbasisTable d.auxiliaryEnergy) := by
        rw [partition_eigenbasisTable]
        exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have hh := extreme_rank_partition_fixed_family T K hV hJ hK hκ d hm
        (by rw [hw]; exact gibbsPopulation_pos _ _)
        (by rw [hw]; exact gibbsPopulation_normalized _ _)
        β S₀ S dim₀ _ G₀ C
      change gramRankPartition β G S = _ at hh
      change gramRankPartition β G S /
        (partition β (eigenbasisTable a)*partition β (eigenbasisTable d.auxiliaryEnergy)) = t₀
      rw [hh,mul_div_mul_right _ _ hB.ne']
    · intro ht
      have hh : t = t₀ := ht
      subst t
      exact h₀
  rw [physicalBudget_infimum u hu hβ ⟨t₀,h₀⟩,heq,csInf_singleton]

#print axioms Vienna46.extreme_rank_partition_fixed_family
#print axioms Vienna46.extreme_work_infimum

theorem finite_work_iff_unit_certificate (T : ThermalTarget ι κ)
    (a : ε → ℝ) (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    (β : ℝ) (hβ : β ≠ 0) :
    {c | PhysicalBudget T a β c}.Nonempty ↔
      ∃ S dim, Nonempty (GramCertificate T.unitData S dim) := by
  classical
  constructor
  · rintro ⟨c,η,D,fη,fD,nη,nD,d,b,occ,hm,ho,hp,hs,hb,⟨G⟩⟩
    have he := collapseAuxData_eq_unitData T d hm
    let G' := collapseAuxCertificate d G hs (fun h => (hp h).le)
    exact ⟨_,_,⟨he ▸ G'⟩⟩
  · rintro ⟨S,dim,⟨G⟩⟩
    apply (physicalBudget_nonempty_iff u hu hβ).mpr
    let t := gramRankPartition β G.family S / partition β (eigenbasisTable a)
    have hP : partition β (eigenbasisTable T.unitData.auxiliaryEnergy) = 1 := by
      simp [partition_eigenbasisTable,ThermalTarget.unitData]
    have hw : T.unitData.auxiliaryWeight = gibbsPopulation β T.unitData.auxiliaryEnergy := by
      funext h
      rw [gibbsPopulation,hP,div_one]
      simp [ThermalTarget.unitData]
    exact ⟨t,Unit,inferInstance,inferInstance,T.unitData,G.family,S,
      ⟨rfl,rfl,rfl,rfl⟩,hw,G.offSupport,G.positive,G.isometry,G.channel,
      by rw [hP,mul_one]⟩

#print axioms Vienna46.finite_work_iff_unit_certificate
end Vienna46
