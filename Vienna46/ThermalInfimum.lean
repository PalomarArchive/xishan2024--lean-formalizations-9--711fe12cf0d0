module
public import Vienna46.ThermalCanonicalTables
public import Vienna46.ZeroWorkEndpoint

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder InnerProductSpace
variable {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]

/-- Fixed data for a work variational problem; the auxiliary data vary. -/
structure ThermalTarget (ι κ : Type) where
  systemEnergy : ι → ℝ
  clockOverlap : ℝ → κ → κ → ℂ
  clockWeight : κ → ℝ
  choi : Matrix (ι × ι) (ι × ι) ℂ

def ThermalTarget.matches {η : Type} (T : ThermalTarget ι κ) (d : GramData ι κ η) : Prop :=
  d.systemEnergy = T.systemEnergy ∧ d.clockOverlap = T.clockOverlap ∧
  d.clockWeight = T.clockWeight ∧ d.choi = T.choi

/-- Physical Gram feasible budgets. The global unitary equivalence
identifies these with the actual finite implementations. -/
def PhysicalBudget (T : ThermalTarget ι κ) (a : ε → ℝ) (β c : ℝ) : Prop :=
  ∃ (η D : Type) (_ : Fintype η) (_ : Fintype D) (_ : Nonempty η) (_ : Nonempty D)
    (d : GramData ι κ η) (b : D → ℝ) (occ : η ↪ D),
    T.matches d ∧ (∀ h, b (occ h) = d.auxiliaryEnergy h) ∧
    (∀ h, 0 < d.auxiliaryWeight h) ∧ (∑ h, d.auxiliaryWeight h) = 1 ∧
    (∀ j, occupiedPopulation occ d.auxiliaryWeight j ≤ c*gibbsPopulation β b j) ∧
    Nonempty (GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b))

/-- Ratios of all finite thermal-weight Gram families, before imposing a
finite output multiplicity cap. -/
def ThermalRatio (T : ThermalTarget ι κ) (a : ε → ℝ) (β t : ℝ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : Nonempty η) (d : GramData ι κ η)
    (G : GramFamily ι κ η) (S : Finset ℝ),
    T.matches d ∧ d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy ∧
    (∀ z ∉ S, G z = 0) ∧ (∀ z, (G z).PosSemidef) ∧
    IsometryEquation d G ∧ outputChoi d S G = d.choi ∧
    t = gramRankPartition β G S /
      (partition β (eigenbasisTable a)*partition β (eigenbasisTable d.auxiliaryEnergy))

theorem thermalRatio_nonneg {T : ThermalTarget ι κ} {a : ε → ℝ} {β t : ℝ}
    (h : ThermalRatio T a β t) : 0 ≤ t := by
  obtain ⟨η,iη,nη,d,G,S,_,_,_,_,_,_,rfl⟩ := h
  have : 0 ≤ gramRankPartition β G S := by
    unfold gramRankPartition
    exact Finset.sum_nonneg fun _ _ => by positivity
  rw [partition_eigenbasisTable,partition_eigenbasisTable]
  exact div_nonneg this (by positivity)

omit [Nonempty ε] in
theorem physicalBudget_ge_one {T : ThermalTarget ι κ} {a : ε → ℝ} {β c : ℝ}
    (h : PhysicalBudget T a β c) : 1 ≤ c := by
  classical
  obtain ⟨η,D,fη,fD,nη,nD,d,b,occ,_,_,hp,hsum,hcharge,_⟩ := h
  have hsum' := (occupiedPopulation_normalized occ d.auxiliaryWeight).trans hsum
  have H := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcharge j
  rw [hsum',← Finset.mul_sum,gibbsPopulation_normalized,mul_one] at H
  exact H

theorem thermalRatio_of_physicalBudget {T : ThermalTarget ι κ}
    {a : ε → ℝ} {β c : ℝ} (hβ : β ≠ 0) (h : PhysicalBudget T a β c) :
    ∃ t, ThermalRatio T a β t ∧ t ≤ c := by
  classical
  have hc := physicalBudget_ge_one h
  obtain ⟨η,D,fη,fD,nη,nD,d,b,occ,hm,ho,hp,hsum,hcharge,⟨G⟩⟩ := h
  obtain ⟨k,C,_,hn,_,hr⟩ :=
    physical_thermalization d a b occ ho β c hβ (by linarith) hp hsum hcharge G
  let G' := layerPhysicalCertificate d a b β hβ
    (stationaryTheta β d.auxiliaryEnergy d.auxiliaryWeight) C G
  let d' := layeredData d β C
  let b' := copiedAuxEnergy b β C
  let S := physicalEnvSupport a b'
  have hneta : Nonempty (RefinedOccupied C) := by
    by_contra hj
    have : IsEmpty (RefinedOccupied C) := not_nonempty_iff.mp hj
    rw [partition_eigenbasisTable,Fintype.sum_empty] at hn
    norm_num at hn
  have hgp : d'.auxiliaryWeight = gibbsPopulation β d'.auxiliaryEnergy := by
    funext j
    change Real.exp (-β*d'.auxiliaryEnergy j) = _
    rw [gibbsPopulation,show partition β (eigenbasisTable d'.auxiliaryEnergy) = 1 from hn,div_one]
  let t := gramRankPartition β G'.family S / partition β (eigenbasisTable a)
  have hR : 0 < partition β (eigenbasisTable a) := by
    rw [partition_eigenbasisTable]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨t,⟨RefinedOccupied C,inferInstance,hneta,d',G'.family,S,hm,hgp,
    G'.offSupport,G'.positive,G'.isometry,G'.channel,?_⟩,?_⟩
  · dsimp [t,d']
    rw [hn,mul_one]
  · exact (div_le_iff₀ hR).mpr (by
      change gramRankPartition β (layeredGram G.family β C) S ≤ _
      simpa [mul_comm] using hr)

theorem physicalBudget_of_gt_thermalRatio {T : ThermalTarget ι κ}
    {a : ε → ℝ} (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    {β t c : ℝ} (hβ : β ≠ 0) (ht : ThermalRatio T a β t) (hc : max 1 t < c) :
    PhysicalBudget T a β c := by
  classical
  obtain ⟨η,fη,nη,d,G,S,hm,hw,hS,hG,hi,hJ,hr⟩ := ht
  obtain ⟨η',D,fη',fD,d',b,occ,ho,hJ',he,hclock',hq,hn,hw',hcharge,U,hU,hinn,hUQ⟩ :=
    strict_thermal_implementation d G β c hβ S hS hG hi hJ a u (hm.2.1.trans hu)
      (rationalBasisTable a) (rationalBasisTable d.auxiliaryEnergy) (rationalRankTable G S)
      (rationalBasisTable_cast _) (rationalBasisTable_cast _)
      (fun z => (rationalRankTable_coeff G S hS z).symm)
      (by rw [rationalBasisTable_cast,partition_eigenbasisTable]
          exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
      (by rw [rationalBasisTable_cast,partition_eigenbasisTable]
          exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
      hw (by simpa only [rationalBasisTable_cast,rank_partition_eq_rational,← hr] using hc)
  have : Nonempty η' := by
    by_contra he
    have : IsEmpty η' := not_nonempty_iff.mp he
    rw [partition_eigenbasisTable,Fintype.sum_empty] at hn
    norm_num at hn
  have : Nonempty D := ⟨occ (Classical.choice ‹Nonempty η'›)⟩
  refine ⟨η',D,inferInstance,inferInstance,inferInstance,inferInstance,d',b,occ,
    ⟨he.trans hm.1,hclock'.trans hm.2.1,hq.trans hm.2.2.1,hJ'.trans hm.2.2.2⟩,ho,?_,?_,?_,?_⟩
  · rw [hw']
    exact gibbsPopulation_pos _ _
  · rw [hw']
    exact gibbsPopulation_normalized _ _
  · have hc0 : 0 ≤ c := (zero_le_one.trans ((le_max_left (1:ℝ) t).trans hc.le))
    apply (charge_bound_iff_occupied β c hc0 b occ d'.auxiliaryWeight).2
    intro h
    rw [ho,hw']
    simp only [gibbsPopulation,hn,div_one]
    rw [← Real.exp_add, show -β*d'.auxiliaryEnergy h + β*d'.auxiliaryEnergy h = 0 by ring,
      Real.exp_zero,one_mul]
    exact hcharge.le
  · exact (global_dynamics_iff_gram d' a b occ u (hclock'.trans (hm.2.1.trans hu)) ho).mp
      ⟨U,hU,hinn,hUQ.trans hJ'.symm⟩

#print axioms Vienna46.thermalRatio_of_physicalBudget
#print axioms Vienna46.physicalBudget_of_gt_thermalRatio

/-- Work feasibility is empty exactly when the set of thermal Gram ratios
is empty; no default real-valued infimum is used for that case. -/
theorem physicalBudget_nonempty_iff {T : ThermalTarget ι κ}
    {a : ε → ℝ} (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    {β : ℝ} (hβ : β ≠ 0) :
    {c | PhysicalBudget T a β c}.Nonempty ↔ {t | ThermalRatio T a β t}.Nonempty := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨t,ht,_⟩ := thermalRatio_of_physicalBudget hβ hc
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨max 1 t + 1,physicalBudget_of_gt_thermalRatio u hu hβ ht (by linarith)⟩

/-- Dimensionless stationary work infimum, with the empty case treated
separately. -/
theorem physicalBudget_infimum {T : ThermalTarget ι κ}
    {a : ε → ℝ} (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    {β : ℝ} (hβ : β ≠ 0) (ht : {t | ThermalRatio T a β t}.Nonempty) :
    sInf {c | PhysicalBudget T a β c} = max 1 (sInf {t | ThermalRatio T a β t}) := by
  let X := {c | PhysicalBudget T a β c}
  let Y := {t | ThermalRatio T a β t}
  have hY : BddBelow Y := ⟨0,fun t h => thermalRatio_nonneg h⟩
  have hX : BddBelow X := ⟨1,fun c h => physicalBudget_ge_one h⟩
  have hXn : X.Nonempty := (physicalBudget_nonempty_iff u hu hβ).mpr ht
  change sInf X = max 1 (sInf Y)
  apply le_antisymm
  · by_contra! hbad
    let c := (sInf X + max 1 (sInf Y))/2
    have hlo : max 1 (sInf Y) < c := by dsimp [c]; linarith
    have hhi : c < sInf X := by dsimp [c]; linarith
    have hex : ∃ t ∈ Y, t < c := by
      by_contra! hn
      have hl := le_csInf ht hn
      exact (not_lt_of_ge hl) ((le_max_right (1:ℝ) _).trans_lt hlo)
    obtain ⟨t,ht',htc⟩ := hex
    have hc : c ∈ X := physicalBudget_of_gt_thermalRatio u hu hβ ht'
      (max_lt ((le_max_left (1:ℝ) _).trans_lt hlo) htc)
    exact (not_lt_of_ge (csInf_le hX hc)) hhi
  · apply le_csInf hXn
    intro c hc
    obtain ⟨t,ht',hle⟩ := thermalRatio_of_physicalBudget hβ hc
    exact max_le (physicalBudget_ge_one hc) ((csInf_le hY ht').trans hle)

#print axioms Vienna46.physicalBudget_infimum

theorem physicalBudget_of_gt_infimum {T : ThermalTarget ι κ}
    {a : ε → ℝ} (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    {β c : ℝ} (hβ : β ≠ 0) (ht : {t | ThermalRatio T a β t}.Nonempty)
    (hc : sInf {b | PhysicalBudget T a β b} < c) :
    PhysicalBudget T a β c := by
  rw [physicalBudget_infimum u hu hβ ht] at hc
  have hex : ∃ t, ThermalRatio T a β t ∧ t < c := by
    by_contra! hh
    exact (not_lt_of_ge (le_csInf ht (fun a ha => hh a ha)))
      ((le_max_right (1 : ℝ) _).trans_lt hc)
  obtain ⟨t,ht',htc⟩ := hex
  exact physicalBudget_of_gt_thermalRatio u hu hβ ht'
    (max_lt ((le_max_left (1:ℝ) _).trans_lt hc) htc)

#print axioms Vienna46.physicalBudget_of_gt_infimum
end Vienna46
