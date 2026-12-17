module
public import Vienna46.ChoiExtremality
public import Vienna46.ThermalEndpoints

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
variable {ι κ η ε D : Type} [Fintype ι] [Fintype κ] [Fintype η]
  [Fintype ε] [Fintype D] [Nonempty ε]

noncomputable def extremeRankEnergyTable (G : GramFamily ι κ η) (S : Finset ℝ) : EnergyTable :=
  rationalCastTable (rationalRankTable G S)

theorem intrinsic_extreme_rank_table (T : ThermalTarget ι κ)
    (hExt : ClockChoiExtreme T.choi) (hκ : ∀ h, 0<T.clockWeight h)
    (d : GramData ι κ η) (hm : T.matches d)
    (hη : ∀ h, 0<d.auxiliaryWeight h) (hp : (∑ h, d.auxiliaryWeight h)=1)
    (S₀ S : Finset ℝ) (dim₀ dim : ℝ → ℕ)
    (G₀ : GramCertificate T.unitData S₀ dim₀) (G : GramCertificate d S dim) :
    extremeRankEnergyTable G.family S =
      extremeRankEnergyTable G₀.family S₀ * eigenbasisTable d.auxiliaryEnergy := by
  classical
  have hmatch := collapseAuxData_eq_unitData T d hm
  let C₀ : GramCertificate (collapseAuxData d) S₀ dim₀ := hmatch.symm ▸ G₀
  have heq : C₀.family = G₀.family := by
    have H (d' : GramData ι κ Unit) (he : T.unitData=d') :
        (he ▸ G₀ : GramCertificate d' S₀ dim₀).family=G₀.family := by
      cases he
      rfl
    exact H _ hmatch.symm
  let C := auxiliaryCloneCertificate d C₀ hp
  have hExt' : ClockChoiExtreme d.choi := hm.2.2.2.symm ▸ hExt
  have H := intrinsic_extreme_gram_unique d hExt' (by rw [hm.2.2.1]; exact hκ) hη S _ dim _ G C
  ext z
  simp only [extremeRankEnergyTable]
  rw [rationalRankTable_coeff G.family S G.offSupport,coeff_mul_eigenbasisTable]
  simp_rw [rationalRankTable_coeff G₀.family S₀ G₀.offSupport]
  rw [H]
  change ((auxiliaryCloneGram d C₀.family z).rank:ℝ) = _
  rw [auxiliaryCloneGram_rank d C₀.family C₀.positive,Nat.cast_sum,heq]

noncomputable def ThermalTarget.thermalAuxData (T : ThermalTarget ι κ) (β : ℝ) (ξ : η → ℝ) :
    GramData ι κ η where
  systemEnergy := T.systemEnergy
  auxiliaryEnergy := ξ
  clockWeight := T.clockWeight
  auxiliaryWeight := gibbsPopulation β ξ
  clockOverlap := T.clockOverlap
  choi := T.choi

theorem exact_clone_rank_table (T : ThermalTarget ι κ) (β : ℝ) (ξ : η → ℝ) [Nonempty η]
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀) :
    let d := T.thermalAuxData β ξ
    ∃ (S : Finset ℝ) (dim : ℝ→ℕ) (G : GramCertificate d S dim),
      extremeRankEnergyTable G.family S = extremeRankEnergyTable G₀.family S₀ * eigenbasisTable ξ := by
  classical
  dsimp only
  let d := T.thermalAuxData β ξ
  have hD : collapseAuxData d = T.unitData := rfl
  let C₀ : GramCertificate (collapseAuxData d) S₀ dim₀ := hD.symm ▸ G₀
  have heq : C₀.family = G₀.family := by
    have H (d' : GramData ι κ Unit) (he : T.unitData=d') :
        (he ▸ G₀ : GramCertificate d' S₀ dim₀).family=G₀.family := by
      cases he
      rfl
    exact H _ hD.symm
  have hn : (∑ h, d.auxiliaryWeight h)=1 := gibbsPopulation_normalized β ξ
  let G := auxiliaryCloneCertificate d C₀ hn
  refine ⟨_,_,G,?_⟩
  ext z
  simp only [extremeRankEnergyTable]
  rw [rationalRankTable_coeff _ _ G.offSupport,coeff_mul_eigenbasisTable]
  simp_rw [rationalRankTable_coeff G₀.family S₀ G₀.offSupport]
  change ((auxiliaryCloneGram d C₀.family z).rank:ℝ)=_
  rw [auxiliaryCloneGram_rank d C₀.family C₀.positive,Nat.cast_sum,heq]
  rfl

abbrev ExtremeRankLabels (G : GramFamily ι κ η) (S : Finset ℝ) :=
  Σ z : (S : Set ℝ), Fin ((G z.val).rank)

def extremeRankLabelEnergy {G : GramFamily ι κ η} {S : Finset ℝ}
    (x : ExtremeRankLabels G S) : ℝ := x.1.val

theorem extremeRankEnergyTable_eq_basis (G : GramFamily ι κ η) (S : Finset ℝ) :
    extremeRankEnergyTable G S = eigenbasisTable (extremeRankLabelEnergy (G:=G) (S:=S)) := by
  classical
  simp only [extremeRankEnergyTable,rationalRankTable,eigenbasisTable,map_sum,Fintype.sum_sigma,
    single_rationalCastTable,Rat.cast_natCast]
  rw [← Finset.sum_attach S]
  apply Finset.sum_congr rfl
  intro z _
  change AddMonoidAlgebra.single z.val (↑(G z.val).rank : ℝ) =
    ∑ _ : Fin ((G z.val).rank), AddMonoidAlgebra.single z.val (1:ℝ)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  ext x
  simp [AddMonoidAlgebra.coeff_single,nsmul_eq_mul]

theorem exists_energy_embedding_of_tables (x : η→ℝ) (y : D→ℝ)
    (h : ∀ z, (eigenbasisTable x).coeff z ≤ (eigenbasisTable y).coeff z) :
    ∃ e : η ↪ D, ∀ i, y (e i)=x i := by
  classical
  have hc (z : ℝ) : Fintype.card {i // x i=z} ≤ Fintype.card {j // y j=z} := by
    have H := h z
    rw [eigenbasisTable_apply,eigenbasisTable_apply] at H
    exact_mod_cast H
  let f (z : ℝ) : {i // x i=z} ↪ {j // y j=z} :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb (hc z)).trans (Fintype.equivFin _).symm.toEmbedding)
  refine ⟨⟨fun i=>(f (x i) ⟨i,rfl⟩).val,?_⟩,fun i=>(f (x i) ⟨i,rfl⟩).property⟩
  intro i j hij
  have hξ : x i=x j := (f (x i) ⟨i,rfl⟩).property.symm.trans
    ((congrArg y hij).trans (f (x j) ⟨j,rfl⟩).property)
  have H (z z' : ℝ) (hi : x i=z) (hj : x j=z') (hz : z=z')
      (hij' : (f z ⟨i,hi⟩).val=(f z' ⟨j,hj⟩).val) : i=j := by
    cases hz
    exact congrArg Subtype.val ((f z).injective (Subtype.ext hij'))
  exact H (x i) (x j) rfl rfl hξ hij

omit [Nonempty ε] in
theorem jointEnvDim_le_of_embed (a : ε → ℝ) (x : η → ℝ) (y : D → ℝ) (o : η ↪ D)
    (ho : ∀ i, y (o i)=x i) (z : ℝ) :
    jointEnvDim a x z ≤ jointEnvDim a y z := by
  classical
  let f (b : {p : ε×η // a p.1+x p.2=z}) :
      {p : ε×D // a p.1+y p.2=z} := ⟨(b.val.1,o b.val.2),by rw [ho]; exact b.property⟩
  apply Fintype.card_le_of_injective f
  intro i j H
  apply Subtype.ext
  have hh := congrArg Subtype.val H
  change (i.val.1,o i.val.2)=(j.val.1,o j.val.2) at hh
  exact Prod.ext (congrArg (fun p : ε×D=>p.1) hh) (o.injective (congrArg (fun p : ε×D=>p.2) hh))

#print axioms Vienna46.intrinsic_extreme_rank_table
#print axioms Vienna46.exact_clone_rank_table
#print axioms Vienna46.extremeRankEnergyTable_eq_basis
end Vienna46
