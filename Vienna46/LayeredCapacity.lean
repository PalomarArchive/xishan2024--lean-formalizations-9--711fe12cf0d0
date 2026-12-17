module
public import Vienna46.LayeredChannel

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix InnerProductSpace
variable {ι κ η ε D L : Type}
  [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η] [Fintype ε] [Fintype D] [Fintype L]
variable {w : η → ℝ} {θ : ℝ}

noncomputable def copiedAuxEnergy (b : D → ℝ) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) : L × D → ℝ :=
  fun x => b x.2 + thermalLayerShift β C x.1

def layeredOccupied (occ : η ↪ D) (C : ThermalLayers (L := L) w θ) :
    RefinedOccupied C ↪ L × D where
  toFun x := (x.1, occ x.2.val)
  inj' := by
    rintro ⟨l,h⟩ ⟨l',h'⟩ H
    have hh := congrArg Prod.fst H
    change l = l' at hh
    subst l'
    have he : h.val = h'.val := occ.injective (congrArg Prod.snd H)
    exact congrArg (Sigma.mk l) (Subtype.ext he)

omit [Fintype ι] [Fintype κ] [Fintype η] [Fintype ε] [Fintype D] in
theorem layeredOccupied_energy (d : GramData ι κ η) (b : D → ℝ) (occ : η ↪ D) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (x : RefinedOccupied C) :
    copiedAuxEnergy b β C (layeredOccupied occ C x) =
      (layeredData d β C).auxiliaryEnergy x := by
  exact congrArg (fun E => E + thermalLayerShift β C x.1) (hocc x.2.val)

omit [Fintype η] in
theorem copiedAux_dim (a : ε → ℝ) (b : D → ℝ) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (z : ℝ) :
    jointEnvDim a (copiedAuxEnergy b β C) z =
      ∑ l, jointEnvDim a b (z - thermalLayerShift β C l) := by
  classical
  let f : {x : ε × (L × D) // a x.1 + copiedAuxEnergy b β C x.2 = z} ≃
      Σ l : L, {x : ε × D // a x.1 + b x.2 = z - thermalLayerShift β C l} :=
    { toFun := fun x => ⟨x.val.2.1, (x.val.1,x.val.2.2), by
        have H := x.property
        change a x.val.1 + (b x.val.2.2 + thermalLayerShift β C x.val.2.1) = z at H
        change a x.val.1 + b x.val.2.2 = z - thermalLayerShift β C x.val.2.1
        linarith⟩
      invFun := fun x => ⟨(x.2.val.1,x.1,x.2.val.2), by
        have H := x.2.property
        change a x.2.val.1 + (b x.2.val.2 + thermalLayerShift β C x.1) = z
        linarith⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold jointEnvDim
  rw [Fintype.card_congr f, Fintype.card_sigma]

omit [Fintype η] in
theorem copiedAux_has_shifted_energy (a : ε → ℝ) (b : D → ℝ) (β : ℝ)
    (C : ThermalLayers (L := L) w θ)
    (S : Finset ℝ) (hS : S ⊆ physicalEnvSupport a b) :
    layeredSupport β C S ⊆ physicalEnvSupport a (copiedAuxEnergy b β C) := by
  classical
  intro z hz
  obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (hS hv)
  apply Finset.mem_image.mpr
  refine ⟨(x.1,l,x.2), Finset.mem_univ _,?_⟩
  change a x.1 + (b x.2 + thermalLayerShift β C l) = v + thermalLayerShift β C l
  linarith

/-- The full copied auxiliary alphabet hosts the rank of every shifted
block without loss, and keeps both target equations exact. -/
noncomputable def layerPhysicalCertificate (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (β : ℝ) (hβ : β ≠ 0) (θ : ℝ)
    (C : ThermalLayers (L := L) (fun h => d.auxiliaryWeight h *
      Real.exp (β*d.auxiliaryEnergy h)) θ)
    (G : GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) :
    GramCertificate (layeredData d β C) (physicalEnvSupport a (copiedAuxEnergy b β C))
      (jointEnvDim a (copiedAuxEnergy b β C)) where
  family := layeredGram G.family β C
  offSupport z hz := layeredGram_offSupport G.family β C _ G.offSupport z
    (fun h => hz (copiedAux_has_shifted_energy a b β C _ (by rfl) h))
  positive := layeredGram_positive G.family β C G.positive
  rank_le z := by
    rw [copiedAux_dim]
    exact (layeredGram_rank G.family β C G.positive z).trans
      (Finset.sum_le_sum fun l _ => G.rank_le _)
  isometry := layeredGram_isometry d G.family β C G.isometry
  channel := by
    change _ = d.choi
    rw [← G.channel, ← layeredGram_channel d G.family β hβ θ C _ G.offSupport]
    ext x y
    unfold outputChoi
    symm
    apply Finset.sum_subset (copiedAux_has_shifted_energy a b β C _ (by rfl))
    intro z _ hz
    simp [layeredGram_offSupport G.family β C _ G.offSupport z hz]

#print axioms Vienna46.layerPhysicalCertificate
#print axioms Vienna46.copiedAux_dim
end Vienna46

