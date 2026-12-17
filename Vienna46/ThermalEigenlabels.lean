module
public import Vienna46.ThermalRational
public import Vienna46.StationaryCharge

@[expose] public section
namespace Vienna46

abbrev IntegralEigenlabels (D : RationalEnergyTable) :=
  Σ z : (D.coeff.support : Set ℝ), Fin ((D.coeff z.val).num.toNat)

def integralLabelEnergy {D : RationalEnergyTable} (x : IntegralEigenlabels D) : ℝ :=
  x.1.val

theorem integralLabel_fibre_card (D : RationalEnergyTable)
    (h : ∀ z, ∃ u : ℕ, D.coeff z = u) (z : ℝ) :
    letI : DecidablePred (fun x : IntegralEigenlabels D => integralLabelEnergy x = z) :=
      Classical.decPred _
    (Fintype.card {x : IntegralEigenlabels D // integralLabelEnergy x = z} : ℚ) =
      D.coeff z := by
  classical
  by_cases hz : z ∈ D.coeff.support
  · let e : {x : IntegralEigenlabels D // integralLabelEnergy x = z} ≃
        Fin ((D.coeff z).num.toNat) :=
      {
      toFun x := Fin.cast (congrArg (fun t : ℝ => (D.coeff t).num.toNat) x.property) x.val.2
      invFun k := ⟨⟨⟨z,hz⟩,k⟩,rfl⟩
      left_inv := by rintro ⟨⟨⟨x,hx⟩,k⟩,he⟩; change x = z at he; subst x; rfl
      right_inv := fun k => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
    obtain ⟨u,hu⟩ := h z
    rw [hu]
    simp
  · have : IsEmpty {x : IntegralEigenlabels D // integralLabelEnergy x = z} :=
      ⟨fun x => hz (x.property ▸ x.val.1.property)⟩
    rw [Fintype.card_of_isEmpty, Nat.cast_zero, Finsupp.notMem_support_iff.mp hz]

theorem eigenbasisTable_integralLabels (D : RationalEnergyTable)
    (h : ∀ z, ∃ u : ℕ, D.coeff z = u) :
    eigenbasisTable (integralLabelEnergy (D := D)) = rationalCastTable D := by
  classical
  ext z
  rw [eigenbasisTable_apply, coeff_rationalCastTable]
  exact_mod_cast integralLabel_fibre_card D h z

/-- The coefficientwise containment of two multiplicity tables is precisely
enough to inject the original occupied eigenlabels into the new basis. -/
theorem exists_occupied_embedding {η : Type} [Fintype η] (ξ : η → ℝ)
    (D : RationalEnergyTable) (h : ∀ z, ∃ u : ℕ, D.coeff z = u)
    (hle : ∀ z, (eigenbasisTable ξ).coeff z ≤ (rationalCastTable D).coeff z) :
    ∃ occ : η ↪ IntegralEigenlabels D, ∀ i, integralLabelEnergy (occ i) = ξ i := by
  classical
  have hc (z : ℝ) : Fintype.card {i // ξ i = z} ≤
      Fintype.card {x : IntegralEigenlabels D // integralLabelEnergy x = z} := by
    have hh := hle z
    rw [← eigenbasisTable_integralLabels D h, eigenbasisTable_apply, eigenbasisTable_apply] at hh
    exact_mod_cast hh
  let sub (z : ℝ) : {i // ξ i = z} ↪
      {x : IntegralEigenlabels D // integralLabelEnergy x = z} :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb (hc z)).trans (Fintype.equivFin _).symm.toEmbedding)
  refine ⟨⟨fun i => (sub (ξ i) ⟨i,rfl⟩).val, ?_⟩, fun i => (sub (ξ i) ⟨i,rfl⟩).property⟩
  intro i j hij
  have hξ : ξ i = ξ j := (sub (ξ i) ⟨i,rfl⟩).property.symm.trans
    ((congrArg integralLabelEnergy hij).trans (sub (ξ j) ⟨j,rfl⟩).property)
  have hequiv (z z' : ℝ) (hi : ξ i = z) (hj : ξ j = z') (hzz : z = z')
      (hij' : (sub z ⟨i,hi⟩).val = (sub z' ⟨j,hj⟩).val) : i = j := by
    cases hzz
    exact congrArg Subtype.val ((sub z).injective (Subtype.ext hij'))
  exact hequiv (ξ i) (ξ j) rfl rfl hξ hij

#print axioms Vienna46.eigenbasisTable_integralLabels
#print axioms Vienna46.exists_occupied_embedding
end Vienna46
