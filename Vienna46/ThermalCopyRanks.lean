module
public import Vienna46.ThermalCopyWeights
public import Vienna46.ThermalEigenlabels

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η L : Type} [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η]
  [Fintype L] [Nonempty L]

omit [Nonempty L] in
theorem coeff_mul_eigenbasisTable (T : EnergyTable) (e : L → ℝ) (z : ℝ) :
    (T * eigenbasisTable e).coeff z = ∑ l, T.coeff (z - e l) := by
  classical
  rw [eigenbasisTable, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [sub_eq_add_neg]

omit [Nonempty L] in
/-- The eigenbasis multiplicity table after translating every energy
by the same constant. -/
theorem eigenbasisTable_translate (e : L → ℝ) (c : ℝ) :
    eigenbasisTable (fun l => e l + c) =
      eigenbasisTable e * AddMonoidAlgebra.single c 1 := by
  classical
  unfold eigenbasisTable
  rw [Finset.sum_mul]
  simp [AddMonoidAlgebra.single_mul_single]

variable {w : η → ℝ} {θ : ℝ}

omit [Nonempty L] in
/-- A direct sum of translated Gram blocks needs at most the convolution
of the old rank table with the shift multiplicity table. -/
theorem layeredGram_rank_le_table (G : GramFamily ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (hG : ∀ z, (G z).PosSemidef)
    (H : EnergyTable) (hH : ∀ z, ((G z).rank : ℝ) = H.coeff z)
    (z : ℝ) :
    ((layeredGram G β C z).rank : ℝ) ≤
      (H * eigenbasisTable (thermalLayerShift β C)).coeff z := by
  rw [coeff_mul_eigenbasisTable]
  simp_rw [← hH]
  exact_mod_cast layeredGram_rank G β C hG z

theorem clonedOccupied_table (β Bβ : ℝ) (e : L → ℝ) (hB : 0 < Bβ) (ξ : η → ℝ) :
    let C := thermalCloneLayers (η := η) β Bβ e hB
    eigenbasisTable (refinedEnergy β ξ C) =
      eigenbasisTable ξ * eigenbasisTable (thermalLayerShift β C) := by
  classical
  dsimp only
  rw [← eigenbasisTable_prod]
  unfold eigenbasisTable
  let C := thermalCloneLayers (η := η) β Bβ e hB
  let equiv : RefinedOccupied C ≃ η × L :=
    { toFun := fun x => (x.2.val,x.1)
      invFun := fun x => ⟨x.2, ⟨x.1, by
        change x.1 ∈ (Finset.univ : Finset η)
        exact Finset.mem_univ _⟩⟩
      left_inv := by rintro ⟨l, h⟩; rfl
      right_inv := by rintro ⟨h,l⟩; rfl }
  exact Equiv.sum_comp equiv (fun x =>
    AddMonoidAlgebra.single (ξ x.1 + thermalLayerShift β C x.2) (1 : ℝ))

#print axioms Vienna46.layeredGram_rank_le_table
#print axioms Vienna46.clonedOccupied_table
end Vienna46
