module
public import Vienna46.ThermalLayers

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η L : Type} [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η] [Fintype L]
variable {w : η → ℝ} {θ : ℝ}

noncomputable def layeredData (d : GramData ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) : GramData ι κ (RefinedOccupied C) where
  systemEnergy := d.systemEnergy
  auxiliaryEnergy := refinedEnergy β d.auxiliaryEnergy C
  clockOverlap := d.clockOverlap
  clockWeight := d.clockWeight
  auxiliaryWeight := fun h => Real.exp (-β * refinedEnergy β d.auxiliaryEnergy C h)
  choi := d.choi

def forgetLayerRow (C : ThermalLayers (L := L) w θ)
    (r : Row ι κ (RefinedOccupied C)) : Σ _l : L, Row ι κ η :=
  ⟨r.1.2.2.1, (r.1.1,r.1.2.1,r.1.2.2.2.val), r.2⟩

/-- Take a direct sum over the shifts, then restrict to the retained rows.
Coincident shifted environment energies never interfere. -/
noncomputable def layeredGram (G : GramFamily ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) : GramFamily ι κ (RefinedOccupied C) := by
  classical
  exact fun z =>
    (Matrix.blockDiagonal' (fun l => G (z - thermalLayerShift β C l))).submatrix
      (forgetLayerRow C) (forgetLayerRow C)

omit [Fintype ι] [Fintype κ] [Fintype η] in
theorem layeredGram_apply (G : GramFamily ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (z : ℝ)
    (r r' : Row ι κ (RefinedOccupied C)) :
    layeredGram G β C z r r' =
      (by
        classical
        exact if r.1.2.2.1 = r'.1.2.2.1 then
          G (z-thermalLayerShift β C r.1.2.2.1)
            ((r.1.1,r.1.2.1,r.1.2.2.2.val),r.2)
            ((r'.1.1,r'.1.2.1,r'.1.2.2.2.val),r'.2)
          else 0) := by
  classical
  unfold layeredGram
  rw [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  by_cases h : r.1.2.2.1 = r'.1.2.2.1 <;> simp [forgetLayerRow, h]

theorem layeredGram_factor (G : GramFamily ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (hG : ∀ z, (G z).PosSemidef) (z : ℝ) :
    ∃ B : Matrix (Row ι κ (RefinedOccupied C))
        (Σ l : L, Fin ((G (z-thermalLayerShift β C l)).rank)) ℂ,
      layeredGram G β C z = B * Bᴴ := by
  classical
  choose A hA using fun l : L =>
    exists_gram_factor_width (G (z-thermalLayerShift β C l)) (hG _) _ (le_refl _)
  let B := Matrix.blockDiagonal' A
  have h : B * Bᴴ = Matrix.blockDiagonal' (fun l => G (z-thermalLayerShift β C l)) := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    congr 1
    funext l
    exact hA l
  refine ⟨B.submatrix (forgetLayerRow C) id, ?_⟩
  rw [layeredGram, ← h]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]

theorem layeredGram_positive (G : GramFamily ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (hG : ∀ z, (G z).PosSemidef) (z : ℝ) :
    (layeredGram G β C z).PosSemidef := by
  obtain ⟨B,hB⟩ := layeredGram_factor G β C hG z
  rw [hB]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem layeredGram_rank (G : GramFamily ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (hG : ∀ z, (G z).PosSemidef) (z : ℝ) :
    (layeredGram G β C z).rank ≤ ∑ l, (G (z-thermalLayerShift β C l)).rank := by
  classical
  obtain ⟨B,hB⟩ := layeredGram_factor G β C hG z
  rw [hB]
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa using Matrix.rank_le_card_width B


omit [Fintype κ] [Fintype η] in
theorem layeredGram_isometry (d : GramData ι κ η) (G : GramFamily ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (hiso : IsometryEquation d G) :
    IsometryEquation (layeredData d β C) (layeredGram G β C) := by
  classical
  rintro g ⟨i,t,⟨l,h⟩⟩ ⟨i',t',⟨l',h'⟩⟩
  by_cases hl : l = l'
  · subst l'
    simp_rw [layeredGram_apply]
    have H := hiso (g-thermalLayerShift β C l) (i,t,h.val) (i',t',h'.val)
    have Haux : g - d.systemEnergy i -
        (d.auxiliaryEnergy h.val + thermalLayerShift β C l) =
        g - thermalLayerShift β C l - d.systemEnergy i - d.auxiliaryEnergy h.val := by ring
    have HE (j : ι) : g - d.systemEnergy j - thermalLayerShift β C l =
        g - thermalLayerShift β C l - d.systemEnergy j := by ring
    have heq : (⟨l,h⟩ : RefinedOccupied C) = ⟨l,h'⟩ ↔ h.val = h'.val := by
      constructor
      · intro hh
        exact congrArg (fun x : RefinedOccupied C => x.2.val) hh
      · intro hh
        exact congrArg (Sigma.mk l) (Subtype.ext hh)
    simpa only [layeredData, refinedEnergy, projectedInputGram, ite_true,
      heq, Haux, HE] using H
  · have hneq : (⟨l,h⟩ : RefinedOccupied C) ≠ ⟨l',h'⟩ :=
      fun hh => hl (congrArg Sigma.fst hh)
    simp [layeredGram_apply, hl, hneq, projectedInputGram]

noncomputable def layeredSupport (β : ℝ) (C : ThermalLayers (L := L) w θ)
    (S : Finset ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion fun l => S.image (fun z => z + thermalLayerShift β C l)

omit [Fintype ι] [Fintype κ] [Fintype η] in
theorem layeredGram_offSupport (G : GramFamily ι κ η) (β : ℝ)
    (C : ThermalLayers (L := L) w θ) (S : Finset ℝ) (hS : ∀ z ∉ S, G z = 0)
    (z : ℝ) (hz : z ∉ layeredSupport β C S) : layeredGram G β C z = 0 := by
  classical
  ext r r'
  have H : z - thermalLayerShift β C r.1.2.2.1 ∉ S := by
    intro hh
    apply hz
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨_,hh,sub_add_cancel _ _⟩⟩
  simp [layeredGram_apply, hS _ H]


#print axioms Vienna46.layeredGram_isometry
#print axioms Vienna46.layeredGram_positive
#print axioms Vienna46.layeredGram_rank
end Vienna46

