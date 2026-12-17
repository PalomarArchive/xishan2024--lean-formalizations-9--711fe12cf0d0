module
public import Vienna16.PaddingCoordinateSplit
public import Vienna16.Blocks

@[expose] public section
namespace Vienna16
open scoped BigOperators

def auxiliarySuffix (h : ℕ) : Finset (Fin (1+h)) :=
  Finset.univ.map ⟨Fin.natAdd 1, Fin.natAdd_injective h 1⟩

def attachZeroSuffix (h : ℕ) (b : Bits 1) : Bits (1+h) :=
  (splitBits 1 h).symm (b, fun _ => false)

theorem attachZeroSuffix_mem (h : ℕ) (b : Bits 1) :
    attachZeroSuffix h b ∈ zeroAuxCoordinates (auxiliarySuffix h) := by
  apply mem_zeroAuxCoordinates.mpr
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
  simp [attachZeroSuffix, splitBits]

def paddingHeadIndex (h : ℕ) : Bits 1 ≃ {b // b ∈ zeroAuxCoordinates (auxiliarySuffix h)} where
  toFun b := ⟨attachZeroSuffix h b, attachZeroSuffix_mem h b⟩
  invFun b := (splitBits 1 h b.1).1
  left_inv b := by simp [attachZeroSuffix]
  right_inv b := by
    apply Subtype.ext
    apply (splitBits 1 h).injective
    simp only [attachZeroSuffix, Equiv.apply_symm_apply]
    congr 1
    funext j
    symm
    exact mem_zeroAuxCoordinates.mp b.2 (Fin.natAdd 1 j)
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)

noncomputable def restrictPaddingHead {h : ℕ} (v : State (1+h)) : State 1 :=
  fun b => v (attachZeroSuffix h b)

def headWord {h : ℕ} (P : PauliWord (1+h)) : PauliWord 1 :=
  fun j => P (Fin.castAdd h j)

theorem headFlip_preserving {h : ℕ} (P : PauliWord (1+h))
    (hp : ∀ j ∈ auxiliarySuffix h, (P j).flip false = false) (b : Bits 1) :
    flipWord P (attachZeroSuffix h b) = attachZeroSuffix h (flipWord (headWord P) b) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [attachZeroSuffix, splitBits, flipWord, headWord]
  · intro i
    have H := hp (Fin.natAdd 1 i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simpa [attachZeroSuffix, splitBits, flipWord] using H

theorem headPhase {h : ℕ} (P : PauliWord (1+h))
    (hp : ∀ j ∈ auxiliarySuffix h, (P j).flip false = false) (b : Bits 1) :
    wordPhase P (attachZeroSuffix h b) = wordPhase (headWord P) b := by
  unfold wordPhase
  rw [Fin.prod_univ_add]
  have haux (j : Fin h) : (P (Fin.natAdd 1 j)).phase false = 1 := by
    have H := hp (Fin.natAdd 1 j) (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    cases hP : P (Fin.natAdd 1 j) <;> simp_all [Axis.flip, Axis.phase]
  simp [headWord, attachZeroSuffix, splitBits, haux]

theorem restrictPaddingHead_pauli {h : ℕ} (P : PauliWord (1+h))
    (hp : ∀ j ∈ auxiliarySuffix h, (P j).flip false = false) (v : State (1+h)) :
    restrictPaddingHead (pauli P v) = pauli (headWord P) (restrictPaddingHead v) := by
  funext b
  simp [restrictPaddingHead, pauli, headFlip_preserving P hp, headPhase P hp]

theorem restrictPaddingHead_pulse {h : ℕ} (P : PauliWord (1+h))
    (hp : ∀ j ∈ auxiliarySuffix h, (P j).flip false = false) (v : State (1+h)) (θ : ℝ) :
    restrictPaddingHead (pulse P θ v) = pulse (headWord P) θ (restrictPaddingHead v) := by
  funext b
  have H := congrFun (restrictPaddingHead_pauli P hp v) b
  simp only [pulse, restrictPaddingHead] at *
  rw [H]

theorem restrictPaddingHead_tensor_zero {h : ℕ} (v : State 1) :
    restrictPaddingHead (tensor v (zeroKet h)) = v := by
  funext b
  simp [restrictPaddingHead, tensor, attachZeroSuffix, zeroKet, basis]

end Vienna16
