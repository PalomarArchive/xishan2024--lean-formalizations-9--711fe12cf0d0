module
public import Vienna16.PaddingProjectedPulse

@[expose] public section
namespace Vienna16
open scoped BigOperators

/-- Keep precisely the coordinates having zero bits on all ancillary wires. -/
def zeroAuxCoordinates {m : ℕ} (aux : Finset (Fin m)) : Finset (Bits m) :=
  Finset.univ.filter (fun b => ∀ j ∈ aux, b j = false)

theorem mem_zeroAuxCoordinates {m : ℕ} {aux : Finset (Fin m)} {b : Bits m} :
    b ∈ zeroAuxCoordinates aux ↔ ∀ j ∈ aux, b j = false := by simp [zeroAuxCoordinates]

theorem flip_zeroAuxCoordinates_iff {m : ℕ} (aux : Finset (Fin m))
    (P : PauliWord m) (h : ∀ j ∈ aux, (P j).flip false = false) (b : Bits m) :
    flipWord P b ∈ zeroAuxCoordinates aux ↔ b ∈ zeroAuxCoordinates aux := by
  rw [mem_zeroAuxCoordinates, mem_zeroAuxCoordinates]
  constructor
  · intro hb j hj
    have hj' := hb j hj
    change (P j).flip (b j) = false at hj'
    exact (h j hj) ▸ ((P j).flip_flip (b j)) ▸ congrArg (P j).flip hj'
  · intro hb j hj
    change (P j).flip (b j) = false
    rw [hb j hj, h j hj]

theorem zeroAuxCoordinates_map_eq {m : ℕ} (aux : Finset (Fin m))
    (P : PauliWord m) (h : ∀ j ∈ aux, (P j).flip false = false) :
    (zeroAuxCoordinates aux).map (flipWord P).toEmbedding = zeroAuxCoordinates aux := by
  ext b
  constructor
  · intro hb
    obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp hb
    change flipWord P a = b at hEq
    exact hEq ▸ (flip_zeroAuxCoordinates_iff aux P h a).mpr ha
  · intro hb
    refine Finset.mem_map.mpr ⟨flipWord P b, (flip_zeroAuxCoordinates_iff aux P h b).mpr hb, ?_⟩
    exact flipWord_twice P b

theorem zeroAuxCoordinates_disjoint {m : ℕ} (aux : Finset (Fin m))
    (P : PauliWord m) {j : Fin m} (hj : j ∈ aux) (h : (P j).flip false = true) :
    Disjoint (zeroAuxCoordinates aux) ((zeroAuxCoordinates aux).map (flipWord P).toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro b hb hmb
  obtain ⟨a, ha, e⟩ := Finset.mem_map.mp hmb
  change flipWord P a = b at e
  have ha0 := mem_zeroAuxCoordinates.mp ha j hj
  have hb0 := mem_zeroAuxCoordinates.mp hb j hj
  rw [← e] at hb0
  change (P j).flip (a j) = false at hb0
  rw [ha0, h] at hb0
  cases hb0

theorem zeroAuxCoordinates_dichotomy {m : ℕ} (aux : Finset (Fin m)) (P : PauliWord m) :
    (zeroAuxCoordinates aux).map (flipWord P).toEmbedding = zeroAuxCoordinates aux ∨
      Disjoint (zeroAuxCoordinates aux) ((zeroAuxCoordinates aux).map (flipWord P).toEmbedding) := by
  classical
  by_cases h : ∀ j ∈ aux, (P j).flip false = false
  · exact Or.inl (zeroAuxCoordinates_map_eq aux P h)
  · push_neg at h
    obtain ⟨j, hj, hf⟩ := h
    exact Or.inr (zeroAuxCoordinates_disjoint aux P hj (Bool.eq_true_of_ne_false hf))

theorem projected_leaking_pauli_speed_sq {m : ℕ} (aux : Finset (Fin m))
    (P : PauliWord m) (v : State m) (t : ℝ) (hv : energy v = 1)
    {j : Fin m} (hj : j ∈ aux) (h : (P j).flip false = true) :
    (∑ b ∈ zeroAuxCoordinates aux, Complex.normSq (Complex.I * pauli P (pulse P t v) b)) ≤
      1 - coordinateEnergy (zeroAuxCoordinates aux) (pulse P t v) := by
  rw [← hv]
  exact projected_pulse_speed_sq_le _ P v t (zeroAuxCoordinates_disjoint aux P hj h)

end Vienna16
