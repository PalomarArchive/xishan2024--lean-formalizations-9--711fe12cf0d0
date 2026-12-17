module

public import Vienna16.Elimination

@[expose] public section

open scoped BigOperators
namespace Vienna16

noncomputable def supportScore {m : ℕ} (v : State m) : ℕ := by
  classical
  exact ∑ b, if v b = 0 then 0 else bitWeight b

theorem score_decreases {m : ℕ} {v w : State m} {a p : Bits m}
    (hpa : bitWeight p < bitWeight a) (hva : v a ≠ 0) (hwa : w a = 0)
    (hfixed : ∀ b, b ≠ a → b ≠ p → w b = v b) :
    supportScore w < supportScore v := by
  classical
  have hpne : p ≠ a := fun h => (Nat.ne_of_lt hpa) (congrArg bitWeight h)
  let s := (Finset.univ : Finset (Bits m)).erase a
  have hp : p ∈ s := Finset.mem_erase.mpr ⟨hpne, Finset.mem_univ _⟩
  let f (u : State m) (b : Bits m) := if u b = 0 then 0 else bitWeight b
  have hsplit (u : State m) :
      supportScore u = (∑ b ∈ s.erase p, f u b) + f u p + f u a := by
    unfold supportScore
    change (∑ b, f u b) = _
    rw [Finset.sum_erase_add s (f u) hp]
    exact (Finset.sum_erase_add Finset.univ (f u) (Finset.mem_univ a)).symm
  have heq : (∑ b ∈ s.erase p, f w b) = ∑ b ∈ s.erase p, f v b := by
    apply Finset.sum_congr rfl
    intro b hb
    have hbp := Finset.ne_of_mem_erase hb
    have hba := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
    simp only [f, hfixed b hba hbp]
  have hpw : f w p ≤ bitWeight p := by
    unfold f
    split <;> omega
  have hfa : f v a = bitWeight a := if_neg hva
  have hwa' : f w a = 0 := if_pos hwa
  rw [hsplit v, hsplit w, heq, hfa, hwa']
  omega

/-- Drain a real state to the all-false coordinate without an ancillary register. -/
theorem exists_drain_real {m : ℕ} (v : State m) (hv : RealCoordinates v) :
    ∃ c : Circuit m, ∀ b, b ≠ (fun _ => false) → run c v b = 0 := by
  classical
  generalize hn : supportScore v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hzero : ∀ b, b ≠ (fun _ => false) → v b = 0
    · exact ⟨[], hzero⟩
    · push Not at hzero
      obtain ⟨a, ha, hva⟩ := hzero
      have hsite : ∃ i, a i = true := by
        by_contra h
        apply ha
        funext i
        cases hval : a i
        · rfl
        · exact False.elim (h ⟨i, hval⟩)
      obtain ⟨i, hi⟩ := hsite
      obtain ⟨c, hclear, hreal, hfixed⟩ := clear_real_coordinate i a hi v hv
      let w := run c v
      have hlt : supportScore w < n := by
        rw [← hn]
        exact score_decreases (weight_parent_lt hi) hva hclear hfixed
      obtain ⟨d, hd⟩ := ih (supportScore w) hlt w hreal rfl
      exact ⟨c ++ d, fun b hb => by rw [run_append]; exact hd b hb⟩

end Vienna16

#print axioms Vienna16.exists_drain_real
