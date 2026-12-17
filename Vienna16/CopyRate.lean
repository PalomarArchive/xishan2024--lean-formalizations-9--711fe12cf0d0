module

public import Vienna16.Regroup
public import Vienna16.Growth
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace Vienna16

theorem amplitudeOne_gt_one_of_two {m : ℕ} (v : State m) (hv : energy v = 1)
    {p q : Bits m} (hpq : p ≠ q) (hp : v p ≠ 0) (hq : v q ≠ 0) :
    1 < amplitudeOne v := by
  classical
  let s := (Finset.univ : Finset (Bits m)).erase p
  let A := ∑ b ∈ s, ‖v b‖
  have hqmem : q ∈ s := Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ _⟩
  have hA : 0 < A := lt_of_lt_of_le (norm_pos_iff.mpr hq)
    (Finset.single_le_sum (fun b _ => norm_nonneg (v b)) hqmem)
  have hp' : 0 < ‖v p‖ := norm_pos_iff.mpr hp
  have hdecomp : A + ‖v p‖ = amplitudeOne v :=
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p)
  have henergy : (∑ b ∈ s, ‖v b‖ ^ 2) + ‖v p‖ ^ 2 = 1 := by
    simp only [Complex.sq_norm]
    exact (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p)).trans hv
  have hA2 : (∑ b ∈ s, ‖v b‖ ^ 2) ≤ A ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => norm_nonneg (v b))
  have hc : 0 < A * ‖v p‖ := mul_pos hA hp'
  have hs : 1 < (A + ‖v p‖) ^ 2 := by nlinarith
  rw [← hdecomp]
  by_contra! h
  have hh : (A + ‖v p‖) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity : 0 ≤ A + ‖v p‖) h 2
  linarith

noncomputable def stateCopyRate {m : ℕ} (v : State m) : ℝ :=
  copyRate (fun n => prepCost (copies v n))

theorem state_copy_rate_limit {m : ℕ} (v : State m) (hv : energy v = 1) :
    Tendsto (fun n : ℕ => prepCost (copies v n) / (n : ℝ)) atTop (𝓝 (stateCopyRate v)) ∧
      Real.log (amplitudeOne v) ≤ stateCopyRate v ∧ stateCopyRate v ≤ prepCost v := by
  obtain ⟨ht, hlo, hhi⟩ := normalized_cost_limit (C := fun n => prepCost (copies v n)) (copyCost_subadditive v hv)
    (fun n => (copyCost_bounds v hv n).1)
  exact ⟨ht, hlo, hhi.trans (by simpa using (copyCost_bounds v hv 1).2)⟩

theorem state_copy_rate_pos {m : ℕ} (v : State m) (hv : energy v = 1)
    {p q : Bits m} (hpq : p ≠ q) (hp : v p ≠ 0) (hq : v q ≠ 0) :
    0 < stateCopyRate v :=
  (Real.log_pos (amplitudeOne_gt_one_of_two v hv hpq hp hq)).trans_le
    (state_copy_rate_limit v hv).2.1

theorem zero_copies_cost {m : ℕ} (n : ℕ) :
    prepCost (copies (zeroKet m) n) = 0 := by
  have he : energy (zeroKet m) = 1 := energy_basis _
  obtain ⟨hl, hh⟩ := copyCost_bounds (zeroKet m) he n
  rw [zeroKet_prepCost, mul_zero] at hh
  have hL : amplitudeOne (zeroKet m) = 1 := amplitudeOne_basis _
  rw [hL, Real.log_one, mul_zero] at hl
  exact le_antisymm hh hl

open scoped Asymptotics in
theorem copy_cost_linear_remainder {m : ℕ} (v : State m) (hv : energy v = 1) :
    (fun n : ℕ => prepCost (copies v n) - (n : ℝ) * stateCopyRate v)
      =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hn => by exact_mod_cast hn
  apply Asymptotics.isLittleO_of_tendsto' (hpos.mono fun _ h hn => (ne_of_gt h hn).elim)
  have hlim := (state_copy_rate_limit v hv).1.sub_const (stateCopyRate v)
  rw [sub_self] at hlim
  refine hlim.congr' (hpos.mono fun n hn => ?_)
  dsimp only
  rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn)]

end Vienna16

#print axioms Vienna16.state_copy_rate_limit
#print axioms Vienna16.state_copy_rate_pos

#print axioms Vienna16.copy_cost_linear_remainder
