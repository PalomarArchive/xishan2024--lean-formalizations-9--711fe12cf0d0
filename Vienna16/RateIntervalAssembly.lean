module
public import Vienna16.RateIntervalHalfPi

@[expose] public section
namespace Vienna16

/-- Here indexed by actual register size, not by the number of auxiliary wires. -/
def RatesOnLargeRegisters (c x : ℝ) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ v : State m,
    energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x

theorem ratesOnLargeRegisters_of_succ {c x : ℝ}
    (h : ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∃ v : State (1+h), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x) :
    RatesOnLargeRegisters c x := by
  obtain ⟨H,h⟩ := h
  refine ⟨H+1,fun m hm => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [Nat.succ_eq_add_one, show k+1 = 1+k by omega]
  exact h k (by omega)

theorem highIntervalFloor_lt_cost {c : ℝ} (hc : Real.pi/2 ≤ c) :
    highIntervalFloor c < c := by
  unfold highIntervalFloor
  have h' : 1 < Real.exp (Real.pi/2) := (Real.one_lt_exp_iff).mpr (by positivity)
  have hn : 0 < 1 + Real.exp c - Real.exp (Real.pi/2) := by
    linarith [Real.exp_le_exp.mpr hc]
  exact (Real.log_lt_iff_lt_exp hn).mpr (by linarith)

theorem rate_interval_manuscript_of_low
    (low : ∀ c : ℝ, 0 < c → c < Real.pi/2 →
      ∃ a : ℝ, a < c ∧ ∀ x ∈ Set.Ioo a c, ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
        ∃ v : State (1+h), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x)
    (c : ℝ) (hc : 0 < c) :
    ∃ a : ℝ, a < c ∧ (Real.pi/2 ≤ c → a = Real.log (1+Real.exp c-Real.exp (Real.pi/2))) ∧
      ∀ x ∈ Set.Ioo a c, RatesOnLargeRegisters c x := by
  by_cases H : Real.pi/2 ≤ c
  · exact ⟨highIntervalFloor c,highIntervalFloor_lt_cost H,fun _ => rfl,
      fun x hx => ratesOnLargeRegisters_of_succ (rate_interval_high_cost H hx.1 hx.2)⟩
  · obtain ⟨a,ha,hx⟩ := low c hc (lt_of_not_ge H)
    exact ⟨a,ha,fun h => False.elim (H h),fun x hh => ratesOnLargeRegisters_of_succ (hx x hh)⟩

theorem rate_interval_manuscript_halfPi :
    (∀ x ∈ Set.Ico (0 : ℝ) (Real.pi/2), RatesOnLargeRegisters (Real.pi/2) x) ∧
      closure (ratesAtCost (Real.pi/2)) = Set.Icc 0 (Real.pi/2) :=
  ⟨fun x hx => ratesOnLargeRegisters_of_succ (rate_interval_half_pi x hx),closure_ratesAt_half_pi⟩

end Vienna16
