module

public import Vienna16.RateIntervalHigh

@[expose] public section
namespace Vienna16

theorem highIntervalFloor_at_half_pi : highIntervalFloor (Real.pi/2) = 0 := by
  unfold highIntervalFloor
  rw [add_sub_cancel_right, Real.log_one]

/-- At cost pi/2 the zero rate is realized by a nonzero basis state on
each nonempty register; all positive rates below pi/2 occur eventually. -/
theorem rate_interval_half_pi (x : ℝ) (hx : x ∈ Set.Ico 0 (Real.pi/2)) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∃ v : State (1+h), energy v = 1 ∧ prepCost v = Real.pi/2 ∧ stateCopyRate v = x := by
  by_cases he : x = 0
  · refine ⟨0, fun h _ => ?_⟩
    let a : Bits (1+h) := fun _ => true
    have ha : a ≠ fun _ => false := by
      intro h
      exact Bool.noConfusion (congrFun h 0)
    exact ⟨basis a, energy_basis a, nonzero_basis_prepCost a ha, (stateCopyRate_basis_zero a).trans he.symm⟩
  · have hp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm he)
    have hl : highIntervalFloor (Real.pi/2) < x := highIntervalFloor_at_half_pi.symm ▸ hp
    exact rate_interval_high_cost le_rfl hl hx.2

def ratesAtCost (c : ℝ) : Set ℝ :=
  {x | ∃ (m : ℕ) (v : State m), 0 < m ∧ energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x}

/-- Exact closure at pi/2; the upper endpoint need not itself be attained. -/
theorem closure_ratesAt_half_pi :
    closure (ratesAtCost (Real.pi/2)) = Set.Icc 0 (Real.pi/2) := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_Icc
    rintro x ⟨m, v, hm, hv, hc, hr⟩
    have hl := (state_copy_rate_limit v hv).2
    rw [hc, hr] at hl
    exact ⟨(Real.log_nonneg (amplitudeOne_ge_one v hv)).trans hl.1, hl.2⟩
  · have hmem : Set.Ico 0 (Real.pi/2) ⊆ ratesAtCost (Real.pi/2) := by
      intro x hx
      obtain ⟨H,hH⟩ := rate_interval_half_pi x hx
      obtain ⟨v,hv,hc,hr⟩ := hH H le_rfl
      exact ⟨1+H,v,by omega,hv,hc,hr⟩
    rw [← closure_Ico (show (0 : ℝ) ≠ Real.pi/2 from ne_of_lt (by positivity))]
    exact closure_mono hmem

end Vienna16

#print axioms Vienna16.rate_interval_half_pi
#print axioms Vienna16.closure_ratesAt_half_pi

