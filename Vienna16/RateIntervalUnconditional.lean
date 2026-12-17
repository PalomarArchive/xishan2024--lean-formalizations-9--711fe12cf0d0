module
public import Vienna16.RateIntervalLowDiagonalCalibration
public import Vienna16.DiagonalCalibrationLower
public import Vienna16.RateIntervalAssembly

@[expose] public section
namespace Vienna16

/-- Exact small-cost branch of the manuscript's fixed-cost interval theorem. -/
theorem rate_interval_low_cost {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi/2) :
    ∃ a : ℝ, a < c ∧ ∀ x ∈ Set.Ioo a c, ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∃ v : State (1+h), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x :=
  rate_interval_low_cost_of_diagonal_lower_calibration diagonalCalibrationRaw_le_prepCost hc hcπ

/-- Full fixed-cost interval statement, including its large-cost floor and
special half-pi endpoint theorem. No calibration or shortcut hypothesis. -/
theorem rate_interval_manuscript :
    (∀ c : ℝ, 0 < c → ∃ a : ℝ, a < c ∧
      (Real.pi/2 ≤ c → a = Real.log (1+Real.exp c-Real.exp (Real.pi/2))) ∧
      ∀ x ∈ Set.Ioo a c, RatesOnLargeRegisters c x) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) (Real.pi/2), RatesOnLargeRegisters (Real.pi/2) x) ∧
    closure (ratesAtCost (Real.pi/2)) = Set.Icc 0 (Real.pi/2) :=
  ⟨rate_interval_manuscript_of_low (fun _ => rate_interval_low_cost),
    rate_interval_manuscript_halfPi⟩

end Vienna16

#print axioms Vienna16.rate_interval_low_cost
#print axioms Vienna16.rate_interval_manuscript
