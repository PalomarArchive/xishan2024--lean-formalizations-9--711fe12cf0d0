module
public import Vienna16.DiagonalRateCalibrationReduction
public import Vienna16.PaddingRigidity
@[expose] public section
namespace Vienna16

theorem rate_interval_low_cost_of_diagonal_lower_calibration
    (hLower : ∀ t : ℝ, 0 ≤ t → t < Real.pi/2 →
      diagonalCalibrationRaw t ≤ prepCost (diagonalHead t))
    {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi/2) :
    ∃ a : ℝ, a < c ∧ ∀ x ∈ Set.Ioo a c, ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∃ v : State (1+h), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x :=
  rate_interval_low_cost_of_calibration_lower
    (fun _ t => exact_oneQubit_padded_rigidity (diagonalHead t) (norm_diagonalHead t))
    hLower hc hcπ

end Vienna16

