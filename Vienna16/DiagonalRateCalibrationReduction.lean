module
public import Vienna16.DiagonalCalibrationValues
public import Vienna16.DiagonalFullShortcut
@[expose] public section
namespace Vienna16

theorem diagonal_calibration_upper {t : ℝ} (h0 : 0 ≤ t) (h1 : t < Real.pi/2) :
    prepCost (diagonalHead t) ≤ diagonalCalibrationRaw t := by
  by_cases hπ : t ≤ Real.pi/4
  · rw [diagonalCalibrationRaw_north h0 hπ]
    exact diagonalHead_prepCost_upper h0
  · let s := Real.pi/2-t
    have hs : 0 < s := by dsimp [s]; linarith
    have hsπ : s ≤ Real.pi/4 := by dsimp [s]; linarith
    have hEq : Real.pi/2-s=t := by dsimp [s]; ring
    obtain ⟨c,hCost,hRay⟩ := southern_diagonal_one_pulse hs hsπ
    have hh := prepCost_run_le c (diagonalHead s)
      (reachable_cost_nonempty _ (norm_diagonalHead s))
    rw [prepCost_sameRay hRay,hCost,hEq] at hh
    calc
      _ ≤ prepCost (diagonalHead s) + southernSwitchAngle s := hh
      _ ≤ Real.sqrt 2*s + southernSwitchAngle s :=
        add_le_add (diagonalHead_prepCost_upper hs.le) le_rfl
      _ = diagonalCalibrationRaw t := by
        rw [← diagonalCalibrationRaw_north hs.le hsπ,← diagonalCalibrationRaw_south,hEq]

theorem rate_interval_low_cost_of_calibration_lower
    (hpadding : ∀ (h : ℕ) (t : ℝ), prepCost (tensor (diagonalHead t) (zeroKet h)) < Real.pi/2 →
      prepCost (tensor (diagonalHead t) (zeroKet h)) = prepCost (diagonalHead t))
    (hLower : ∀ t : ℝ, 0 ≤ t → t < Real.pi/2 → diagonalCalibrationRaw t ≤ prepCost (diagonalHead t))
    {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi/2) :
    ∃ a : ℝ, a < c ∧ ∀ x ∈ Set.Ioo a c, ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∃ v : State (1+h), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x := by
  have H (t : ℝ) (h0 : 0 ≤ t) (h1 : t < Real.pi/2) :=
    le_antisymm (diagonal_calibration_upper h0 h1) (hLower t h0 h1)
  have hNorth (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ Real.pi/4) :
      prepCost (diagonalHead t)=Real.sqrt 2*t := by
    rw [H t h0 (by linarith [Real.pi_pos]),diagonalCalibrationRaw_north h0 h1]
  have hSouth (s : ℝ) (h0 : 0 < s) (h1 : s < Real.pi/4) :
      prepCost (diagonalHead (Real.pi/2-s)) = prepCost (diagonalHead s)+southernSwitchAngle s := by
    rw [H (Real.pi/2-s) (by linarith [Real.pi_pos]) (by linarith),
      H s h0.le (by linarith [Real.pi_pos]),diagonalCalibrationRaw_south]
  exact rate_interval_low_cost_of_calibration hpadding hNorth hSouth hc hcπ

end Vienna16

