module
public import Vienna16.DiagonalNorthernShortcut
public import Vienna16.DiagonalSouthernPulse
@[expose] public section
namespace Vienna16

theorem diagonal_southern_shortcut_of_calibration {s : ℝ}
    (hs : 0 < s) (hsπ : s ≤ Real.pi/4)
    (hNorth : prepCost (copies (diagonalHead s) 2) < 2*prepCost (diagonalHead s))
    (hSouth : prepCost (diagonalHead (Real.pi/2-s)) =
      prepCost (diagonalHead s) + southernSwitchAngle s) :
    prepCost (copies (diagonalHead (Real.pi/2-s)) 2) <
      2*prepCost (diagonalHead (Real.pi/2-s)) := by
  apply strict_two_copy_saving_propagates _ _ (norm_diagonalHead _) hNorth
  intro ε hε
  obtain ⟨c,hc,hRun⟩ := southern_diagonal_one_pulse hs hsπ
  exact ⟨c,hRun,by linarith⟩

theorem diagonal_shortcut_of_calibration
    (hNorth : ∀ s : ℝ, 0 ≤ s → s ≤ Real.pi/4 →
      prepCost (diagonalHead s) = Real.sqrt 2*s)
    (hSouth : ∀ s : ℝ, 0 < s → s < Real.pi/4 →
      prepCost (diagonalHead (Real.pi/2-s)) = prepCost (diagonalHead s) + southernSwitchAngle s)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) (Real.pi/2)) :
    prepCost (copies (diagonalHead t) 2) < 2*prepCost (diagonalHead t) := by
  by_cases hh : t ≤ Real.pi/4
  · exact diagonal_northern_shortcut_of_calibration hNorth ht.1 hh
  · let s := Real.pi/2-t
    have hs : 0 < s := by dsimp [s]; linarith [ht.2]
    have hs' : s < Real.pi/4 := by dsimp [s]; linarith
    have h := diagonal_southern_shortcut_of_calibration hs hs'.le
      (diagonal_northern_shortcut_of_calibration hNorth hs hs'.le) (hSouth s hs hs')
    have hEq : Real.pi/2-s=t := by dsimp [s]; ring
    rwa [hEq] at h

theorem rate_interval_low_cost_of_calibration
    (hpadding : ∀ (h : ℕ) (t : ℝ), prepCost (tensor (diagonalHead t) (zeroKet h)) < Real.pi/2 →
      prepCost (tensor (diagonalHead t) (zeroKet h)) = prepCost (diagonalHead t))
    (hNorth : ∀ s : ℝ, 0 ≤ s → s ≤ Real.pi/4 →
      prepCost (diagonalHead s) = Real.sqrt 2*s)
    (hSouth : ∀ s : ℝ, 0 < s → s < Real.pi/4 →
      prepCost (diagonalHead (Real.pi/2-s)) = prepCost (diagonalHead s) + southernSwitchAngle s)
    {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi/2) :
    ∃ a : ℝ, a < c ∧ ∀ x ∈ Set.Ioo a c, ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∃ v : State (1+h), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x :=
  rate_interval_low_cost_of_padding_and_shortcut hpadding
    (diagonal_shortcut_of_calibration hNorth hSouth) hc hcπ

end Vienna16

