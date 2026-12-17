module
public import Vienna16.DiagonalSeedStrictUpper
public import Vienna16.DiagonalHeadTransport
@[expose] public section
namespace Vienna16

theorem diagonal_northern_shortcut_of_calibration
    (hCal : ∀ s : ℝ, 0 ≤ s → s ≤ Real.pi/4 →
      prepCost (diagonalHead s) = Real.sqrt 2*s)
    {t : ℝ} (ht : 0 < t) (hlt : t ≤ Real.pi/4) :
    prepCost (copies (diagonalHead t) 2) < 2*prepCost (diagonalHead t) := by
  obtain ⟨e,he,H⟩ := diagonal_seed_strict_upper
  let r := min (e/2) (Real.sqrt t/2)
  have hr : 0 < r := lt_min (half_pos he) (half_pos (Real.sqrt_pos_of_pos ht))
  have hre : r < e := (min_le_left _ _).trans_lt (by linarith)
  have hrt₀ : r ≤ Real.sqrt t := (min_le_right _ _).trans (by linarith [Real.sqrt_nonneg t])
  have hrt : r^2 ≤ t := by
    have h := pow_le_pow_left₀ hr.le hrt₀ 2
    rwa [Real.sq_sqrt ht.le] at h
  have hs := hCal _ (sq_nonneg r) (hrt.trans hlt)
  have hh := H r hr hre
  have hshortcut : prepCost (copies (diagonalHead (r^2)) 2) <
      2*prepCost (diagonalHead (r^2)) := by
    rw [hs]
    linarith
  exact strict_two_copy_saving_propagates _ _ (norm_diagonalHead _) hshortcut
    (diagonalHead_optimal_transport_of_calibrated hrt hs (hCal _ ht.le hlt))

end Vienna16

