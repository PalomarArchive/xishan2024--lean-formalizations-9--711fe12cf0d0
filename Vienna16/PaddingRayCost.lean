module
public import Vienna16.SmallRayTransport
public import Vienna16.CostTransport
public import Vienna16.RateContinuity
public import Vienna16.PaddingChord

@[expose] public section
namespace Vienna16

theorem oneQubit_prepCost_sub_le_twice_rayAngle (u w : State 1)
    (hu : energy u = 1) (hw : energy w = 1) :
    prepCost w - prepCost u ≤ 2 * Real.arccos ‖star u ⬝ᵥ w‖ := by
  by_contra! hn
  let ε := (prepCost w - prepCost u - 2 * Real.arccos ‖star u ⬝ᵥ w‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨c,hc,hcost⟩ := exists_small_ray_transport u w hu hw ε hε
  have H := prepCost_run_le c u (reachable_cost_nonempty u hu)
  rw [prepCost_sameRay hc] at H
  have h2 : Real.sqrt (2 * (2:ℝ)^1) = 2 := by
    norm_num
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num), Real.sqrt_nonneg 4]
  rw [h2] at hcost
  dsimp [ε] at hcost
  linarith

/-- The exact finite Pauli transport theorem uses factor 2 instead of √3.
Even this factor remains below the leakage cost, with strict slack. -/
theorem projected_padding_cost_two_le {U : ℝ} (hU : U ∈ Set.Icc 0 (Real.pi/2)) :
    -4 * Real.log (Real.cos (U/2)) ≤ U := by
  let b := U / (Real.pi/2)
  have hden : 0 < Real.pi/2 := by positivity
  have hb0 : 0 ≤ b := div_nonneg hU.1 hden.le
  have hb1 : b ≤ 1 := (div_le_one hden).mpr hU.2
  have hd := padding_log_cos_concave.2
     (show (0 : ℝ) ∈ Set.Icc 0 (Real.pi/4) from ⟨le_rfl, by positivity⟩)
     (show Real.pi/4 ∈ Set.Icc (0 : ℝ) (Real.pi/4) from ⟨by positivity,le_rfl⟩)
     (sub_nonneg.mpr hb1) hb0 (sub_add_cancel 1 b)
  simp only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add, Real.cos_zero, Real.log_one] at hd
  have he : b * (Real.pi/4) = U/2 := by dsimp [b]; field_simp; ring
  have hl : Real.log (Real.cos (Real.pi/4)) = -(Real.log 2)/2 := by
    rw [Real.cos_pi_div_four, Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by norm_num)]
    ring
  rw [he, hl] at hd
  have hlog : 2 * Real.log 2 ≤ Real.pi/2 := by linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hb : b * (Real.pi/2) = U := div_mul_cancel₀ U hden.ne'
  calc
    _ ≤ b * (2 * Real.log 2) := by linarith [hd]
    _ ≤ b * (Real.pi/2) := mul_le_mul_of_nonneg_left hlog hb0
    _ = U := hb

end Vienna16
