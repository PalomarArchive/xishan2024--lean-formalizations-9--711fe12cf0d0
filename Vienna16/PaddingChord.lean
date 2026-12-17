module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace Vienna16
open Set

theorem padding_cos_concave : ConcaveOn ℝ (Icc (0 : ℝ) (Real.pi/4)) Real.cos := by
  apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
  · exact Real.differentiable_cos.differentiableOn
  · rw [Real.deriv_cos']
    exact Real.differentiable_sin.neg.differentiableOn
  · intro x hx
    have hx' := hx
    change deriv (deriv Real.cos) x ≤ 0
    rw [Real.deriv_cos']
    change deriv (-Real.sin) x ≤ 0
    rw [(Real.hasDerivAt_sin x).neg.deriv]
    apply neg_nonpos.mpr
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx'.1],
      by linarith [Real.pi_pos, hx'.2]⟩).le

theorem padding_log_cos_concave :
    ConcaveOn ℝ (Icc (0 : ℝ) (Real.pi/4)) (Real.log ∘ Real.cos) := by
  have hsub : Real.cos '' Icc (0 : ℝ) (Real.pi/4) ⊆ Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
      by linarith [Real.pi_pos, hx.2]⟩
  have hc : Convex ℝ (Real.cos '' Icc (0 : ℝ) (Real.pi/4)) :=
    (isPreconnected_Icc.image _ Real.continuous_cos.continuousOn).convex
  exact (ConcaveOn.subset (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi) hsub hc).comp
    padding_cos_concave (Real.strictMonoOn_log.monotoneOn.mono hsub)

theorem projected_padding_cost_le {U : ℝ} (hU : U ∈ Icc 0 (Real.pi/2)) :
    -2 * Real.sqrt 3 * Real.log (Real.cos (U/2)) ≤ U := by
  let b := U / (Real.pi/2)
  have hden : 0 < Real.pi/2 := by positivity
  have hb0 : 0 ≤ b := div_nonneg hU.1 hden.le
  have hb1 : b ≤ 1 := (div_le_one hden).mpr hU.2
  have hd := padding_log_cos_concave.2
     (show (0 : ℝ) ∈ Icc 0 (Real.pi/4) from ⟨le_rfl, by positivity⟩)
     (show Real.pi/4 ∈ Icc (0 : ℝ) (Real.pi/4) from ⟨by positivity,le_rfl⟩)
     (sub_nonneg.mpr hb1) hb0 (sub_add_cancel 1 b)
  simp only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add, Real.cos_zero, Real.log_one] at hd
  have he : b * (Real.pi/4) = U/2 := by dsimp [b]; field_simp; ring
  have hl : Real.log (Real.cos (Real.pi/4)) = -(Real.log 2)/2 := by
    rw [Real.cos_pi_div_four, Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by norm_num)]
    ring
  rw [he, hl] at hd
  have hsq : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hlog : Real.log 2 ≤ 7/10 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hm : Real.sqrt 3 * Real.log 2 ≤ Real.pi/2 := by
    have H := mul_le_mul hsq hlog (Real.log_nonneg (by norm_num)) (by norm_num : (0:ℝ) ≤ 2)
    linarith [Real.pi_gt_three]
  have hb : b * (Real.pi/2) = U := div_mul_cancel₀ U hden.ne'
  calc
    _ ≤ b * (Real.sqrt 3 * Real.log 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 3)]
    _ ≤ b * (Real.pi/2) := mul_le_mul_of_nonneg_left hm hb0
    _ = U := hb

end Vienna16
