module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

public section
namespace Vienna46

theorem sign_round_circle_sq (x y : ℝ) (h : x^2+y^2=1) :
    (x - (if 0 ≤ x then 1 else -1))^2 + y^2 ≤ 2*y^2 := by
  have hx : x^2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hb : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  split_ifs with hn
  · nlinarith [mul_nonneg hn (sub_nonneg.mpr hb.2)]
  · have hx0 : x ≤ 0 := le_of_not_ge hn
    have ha : 0 ≤ x+1 := by linarith [hb.1]
    nlinarith [mul_nonneg (neg_nonneg.mpr hx0) ha]

theorem projection_threshold_sq (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (x - (if (1:ℝ)/2 ≤ x then 1 else 0))^2 ≤ 4*(x-x^2)^2 := by
  have hm : 0 ≤ x-x^2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  rw [show (4:ℝ)*(x-x^2)^2 = (2*(x-x^2))^2 by ring]
  split_ifs with h
  · rw [show (x-1)^2 = (1-x)^2 by ring]
    apply pow_le_pow_left₀ (sub_nonneg.mpr h1) _ 2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)]
  · rw [sub_zero]
    apply pow_le_pow_left₀ h0 _ 2
    have hb : 0 ≤ 1/2-x := sub_nonneg.mpr (le_of_not_ge h)
    nlinarith [mul_nonneg h0 hb]

theorem phase_residual_im (z v : ℂ) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    |z.im| ≤ 3 * ‖v - (1 + Complex.I * z) / (Real.sqrt 2 : ℂ)‖ := by
  let w : ℂ := (1 + Complex.I * z) / (Real.sqrt 2 : ℂ)
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hz2 : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; norm_num
  have hw2 : ‖w‖^2 = 1-z.im := by
    rw [Complex.sq_norm, show w = (1 + Complex.I * z) / (Real.sqrt 2 : ℂ) by rfl,
      Complex.normSq_div, Complex.normSq_ofReal]
    rw [← pow_two, hs]
    rw [Complex.normSq_apply] at hz2 ⊢
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    nlinarith
  change |z.im| ≤ 3 * ‖v-w‖
  have hb : ‖w‖ ≤ 2 := by
    have hi : |z.im| ≤ 1 := hz ▸ Complex.abs_im_le_norm z
    have hlo := (abs_le.mp hi).1
    nlinarith [norm_nonneg w]
  have hd : |‖v‖-‖w‖| ≤ ‖v-w‖ := abs_norm_sub_norm_le _ _
  rw [hv] at hd
  rw [show z.im = (1-‖w‖)*(1+‖w‖) by nlinarith, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1+‖w‖)]
  exact mul_comm (3:ℝ) _ ▸ mul_le_mul hd (by linarith) (by positivity) (norm_nonneg _)

theorem projection_threshold_all_sq (x : ℝ) :
    (x - (if (1:ℝ)/2 ≤ x then 1 else 0))^2 ≤ 4*(x-x^2)^2 := by
  rw [show (4:ℝ)*(x-x^2)^2 = ((2*x)*(1-x))^2 by ring]
  split_ifs with h
  · rw [show (x-1)^2 = (1-x)^2 by ring, mul_pow]
    have h' : (1:ℝ) ≤ (2*x)^2 := by nlinarith
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right h' (sq_nonneg (1-x)))
  · rw [sub_zero, show ((2*x)*(1-x))^2 = x^2*(2*(1-x))^2 by ring]
    have h' : (1:ℝ) ≤ (2*(1-x))^2 := by have hx := le_of_not_ge h; nlinarith
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left h' (sq_nonneg x))

end Vienna46
