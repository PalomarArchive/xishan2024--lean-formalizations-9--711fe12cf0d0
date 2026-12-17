module
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Vienna16
open scoped BigOperators

theorem exp5Taylor_coeff (r : ℝ) :
    (∑ m ∈ Finset.range 5, ((r:ℂ)*Complex.I)^m / m.factorial) =
      ((1-r^2/2+r^4/24 : ℝ) : ℂ) + ((r-r^3/6 : ℝ) : ℂ)*Complex.I := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one, mul_pow, Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  push_cast
  norm_num
  ring

theorem cubic_cos_sin_remainders {r : ℝ} (hr : |r| ≤ 1) :
    |Real.cos r - (1-r^2/2+r^4/24)| ≤ |r|^5 ∧
    |Real.sin r - (r-r^3/6)| ≤ |r|^5 := by
  have hnorm : ‖(r:ℂ)*Complex.I‖ = |r| := by simp [Complex.norm_mul]
  have h := Complex.exp_bound (x := (r:ℂ)*Complex.I) (by rwa [hnorm]) (n:=5) (by decide)
  rw [exp5Taylor_coeff, Complex.exp_mul_I, hnorm] at h
  have h' : ‖Complex.cos (r:ℂ) + Complex.sin (r:ℂ) * Complex.I -
      (((1-r^2/2+r^4/24 : ℝ) : ℂ) + ((r-r^3/6 : ℝ) : ℂ)*Complex.I)‖ ≤ |r|^5 := by
    apply le_trans h
    norm_num
    nlinarith [pow_nonneg (abs_nonneg r) 5]
  let z := Complex.cos (r:ℂ) + Complex.sin (r:ℂ) * Complex.I -
      (((1-r^2/2+r^4/24 : ℝ) : ℂ) + ((r-r^3/6 : ℝ) : ℂ)*Complex.I)
  have hz : ‖z‖ ≤ |r|^5 := h'
  have hre : z.re = Real.cos r - (1-r^2/2+r^4/24) := by
    simp [z, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_re,Complex.add_re,Complex.mul_re,-Complex.ofReal_pow]
  have him : z.im = Real.sin r - (r-r^3/6) := by
    simp [z, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_im,Complex.add_im,Complex.mul_im,-Complex.ofReal_pow]
  constructor
  · rw [← hre]
    exact (Complex.abs_re_le_norm z).trans hz
  · rw [← him]
    exact (Complex.abs_im_le_norm z).trans hz

theorem cubic_sinc_remainder {r : ℝ} (hr : |r| ≤ 1) (h0 : r ≠ 0) :
    |Real.sin r/r - (1-r^2/6)| ≤ |r|^4 := by
  have hmul : (Real.sin r/r - (1-r^2/6))*r = Real.sin r - (r-r^3/6) := by
    field_simp
  have h := (cubic_cos_sin_remainders hr).2
  rw [← hmul, abs_mul, pow_succ] at h
  exact (mul_le_mul_iff_of_pos_right (abs_pos.mpr h0)).mp h

noncomputable def cubicEntry (r : ℝ) (d : ℂ) (H : ℂ) : ℂ :=
  (Real.cos r : ℂ)*d + Complex.I*(Real.sin r/r : ℝ)*H

noncomputable def cubicEntryTaylor (r : ℝ) (d : ℂ) (H : ℂ) : ℂ :=
  ((1-r^2/2+r^4/24 : ℝ) : ℂ)*d + Complex.I*((1-r^2/6 : ℝ) : ℂ)*H

theorem cubicEntry_remainder {r : ℝ} (hr : |r| ≤ 1) (h0 : r ≠ 0) (d H : ℂ) :
    ‖cubicEntry r d H - cubicEntryTaylor r d H‖ ≤ |r|^5*‖d‖ + |r|^4*‖H‖ := by
  have hCos := (cubic_cos_sin_remainders hr).1
  have hSinc := cubic_sinc_remainder hr h0
  unfold cubicEntry cubicEntryTaylor
  have h :
      (Real.cos r : ℂ)*d + Complex.I*(Real.sin r/r : ℝ)*H -
      (((1-r^2/2+r^4/24 : ℝ) : ℂ)*d + Complex.I*((1-r^2/6 : ℝ) : ℂ)*H) =
      ((Real.cos r - (1-r^2/2+r^4/24) : ℝ) : ℂ)*d +
        Complex.I*((Real.sin r/r - (1-r^2/6) : ℝ) : ℂ)*H := by push_cast; ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I,one_mul, Real.norm_eq_abs]
  gcongr

theorem cubicEntry_order10 {t r A B : ℝ} {d H : ℂ} (hr : |r| ≤ 1) (h0 : r ≠ 0)
    (hrate : |r| ≤ A*|t|^2) (hH : ‖H‖ ≤ B*|t|^2) (hd : ‖d‖ ≤ 1) :
    ‖cubicEntry r d H - cubicEntryTaylor r d H‖ ≤ (A^5 + A^4*B)*|t|^10 := by
  refine (cubicEntry_remainder hr h0 d H).trans ?_
  calc
    |r|^5*‖d‖ + |r|^4*‖H‖ ≤ (A*|t|^2)^5*1 + (A*|t|^2)^4*(B*|t|^2) := by
      have hA : 0 ≤ A*|t|^2 := (abs_nonneg r).trans hrate
      gcongr
    _ = (A^5 + A^4*B)*|t|^10 := by ring

end Vienna16

