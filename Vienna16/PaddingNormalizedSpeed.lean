module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace Vienna16

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_radial_removal_le (v w : E) (hv : v ≠ 0) :
    ‖w - (inner ℝ v w / ‖v‖ ^ 2) • v‖ ≤ ‖w‖ := by
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let q := inner ℝ v w / ‖v‖ ^ 2
  have hq : q * ‖v‖ ^ 2 = inner ℝ v w := div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')
  have H : ‖w - q • v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v w, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hn := mul_nonneg (sq_nonneg q) (sq_nonneg ‖v‖)
    nlinarith [congrArg (fun x : ℝ => q*x) hq]
  change ‖w - q • v‖ ≤ ‖w‖
  nlinarith [norm_nonneg (w - q • v), norm_nonneg w]

/-- Differentiating the normalized projection removes radial velocity.
Its speed bound has constant exactly one. -/
theorem normalize_path_speed {f : ℝ → E} {w : E} {t : ℝ}
    (hf : HasDerivAt f w t) (hn : f t ≠ 0) :
    ∃ d : E, HasDerivAt (fun s => ‖f s‖⁻¹ • f s) d t ∧ ‖d‖ ≤ ‖w‖ / ‖f t‖ := by
  have hr : 0 < ‖f t‖ := norm_pos_iff.mpr hn
  have H := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hr.ne')).comp t hf.norm_sq
  have Hn : HasDerivAt (fun s => ‖f s‖) (inner ℝ (f t) w / ‖f t‖) t := by
    convert H using 1
    · funext s
      simp [Real.sqrt_sq (norm_nonneg _)]
    · rw [Real.sqrt_sq (norm_nonneg _)]
      field_simp
  have HD := (Hn.inv hr.ne').smul hf
  let q := inner ℝ (f t) w / ‖f t‖ ^ 2
  refine ⟨‖f t‖⁻¹ • (w - q • f t), ?_, ?_⟩
  · convert HD using 1
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    change _ = ‖f t‖⁻¹ • w + _
    congr 1
    congr 1
    dsimp [q]
    field_simp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_radial_removal_le _ _ hn) (inv_nonneg.mpr hr.le)

end Vienna16
