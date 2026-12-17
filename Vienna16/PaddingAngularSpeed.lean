module
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace Vienna16
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_tangent_inner_bound (x y w : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hw : inner ℝ y w = 0) :
    |inner ℝ x w| ≤ Real.sqrt (1-(inner ℝ x y)^2) * ‖w‖ := by
  let c := inner ℝ x y
  have hn : ‖x-c • y‖^2 = 1-c^2 := by
    rw [norm_sub_sq_real, hx, real_inner_smul_right, norm_smul, hy, mul_one,
      Real.norm_eq_abs, sq_abs]
    change _ - 2*(c*c) + c^2 = _
    ring
  have hi : inner ℝ (x-c • y) w = inner ℝ x w := by
    rw [inner_sub_left, real_inner_smul_left, hw, mul_zero, sub_zero]
  have H := norm_inner_le_norm (𝕜 := ℝ) (x-c • y) w
  rw [hi, Real.norm_eq_abs, ← Real.sqrt_sq (norm_nonneg (x-c • y)), hn] at H
  exact H

theorem unit_path_tangent {f : ℝ → E} {d : E} {t : ℝ}
    (hf : HasDerivAt f d t) (h : ∀ᶠ s in nhds t, ‖f s‖ = 1) :
    inner ℝ (f t) d = 0 := by
  have H : (fun s => ‖f s‖^2) =ᶠ[nhds t] fun _ => (1:ℝ) := h.mono fun s hs => by simp [hs]
  have K := hf.norm_sq.congr_of_eventuallyEq H.symm
  have hh := K.unique (hasDerivAt_const t (1:ℝ))
  linarith

end Vienna16
