module
public import Vienna16.PaddingAngularSpeed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace Vienna16
open scoped Topology
open Filter Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem regularized_angle_speed {f : ℝ → E} {d x : E} {t a : ℝ}
    (hx : ‖x‖ = 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (hf : HasDerivAt f d t) (h : ∀ᶠ s in nhds t, ‖f s‖ = 1) :
    ∃ D : ℝ, HasDerivAt (fun s => Real.arccos (a * inner ℝ x (f s))) D t ∧
      |D| ≤ ‖d‖ := by
  let c := inner ℝ x (f t)
  have hy : ‖f t‖ = 1 := h.self_of_nhds
  have hc : |c| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hx, hy, mul_one] using (norm_inner_le_norm (𝕜 := ℝ) x (f t))
  have hacc : |a*c| < 1 := by
    rw [abs_mul, abs_of_pos ha.1]
    exact (mul_le_of_le_one_right ha.1.le hc).trans_lt ha.2
  have hmin : a * c ≠ -1 := by have H := abs_lt.mp hacc; linarith
  have hmax : a * c ≠ 1 := by have H := abs_lt.mp hacc; linarith
  have Hinner : HasDerivAt (fun s => inner ℝ x (f s)) (inner ℝ x d) t :=
    (innerSL ℝ x).hasFDerivAt.comp_hasDerivAt t hf
  have H := (Real.hasDerivAt_arccos hmin hmax).comp t (Hinner.const_mul a)
  refine ⟨_,H,?_⟩
  have ht := unit_tangent_inner_bound x (f t) d hx hy (unit_path_tangent hf h)
  have hc0 : 0 ≤ 1-c^2 := by
    have Hc := abs_le.mp hc
    nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) (show 0 ≤ 1+c by linarith)]
  have hac0 : 0 < 1-(a*c)^2 := by
    have Hc := abs_lt.mp hacc
    nlinarith [mul_pos (show 0 < 1-a*c by linarith) (show 0 < 1+a*c by linarith)]
  have hscale : a * Real.sqrt (1-c^2) ≤ Real.sqrt (1-(a*c)^2) := by
    apply (Real.le_sqrt (mul_nonneg ha.1.le (Real.sqrt_nonneg _)) hac0.le).mpr
    rw [mul_pow, Real.sq_sqrt hc0]
    nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith [ha.2]) (show 0 ≤ 1+a by linarith [ha.1])]
  simp only [one_div, neg_mul, abs_neg, abs_mul, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ha.1]
  change (Real.sqrt (1-(a*c)^2))⁻¹ * (a * |inner ℝ x d|) ≤ _
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hac0)]
  calc
    _ ≤ a * (Real.sqrt (1-c^2) * ‖d‖) := mul_le_mul_of_nonneg_left ht ha.1.le
    _ = (a * Real.sqrt (1-c^2)) * ‖d‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)


/-- Integrate an angular speed majorant by comparing its antiderivative.
Regularization removes the derivative singularities at antipodal/equal rays. -/
theorem endpoint_angle_le_antiderivative {f : ℝ → E} {L speed : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hfcont : ContinuousOn f (Icc s t)) (hc : ContinuousOn L (Icc s t))
    (hstart : ‖f s‖ = 1)
    (hf : ∀ u ∈ interior (Icc s t), ∃ d,
      HasDerivAt f d u ∧ ‖d‖ ≤ speed u ∧ (∀ᶠ v in nhds u, ‖f v‖ = 1))
    (hL : ∀ u ∈ interior (Icc s t), HasDerivAt L (speed u) u) :
    Real.arccos (inner ℝ (f s) (f t)) ≤ L t - L s := by
  have bound (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
      Real.arccos (a * inner ℝ (f s) (f t)) - Real.arccos a ≤ L t - L s := by
    let g := fun u => L u - Real.arccos (a * inner ℝ (f s) (f u))
    have hg : ContinuousOn g (Icc s t) := by
      apply hc.sub
      exact Real.continuous_arccos.comp_continuousOn
        (((innerSL ℝ (f s)).continuous.comp_continuousOn hfcont).const_mul a)
    have hh (u : ℝ) (hu : u ∈ interior (Icc s t)) :
        ∃ y, HasDerivAt g y u ∧ 0 ≤ y := by
      obtain ⟨d,hd,hspeed,hn⟩ := hf u hu
      obtain ⟨_,hk,hk'⟩ := regularized_angle_speed hstart ha hd hn
      exact ⟨_, (hL u hu).sub hk, sub_nonneg.mpr ((le_abs_self _).trans (hk'.trans hspeed))⟩
    have hgmono := monotoneOn_of_deriv_nonneg (convex_Icc s t) hg
      (fun u hu => (hh u hu).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hh u hu).choose_spec.1.deriv]; exact (hh u hu).choose_spec.2)
    have H := hgmono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
    have hhself : inner ℝ (f s) (f s) = 1 := by rw [real_inner_self_eq_norm_sq,hstart,one_pow]
    dsimp [g] at H
    rw [hhself, mul_one] at H
    linarith
  have Hcont : Continuous (fun a : ℝ =>
      Real.arccos (a * inner ℝ (f s) (f t)) - Real.arccos a) :=
    (Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub Real.continuous_arccos
  have He : ∀ᶠ a in 𝓝[<] (1:ℝ),
      Real.arccos (a * inner ℝ (f s) (f t)) - Real.arccos a ≤ L t - L s := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with a ha
    exact bound a ha
  have Hb := le_of_tendsto ((Hcont.continuousAt (x := 1)).continuousWithinAt (s := Iio 1)) He
  simpa [Real.arccos_one] using Hb

end Vienna16
