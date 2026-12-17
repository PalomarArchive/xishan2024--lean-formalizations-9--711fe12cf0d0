module
public import Vienna16.PaddingTangentIntegral
public import Vienna16.PaddingChord

@[expose] public section
namespace Vienna16
open Set MeasureTheory Filter
open scoped Topology

noncomputable def paddingSpeed (U u : ℝ) : ℝ :=
  Real.tan (min u (U-u))

noncomputable def paddingPotential (U x : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..x, paddingSpeed U u

theorem paddingSpeed_continuousAt {U u : ℝ} (hU : U < Real.pi/2) (hu : u ∈ Icc 0 U) :
    ContinuousAt (paddingSpeed U) u := by
  have hmin0 : 0 ≤ min u (U-u) := le_min hu.1 (sub_nonneg.mpr hu.2)
  have hmin : min u (U-u) ≤ U/2 := by
    rcases le_total u (U-u) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have H : Real.cos (min u (U-u)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have Hc : ContinuousAt (fun x : ℝ => min x (U-x)) u := by fun_prop
  change ContinuousAt (Real.tan ∘ fun x : ℝ => min x (U-x)) u
  exact ContinuousAt.comp (f := fun x : ℝ => min x (U-x)) (g := Real.tan) (x := u) (Real.continuousAt_tan.mpr H) Hc

theorem paddingPotential_deriv {U u : ℝ} (hU : U < Real.pi/2) (hu : u ∈ Icc 0 U) :
    HasDerivAt (paddingPotential U) (paddingSpeed U u) u := by
  have hc := paddingSpeed_continuousAt hU hu
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable_of_Icc hu.1
    intro x hx
    exact (paddingSpeed_continuousAt hU ⟨hx.1,hx.2.trans hu.2⟩).continuousWithinAt
  · change StronglyMeasurableAtFilter (fun u => Real.tan (min u (U-u))) (𝓝 u)
    have H : Measurable (fun u => Real.tan (min u (U-u))) := by
      simp only [Real.tan_eq_sin_div_cos]
      fun_prop
    exact H.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hc

theorem paddingPotential_zero (U : ℝ) : paddingPotential U 0 = 0 := by simp [paddingPotential]

theorem paddingPotential_bound {U : ℝ} (hU : U < Real.pi/2) (h0 : 0 ≤ U) :
    paddingPotential U U = -2 * Real.log (Real.cos (U/2)) :=
  padding_tan_integral h0 hU

end Vienna16
