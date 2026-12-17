module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Vienna16
open Set MeasureTheory

theorem padding_tan_integral {U : ℝ} (h0 : 0 ≤ U) (hU : U < Real.pi/2) :
    (∫ u in (0:ℝ)..U, Real.tan (min u (U-u))) = -2 * Real.log (Real.cos (U/2)) := by
  have hm : 0 ≤ U/2 := by linarith
  have hmu : U/2 ≤ U := by linarith
  have hc (x : ℝ) (hx : x ∈ Icc (0:ℝ) (U/2)) : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],by linarith [hx.2]⟩).ne'
  have htanc : ContinuousOn Real.tan (Icc (0:ℝ) (U/2)) :=
    Real.continuousOn_tan.mono (fun x hx => hc x hx)
  have htan : IntervalIntegrable Real.tan volume 0 (U/2) := htanc.intervalIntegrable_of_Icc hm
  have hlog : (∫ u in (0:ℝ)..U/2, Real.tan u) = -Real.log (Real.cos (U/2)) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -Real.log (Real.cos x)) (f' := Real.tan)
      (a := 0) (b := U/2) (fun x hx => by
        rw [uIcc_of_le hm] at hx
        convert ((Real.hasDerivAt_log (hc x hx)).comp x (Real.hasDerivAt_cos x)).neg using 1
        · rfl
        · simp [Real.tan_eq_sin_div_cos, div_eq_inv_mul,mul_comm]) htan
    simpa using H
  let f := fun u => Real.tan (min u (U-u))
  have hleft (u : ℝ) (hu : u ∈ Icc (0:ℝ) (U/2)) : f u = Real.tan u := by
    simp [f,min_eq_left (by linarith [hu.2] : u ≤ U-u)]
  have hright (u : ℝ) (hu : u ∈ Icc (U/2) U) : f u = Real.tan (U-u) := by
    simp [f,min_eq_right (by linarith [hu.1] : U-u ≤ u)]
  have hfi : ContinuousOn f (Icc (0:ℝ) U) := by
    apply Real.continuousOn_tan.comp ((continuous_id.min (continuous_const.sub continuous_id)).continuousOn)
    intro x hx
    apply hc
    change min x (U-x) ∈ Icc (0:ℝ) (U/2)
    refine ⟨le_min hx.1 (by linarith [hx.2]),?_⟩
    rcases le_total x (U-x) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hi1 : IntervalIntegrable f volume 0 (U/2) := (hfi.mono (Icc_subset_Icc_right hmu)).intervalIntegrable_of_Icc hm
  have hi2 : IntervalIntegrable f volume (U/2) U := (hfi.mono (Icc_subset_Icc_left hm)).intervalIntegrable_of_Icc hmu
  change (∫ u in (0:ℝ)..U,f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  rw [intervalIntegral.integral_congr (fun u hu => hleft u (by rwa [uIcc_of_le hm] at hu))]
  rw [intervalIntegral.integral_congr (fun u hu => hright u (by rwa [uIcc_of_le hmu] at hu))]
  rw [intervalIntegral.integral_comp_sub_left, sub_self, show U-U/2 = U/2 by ring, hlog]
  ring

end Vienna16
