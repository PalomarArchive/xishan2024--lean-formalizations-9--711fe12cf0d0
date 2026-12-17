module
public import Vienna16.CalibrationTrigZeros

@[expose] public section
namespace Vienna16
open Set Filter
open scoped Topology

def CalibTrig (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ t, f t = a*Real.cos (2*t)+b*Real.sin (2*t)+c

theorem CalibTrig.add {f g : ℝ → ℝ} (hf : CalibTrig f) (hg : CalibTrig g) :
    CalibTrig (fun t => f t + g t) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,f,H⟩ := hg
  exact ⟨a+d,b+e,c+f,fun t => by simp only [h,H]; ring⟩

theorem CalibTrig.sub {f g : ℝ → ℝ} (hf : CalibTrig f) (hg : CalibTrig g) :
    CalibTrig (fun t => f t - g t) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,f,H⟩ := hg
  exact ⟨a-d,b-e,c-f,fun t => by simp only [h,H]; ring⟩

theorem CalibTrig.continuous {f : ℝ → ℝ} (hf : CalibTrig f) : Continuous f := by
  obtain ⟨a,b,c,h⟩ := hf
  simp_rw [funext h]
  fun_prop

theorem CalibTrig.zeros {f : ℝ → ℝ} (hf : CalibTrig f) (a b : ℝ) :
    (∀ t, f t = 0) ∨ {t ∈ Icc a b | f t = 0}.Finite := by
  obtain ⟨x,y,z,h⟩ := hf
  simpa only [h] using affine_trig_identically_zero_or_finite a b x y z

theorem local_sign_of_nonzero_or_identically_zero (f : ℝ → ℝ) (t : ℝ)
    (hf : ContinuousAt f t) (h : f t ≠ 0 ∨ (∀ u, f u = 0)) :
    (∀ᶠ u in nhds t, 0 ≤ f u) ∨ (∀ᶠ u in nhds t, f u ≤ 0) := by
  rcases h with hn | hz
  · rcases lt_or_gt_of_ne hn with h'|h'
    · right
      exact (hf.eventually (gt_mem_nhds h')).mono (fun u hu => hu.le)
    · left
      exact (hf.eventually (lt_mem_nhds h')).mono (fun u hu => hu.le)
  · exact Or.inl (Filter.Eventually.of_forall (fun u => (hz u).symm ▸ le_rfl))

theorem CalibTrig.exceptionalSet {f : ℝ → ℝ} (hf : CalibTrig f) (a b : ℝ) :
    ∃ bad : Finset ℝ, ∀ t ∈ Icc a b, t ∉ bad →
      (∀ᶠ u in nhds t, 0 ≤ f u) ∨ (∀ᶠ u in nhds t, f u ≤ 0) := by
  classical
  rcases hf.zeros a b with h | h
  · exact ⟨∅,fun t _ _ => local_sign_of_nonzero_or_identically_zero f t hf.continuous.continuousAt
      (Or.inr h)⟩
  · refine ⟨h.toFinset,fun t ht hb => local_sign_of_nonzero_or_identically_zero f t
      hf.continuous.continuousAt (Or.inl ?_)⟩
    intro hz
    exact hb (h.mem_toFinset.mpr ⟨ht,hz⟩)

/-- If the four affine trig comparators have stable signs, sorting the
horizontal magnitudes is locally a fixed signed coordinate permutation.
This also handles comparator functions which vanish identically. -/
theorem sorted_abs_local {x y : ℝ → ℝ} {t : ℝ}
    (hx : (∀ᶠ u in nhds t, 0 ≤ x u) ∨ (∀ᶠ u in nhds t, x u ≤ 0))
    (hy : (∀ᶠ u in nhds t, 0 ≤ y u) ∨ (∀ᶠ u in nhds t, y u ≤ 0))
    (ha : (∀ᶠ u in nhds t, 0 ≤ x u + y u) ∨ (∀ᶠ u in nhds t, x u + y u ≤ 0))
    (hs : (∀ᶠ u in nhds t, 0 ≤ x u - y u) ∨ (∀ᶠ u in nhds t, x u - y u ≤ 0)) :
    ∃ (swap : Bool) (sx sy : ℝ), (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
      ∀ᶠ u in nhds t,
        max |x u| |y u| = (if swap then sy * y u else sx * x u) ∧
        min |x u| |y u| = (if swap then sx * x u else sy * y u) := by
  rcases hx with hx|hx
  · rcases hy with hy|hy
    · rcases hs with hs|hs
      · refine ⟨false,1,1,Or.inl rfl,Or.inl rfl,?_⟩
        filter_upwards [hx,hy,hs] with u hu hv h
        simp [abs_of_nonneg hu,abs_of_nonneg hv,max_eq_left (sub_nonneg.mp h),min_eq_right (sub_nonneg.mp h)]
      · refine ⟨true,1,1,Or.inl rfl,Or.inl rfl,?_⟩
        filter_upwards [hx,hy,hs] with u hu hv h
        simp [abs_of_nonneg hu,abs_of_nonneg hv,max_eq_right (sub_nonpos.mp h),min_eq_left (sub_nonpos.mp h)]
    · rcases ha with ha|ha
      · refine ⟨false,1,-1,Or.inl rfl,Or.inr rfl,?_⟩
        filter_upwards [hx,hy,ha] with u hu hv h
        simp [abs_of_nonneg hu,abs_of_nonpos hv,max_eq_left (by linarith : -y u ≤ x u),
          min_eq_right (by linarith : -y u ≤ x u)]
      · refine ⟨true,1,-1,Or.inl rfl,Or.inr rfl,?_⟩
        filter_upwards [hx,hy,ha] with u hu hv h
        simp [abs_of_nonneg hu,abs_of_nonpos hv,max_eq_right (by linarith : x u ≤ -y u),
          min_eq_left (by linarith : x u ≤ -y u)]
  · rcases hy with hy|hy
    · rcases ha with ha|ha
      · refine ⟨true,-1,1,Or.inr rfl,Or.inl rfl,?_⟩
        filter_upwards [hx,hy,ha] with u hu hv h
        simp [abs_of_nonpos hu,abs_of_nonneg hv,max_eq_right (by linarith : -x u ≤ y u),
          min_eq_left (by linarith : -x u ≤ y u)]
      · refine ⟨false,-1,1,Or.inr rfl,Or.inl rfl,?_⟩
        filter_upwards [hx,hy,ha] with u hu hv h
        simp [abs_of_nonpos hu,abs_of_nonneg hv,max_eq_left (by linarith : y u ≤ -x u),
          min_eq_right (by linarith : y u ≤ -x u)]
    · rcases hs with hs|hs
      · refine ⟨true,-1,-1,Or.inr rfl,Or.inr rfl,?_⟩
        filter_upwards [hx,hy,hs] with u hu hv h
        simp [abs_of_nonpos hu,abs_of_nonpos hv,max_eq_right (by linarith : -x u ≤ -y u),
          min_eq_left (by linarith : -x u ≤ -y u)]
      · refine ⟨false,-1,-1,Or.inr rfl,Or.inr rfl,?_⟩
        filter_upwards [hx,hy,hs] with u hu hv h
        simp [abs_of_nonpos hu,abs_of_nonpos hv,max_eq_left (by linarith : -y u ≤ -x u),
          min_eq_right (by linarith : -y u ≤ -x u)]

end Vienna16
