module

public import Vienna16.RateIntervalHigh

@[expose] public section
namespace Vienna16

theorem familyTrig_ge_one {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi/4)) :
    1 ≤ Real.cos t + Real.sin t := by
  have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [ht.1, Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  nlinarith [Real.cos_sq_add_sin_sq t, mul_nonneg hc hs]

theorem familyLog_quadratic_lower {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi/4)) :
    t - t^2 ≤ familyLog t := by
  let q (x : ℝ) := familyLog x - x + x^2
  have hd (x : ℝ) (hx : x ∈ Set.Icc 0 (Real.pi/4)) :
      HasDerivAt q (2*x - 2*Real.sin x/(Real.cos x+Real.sin x)) x := by
    have hpos := zero_lt_one.trans_le (familyTrig_ge_one hx)
    have hl := (Real.hasDerivAt_log hpos.ne').comp x
      ((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x))
    have hp := (hasDerivAt_id x).pow 2
    have hh := (hl.sub (hasDerivAt_id x)).add hp
    have hEq : (Real.cos x + Real.sin x)⁻¹ * (-Real.sin x + Real.cos x) -
        1 + ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 =
        2*x - 2*Real.sin x/(Real.cos x+Real.sin x) := by
      norm_num
      field_simp
      ring
    have hfun : (Real.log ∘ (Real.cos + Real.sin) - id + id ^ 2) = q := by
      funext y
      rfl
    rw [← hfun]
    simpa only [id_eq, hEq] using hh
  have hmono : MonotoneOn q (Set.Icc 0 (Real.pi/4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxx := interior_subset hx
      rw [(hd x hxx).deriv]
      have hden := familyTrig_ge_one hxx
      have hpos := zero_lt_one.trans_le hden
      have hle : 2*Real.sin x/(Real.cos x+Real.sin x) ≤ 2*x := by
        apply (div_le_iff₀ hpos).2
        have hh := Real.sin_le hxx.1
        nlinarith [mul_nonneg hxx.1 (sub_nonneg.mpr hden)]
      exact sub_nonneg.mpr hle
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi/4) := ⟨le_rfl,by positivity⟩
  have hn := hmono h0 ht ht.1
  change q 0 ≤ q t at hn
  simp [q, familyLog] at hn ⊢
  linarith

/-- High-rate half of the fixed-register separation, with explicit additive
loss one and exactly m = ceil(c^2) qubits. -/
theorem exists_fixed_register_high_rate {c : ℝ} (hc : 8 ≤ c) :
    ∃ v : State (Nat.ceil (c^2)), energy v = 1 ∧ prepCost v = c ∧
      c - 1 ≤ stateCopyRate v := by
  let m := Nat.ceil (c^2)
  have hm : c^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hc0 : 0 < c := by linarith
  have hm0 : 0 < (m : ℝ) := (sq_pos_of_pos hc0).trans_le hm
  let u := 2*c/m
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have huπ : u ≤ Real.pi/4 := by
    apply (div_le_iff₀ hm0).2
    have hquad : 8*c ≤ (m : ℝ) := by nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hc)]
    have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hm0.le]
  have hcut : (m : ℝ)*u = 2*c := by dsimp [u]; field_simp
  have hcui : (m : ℝ)*u^2 ≤ 4 := by
    dsimp [u]
    rw [div_pow]
    have he : (m : ℝ) * ((2*c)^2 / (m : ℝ)^2) = (2*c)^2/(m : ℝ) := by
      field_simp
    rw [he]
    apply (div_le_iff₀ hm0).2
    nlinarith
  have htop : c < familyCost m u := by
    have hh := mul_le_mul_of_nonneg_left (familyLog_quadratic_lower ⟨hu0,huπ⟩) hm0.le
    rw [mul_sub, hcut] at hh
    have hb := (prepCost_productFamily_bounds m hu0 huπ).1
    change (m : ℝ) * familyLog u ≤ familyCost m u at hb
    linarith
  have hzero : familyCost m 0 = 0 := by rw [familyCost, angleProduct_zero, zeroKet_prepCost]
  obtain ⟨t,ht,htc⟩ := intermediate_value_Icc hu0 (familyCost_continuous m).continuousOn
    (⟨hzero.symm ▸ hc0.le, htop.le⟩ : c ∈ Set.Icc (familyCost m 0) (familyCost m u))
  let v := angleProduct (fun _ : Fin m => t)
  have hv : energy v = 1 := energy_productFamily _ _
  have htπ := ht.2.trans huπ
  have hcost : prepCost v = c := htc
  have htlo : c/m ≤ t := by
    have hb := productFamily_cost_upper m t ht.1
    change prepCost v ≤ _ at hb
    rw [hcost] at hb
    exact (div_le_iff₀ hm0).2 (by linarith)
  have htm : c/m ∈ Set.Icc 0 (Real.pi/4) :=
    ⟨div_nonneg hc0.le hm0.le, htlo.trans htπ⟩
  have hquad := familyLog_quadratic_lower htm
  have hmon := familyLog_mono htm ⟨ht.1,htπ⟩ htlo
  have hsum : (m : ℝ) * (c/m - (c/m)^2) ≥ c - 1 := by
    have he : (m : ℝ) * (c/m - (c/m)^2) = c - c^2/m := by field_simp
    rw [he]
    have hh := (div_le_one hm0).2 hm
    linarith
  refine ⟨v,hv,hcost,?_⟩
  have hlog : Real.log (amplitudeOne v) = (m : ℝ) * familyLog t := by
    change Real.log (amplitudeOne (angleProduct (fun _ : Fin m => t))) = _
    rw [amplitudeOne_productFamily, familyLog, ← Real.log_pow]
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,Real.pi_pos],
      by linarith [Real.pi_pos]⟩), abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [Real.pi_pos]))]
  have hr := (state_copy_rate_limit v hv).2.1
  rw [hlog] at hr
  exact hsum.trans ((mul_le_mul_of_nonneg_left (hquad.trans hmon) hm0.le).trans hr)

end Vienna16


