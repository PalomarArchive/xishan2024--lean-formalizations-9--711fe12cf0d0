module

public import Vienna16.UpperEnvelope
public import Vienna16.RateContinuity
public import Vienna16.RefinedCost
public import Vienna16.SquareConditional

@[expose] public section
namespace Vienna16
open Filter Topology

noncomputable def registerFamily (h : ℕ) (t u : ℝ) : State (1+h) :=
  tensor (angleProduct (fun _ : Fin 1 => t)) (angleProduct (fun _ : Fin h => u/h))

theorem norm_registerFamily (h : ℕ) (t u : ℝ) :
    energy (registerFamily h t u) = 1 := by
  simp [registerFamily, energy_tensor, energy_productFamily]

theorem continuous_productFamily (h : ℕ) :
    Continuous (fun t : ℝ => angleProduct (fun _ : Fin h => t)) := by
  apply continuous_pi
  intro b
  unfold angleProduct bitAmplitude
  apply continuous_finsetProd
  intro i _
  cases b i
  · exact Complex.continuous_ofReal.comp Real.continuous_cos
  · exact Complex.continuous_ofReal.comp Real.continuous_sin

theorem continuous_registerFamily (h : ℕ) :
    Continuous (fun p : ℝ × ℝ => registerFamily h p.1 p.2) := by
  apply continuous_pi
  intro b
  change Continuous (fun p : ℝ × ℝ =>
    angleProduct (fun _ : Fin 1 => p.1) (splitBits 1 h b).1 *
    angleProduct (fun _ : Fin h => p.2/h) (splitBits 1 h b).2)
  apply Continuous.mul
  · exact (continuous_apply (splitBits 1 h b).1).comp ((continuous_productFamily 1).comp continuous_fst)
  · exact (continuous_apply (splitBits 1 h b).2).comp ((continuous_productFamily h).comp (continuous_snd.div_const _))

theorem productFamily_cost_upper (h : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    prepCost (angleProduct (fun _ : Fin h => t)) ≤ h*t := by
  have hh := prepCost_productFamily_lipschitz h 0 t
  rw [angleProduct_zero, zeroKet_prepCost, sub_zero, sub_zero, abs_of_nonneg ht] at hh
  exact (le_abs_self _).trans hh

theorem registerFamily_cost_upper (h : ℕ) (t u : ℝ) (hh : 0 < (h : ℝ))
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    prepCost (registerFamily h t u) ≤ t+u := by
  apply (prepCost_tensor_le
    (reachable_cost_nonempty _ (energy_productFamily 1 t))
    (reachable_cost_nonempty _ (energy_productFamily h (u/h)))).trans
  have hH := productFamily_cost_upper 1 t ht
  have hT := productFamily_cost_upper h (u/h) (div_nonneg hu hh.le)
  rw [mul_div_cancel₀ _ hh.ne'] at hT
  push_cast at hH
  linarith

theorem registerFamily_log_ge (h : ℕ) (t u : ℝ) (hu : 0 ≤ u) (huπ : u/h ≤ Real.pi/4) :
    (h : ℝ) * familyLog (u/h) ≤ Real.log (amplitudeOne (registerFamily h t u)) := by
  let head := angleProduct (fun _ : Fin 1 => t)
  let tail := angleProduct (fun _ : Fin h => u/h)
  have hH : 1 ≤ amplitudeOne head := amplitudeOne_ge_one _ (energy_productFamily _ _)
  have hT : 1 ≤ amplitudeOne tail := amplitudeOne_ge_one _ (energy_productFamily _ _)
  have hT0 := zero_lt_one.trans_le hT
  rw [registerFamily, amplitudeOne_tensor]
  change _ ≤ Real.log (amplitudeOne head * amplitudeOne tail)
  have hg : Real.log (amplitudeOne tail) ≤ Real.log (amplitudeOne head * amplitudeOne tail) :=
    Real.log_le_log hT0 (by nlinarith [mul_nonneg (sub_nonneg.mpr hH) hT0.le])
  refine le_trans ?_ hg
  have hnorm : amplitudeOne tail = (Real.cos (u/h) + Real.sin (u/h))^h := by
    unfold tail
    rw [amplitudeOne_productFamily,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [div_nonneg hu (Nat.cast_nonneg h), Real.pi_pos],
        by linarith [Real.pi_pos]⟩),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hu (Nat.cast_nonneg h))
        (by linarith [Real.pi_pos]))]
  rw [hnorm, Real.log_pow, familyLog]

theorem angleProduct_one_piDivTwo :
    angleProduct (fun _ : Fin 1 => Real.pi/2) = basis (fun _ => true) := by
  ext b
  rw [angleProduct, Fin.prod_univ_one]
  have he : ((fun _ : Fin 1 => true) = b) ↔ b 0 = true := by
    constructor
    · intro h; exact (congrFun h 0).symm
    · intro h; funext i; fin_cases i; exact h.symm
  cases hb : b 0 <;> simp [basis, he, hb, bitAmplitude, Real.sin_pi_div_two, Real.cos_pi_div_two]

theorem stateCopyRate_basis_zero {m : ℕ} (b : Bits m) : stateCopyRate (basis b) = 0 := by
  have h₀ := (state_copy_rate_limit (basis b) (energy_basis _)).1
  have h₁ : Tendsto (fun n : ℕ => prepCost (copies (basis b) n) / (n : ℝ)) atTop (𝓝 0) := by
    by_cases h : b = fun _ => false
    · subst b
      change Tendsto (fun n : ℕ => prepCost (copies (zeroKet m) n) / (n : ℝ)) atTop (𝓝 0)
      simp only [zero_copies_cost, zero_div]
      exact tendsto_const_nhds
    · apply (tendsto_const_div_atTop_nhds_zero_nat (Real.pi/2)).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [nonzero_basis_copies_prepCost b h hn]
  exact tendsto_nhds_unique h₀ h₁

theorem registerFamily_left_rate_upper (h : ℕ) (u : ℝ) (hh : 0 < (h:ℝ)) (hu : 0 ≤ u) :
    stateCopyRate (registerFamily h (Real.pi/2) u) ≤ u := by
  obtain ⟨c, hrun, hc⟩ := exists_productFamily_transport h 0 (u/h)
  rw [angleProduct_zero] at hrun
  let b := (splitBits 1 h).symm ((fun _ => true),(fun _ => false))
  have hb : tensor (basis (fun _ : Fin 1 => true)) (zeroKet h) = basis b := tensor_basis _ _
  have hcon : run (rightCircuit (m := 1) c) (basis b) = registerFamily h (Real.pi/2) u := by
    rw [← hb, run_right_tensor, hrun, registerFamily, angleProduct_one_piDivTwo]
  have ha := abs_stateCopyRate_run_sub_le (basis b) (energy_basis _) (rightCircuit (m := 1) c)
  rw [hcon, stateCopyRate_basis_zero, sub_zero, circuitCost_right, hc, sub_zero,
    abs_of_nonneg (div_nonneg hu hh.le), mul_div_cancel₀ _ hh.ne'] at ha
  exact (le_abs_self _).trans ha

theorem registerFamily_left_zero_overlap (h : ℕ) (u : ℝ) :
    registerFamily h (Real.pi/2) u (fun _ => false) = 0 := by
  rw [registerFamily, angleProduct_one_piDivTwo, tensor]
  have hne : (fun _ : Fin 1 => true) ≠ (splitBits 1 h (fun _ => false)).1 := by
    intro he
    have hc := congrFun he 0
    exact Bool.noConfusion hc
  simp [basis, hne]

theorem registerFamily_left_log_eq (h : ℕ) (u : ℝ) (hu : 0 ≤ u) (huπ : u/h ≤ Real.pi/4) :
    Real.log (amplitudeOne (registerFamily h (Real.pi/2) u)) =
      (h : ℝ) * familyLog (u/h) := by
  rw [registerFamily, amplitudeOne_tensor, angleProduct_one_piDivTwo, amplitudeOne_basis, one_mul,
    amplitudeOne_productFamily, familyLog]
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [div_nonneg hu (Nat.cast_nonneg h), Real.pi_pos],
        by linarith [Real.pi_pos]⟩),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hu (Nat.cast_nonneg h))
        (by linarith [Real.pi_pos])), Real.log_pow]

noncomputable def highIntervalFloor (c : ℝ) : ℝ :=
  Real.log (1 + Real.exp c - Real.exp (Real.pi/2))

/-- For c at least pi/2 all interior rates above the exact floor in the paper
are attained at cost exactly c on every sufficiently large register. -/
theorem rate_interval_high_cost {c x : ℝ} (hcπ : Real.pi / 2 ≤ c)
    (hx : highIntervalFloor c < x) (hxc : x < c) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∃ v : State (1+h), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x := by
  have hc : 0 < c := (by positivity : 0 < Real.pi / 2).trans_le hcπ
  have hM1 : 1 ≤ 1 + Real.exp c - Real.exp (Real.pi/2) := by linarith [Real.exp_le_exp.mpr hcπ]
  have ha0 : 0 ≤ highIntervalFloor c := Real.log_nonneg hM1
  have hx0 : 0 < x := ha0.trans_lt hx
  let k := (1 + max (1/2 : ℝ) (max (x/c) (highIntervalFloor c/x)))/2
  have hmax : max (1/2 : ℝ) (max (x/c) (highIntervalFloor c/x)) < 1 :=
    max_lt (by norm_num)
      (max_lt ((div_lt_one hc).2 hxc) ((div_lt_one hx0).2 hx))
  have hkL : max (1/2 : ℝ) (max (x/c) (highIntervalFloor c/x)) < k := by dsimp [k]; linarith
  have hkl : 1/2 < k := (le_max_left _ _).trans_lt hkL
  have hk0 : 0 < k := (by norm_num : (0 : ℝ) < 1/2).trans hkl
  have hk : k < 1 := by dsimp [k]; linarith
  have hkx : x < k*c := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans
    (le_max_right (1/2 : ℝ) _ ) |>.trans_lt hkL)
  have hka : highIntervalFloor c < k*x := (div_lt_iff₀ hx0).mp ((le_max_right _ _).trans
    (le_max_right (1/2 : ℝ) _ ) |>.trans_lt hkL)
  obtain ⟨δ,hδ,hsmall⟩ := familyLog_small hk
  obtain ⟨H,hH⟩ := exists_nat_gt (max (2*c/δ) (8*c/Real.pi))
  refine ⟨H, fun h hh => ?_⟩
  have hhR : (H : ℝ) ≤ h := by exact_mod_cast hh
  have hhδ := (lt_of_le_of_lt (le_max_left (2*c/δ) (8*c/Real.pi)) hH).trans_le hhR
  have hhπ := (lt_of_le_of_lt (le_max_right (2*c/δ) (8*c/Real.pi)) hH).trans_le hhR
  have hh0 : 0 < (h : ℝ) := (by positivity : 0 < 2*c/δ).trans hhδ
  have hscaleδ : 2*c/h < δ := by
    apply (div_lt_iff₀ hh0).2
    simpa only [mul_comm δ] using (div_lt_iff₀ hδ).mp hhδ
  have hscaleπ : 2*c/h ≤ Real.pi/4 := by
    apply (div_le_iff₀ hh0).2
    linarith [(div_lt_iff₀ Real.pi_pos).mp hhπ]
  have hSlope (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 2*c) :
      k*u < (h : ℝ) * familyLog (u/h) := by
    have hpos := div_pos hu0 hh0
    have ht := (div_le_div_iff_of_pos_right hh0).2 hu
    have hs := mul_lt_mul_of_pos_left (hsmall (u/h) ⟨hpos, ht.trans_lt hscaleδ⟩) hh0
    rwa [mul_left_comm (h : ℝ) k, mul_div_cancel₀ _ hh0.ne'] at hs
  let θ (p : ℝ × ℝ) := (1-p.1) * min (2*p.2) 1 * (Real.pi/2)
  let u (p : ℝ × ℝ) := 2*c * max (2*p.2-1) 0
  let v (p : ℝ × ℝ) := registerFamily h (θ p) (u p)
  let F (p : ℝ × ℝ) := prepCost (v p) - c
  let B (p : ℝ × ℝ) := stateCopyRate (v p) - x
  have hv (p) : energy (v p) = 1 := norm_registerFamily _ _ _
  let vv (p : ℝ × ℝ) : NormOneState (1+h) := ⟨v p,hv p⟩
  have hθc : Continuous θ :=
    (((continuous_const.sub continuous_fst).mul
      ((continuous_const.mul continuous_snd).min continuous_const)).mul continuous_const)
  have huc : Continuous u :=
    continuous_const.mul (((continuous_const.mul continuous_snd).sub continuous_const).max continuous_const)
  have hvc : Continuous vv :=
    ((continuous_registerFamily h).comp (hθc.prodMk huc)).subtype_mk hv
  have hFc : Continuous F := (continuous_prepCost_normOneState.comp hvc).sub continuous_const
  have hBc : Continuous B := (continuous_copyRate_normOneState.comp hvc).sub continuous_const
  have huR (a b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ u (a,b) ∧ u (a,b) ≤ 2*c := by
    dsimp [u]
    have hh' : max (2*b-1) 0 ≤ 1 := max_le (by linarith [hb.2]) zero_le_one
    exact ⟨mul_nonneg (by positivity) (le_max_right _ _), by
      simpa using mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2*c by positivity)⟩
  have huπR (a b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) : u (a,b)/h ≤ Real.pi/4 :=
    ((div_le_div_iff_of_pos_right hh0).2 (huR a b hb).2).trans hscaleπ
  have hbottom (a : ℝ) (_ : a ∈ Set.Icc (0 : ℝ) 1) : F (a,0) < 0 := by
    dsimp [F, v, θ, u]
    simp only [mul_zero, min_eq_left zero_le_one, zero_mul, zero_sub]
    rw [show max (-(1 : ℝ)) 0 = 0 by norm_num, mul_zero]
    have hh' : registerFamily h 0 0 = zeroKet (1+h) := by
      simp [registerFamily, angleProduct_zero]
    rw [hh', zeroKet_prepCost]
    linarith
  have htop (a : ℝ) (_ : a ∈ Set.Icc (0 : ℝ) 1) : 0 < F (a,1) := by
    have hu1 : u (a,1) = 2*c := by norm_num [u]
    have hv' := registerFamily_log_ge h (θ (a,1)) (u (a,1))
      (by rw [hu1]; positivity) (by rw [hu1]; exact hscaleπ)
    have hlw := (state_copy_rate_limit (v (a,1)) (hv (a,1))).2
    have hlarge := hSlope (2*c) (by positivity) le_rfl
    have hkc : c < k*(2*c) := by nlinarith [mul_pos (sub_pos.mpr hkl) hc]
    dsimp [F]
    have hv'' : (h : ℝ) * familyLog (2*c/h) ≤ Real.log (amplitudeOne (v (a,1))) := by
      change _ ≤ Real.log (amplitudeOne (registerFamily h (θ (a,1)) (u (a,1))))
      rw [← hu1]
      exact hv'
    exact sub_pos.mpr (hkc.trans (hlarge.trans_le (hv''.trans (hlw.1.trans hlw.2))))
  have hright (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hcEq : F (1,r) = 0) : 0 < B (1,r) := by
    have hθ1 : θ (1,r) = 0 := by simp [θ]
    have hz : prepCost (v (1,r)) = c := sub_eq_zero.mp hcEq
    have hcost := registerFamily_cost_upper h (θ (1,r)) (u (1,r)) hh0
      (by rw [hθ1]) (huR 1 r hr).1
    change prepCost (v (1,r)) ≤ θ (1,r) + u (1,r) at hcost
    rw [hz, hθ1, zero_add] at hcost
    have hcv : c ≤ u (1,r) := hcost
    have hv' := registerFamily_log_ge h (θ (1,r)) (u (1,r))
      (huR 1 r hr).1 (huπR 1 r hr)
    have hlow := hSlope (u (1,r)) (hc.trans_le hcv) (huR 1 r hr).2
    exact sub_pos.mpr (hkx.trans_le ((mul_le_mul_of_nonneg_left hcv hk0.le).trans
      (hlow.le.trans (hv'.trans (state_copy_rate_limit _ (hv (1,r))).2.1))))
  have hleft (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hcEq : F (0,r) = 0) : B (0,r) < 0 := by
    have hz : prepCost (v (0,r)) = c := sub_eq_zero.mp hcEq
    have hr2 : 1 ≤ 2*r := by
      by_contra! hr2
      have hu0 : u (0,r) = 0 := by
        simp [u, max_eq_right (by linarith : 2*r-1 ≤ 0)]
      have ht' : θ (0,r) = 2*r*(Real.pi/2) := by simp [θ, min_eq_left hr2.le]
      have ht0 : 0 ≤ θ (0,r) := by rw [ht']; exact mul_nonneg (by linarith [hr.1]) (by positivity)
      have hvbound := registerFamily_cost_upper h (θ (0,r)) (u (0,r)) hh0 ht0 (huR 0 r hr).1
      change prepCost (v (0,r)) ≤ _ at hvbound
      rw [hz, hu0, ht', add_zero] at hvbound
      have hlt : 2*r*(Real.pi/2) < Real.pi/2 := by nlinarith [Real.pi_pos]
      exact (not_lt_of_ge (hvbound.trans' hcπ)) hlt
    have hθ0 : θ (0,r) = Real.pi/2 := by simp [θ, min_eq_right hr2]
    have hL := amplitudeOne_le_exp_cost_of_zero_overlap (v (0,r)) (hv (0,r))
      (by rw [show v (0,r) = registerFamily h (θ (0,r)) (u (0,r)) from rfl, hθ0]; exact registerFamily_left_zero_overlap _ _)
    rw [hz] at hL
    have hlog := Real.log_le_log (zero_lt_one.trans_le (amplitudeOne_ge_one _ (hv (0,r)))) hL
    have hlog' : (h : ℝ) * familyLog (u (0,r)/h) ≤ highIntervalFloor c := by
      rw [show v (0,r) = registerFamily h (θ (0,r)) (u (0,r)) from rfl, hθ0,
        registerFamily_left_log_eq h (u (0,r)) (huR 0 r hr).1 (huπR 0 r hr)] at hlog
      exact hlog
    have huLt : u (0,r) < x := by
      by_contra! hu_ge
      have hcontr := hSlope (u (0,r)) (hx0.trans_le hu_ge) (huR 0 r hr).2
      have hkk := mul_le_mul_of_nonneg_left hu_ge hk0.le
      linarith
    have hrate := registerFamily_left_rate_upper h (u (0,r)) hh0 (huR 0 r hr).1
    change stateCopyRate (v (0,r)) - x < 0
    rw [show v (0,r) = registerFamily h (θ (0,r)) (u (0,r)) from rfl, hθ0]
    exact sub_neg.mpr (hrate.trans_lt huLt)
  obtain ⟨p, _, hFp, hBp⟩ := square_intermediate_value_conditional F B hFc hBc hbottom htop hleft hright
  exact ⟨v p,hv p,sub_eq_zero.mp hFp,sub_eq_zero.mp hBp⟩

end Vienna16

#print axioms Vienna16.registerFamily_cost_upper
#print axioms Vienna16.registerFamily_left_rate_upper

#print axioms Vienna16.rate_interval_high_cost

