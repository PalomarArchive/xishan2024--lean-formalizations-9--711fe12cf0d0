module

public import Vienna16.RateIntervalHigh
public import Vienna16.WireRelabel

@[expose] public section
namespace Vienna16

noncomputable def diagonalHead (t : ℝ) : State 1 :=
  run (coordinatePhaseCircuit (fun _ => true) (Real.pi/4)) (angleProduct (fun _ : Fin 1 => t))

theorem diagonalHead_apply (t : ℝ) (b : Bits 1) :
    diagonalHead t b = if b = (fun _ => true) then
      Complex.exp (((Real.pi/4 : ℝ) : ℂ) * Complex.I) * angleProduct (fun _ : Fin 1 => t) b
      else angleProduct (fun _ : Fin 1 => t) b :=
  coordinatePhaseCircuit_apply _ _ _ _

theorem norm_diagonalHead (t : ℝ) : energy (diagonalHead t) = 1 := by
  rw [diagonalHead, energy_run, energy_productFamily]

theorem continuous_diagonalHead : Continuous diagonalHead := by
  apply continuous_pi
  intro b
  classical
  by_cases hb : b = (fun _ => true)
  · simp only [diagonalHead_apply, ite_eq_left hb]
    exact continuous_const.mul ((continuous_apply b).comp (continuous_productFamily 1))
  · simp only [diagonalHead_apply, ite_eq_right hb]
    exact (continuous_apply b).comp (continuous_productFamily 1)

theorem diagonalHead_zero : diagonalHead 0 = zeroKet 1 := by
  classical
  ext b
  rw [diagonalHead_apply, angleProduct_zero]
  by_cases hb : b = (fun _ => true)
  · subst b
    have hh : (fun _ : Fin 1 => false) ≠ fun _ => true := by
      intro h
      exact Bool.noConfusion (congrFun h 0)
    simp [zeroKet, basis, hh]
  · exact ite_eq_right hb

theorem norm_diagonal_phase : ‖Complex.exp (((Real.pi/4 : ℝ) : ℂ)*Complex.I)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

theorem diagonalHead_top_sameRay : sameRay (diagonalHead (Real.pi/2)) (basis (fun _ => true)) := by
  classical
  refine ⟨_, norm_diagonal_phase, ?_⟩
  intro b
  rw [diagonalHead_apply, angleProduct_one_piDivTwo]
  by_cases hb : b = (fun _ => true)
  · exact ite_eq_left hb
  · simp [hb, basis, Ne.symm hb]

theorem diagonalHead_top_cost : prepCost (diagonalHead (Real.pi/2)) = Real.pi/2 := by
  rw [prepCost_sameRay diagonalHead_top_sameRay]
  apply nonzero_basis_prepCost
  intro h
  exact Bool.noConfusion (congrFun h 0)

theorem diagonalHead_top_orthogonal : diagonalHead (Real.pi/2) (fun _ => false) = 0 := by
  obtain ⟨z, _, hz⟩ := diagonalHead_top_sameRay
  rw [hz]
  have ha : (fun _ : Fin 1 => true) ≠ fun _ => false := by
    intro h
    exact Bool.noConfusion (congrFun h 0)
  simp [basis, ha]

theorem continuous_diagonalCost : Continuous (fun t : ℝ => prepCost (diagonalHead t)) := by
  exact continuous_prepCost_normOneState.comp (continuous_diagonalHead.subtype_mk norm_diagonalHead)

theorem continuous_tensor_head_self (a : ℕ) (f : ℝ → State a) (hf : Continuous f) :
    Continuous (fun t : ℝ => tensor (f t) (f t)) := by
  apply continuous_pi
  intro b
  exact ((continuous_apply (splitBits a a b).1).comp hf).mul
    ((continuous_apply (splitBits a a b).2).comp hf)

theorem continuous_diagonalTwoCost : Continuous (fun t : ℝ => prepCost (copies (diagonalHead t) 2)) := by
  simp only [prepCost_copies_two_eq]
  exact continuous_prepCost_normOneState.comp
    ((continuous_tensor_head_self 1 diagonalHead continuous_diagonalHead).subtype_mk
      (fun t => by rw [energy_tensor, norm_diagonalHead, mul_one]))

def diagonalCostLevel (c : ℝ) : Set ℝ :=
  Set.Icc 0 (Real.pi/2) ∩ (fun t => prepCost (diagonalHead t)) ⁻¹' {c}

theorem compact_diagonalCostLevel (c : ℝ) : IsCompact (diagonalCostLevel c) :=
  isCompact_Icc.inter_right (isClosed_singleton.preimage continuous_diagonalCost)

theorem nonempty_diagonalCostLevel {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi/2) :
    (diagonalCostLevel c).Nonempty := by
  have hmem : c ∈ Set.Icc (prepCost (diagonalHead 0)) (prepCost (diagonalHead (Real.pi/2))) := by
    rw [diagonalHead_zero, zeroKet_prepCost, diagonalHead_top_cost]
    exact ⟨hc.le,hcπ.le⟩
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by positivity : 0 ≤ Real.pi/2)
    continuous_diagonalCost.continuousOn hmem
  exact ⟨t,ht,hte⟩

theorem rate_le_two_cost {m : ℕ} (v : State m) (hv : energy v = 1) :
    stateCopyRate v ≤ prepCost (copies v 2) / 2 := by
  unfold stateCopyRate copyRate
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro a ⟨n,hn,rfl⟩
    have hl := (copyCost_bounds v hv n).1
    exact div_nonneg ((mul_nonneg (Nat.cast_nonneg n)
      (Real.log_nonneg (amplitudeOne_ge_one v hv))).trans hl) (Nat.cast_nonneg n)
  · exact ⟨2, by norm_num, by norm_num⟩

/-- Continuous maximum of half the two-copy cost along the level set.
The strict-saving premise is precisely the cited diagonal special case of
Zhu et al.'s two-copy theorem, not assumed as a new axiom. -/
theorem exists_diagonal_interval_floor {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi/2)
    (hshortcut : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi/2),
      prepCost (copies (diagonalHead t) 2) < 2 * prepCost (diagonalHead t)) :
    ∃ a : ℝ, 0 ≤ a ∧ a < c ∧
      ∀ t ∈ diagonalCostLevel c, prepCost (copies (diagonalHead t) 2) / 2 ≤ a := by
  obtain ⟨t, ⟨ht, htc⟩, hmax⟩ := (compact_diagonalCostLevel c).exists_isMaxOn
    (nonempty_diagonalCostLevel hc hcπ) (continuous_diagonalTwoCost.div_const 2).continuousOn
  have htc' : prepCost (diagonalHead t) = c := htc
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, diagonalHead_zero, zeroKet_prepCost] at htc'
    linarith
  have htπ : t ≠ Real.pi/2 := by
    intro h
    rw [h, diagonalHead_top_cost] at htc'
    linarith
  have hlt := hshortcut t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 htπ⟩
  rw [htc'] at hlt
  refine ⟨prepCost (copies (diagonalHead t) 2) / 2, ?_, by linarith, fun s hs => hmax hs⟩
  exact (Real.log_nonneg (amplitudeOne_ge_one _ (norm_diagonalHead t))).trans
    ((state_copy_rate_limit _ (norm_diagonalHead t)).2.1.trans (rate_le_two_cost _ (norm_diagonalHead t)))

noncomputable def lowRegisterFamily (h : ℕ) (t u : ℝ) : State (1+h) :=
  tensor (diagonalHead t) (angleProduct (fun _ : Fin h => u/h))

theorem norm_lowRegisterFamily (h : ℕ) (t u : ℝ) :
    energy (lowRegisterFamily h t u) = 1 := by
  simp [lowRegisterFamily, energy_tensor, norm_diagonalHead, energy_productFamily]

theorem continuous_lowRegisterFamily (h : ℕ) :
    Continuous (fun p : ℝ × ℝ => lowRegisterFamily h p.1 p.2) := by
  apply continuous_pi
  intro b
  change Continuous (fun p : ℝ × ℝ =>
    diagonalHead p.1 (splitBits 1 h b).1 *
    angleProduct (fun _ : Fin h => p.2/h) (splitBits 1 h b).2)
  exact ((continuous_apply (splitBits 1 h b).1).comp (continuous_diagonalHead.comp continuous_fst)).mul
    ((continuous_apply (splitBits 1 h b).2).comp ((continuous_productFamily h).comp (continuous_snd.div_const _)))

theorem amplitudeOne_diagonalHead (t : ℝ) :
    amplitudeOne (diagonalHead t) = amplitudeOne (angleProduct (fun _ : Fin 1 => t)) := by
  classical
  unfold amplitudeOne
  apply Finset.sum_congr rfl
  intro b _
  rw [diagonalHead_apply]
  split
  · rw [norm_mul, norm_diagonal_phase, one_mul]
  · rfl

theorem amplitudeOne_lowRegisterFamily (h : ℕ) (t u : ℝ) :
    amplitudeOne (lowRegisterFamily h t u) = amplitudeOne (registerFamily h t u) := by
  rw [lowRegisterFamily, registerFamily, amplitudeOne_tensor, amplitudeOne_tensor, amplitudeOne_diagonalHead]

theorem lowRegisterFamily_top_orthogonal (h : ℕ) (u : ℝ) :
    lowRegisterFamily h (Real.pi/2) u (fun _ => false) = 0 := by
  unfold lowRegisterFamily tensor
  rw [show (splitBits 1 h (fun _ => false)).1 = (fun _ => false) from rfl, diagonalHead_top_orthogonal, zero_mul]

theorem lowRegisterFamily_zero_left (h : ℕ) (u : ℝ) :
    lowRegisterFamily h 0 u = registerFamily h 0 u := by
  rw [lowRegisterFamily, registerFamily, diagonalHead_zero, angleProduct_zero]

/-- All steps of the low-cost rate interval after the one-copy padding
rigidity and cited diagonal two-copy strict-saving subresults. -/
theorem rate_interval_low_cost_of_padding_and_shortcut
    (hpadding : ∀ (h : ℕ) (t : ℝ), prepCost (tensor (diagonalHead t) (zeroKet h)) < Real.pi/2 →
      prepCost (tensor (diagonalHead t) (zeroKet h)) = prepCost (diagonalHead t))
    (hshortcut : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi/2),
      prepCost (copies (diagonalHead t) 2) < 2 * prepCost (diagonalHead t))
    {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi/2) :
    ∃ a : ℝ, a < c ∧ ∀ x ∈ Set.Ioo a c, ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      ∃ v : State (1+h), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x := by
  obtain ⟨a,ha0,hac,hfloor⟩ := exists_diagonal_interval_floor hc hcπ hshortcut
  refine ⟨a,hac, ?_⟩
  intro x hx
  have hx0 : 0 < x := ha0.trans_lt hx.1
  let k := (1 + max (1/2 : ℝ) (x/c))/2
  have hm : max (1/2 : ℝ) (x/c) < 1 := max_lt (by norm_num) ((div_lt_one hc).2 hx.2)
  have hkL : max (1/2 : ℝ) (x/c) < k := by dsimp [k]; linarith
  have hkl : 1/2 < k := (le_max_left _ _).trans_lt hkL
  have hk0 : 0 < k := (by norm_num : (0 : ℝ) < 1/2).trans hkl
  have hk : k < 1 := by dsimp [k]; linarith
  have hkx : x < k*c := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hkL)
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
  let v (p : ℝ × ℝ) := lowRegisterFamily h (θ p) (u p)
  let F (p : ℝ × ℝ) := prepCost (v p) - c
  let B (p : ℝ × ℝ) := stateCopyRate (v p) - x
  have hv (p) : energy (v p) = 1 := norm_lowRegisterFamily _ _ _
  let vv (p : ℝ × ℝ) : NormOneState (1+h) := ⟨v p,hv p⟩
  have hθc : Continuous θ :=
    (((continuous_const.sub continuous_fst).mul
      ((continuous_const.mul continuous_snd).min continuous_const)).mul continuous_const)
  have huc : Continuous u :=
    continuous_const.mul (((continuous_const.mul continuous_snd).sub continuous_const).max continuous_const)
  have hvc : Continuous vv :=
    ((continuous_lowRegisterFamily h).comp (hθc.prodMk huc)).subtype_mk hv
  have hFc : Continuous F := (continuous_prepCost_normOneState.comp hvc).sub continuous_const
  have hBc : Continuous B := (continuous_copyRate_normOneState.comp hvc).sub continuous_const
  have huR (a b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ u (a,b) ∧ u (a,b) ≤ 2*c := by
    dsimp [u]
    have hh' : max (2*b-1) 0 ≤ 1 := max_le (by linarith [hb.2]) zero_le_one
    exact ⟨mul_nonneg (by positivity) (le_max_right _ _), by
      simpa using mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2*c by positivity)⟩
  have huπR (a b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) : u (a,b)/h ≤ Real.pi/4 :=
    ((div_le_div_iff_of_pos_right hh0).2 (huR a b hb).2).trans hscaleπ
  have hlog (p : ℝ × ℝ) (hp : p.2 ∈ Set.Icc (0 : ℝ) 1) :
      (h : ℝ) * familyLog (u p/h) ≤ Real.log (amplitudeOne (v p)) := by
    change _ ≤ Real.log (amplitudeOne (lowRegisterFamily h (θ p) (u p)))
    rw [amplitudeOne_lowRegisterFamily]
    exact registerFamily_log_ge h _ _ (huR p.1 p.2 hp).1 (huπR _ _ hp)
  have hbottom (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : F (s,0) < 0 := by
    dsimp [F, v, θ, u]
    simp only [mul_zero, min_eq_left zero_le_one, zero_mul, zero_sub]
    rw [show max (-(1 : ℝ)) 0 = 0 by norm_num, mul_zero, lowRegisterFamily_zero_left]
    have hh' : registerFamily h 0 0 = zeroKet (1+h) := by
      simp [registerFamily, angleProduct_zero]
    rw [hh', zeroKet_prepCost]
    linarith
  have htop (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : 0 < F (s,1) := by
    have hu1 : u (s,1) = 2*c := by norm_num [u]
    have hv' := hlog (s,1) (by norm_num)
    rw [hu1] at hv'
    have hlw := (state_copy_rate_limit (v (s,1)) (hv (s,1))).2
    have hlarge := hSlope (2*c) (by positivity) le_rfl
    have hkc : c < k*(2*c) := by nlinarith [mul_pos (sub_pos.mpr hkl) hc]
    exact sub_pos.mpr (hkc.trans (hlarge.trans_le (hv'.trans (hlw.1.trans hlw.2))))
  have hright (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hcEq : F (1,r) = 0) : 0 < B (1,r) := by
    have hθ1 : θ (1,r) = 0 := by simp [θ]
    have hz : prepCost (v (1,r)) = c := sub_eq_zero.mp hcEq
    have hcost : prepCost (v (1,r)) ≤ u (1,r) := by
      change prepCost (lowRegisterFamily h (θ (1,r)) (u (1,r))) ≤ _
      rw [hθ1, lowRegisterFamily_zero_left]
      simpa using registerFamily_cost_upper h 0 (u (1,r)) hh0 le_rfl (huR 1 r hr).1
    rw [hz] at hcost
    have hlow := hSlope (u (1,r)) (hc.trans_le hcost) (huR 1 r hr).2
    exact sub_pos.mpr (hkx.trans_le ((mul_le_mul_of_nonneg_left hcost hk0.le).trans
      (hlow.le.trans ((hlog (1,r) hr).trans (state_copy_rate_limit _ (hv (1,r))).2.1))))
  have hleft (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hcEq : F (0,r) = 0) : B (0,r) < 0 := by
    have hz : prepCost (v (0,r)) = c := sub_eq_zero.mp hcEq
    have h2 : 2*r < 1 := by
      by_contra! hn
      have hθ0 : θ (0,r) = Real.pi/2 := by simp [θ,min_eq_right hn]
      have hO : v (0,r) (fun _ => false) = 0 := by
        change lowRegisterFamily h (θ (0,r)) (u (0,r)) (fun _ => false) = _
        rw [hθ0, lowRegisterFamily_top_orthogonal]
      have hl := angleFromZero_le_prepCost (v (0,r)) (hv (0,r))
      rw [angleFromBasis, hO, norm_zero, Real.arccos_zero, hz] at hl
      exact (not_le_of_gt hcπ) hl
    have hu0 : u (0,r) = 0 := by simp [u,max_eq_right (by linarith : 2*r-1 ≤ 0)]
    have ht' : θ (0,r) = 2*r*(Real.pi/2) := by simp [θ,min_eq_left h2.le]
    have htI : θ (0,r) ∈ Set.Icc 0 (Real.pi/2) := by
      rw [ht']
      exact ⟨mul_nonneg (by linarith [hr.1]) (by positivity), by nlinarith [Real.pi_pos]⟩
    let w := diagonalHead (θ (0,r))
    have hw : energy w = 1 := norm_diagonalHead _
    have he : v (0,r) = tensor w (zeroKet h) := by
      change lowRegisterFamily h (θ (0,r)) (u (0,r)) = _
      rw [lowRegisterFamily, hu0, zero_div, angleProduct_zero]
    have hcheck := hz
    rw [he] at hcheck
    have hpd := hpadding h (θ (0,r)) (hcheck ▸ hcπ)
    have hct : prepCost w = c := hpd.symm.trans hcheck
    have hbound := hfloor (θ (0,r)) ⟨htI, hct⟩
    have hrate := rate_le_two_cost (v (0,r)) (hv (0,r))
    change stateCopyRate (v (0,r)) - x < 0
    rw [he] at hrate ⊢
    exact sub_neg.mpr (hrate.trans_lt
      ((div_le_div_of_nonneg_right (prepCost_two_copies_pad_le w hw) (by norm_num : (0 : ℝ) ≤ 2)).trans_lt
        (hbound.trans_lt hx.1)))
  obtain ⟨p, _, hFp, hBp⟩ := square_intermediate_value_conditional F B hFc hBc hbottom htop hleft hright
  exact ⟨v p,hv p,sub_eq_zero.mp hFp,sub_eq_zero.mp hBp⟩

end Vienna16

#print axioms Vienna16.exists_diagonal_interval_floor

#print axioms Vienna16.rate_interval_low_cost_of_padding_and_shortcut

