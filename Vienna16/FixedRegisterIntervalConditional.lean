module
public import Vienna16.ExactCostPhaseHead
public import Vienna16.FixedRegisterHighRate
@[expose] public section
namespace Vienna16

theorem hardTailSize_lower {c : ℝ} (hc : 20000 ≤ c) :
    c^2/2 ≤ (hardTailSize c : ℝ) := by
  have hp : 0 < c := by linarith
  have hh : Real.log c ≤ c-1 := Real.log_le_sub_one_of_pos hp
  have hl : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : 5*Real.log c/Real.log 2 ≤ 10*c := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hl.le)]
  have hHead : (hardHeadSize c : ℝ) < 5*Real.log c/Real.log 2+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith))
  have hM : c^2 ≤ (hardRegisterSize c : ℝ) := Nat.le_ceil _
  have hA : hardHeadSize c + hardTailSize c = hardRegisterSize c := by
    have ht := hardHeadSize_le_quadratic_register hc
    unfold hardTailSize; omega
  have hA' : (hardHeadSize c : ℝ) + (hardTailSize c:ℝ) = hardRegisterSize c := by exact_mod_cast hA
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hc)]

noncomputable def completeHeadPath {h : ℕ} (b : Bits h → Bool) (z : ℝ) : State h :=
  if z ≤ 1/2 then angleProduct (fun _ : Fin h => z*Real.pi/2) else phaseHead b ((2*z-1)*Real.pi)

theorem completeHeadPath_continuous {h : ℕ} (b : Bits h → Bool) :
    Continuous (completeHeadPath b) := by
  unfold completeHeadPath
  apply Continuous.if_le
  · exact (continuous_productFamily h).comp ((continuous_id.mul continuous_const).div_const _)
  · exact (phaseHead_continuous b).comp (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const)
  · exact continuous_id
  · exact continuous_const
  · intro x hx
    change x = (1/2:ℝ) at hx
    subst x
    rw [show (1/2:ℝ)*Real.pi/2 = Real.pi/4 by ring, show (2*(1/2:ℝ)-1)*Real.pi = 0 by ring,
      phaseHead_at_zero]

theorem energy_completeHeadPath {h : ℕ} (b : Bits h → Bool) (z : ℝ) :
    energy (completeHeadPath b z) = 1 := by
  unfold completeHeadPath
  split
  · exact energy_productFamily _ _
  · exact energy_phaseHead _ _

theorem completeHeadPath_zero {h : ℕ} (b : Bits h → Bool) : completeHeadPath b 0 = zeroKet h := by
  simp [completeHeadPath,angleProduct_zero]

theorem completeHeadPath_one {h : ℕ} (b : Bits h → Bool) :
    completeHeadPath b 1 = signNormalized (fun x => !b x) := by
  norm_num [completeHeadPath,phaseHead_at_pi]

theorem sign_separation_tail_angle_lower {k : ℕ} {c u : ℝ} (hc : 20000 ≤ c)
    (hk : c^2/2 ≤ (k:ℝ)) (hu0 : 0 ≤ u) (hu : u ≤ 2*c) :
    u-u^2/k ≤ (k:ℝ)*familyLog (u/k) := by
  have hk0 : 0 < (k:ℝ) := (by positivity : 0 < c^2/2).trans_le hk
  have hq : 8*c ≤ (k:ℝ) := by nlinarith [mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr hc)]
  have ht : u/k ≤ Real.pi/4 := by
    apply (div_le_iff₀ hk0).2
    nlinarith [mul_nonneg hk0.le (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three])]
  have hh := mul_le_mul_of_nonneg_left (familyLog_quadratic_lower ⟨div_nonneg hu0 hk0.le,ht⟩) hk0.le
  have he : (k:ℝ)*(u/k-(u/k)^2)=u-u^2/k := by field_simp
  rwa [he] at hh

theorem padded_head_tail_log_ge {h k : ℕ} (v : State h) (hv : energy v = 1) (t : ℝ)
    (ht : 0 ≤ t) (htπ : t ≤ Real.pi/4) :
    (k:ℝ)*familyLog t ≤ Real.log (amplitudeOne (tensor v (angleProduct (fun _ : Fin k => t)))) := by
  let w := angleProduct (fun _ : Fin k => t)
  have hw : 1 ≤ amplitudeOne w := amplitudeOne_ge_one _ (energy_productFamily _ _)
  have h1 : 1 ≤ amplitudeOne v := amplitudeOne_ge_one _ hv
  rw [amplitudeOne_tensor]
  change _ ≤ Real.log (amplitudeOne v * amplitudeOne w)
  have hh : Real.log (amplitudeOne w) = (k:ℝ)*familyLog t := by
    dsimp [w]
    rw [amplitudeOne_productFamily, familyLog,← Real.log_pow,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩),
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos]))]
  rw [← hh]
  exact Real.log_le_log (zero_lt_one.trans_le hw)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ amplitudeOne w by linarith)])

@[simp] theorem stateCopyRate_cast_state {m n : ℕ} (h : m = n) (v : State m) :
    stateCopyRate (castState h v) = stateCopyRate v := by subst n; rfl

/-- Fixed-register interpolation: the only non-numeric premise is the batch
preparation rate for the phase path. All cost/topology/sign arguments are exact. -/
theorem fixed_register_interval_of_phase_rate {c x L : ℝ} (hc : 20000 ≤ c)
    (hL : (hardHeadSize c : ℝ)*Real.pi/4 ≤ L)
    (hx : L < x) (hxc : x < c-2)
    (hBatch : ∀ (b : Bits (hardHeadSize c) → Bool) (α : ℝ), α ∈ Set.Icc 0 Real.pi →
      stateCopyRate (tensor (phaseHead b α) (zeroKet (hardTailSize c))) ≤ L) :
    ∃ v : State (hardRegisterSize c), energy v=1 ∧ prepCost v=c ∧ stateCopyRate v=x := by
  obtain ⟨hreg,sign,hHard⟩ := exists_hard_sign_family_manuscript_sizes hc
  let h := hardHeadSize c
  let k := hardTailSize c
  let b (i : Bits h) := !sign i
  have hp : 0 < c := by linarith
  have hk := hardTailSize_lower hc
  have hk0 : 0 < (k:ℝ) := (show 0 < c^2/2 by positivity).trans_le hk
  have hk8 : 8*c ≤ (k:ℝ) := by
    change c^2/2 ≤ (k:ℝ) at hk
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hc)]
  have htπ (u : ℝ) (hu : u≤2*c) : u/k ≤ Real.pi/4 := by
    apply (div_le_iff₀ hk0).2
    nlinarith [mul_nonneg hk0.le (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three])]
  let z (p : ℝ × ℝ) := (1-p.1)*min (2*p.2) 1
  let u (p : ℝ × ℝ) := 2*c*max (2*p.2-1) 0
  let v (p : ℝ × ℝ) := tensor (completeHeadPath b (z p))
    (angleProduct (fun _ : Fin k => u p/k))
  have hv (p : ℝ × ℝ) : energy (v p) = 1 := by
    simp [v,energy_tensor,energy_completeHeadPath,energy_productFamily]
  let V (p : ℝ × ℝ) : NormOneState (h+k) := ⟨v p,hv p⟩
  let F (p : ℝ × ℝ) := prepCost (v p)-c
  let G (p : ℝ × ℝ) := stateCopyRate (v p)-x
  have hzc : Continuous z := (continuous_const.sub continuous_fst).mul
    ((continuous_const.mul continuous_snd).min continuous_const)
  have huc : Continuous u := continuous_const.mul
    (((continuous_const.mul continuous_snd).sub continuous_const).max continuous_const)
  have hvc : Continuous v := by
    apply continuous_pi
    intro a
    exact ((continuous_apply _).comp ((completeHeadPath_continuous b).comp hzc)).mul
      ((continuous_apply _).comp ((continuous_productFamily k).comp (huc.div_const _)))
  have hVc : Continuous V := hvc.subtype_mk hv
  have hFc : Continuous F := (continuous_prepCost_normOneState.comp hVc).sub continuous_const
  have hGc : Continuous G := (continuous_copyRate_normOneState.comp hVc).sub continuous_const
  have hU (a r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : 0 ≤ u (a,r) ∧ u (a,r) ≤ 2*c := by
    dsimp [u]
    exact ⟨mul_nonneg (by positivity) (le_max_right _ _), by
      simpa using mul_le_mul_of_nonneg_left (max_le (by linarith [hr.2]) zero_le_one)
        (show 0 ≤ 2*c by positivity)⟩
  have hTail (a r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
      (k:ℝ)*familyLog (u (a,r)/k) ≤ stateCopyRate (v (a,r)) := by
    have hh := padded_head_tail_log_ge (k := k) (completeHeadPath b (z (a,r))) (energy_completeHeadPath _ _) _
      (div_nonneg (hU a r hr).1 hk0.le) (htπ _ (hU a r hr).2)
    exact hh.trans ((state_copy_rate_limit _ (hv (a,r))).2.1)
  have bot (a : ℝ) (_ : a ∈ Set.Icc (0:ℝ) 1) : F (a,0) < 0 := by
    have hz : z (a,0) = 0 := by norm_num [z]
    have hu : u (a,0) = 0 := by norm_num [u]
    dsimp only [F,v]
    rw [hz,hu,completeHeadPath_zero,zero_div,angleProduct_zero,tensor_zeroKet,zeroKet_prepCost]
    linarith
  have top (a : ℝ) (_ : a ∈ Set.Icc (0:ℝ) 1) : 0 < F (a,1) := by
    have hu : u (a,1) = 2*c := by norm_num [u]
    have h1 := hTail a 1 ⟨zero_le_one,le_rfl⟩
    have h2 := (state_copy_rate_limit _ (hv (a,1))).2.2
    rw [hu] at h1
    have h3 := sign_separation_tail_angle_lower hc hk (by linarith : 0 ≤ 2*c) le_rfl
    have h4 : (2*c)^2/(k:ℝ) ≤ 8 := (div_le_iff₀ hk0).2 (by linarith)
    dsimp only [F]
    linarith
  have right (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hF : F (1,r)=0) : 0 < G (1,r) := by
    have hz : z (1,r)=0 := by simp [z]
    have he : prepCost (v (1,r))=c := sub_eq_zero.mp hF
    have hcost : prepCost (v (1,r)) ≤ u (1,r) := by
      dsimp only [v]
      rw [hz,completeHeadPath_zero]
      apply (prepCost_tensor_le
        (reachable_cost_nonempty (zeroKet h) (by simp [zeroKet,energy_basis]))
        (reachable_cost_nonempty _ (energy_productFamily k _))).trans
      rw [zeroKet_prepCost,zero_add]
      have h := productFamily_cost_upper k (u (1,r)/k) (div_nonneg (hU 1 r hr).1 hk0.le)
      have e : (k:ℝ)*(u (1,r)/k)=u (1,r) := by field_simp
      rwa [e] at h
    have hcu : c ≤ u (1,r) := he ▸ hcost
    have hlow := sign_separation_tail_angle_lower hc hk hp.le (by linarith : c ≤ 2*c)
    have hcoef : c^2/(k:ℝ) ≤ 2 := (div_le_iff₀ hk0).2 (by linarith)
    have hmon := familyLog_mono
      (show c/(k:ℝ) ∈ Set.Icc 0 (Real.pi/4) from ⟨div_nonneg hp.le hk0.le,htπ c (by linarith)⟩)
      (show u (1,r)/(k:ℝ) ∈ Set.Icc 0 (Real.pi/4) from ⟨div_nonneg (hU 1 r hr).1 hk0.le,htπ _ (hU 1 r hr).2⟩)
      ((div_le_div_iff_of_pos_right hk0).2 hcu)
    have hle := (hlow.trans (mul_le_mul_of_nonneg_left hmon hk0.le)).trans (hTail 1 r hr)
    dsimp only [G]
    linarith
  have left (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (hF : F (0,r)=0) : G (0,r)<0 := by
    have he : prepCost (v (0,r))=c := sub_eq_zero.mp hF
    have hr2 : r<1/2 := by
      by_contra! hh
      have hz : z (0,r)=1 := by simp [z,min_eq_right (show 1 ≤ 2*r by linarith)]
      have hh' := hHard (u (0,r)) (hU 0 r hr)
      change c+1 ≤ prepCost (tensor (signNormalized sign) (angleProduct (fun _ : Fin k => u (0,r)/k))) at hh'
      have hv' : v (0,r) = tensor (signNormalized sign) (angleProduct (fun _ : Fin k => u (0,r)/k)) := by
        simp [v,hz,completeHeadPath_one,b]
      rw [← hv',he] at hh'
      linarith
    have hu : u (0,r)=0 := by simp [u,max_eq_right (show 2*r-1≤0 by linarith)]
    have hz : z (0,r)=2*r := by simp [z,min_eq_left (show 2*r≤1 by linarith)]
    have hz0 : 0 ≤ z (0,r) := by rw [hz]; linarith [hr.1]
    have hz1 : z (0,r) ≤ 1 := by rw [hz]; linarith
    have hpath : stateCopyRate (v (0,r)) ≤ L := by
      dsimp only [v]
      rw [hu,zero_div,angleProduct_zero]
      unfold completeHeadPath
      split
      · rename_i hh
        refine ((state_copy_rate_limit _ ?_).2.2).trans (?_ : prepCost _ ≤ L)
        · simp [energy_tensor,energy_productFamily,zeroKet,energy_basis]
        · have ht := prepCost_tensor_le (reachable_cost_nonempty _ (energy_productFamily h (z (0,r)*Real.pi/2)))
            (reachable_cost_nonempty (zeroKet k) (by simp [zeroKet,energy_basis]))
          rw [zeroKet_prepCost,add_zero] at ht
          apply ht.trans
          refine (productFamily_cost_upper h _ (div_nonneg (mul_nonneg hz0 Real.pi_pos.le) (by norm_num))).trans ?_
          have hm := mul_le_mul_of_nonneg_left
            (show z (0,r)*Real.pi/2 ≤ Real.pi/4 by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hh)])
            (Nat.cast_nonneg' h)
          exact hm.trans (by change (h:ℝ)*Real.pi/4 ≤ L at hL; linarith)
      · rename_i hh
        apply hBatch b
        exact ⟨by nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 2*z (0,r)-1 by linarith)],
          by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hz1)]⟩
    dsimp only [G]
    linarith
  obtain ⟨p,_,hF,hG⟩ := square_intermediate_value_conditional F G hFc hGc bot top left right
  exact ⟨castState hreg (v p),by simpa using hv p,by simpa using sub_eq_zero.mp hF,
    by simpa using sub_eq_zero.mp hG⟩

end Vienna16


