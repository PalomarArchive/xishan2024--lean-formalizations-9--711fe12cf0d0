module
public import Vienna16.HardSignAsymptotic
@[expose] public section
namespace Vienna16
open scoped BigOperators

noncomputable def phaseHead {h : ℕ} (s : Bits h → Bool) (α : ℝ) : State h :=
  fun b => (if s b then (Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) else 1) /
    (Real.sqrt ((2:ℝ)^h) : ℂ)

theorem phaseHead_continuous {h : ℕ} (s : Bits h → Bool) : Continuous (phaseHead s) := by
  apply continuous_pi
  intro b
  unfold phaseHead
  cases s b
  · exact (continuous_const : Continuous (fun _ : ℝ => (1:ℂ)/(Real.sqrt ((2:ℝ)^h):ℂ)))
  · exact ((Complex.continuous_ofReal.comp Real.continuous_cos).add
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin))).div_const _

theorem energy_phaseHead {h : ℕ} (s : Bits h → Bool) (α : ℝ) : energy (phaseHead s α) = 1 := by
  have hh (b : Bits h) : Complex.normSq (phaseHead s α b) = (1:ℝ)/2^h := by
    rw [phaseHead, map_div₀, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by positivity)]
    congr 1
    cases s b
    · simp
    · simp only [ite_true,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,sub_zero,zero_add]
      nlinarith [Real.cos_sq_add_sin_sq α]
  simp_rw [energy, hh]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  push_cast
  field_simp

theorem phaseHead_at_pi {h : ℕ} (s : Bits h → Bool) : phaseHead s Real.pi = signNormalized (fun b => !s b) := by
  ext b : 1
  unfold phaseHead signNormalized
  cases hb : s b <;> simp [hb,signBit, Real.cos_pi, Real.sin_pi]

theorem phaseHead_at_zero {h : ℕ} (s : Bits h → Bool) :
    phaseHead s 0 = angleProduct (fun _ : Fin h => Real.pi/4) := by
  ext b : 1
  have hθ (b' : Bool) : bitAmplitude (Real.pi/4) b' = (Real.sqrt 2 : ℂ)/2 := by
    cases b' <;> simp [bitAmplitude,Real.cos_pi_div_four,Real.sin_pi_div_four]
  simp only [phaseHead,Real.sin_zero,Real.cos_zero,Complex.ofReal_zero,Complex.ofReal_one,mul_zero,add_zero,ite_self]
  simp only [angleProduct,hθ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hh : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  have hhC : (1:ℂ)/(Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ)/2 := by exact_mod_cast hh
  have hsqrt (n : ℕ) : Real.sqrt ((2:ℝ)^n) = (Real.sqrt 2)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Real.sqrt_mul (by norm_num),ih,pow_succ']
  rw [hsqrt, Complex.ofReal_pow, ← hhC, div_pow, one_pow]

theorem hardHeadSize_piDivFour_lt {c : ℝ} (hc : 20000 ≤ c) :
    (hardHeadSize c : ℝ)*(Real.pi/4) < c := by
  have h0 : 0 < c := by linarith
  have hl0 := Real.log_nonneg (show 1 ≤ c by linarith)
  have hl2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hs0 : 0 < Real.sqrt c := Real.sqrt_pos.2 h0
  have hsq := Real.sq_sqrt h0.le
  have hlogs : Real.log c ≤ 2*Real.sqrt c := by
    have hh := Real.log_le_sub_one_of_pos hs0
    have hp := Real.log_pow (Real.sqrt c) 2
    rw [hsq] at hp
    norm_num at hp
    linarith
  have hcS : 21 ≤ Real.sqrt c := by nlinarith [Real.sqrt_nonneg c]
  have hr : 5*Real.log c/Real.log 2 ≤ 20*Real.sqrt c := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hl2.le)]
  have hh : (hardHeadSize c : ℝ) < 5*Real.log c/Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hp : (hardHeadSize c : ℝ)*(Real.pi/4) ≤ hardHeadSize c := by
    nlinarith [mul_nonneg (Nat.cast_nonneg' (hardHeadSize c))
      (sub_nonneg.mpr (show Real.pi/4 ≤ 1 by linarith [Real.pi_lt_four]))]
  nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hcS)]

theorem exists_exact_cost_phase_head {c : ℝ} (hc : 20000 ≤ c) :
    ∃ (b : Bits (hardHeadSize c) → Bool) (α : ℝ), α ∈ Set.Icc 0 Real.pi ∧
      prepCost (tensor (phaseHead b α) (zeroKet (hardTailSize c))) = c := by
  obtain ⟨_,s,hs⟩ := exists_hard_sign_family_manuscript_sizes hc
  let b (x : Bits (hardHeadSize c)) := !s x
  let path (α : ℝ) := tensor (phaseHead b α) (zeroKet (hardTailSize c))
  have hp (α : ℝ) : energy (path α) = 1 := by simp [path, energy_tensor, energy_phaseHead, zeroKet,energy_basis]
  have hcon : Continuous path := by
    apply continuous_pi
    intro a
    exact ((continuous_apply _).comp (phaseHead_continuous b)).mul continuous_const
  have hNorm : Continuous (fun α : ℝ => (⟨path α,hp α⟩ : NormOneState (hardHeadSize c + hardTailSize c))) :=
    hcon.subtype_mk hp
  have hcost : Continuous (fun α : ℝ => prepCost (path α)) :=
    continuous_prepCost_normOneState.comp hNorm
  have hA : prepCost (path 0) < c := by
    dsimp [path]
    rw [phaseHead_at_zero]
    have hr := prepCost_tensor_le
      (reachable_cost_nonempty _ (energy_productFamily (hardHeadSize c) (Real.pi/4)))
      (reachable_cost_nonempty (zeroKet (hardTailSize c)) (by simp [zeroKet,energy_basis]))
    rw [zeroKet_prepCost,add_zero] at hr
    exact hr.trans_lt ((productFamily_cost_upper _ _ (by positivity)).trans_lt (hardHeadSize_piDivFour_lt hc))
  have hB : c < prepCost (path Real.pi) := by
    have hh := hs 0 ⟨le_rfl,by linarith⟩
    simp only [zero_div,angleProduct_zero] at hh
    have hπ : path Real.pi = tensor (signNormalized s) (zeroKet (hardTailSize c)) := by
      simp [path,phaseHead_at_pi,b]
    rw [hπ]
    linarith
  obtain ⟨α,hα,he⟩ := intermediate_value_Icc Real.pi_pos.le hcost.continuousOn
    (⟨hA.le,hB.le⟩ : c ∈ Set.Icc (prepCost (path 0)) (prepCost (path Real.pi)))
  exact ⟨b,α,hα,he⟩

end Vienna16


