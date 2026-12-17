module
public import Vienna16.PhysicalLookupBatch
public import Vienna16.BooleanSortingTransfer
public import Vienna16.FixedRegisterIntervalConditional
@[expose] public section
namespace Vienna16

/-- Precisely the classical size premise: a uniform bound on Boolean sorting
networks on twice a power of two. This is an input proposition, not an axiom. -/
def EfficientPowerOfTwoSorting (A : ℝ) : Prop :=
  ∀ h : ℕ, ∃ L : ℕ, ∃ net : Fin L → Fin (LookupSize h+LookupSize h) × Fin (LookupSize h+LookupSize h),
    (∀ i, (net i).1 ≠ (net i).2) ∧ BooleanSortingCertificate net ∧
    (L:ℝ) ≤ 2*A*(LookupSize h:ℝ)*(h+1)

theorem hardHeadSize_log_bounds {c : ℝ} (hc : 20000 ≤ c) :
    1 ≤ Real.log c ∧ 1 ≤ hardHeadSize c ∧ (hardHeadSize c : ℝ) ≤ 11*Real.log c := by
  have h2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh : Real.log ((2:ℝ)^2) ≤ Real.log c := Real.log_le_log (by positivity) (by linarith : (2:ℝ)^2 ≤ c)
  rw [Real.log_pow] at hh
  have hl : 1 ≤ Real.log c := by norm_num at hh; linarith
  have harg : 0 < 5*Real.log c/Real.log 2 := by positivity
  have hu : 5*Real.log c/Real.log 2 ≤ 10*Real.log c := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg (show 0 ≤ Real.log c by linarith) (sub_nonneg.mpr h2.le)]
  have hs : (hardHeadSize c : ℝ) < 5*Real.log c/Real.log 2+1 := Nat.ceil_lt_add_one harg.le
  have hp : 0 < (hardHeadSize c:ℝ) := harg.trans_le (Nat.le_ceil _)
  exact ⟨hl,by exact_mod_cast hp,by linarith⟩

noncomputable def separationRateCoefficient (A : ℝ) : ℝ :=
  121*(27+256*A)*Real.pi

theorem phase_rate_under_efficient_sort {A c : ℝ} (hA : 0 ≤ A)
    (hSort : EfficientPowerOfTwoSorting A) (hc : 20000 ≤ c)
    (s : Bits (hardHeadSize c) → Bool) {α : ℝ} (ha : α ∈ Set.Icc 0 Real.pi) :
    stateCopyRate (tensor (phaseHead s α) (zeroKet (hardTailSize c))) ≤
      separationRateCoefficient A*(Real.log c)^2 := by
  let h := hardHeadSize c
  let k := hardTailSize c
  obtain ⟨_,h1,hh⟩ := hardHeadSize_log_bounds hc
  have hm : 0 < h+k := by change 1 ≤ h at h1; omega
  obtain ⟨L,net,hd,hs,hn⟩ := hSort h
  have hrate := lookup_copy_rate_of_lex_sorter (k := k) net hd (lexSortingCertificate_of_boolean hs) s ha hm
  have hD : 0 < (LookupSize h : ℝ) := by rw [lookupSize_eq]; positivity
  have hR : (L:ℝ)/LookupSize h ≤ 2*A*(h+1) := (div_le_iff₀ hD).2
    (hn.trans_eq (by ring))
  have hp : 0 ≤ (L:ℝ)/LookupSize h := by positivity
  have hhr : 1 ≤ (h:ℝ) := by exact_mod_cast h1
  have hhead : (h:ℝ)*(Real.pi/4) ≤ (h:ℝ)^2*Real.pi := by
    have hm := mul_le_mul_of_nonneg_right (show (h:ℝ)/4 ≤ h^2 by nlinarith) Real.pi_pos.le
    linarith
  have hh2 : 10+4*((h:ℝ)+3) ≤ 26*(h:ℝ)^2 := by nlinarith
  have hL : 16*((L:ℝ)/LookupSize h)*((h:ℝ)+3) ≤ 256*A*(h:ℝ)^2 := by
    have H := mul_le_mul_of_nonneg_right hR (show 0 ≤ (h:ℝ)+3 by positivity)
    have H' : (2*A*((h:ℝ)+1))*((h:ℝ)+3) ≤ 16*A*(h:ℝ)^2 := by
      calc
        _ ≤ (2*A*(2*(h:ℝ)))*(4*(h:ℝ)) := mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    nlinarith [H.trans H']
  have hBound := mul_le_mul_of_nonneg_right (add_le_add hh2 hL) Real.pi_pos.le
  have hhBound : stateCopyRate (tensor (phaseHead s α) (zeroKet k)) ≤
      (27+256*A)*Real.pi*(h:ℝ)^2 := by
    change stateCopyRate (tensor (phaseHead s α) (zeroKet k)) ≤ _ at hrate ⊢
    exact (by simpa only [mul_div_assoc] using hrate : _ ≤ _).trans
      ((add_le_add hhead hBound).trans_eq (by ring))
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg' h) hh 2
  have hsq' : (h:ℝ)^2 ≤ 121*(Real.log c)^2 := by nlinarith
  apply hhBound.trans
  unfold separationRateCoefficient
  exact (mul_le_mul_of_nonneg_left hsq' (show 0 ≤ (27+256*A)*Real.pi by positivity)).trans_eq (by ring)

theorem separation_rate_coefficient_covers_head {A c : ℝ} (hA : 0 ≤ A) (hc : 20000 ≤ c) :
    (hardHeadSize c : ℝ)*Real.pi/4 ≤ separationRateCoefficient A*(Real.log c)^2 := by
  obtain ⟨hl,_,hh⟩ := hardHeadSize_log_bounds hc
  have H1 : (hardHeadSize c:ℝ)*Real.pi/4 ≤ 121*27*Real.pi*(Real.log c)^2 := by
    have hj : (hardHeadSize c:ℝ)/4 ≤ 121*27*(Real.log c)^2 := by nlinarith
    have hj' := mul_le_mul_of_nonneg_right hj Real.pi_pos.le
    linarith
  have H2 : 121*27*Real.pi*(Real.log c)^2 ≤ separationRateCoefficient A*(Real.log c)^2 := by
    unfold separationRateCoefficient
    nlinarith [show 0 ≤ A*Real.pi*(Real.log c)^2 by positivity]
  exact H1.trans H2

/-- All quantum and analytic statements of fixed-register separation follow
from the classical uniform size bound above. -/
theorem fixed_register_separation_of_efficient_sort {A : ℝ} (hA : 0 ≤ A)
    (hSort : EfficientPowerOfTwoSorting A) :
    ∀ c ≥ (20000:ℝ),
      (∃ φ ψ : State (Nat.ceil (c^2)), energy φ = 1 ∧ energy ψ = 1 ∧
        prepCost φ = c ∧ prepCost ψ = c ∧ c-1 ≤ stateCopyRate φ ∧
        stateCopyRate ψ ≤ separationRateCoefficient A*(Real.log c)^2) ∧
      ∀ x, separationRateCoefficient A*(Real.log c)^2 < x → x < c-2 →
        ∃ v : State (Nat.ceil (c^2)), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x := by
  intro c hc
  have hh := (exists_hard_sign_family_manuscript_sizes hc).1
  refine ⟨?_,fun x hxl hxu => fixed_register_interval_of_phase_rate hc
    (separation_rate_coefficient_covers_head hA hc) hxl hxu
    (fun _ _ ha => phase_rate_under_efficient_sort hA hSort hc _ ha)⟩
  obtain ⟨φ,hφ,hcφ,hrφ⟩ := exists_fixed_register_high_rate (show 8 ≤ c by linarith)
  obtain ⟨b,α,ha,hcost⟩ := exists_exact_cost_phase_head hc
  let ψ := castState hh (tensor (phaseHead b α) (zeroKet (hardTailSize c)))
  refine ⟨φ,ψ,hφ, ?_,hcφ,?_,hrφ,?_⟩
  · change energy (castState hh _) = 1
    rw [energy_castState,energy_tensor,energy_phaseHead,zeroKet,energy_basis,one_mul]
  · change prepCost (castState hh _) = c
    rw [prepCost_castState,hcost]
  · change stateCopyRate (castState hh _) ≤ _
    rw [stateCopyRate_cast_state]
    exact phase_rate_under_efficient_sort hA hSort hc b ha

end Vienna16


