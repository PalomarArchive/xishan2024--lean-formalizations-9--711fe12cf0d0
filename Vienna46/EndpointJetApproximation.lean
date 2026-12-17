module
public import Vienna46.RationalHermite

@[expose] public section
namespace Vienna46
open Polynomial Filter Topology

noncomputable def endpointQuotient (f : ℝ → ℝ) (p r₀ b₀ r₁ b₁ : ℝ[X]) (n : ℕ) (t : ℝ) : ℝ :=
  if t=0 then r₀.eval 0/(b₀.eval 0*(endpointJetModulus 1 n).eval 0) else
  if t=1 then r₁.eval 1/(b₁.eval 1*(endpointJetModulus 0 n).eval 1) else
    (f t-p.eval t)/((endpointJetModulus 0 n).eval t*(endpointJetModulus 1 n).eval t)

theorem endpointJetModulus_eval (r t : ℝ) (n : ℕ) :
    (endpointJetModulus r n).eval t = (t-r)^n := by simp [endpointJetModulus]

theorem endpointQuotient_eventually_left (f : ℝ → ℝ) (p a₀ r₀ b₀ r₁ b₁ : ℝ[X]) (n : ℕ)
    (hb₀ : b₀.eval 0≠0)
    (hF : f =ᶠ[𝓝 0] fun t => a₀.eval t / b₀.eval t)
    (hP : a₀-b₀*p=endpointJetModulus 0 n*r₀) :
    endpointQuotient f p r₀ b₀ r₁ b₁ n =ᶠ[𝓝 0]
      fun t => r₀.eval t/(b₀.eval t*(endpointJetModulus 1 n).eval t) := by
  have Hb : ∀ᶠ t in 𝓝 0, b₀.eval t≠0 := b₀.continuous.continuousAt.eventually_ne hb₀
  have Ht : ∀ᶠ t : ℝ in 𝓝 0, t≠1 := continuousAt_id.eventually_ne (by norm_num)
  filter_upwards [hF,Hb,Ht] with t hf hb ht
  by_cases ht0 : t=0
  · simp [endpointQuotient,ht0]
  have HP := congrArg (Polynomial.eval t) hP
  simp only [eval_sub,eval_mul] at HP
  rw [endpointQuotient,ite_eq_right ht0,ite_eq_right ht,hf]
  have H0 : (endpointJetModulus 0 n).eval t≠0 := by simp [endpointJetModulus_eval,pow_ne_zero _ ht0]
  have H1 : (endpointJetModulus 1 n).eval t≠0 :=
    by rw [endpointJetModulus_eval]; exact pow_ne_zero _ (sub_ne_zero.mpr ht)
  field_simp
  linear_combination HP

theorem endpointQuotient_eventually_right (f : ℝ → ℝ) (p a₁ r₀ b₀ r₁ b₁ : ℝ[X]) (n : ℕ)
    (hb₁ : b₁.eval 1≠0)
    (hF : f =ᶠ[𝓝 1] fun t => a₁.eval t / b₁.eval t)
    (hP : a₁-b₁*p=endpointJetModulus 1 n*r₁) :
    endpointQuotient f p r₀ b₀ r₁ b₁ n =ᶠ[𝓝 1]
      fun t => r₁.eval t/(b₁.eval t*(endpointJetModulus 0 n).eval t) := by
  have Hb : ∀ᶠ t in 𝓝 1, b₁.eval t≠0 := b₁.continuous.continuousAt.eventually_ne hb₁
  have Ht : ∀ᶠ t : ℝ in 𝓝 1, t≠0 := continuousAt_id.eventually_ne (by norm_num)
  filter_upwards [hF,Hb,Ht] with t hf hb ht
  by_cases ht1 : t=1
  · simp [endpointQuotient,ht1]
  have HP := congrArg (Polynomial.eval t) hP
  simp only [eval_sub,eval_mul] at HP
  rw [endpointQuotient,ite_eq_right ht,ite_eq_right ht1,hf]
  have H0 : (endpointJetModulus 0 n).eval t≠0 := by simp [endpointJetModulus_eval,pow_ne_zero _ ht]
  have H1 : (endpointJetModulus 1 n).eval t≠0 :=
    by rw [endpointJetModulus_eval]; exact pow_ne_zero _ (sub_ne_zero.mpr ht1)
  field_simp
  linear_combination HP

theorem endpointQuotient_continuous (f : ℝ → ℝ) (p a₀ b₀ a₁ b₁ r₀ r₁ : ℝ[X]) (n : ℕ)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hb₀ : b₀.eval 0≠0) (hb₁ : b₁.eval 1≠0)
    (hF₀ : f =ᶠ[𝓝 0] fun t => a₀.eval t / b₀.eval t)
    (hF₁ : f =ᶠ[𝓝 1] fun t => a₁.eval t / b₁.eval t)
    (hP₀ : a₀-b₀*p=endpointJetModulus 0 n*r₀)
    (hP₁ : a₁-b₁*p=endpointJetModulus 1 n*r₁) :
    ContinuousOn (endpointQuotient f p r₀ b₀ r₁ b₁ n) (Set.Icc 0 1) := by
  intro x hx
  by_cases h0 : x=0
  · subst x
    have H := endpointQuotient_eventually_left f p a₀ r₀ b₀ r₁ b₁ n hb₀ hF₀ hP₀
    have HD : b₀.eval 0*(endpointJetModulus 1 n).eval 0≠0 := by
      apply mul_ne_zero hb₀
      simp [endpointJetModulus_eval]
    have HC : ContinuousAt (fun t => r₀.eval t/(b₀.eval t*(endpointJetModulus 1 n).eval t)) 0 :=
      r₀.continuous.continuousAt.div (b₀.continuous.mul (endpointJetModulus 1 n).continuous).continuousAt HD
    exact (HC.congr H.symm).continuousWithinAt
  by_cases h1 : x=1
  · subst x
    have H := endpointQuotient_eventually_right f p a₁ r₀ b₀ r₁ b₁ n hb₁ hF₁ hP₁
    have HD : b₁.eval 1*(endpointJetModulus 0 n).eval 1≠0 := by
      apply mul_ne_zero hb₁
      simp [endpointJetModulus_eval]
    have HC : ContinuousAt (fun t => r₁.eval t/(b₁.eval t*(endpointJetModulus 0 n).eval t)) 1 :=
      r₁.continuous.continuousAt.div (b₁.continuous.mul (endpointJetModulus 0 n).continuous).continuousAt HD
    exact (HC.congr H.symm).continuousWithinAt
  have H0 : ∀ᶠ t : ℝ in 𝓝 x, t≠0 := continuousAt_id.eventually_ne h0
  have H1 : ∀ᶠ t : ℝ in 𝓝 x, t≠1 := continuousAt_id.eventually_ne h1
  have H : endpointQuotient f p r₀ b₀ r₁ b₁ n =ᶠ[𝓝 x]
      fun t => (f t-p.eval t)/((endpointJetModulus 0 n).eval t*(endpointJetModulus 1 n).eval t) := by
    filter_upwards [H0,H1] with t h h'
    simp [endpointQuotient,h,h']
  have hd : (endpointJetModulus 0 n).eval x*(endpointJetModulus 1 n).eval x≠0 := by
    simp [endpointJetModulus_eval,pow_ne_zero _ h0,pow_ne_zero _ (sub_ne_zero.mpr h1)]
  exact ((hf x hx).sub p.continuous.continuousWithinAt |>.div
    ((endpointJetModulus 0 n).continuous.mul (endpointJetModulus 1 n).continuous).continuousWithinAt hd).congr_of_eventuallyEq
    (H.filter_mono nhdsWithin_le_nhds) H.eq_of_nhds

#print axioms Vienna46.endpointQuotient_continuous
/-- Uniform approximation preserving both rational endpoint jets to order
n-1. The discrepancy is controlled by the vanishing weight [t(1-t)]^n. -/
theorem polynomial_approx_rational_endpoint_jets (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ[X])
    (n : ℕ) (hn : 0<n) (ε : ℝ) (hε : 0<ε)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hb₀ : b₀.eval 0≠0) (hb₁ : b₁.eval 1≠0)
    (hF₀ : f =ᶠ[𝓝 0] fun t => a₀.eval t / b₀.eval t)
    (hF₁ : f =ᶠ[𝓝 1] fun t => a₁.eval t / b₁.eval t) :
    ∃ P R₀ R₁ : ℝ[X], a₀-b₀*P=endpointJetModulus 0 n*R₀ ∧
      a₁-b₁*P=endpointJetModulus 1 n*R₁ ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, |P.eval t - f t| ≤ ε*(t*(1-t))^n) := by
  obtain ⟨p,r₀,r₁,hP₀,hP₁⟩ := two_point_rational_hermite n a₀ b₀ a₁ b₁ hb₀ hb₁
  let q := endpointQuotient f p r₀ b₀ r₁ b₁ n
  have hq : ContinuousOn q (Set.Icc 0 1) :=
    endpointQuotient_continuous f p a₀ b₀ a₁ b₁ r₀ r₁ n hf hb₀ hb₁ hF₀ hF₁ hP₀ hP₁
  obtain ⟨z,hz⟩ := exists_polynomial_near_of_continuousOn 0 1 q hq ε hε
  let m₀ := endpointJetModulus 0 n
  let m₁ := endpointJetModulus 1 n
  let P := p+m₀*m₁*z
  refine ⟨P,r₀-b₀*m₁*z,r₁-b₁*m₀*z,?_,?_,?_⟩
  · change a₀-b₀*P=m₀*(r₀-b₀*m₁*z)
    change a₀-b₀*p=m₀*r₀ at hP₀
    dsimp only [P]
    linear_combination hP₀
  · change a₁-b₁*P=m₁*(r₁-b₁*m₀*z)
    change a₁-b₁*p=m₁*r₁ at hP₁
    dsimp only [P]
    linear_combination hP₁
  · intro t ht
    have HE : f t = p.eval t + m₀.eval t*m₁.eval t*q t := by
      by_cases h0 : t=0
      · subst t
        have h := congrArg (Polynomial.eval (0:ℝ)) hP₀
        simp only [eval_sub,eval_mul,endpointJetModulus_eval,sub_self,zero_pow hn.ne',zero_mul] at h
        have hh : f 0=p.eval 0 := by
          rw [hF₀.eq_of_nhds,div_eq_iff hb₀]
          linear_combination h
        simp [m₀,endpointJetModulus_eval,zero_pow hn.ne',hh]
      · by_cases h1 : t=1
        · subst t
          have h := congrArg (Polynomial.eval (1:ℝ)) hP₁
          simp only [eval_sub,eval_mul,endpointJetModulus_eval,sub_self,zero_pow hn.ne',zero_mul] at h
          have hh : f 1=p.eval 1 := by
            rw [hF₁.eq_of_nhds,div_eq_iff hb₁]
            linear_combination h
          simp [m₁,endpointJetModulus_eval,zero_pow hn.ne',hh]
        · have H0 : m₀.eval t≠0 := by simp [m₀,endpointJetModulus_eval,pow_ne_zero _ h0]
          have H1 : m₁.eval t≠0 := by dsimp [m₁]; rw [endpointJetModulus_eval]; exact pow_ne_zero _ (sub_ne_zero.mpr h1)
          simp only [q,endpointQuotient,ite_eq_right h0,ite_eq_right h1]
          change f t = p.eval t+m₀.eval t*m₁.eval t*((f t-p.eval t)/(m₀.eval t*m₁.eval t))
          field_simp
          ring
    have Hdiff : P.eval t-f t = m₀.eval t*m₁.eval t*(z.eval t-q t) := by
      rw [HE]
      simp only [P,eval_add,eval_mul]
      ring
    rw [Hdiff,abs_mul]
    have HW : |m₀.eval t*m₁.eval t| = (t*(1-t))^n := by
      simp only [m₀,m₁,endpointJetModulus_eval,sub_zero,abs_mul,abs_pow,abs_of_nonneg ht.1]
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub,mul_pow]
    rw [HW,mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hz t ht).le (pow_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) _)

#print axioms Vienna46.polynomial_approx_rational_endpoint_jets
end Vienna46

