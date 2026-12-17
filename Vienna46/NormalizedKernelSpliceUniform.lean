module
public import Vienna46.FiniteIntervalRationalWeights

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial Filter Topology
variable {I : Type}

noncomputable def normalizedLocalJet (v₀ : I → ℝ[X]) (v : UnitIntervalCenter → I → ℝ[X])
    (i₀ : I) (t : UnitIntervalCenter) : I → ℝ[X] :=
  v t - (v t i₀) • v₀

/-- A finite rational-germ splice for arbitrary local polynomial kernel
vectors. The polynomial scalar component is kept exactly one even after
approximating the weights. -/
theorem normalized_kernel_splice_uniform (K : Submodule ℝ[X] (I → ℝ[X])) (i₀ : I)
    (v₀ : I → ℝ[X]) (v : UnitIntervalCenter → I → ℝ[X])
    (r : UnitIntervalCenter → ℝ) (hr : ∀ x, 0<r x)
    (h0 : ∀ x ≠ intervalCenterZero, r x < |0-x.val|)
    (h1 : ∀ x ≠ intervalCenterOne, r x < |1-x.val|)
    (hv₀ : v₀∈K) (hNorm : v₀ i₀=1) (hv : ∀ x, v x∈K)
    (hp : ∀ x t, |t-x.val|≤r x → 0<(v x i₀).eval t)
    (n : ℕ) (hn : 0<n) :
    ∃ S : Finset UnitIntervalCenter, ∃ f : {a // a∈S} → ℝ → ℝ,
      (∀ a t, 0≤f a t) ∧
      (∀ a t, f a t≠0 → |t-a.val.val|<r a.val) ∧
      (∀ t∈Set.Icc (0:ℝ) 1, (∑ a, f a t*(v a.val i₀).eval t)=1) ∧
      (∀ a, ContinuousOn (f a) (Set.Icc 0 1)) ∧
      (∀ᶠ t in 𝓝 0, ∀ i, (∑ a, f a t*(v a.val i).eval t) =
        (v intervalCenterZero i).eval t / (v intervalCenterZero i₀).eval t) ∧
      (∀ᶠ t in 𝓝 1, ∀ i, (∑ a, f a t*(v a.val i).eval t) =
        (v intervalCenterOne i).eval t / (v intervalCenterOne i₀).eval t) ∧
      ∀ ε>0, ∃ w : I → ℝ[X], w∈K ∧ w i₀=1 ∧
      (∀ i, endpointJetModulus 0 n ∣ v intervalCenterZero i - v intervalCenterZero i₀ * w i) ∧
      (∀ i, endpointJetModulus 1 n ∣ v intervalCenterOne i - v intervalCenterOne i₀ * w i) ∧
      ∀ i t, t∈Set.Icc (0:ℝ) 1 →
        |(w i).eval t - (∑ a, f a t * (v a.val i).eval t)| ≤
          ε*(t*(1-t))^n * (∑ a : {x // x∈S}, |(normalizedLocalJet v₀ v i₀ a.val i).eval t|) := by
  classical
  let p (x : UnitIntervalCenter) := v x i₀
  obtain ⟨S,z,o,hz,ho,f,hf,hSum,hfN,hfSupport,hF₀,hF₁⟩ :=
    finite_interval_rational_weights r p hr h0 h1 hp
  let R (a : {x // x∈S}) := normalizedLocalJet v₀ v i₀ a.val
  have hR (a : {x // x∈S}) : R a∈K := K.sub_mem (hv a.val) (K.smul_mem _ hv₀)
  have hZ (a : {x // x∈S}) : R a i₀=0 := by simp [R,normalizedLocalJet,hNorm]
  let A₀ (a : {x // x∈S}) : ℝ[X] := if a=z then 1 else 0
  let A₁ (a : {x // x∈S}) : ℝ[X] := if a=o then 1 else 0
  let B₀ (a : {x // x∈S}) : ℝ[X] := p z.val
  let B₁ (a : {x // x∈S}) : ℝ[X] := p o.val
  have hB₀ (a : {x // x∈S}) : (B₀ a).eval 0≠0 :=
    (hp z.val 0 (by simpa [hz,intervalCenterZero] using (hr z.val).le)).ne'
  have hB₁ (a : {x // x∈S}) : (B₁ a).eval 1≠0 :=
    (hp o.val 1 (by simpa [ho,intervalCenterOne] using (hr o.val).le)).ne'
  have hf₀ (a : {x // x∈S}) : f a =ᶠ[𝓝 0] fun t => (A₀ a).eval t/(B₀ a).eval t := by
    filter_upwards [hF₀ a] with t ht
    by_cases h : a=z
    · subst a; simpa [A₀,B₀] using ht
    · simp [ht,h,A₀]
  have hf₁ (a : {x // x∈S}) : f a =ᶠ[𝓝 1] fun t => (A₁ a).eval t/(B₁ a).eval t := by
    filter_upwards [hF₁ a] with t ht
    by_cases h : a=o
    · subst a; simpa [A₁,B₁] using ht
    · simp [ht,h,A₁]
  have H₀ := Filter.eventually_all.mpr hF₀
  have H₁ := Filter.eventually_all.mpr hF₁
  refine ⟨S,f,hfN,hfSupport,hSum,hf,?_,?_,?_⟩
  · filter_upwards [H₀] with t ht
    intro i
    simp_rw [ht]
    rw [Finset.sum_eq_single z]
    · simp [hz,p,div_eq_mul_inv,mul_comm]
    · intro j _ hj
      simp [hj]
    · simp
  · filter_upwards [H₁] with t ht
    intro i
    simp_rw [ht]
    rw [Finset.sum_eq_single o]
    · simp [ho,p,div_eq_mul_inv,mul_comm]
    · intro j _ hj
      simp [hj]
    · simp
  intro ε hε
  obtain ⟨w,Q,hW,hw,hScalar,hQ₀,hQ₁,herror⟩ :=
    polynomial_kernel_approx_keep_jets K i₀ v₀ R hv₀ hNorm hR hZ f A₀ B₀ A₁ B₁ hf hB₀ hB₁ hf₀ hf₁ n hn ε hε
  refine ⟨w,hw,hScalar,?_,?_,?_⟩
  · intro i
    have H (a : {x // x∈S}) : endpointJetModulus 0 n ∣ (A₀ a - p z.val * Q a)*R a i :=
      (hQ₀ a).mul_right _
    have HS := Finset.dvd_sum (fun a (_ : a∈Finset.univ) => H a)
    have HE : v z.val i-p z.val*w i = ∑ a, (A₀ a-p z.val*Q a)*R a i := by
      simp only [hW,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,
        sub_mul,Finset.sum_sub_distrib]
      have E : (∑ a : {x // x∈S}, A₀ a*R a i)= R z i := by simp [A₀,ite_mul]
      rw [E]
      simp only [R,normalizedLocalJet,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,p]
      simp_rw [mul_assoc]
      ring
    rw [← HE,hz] at HS
    exact HS
  · intro i
    have H (a : {x // x∈S}) : endpointJetModulus 1 n ∣ (A₁ a-p o.val*Q a)*R a i :=
      (hQ₁ a).mul_right _
    have HS := Finset.dvd_sum (fun a (_ : a∈Finset.univ) => H a)
    have HE : v o.val i-p o.val*w i = ∑ a, (A₁ a-p o.val*Q a)*R a i := by
      simp only [hW,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,
        sub_mul,Finset.sum_sub_distrib]
      have E : (∑ a : {x // x∈S}, A₁ a*R a i)= R o i := by simp [A₁,ite_mul]
      rw [E]
      simp only [R,normalizedLocalJet,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,p]
      simp_rw [mul_assoc]
      ring
    rw [← HE,ho] at HS
    exact HS
  · intro i t ht
    have HE : smoothKernelCombination v₀ R f t i = ∑ a, f a t*(v a.val i).eval t := by
      simp only [smoothKernelCombination,R,normalizedLocalJet,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        eval_sub,eval_mul,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
      have HH : (∑ a : {x // x∈S}, f a t * (v a.val i₀).eval t)=1 := hSum t ht
      rw [HH]
      ring
    simpa [HE,R] using herror i t ht

#print axioms Vienna46.normalized_kernel_splice_uniform
end Vienna46

