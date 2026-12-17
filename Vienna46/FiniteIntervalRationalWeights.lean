module
public import Vienna46.IntervalTentPartition

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial Filter Topology

abbrev UnitIntervalCenter := {x : ℝ // x∈Set.Icc (0:ℝ) 1}

def intervalCenterZero : UnitIntervalCenter := ⟨0,by norm_num⟩
def intervalCenterOne : UnitIntervalCenter := ⟨1,by norm_num⟩

theorem finite_interval_tent_cover (r : UnitIntervalCenter → ℝ) (hr : ∀ x, 0<r x) :
    ∃ S : Finset UnitIntervalCenter, intervalCenterZero∈S ∧ intervalCenterOne∈S ∧
      ∀ t∈Set.Icc (0:ℝ) 1, ∃ a∈S, |t-a.val|<r a := by
  classical
  let U (a : UnitIntervalCenter) := Metric.ball a.val (r a)
  have H : Set.Icc (0:ℝ) 1 ⊆ ⋃ a, U a := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,Metric.mem_ball.mpr (by simpa using hr ⟨t,ht⟩)⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover U (fun _=>Metric.isOpen_ball) H
  refine ⟨insert intervalCenterZero (insert intervalCenterOne S),by simp,by simp,?_⟩
  intro t ht
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hS ht)
  obtain ⟨haS,hU⟩ := Set.mem_iUnion.mp ha
  refine ⟨a,by simp [haS],?_⟩
  simpa [U,Metric.mem_ball,Real.dist_eq] using hU

/-- Normalize the tent cover by local polynomial denominators. The
resulting continuous weights are single rational germs at each endpoint. -/
theorem finite_interval_rational_weights (r : UnitIntervalCenter → ℝ) (p : UnitIntervalCenter → ℝ[X])
    (hr : ∀ x, 0<r x)
    (h0 : ∀ x ≠ intervalCenterZero, r x < |0-x.val|)
    (h1 : ∀ x ≠ intervalCenterOne, r x < |1-x.val|)
    (hp : ∀ x t, |t-x.val|≤r x → 0<(p x).eval t) :
    ∃ S : Finset UnitIntervalCenter, ∃ (z o : {a // a∈S}),
      z.val=intervalCenterZero ∧ o.val=intervalCenterOne ∧
      ∃ f : {a // a∈S} → ℝ → ℝ,
      (∀ a, ContinuousOn (f a) (Set.Icc 0 1)) ∧
      (∀ t∈Set.Icc (0:ℝ) 1, (∑ a, f a t*(p a.val).eval t)=1) ∧
      (∀ a t, 0 ≤ f a t) ∧
      (∀ a t, f a t ≠ 0 → |t-a.val.val|<r a.val) ∧
      (∀ a, f a =ᶠ[𝓝 0] fun t => (if a=z then 1 else 0)/((p a.val).eval t)) ∧
      (∀ a, f a =ᶠ[𝓝 1] fun t => (if a=o then 1 else 0)/((p a.val).eval t)) := by
  classical
  obtain ⟨S,hz,ho,hcover⟩ := finite_interval_tent_cover r hr
  let c (x : {a // a∈S}) := x.val.val
  let R (x : {a // a∈S}) := r x.val
  let P (x : {a // a∈S}) := p x.val
  let z : {a // a∈S} := ⟨intervalCenterZero,hz⟩
  let o : {a // a∈S} := ⟨intervalCenterOne,ho⟩
  let f (a : {a // a∈S}) (t : ℝ) := intervalTentPartition c R a t / (P a).eval t
  have HC (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : ∃ a : {a // a∈S}, |t-c a|<R a := by
    obtain ⟨a,ha,ht⟩ := hcover t ht
    exact ⟨⟨a,ha⟩,ht⟩
  have Hs (a : {a // a∈S}) (t : ℝ) (h : intervalTentPartition c R a t≠0) :
      |t-c a|<R a := by
    by_contra! hh
    exact h (by simp [intervalTentPartition,intervalTent_eq_zero _ _ _ hh])
  refine ⟨S,z,o,rfl,rfl,f,intervalTentOverPoly_continuousOn c R P _ HC (fun a t h=>hp a.val t h),
    ?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [← intervalTentPartition_sum c R t (HC t ht)]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : intervalTentPartition c R a t=0
    · simp [f,h]
    · exact div_mul_cancel₀ _ (hp a.val t (Hs a t h).le).ne'
  · intro a t
    by_cases h : intervalTentPartition c R a t=0
    · simp [f,h]
    · exact div_nonneg (div_nonneg (intervalTent_nonneg _ _ _)
        (Finset.sum_nonneg fun _ _=>intervalTent_nonneg _ _ _)) (hp a.val t (Hs a t h).le).le
  · intro a t h
    exact Hs a t (fun hh => h (by simp [f,hh]))
  · intro a
    have HE := intervalTentPartition_family_eventually c R 0 z (by simpa [c,z,R,intervalCenterZero] using hr intervalCenterZero)
      (fun b hb => h0 b.val (fun h => hb (Subtype.ext h)))
    filter_upwards [HE] with t ht
    dsimp [f,P]
    rw [ht a]
  · intro a
    have HE := intervalTentPartition_family_eventually c R 1 o (by simpa [c,o,R,intervalCenterOne] using hr intervalCenterOne)
      (fun b hb => h1 b.val (fun h => hb (Subtype.ext h)))
    filter_upwards [HE] with t ht
    dsimp [f,P]
    rw [ht a]

#print axioms Vienna46.finite_interval_rational_weights
end Vienna46

