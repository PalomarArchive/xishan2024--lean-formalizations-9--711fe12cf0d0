module
public import Vienna46.KernelApproxKeepJets

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial Filter Topology
variable {A : Type} [Fintype A]

noncomputable def intervalTent (center radius t : ℝ) : ℝ := max 0 (radius-|t-center|)

theorem intervalTent_nonneg (c r t : ℝ) : 0 ≤ intervalTent c r t := le_max_left _ _

theorem intervalTent_pos_iff (c r t : ℝ) : 0 < intervalTent c r t ↔ |t-c|<r := by
  unfold intervalTent
  simp [sub_pos]

theorem intervalTent_eq_zero (c r t : ℝ) (h : r≤|t-c|) : intervalTent c r t=0 :=
  max_eq_left (sub_nonpos.mpr h)

theorem intervalTent_continuous (c r : ℝ) : Continuous (intervalTent c r) := by
  unfold intervalTent; fun_prop

noncomputable def intervalTentSum (c r : A → ℝ) (t : ℝ) : ℝ :=
  ∑ a, intervalTent (c a) (r a) t

noncomputable def intervalTentPartition (c r : A → ℝ) (a : A) (t : ℝ) : ℝ :=
  intervalTent (c a) (r a) t / intervalTentSum c r t

theorem intervalTentSum_pos (c r : A → ℝ) (t : ℝ) (hcover : ∃ a, |t-c a|<r a) :
    0 < intervalTentSum c r t := by
  obtain ⟨a,ha⟩ := hcover
  exact Finset.sum_pos' (by intro j _; exact intervalTent_nonneg _ _ _)
    ⟨a,Finset.mem_univ _,(intervalTent_pos_iff _ _ _).2 ha⟩

theorem intervalTentPartition_sum (c r : A → ℝ) (t : ℝ) (hcover : ∃ a, |t-c a|<r a) :
    (∑ a, intervalTentPartition c r a t)=1 := by
  unfold intervalTentPartition
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ (intervalTentSum_pos c r t hcover).ne'

variable [DecidableEq A] in
theorem intervalTentPartition_family_eventually (c r : A → ℝ) (s : ℝ) (a₀ : A)
    (ha₀ : |s-c a₀|<r a₀) (hexcl : ∀ a, a ≠ a₀ → r a < |s-c a|) :
    ∀ᶠ t in 𝓝 s, ∀ a, intervalTentPartition c r a t = (if a=a₀ then 1 else 0) := by
  classical
  have H (a : A) : ∀ᶠ t in 𝓝 s, intervalTentPartition c r a t = if a=a₀ then 1 else 0 := by
    by_cases h : a=a₀
    · subst a
      have H0 : ∀ᶠ t in 𝓝 s, |t-c a₀|<r a₀ :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt continuousAt_const ha₀
      have H1 : ∀ᶠ t in 𝓝 s, ∀ a, a ≠ a₀ → r a < |t-c a| := Filter.eventually_all.mpr fun a => by
        by_cases he : a=a₀
        · exact Filter.Eventually.of_forall fun _ hh => False.elim (hh he)
        · exact (continuousAt_const.eventually_lt
            (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt (hexcl a he)).mono
            (fun _ H _ => H)
      filter_upwards [H0,H1] with t ht ht'
      have HS : intervalTentSum c r t = intervalTent (c a₀) (r a₀) t := by
        unfold intervalTentSum
        rw [Finset.sum_eq_single a₀]
        · intro a _ h
          exact intervalTent_eq_zero _ _ _ (ht' a h).le
        · simp
      simp [intervalTentPartition,HS,div_self ((intervalTent_pos_iff _ _ _).2 ht).ne']
    · have HH : ∀ᶠ t in 𝓝 s, r a < |t-c a| := continuousAt_const.eventually_lt
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt (hexcl a h)
      filter_upwards [HH] with t ht
      simp [intervalTentPartition,h,intervalTent_eq_zero _ _ _ ht.le]
  exact Filter.eventually_all.mpr H

/-- The weight divided by a positive local polynomial denominator is
continuous even where that denominator vanishes, since the weight is
identically zero off its closed tent support. -/
theorem intervalTentOverPoly_continuousOn (c r : A → ℝ) (p : A → ℝ[X])
    (K : Set ℝ) (hcover : ∀ t ∈ K, ∃ a, |t-c a|<r a)
    (hdenom : ∀ a t, |t-c a|≤r a → 0<(p a).eval t) (a : A) :
    ContinuousOn (fun t => intervalTentPartition c r a t/(p a).eval t) K := by
  have hsum : Continuous (intervalTentSum c r) := by
    unfold intervalTentSum
    exact continuous_finsetSum _ fun b _ => intervalTent_continuous _ _
  intro t ht
  by_cases hb : |t-c a|≤r a
  · exact ((intervalTent_continuous _ _).continuousAt.div hsum.continuousAt
      (intervalTentSum_pos c r t (hcover t ht)).ne' |>.div (p a).continuous.continuousAt (hdenom a t hb).ne').continuousWithinAt
  · have HH : ∀ᶠ u in 𝓝 t, r a < |u-c a| := continuousAt_const.eventually_lt
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt (lt_of_not_ge hb)
    have HE : (fun u => intervalTentPartition c r a u/(p a).eval u) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [HH] with u hu
      simp [intervalTentPartition,intervalTent_eq_zero _ _ _ hu.le]
    exact (continuousAt_const.congr HE.symm).continuousWithinAt

#print axioms Vienna46.intervalTentPartition_family_eventually
#print axioms Vienna46.intervalTentOverPoly_continuousOn
end Vienna46

