module
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

theorem polynomial_approx_fixed_value (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ u : ℝ[X], u.eval s = f s ∧ ∀ t ∈ Set.Icc 0 1, |u.eval t - f t| < δ := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf (δ/2) (by positivity)
  refine ⟨p+C (f s-p.eval s), by simp, ?_⟩
  intro t ht
  simp only [eval_add,eval_C]
  rw [show p.eval t + (f s - p.eval s) - f t = (p.eval t - f t) - (p.eval s - f s) by ring]
  have H := abs_sub_le (p.eval t-f t) 0 (p.eval s-f s)
  simp only [sub_zero,zero_sub,abs_neg] at H
  exact H.trans_lt (by linarith [hp s hs,hp t ht])

theorem positive_bezout_fixed_value {I : Type} [Fintype I]
    (h v : I → ℝ[X]) (w : I → ℝ)
    (hh : ∀ i t, t ∈ Set.Icc (0:ℝ) 1 → 0 < (h i).eval t)
    (hw : ∀ i, 0 < w i) (hW : (∑ i, w i) = 1)
    (hv : (∑ i, h i * v i) = 1)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ r : I → ℝ[X], (∑ i, h i * r i)=1 ∧
      (∀ i, (r i).eval s = w i / (h i).eval s) ∧
      (∀ i t, t ∈ Set.Icc (0:ℝ) 1 → 0 < (r i).eval t) := by
  classical
  let f (i : I) (t : ℝ) := w i / (h i).eval t
  have hfc (i : I) : ContinuousOn (f i) (Set.Icc 0 1) :=
    continuousOn_const.div (h i).continuous.continuousOn (fun t ht => (hh i t ht).ne')
  have hf (i : I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < f i t := div_pos (hw i) (hh i t ht)
  have hsW (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (∑ i, (h i).eval t * f i t) = 1 := by
    rw [← hW]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    field_simp [(hh i t ht).ne']
  let errorFactor (i : I) (t : ℝ) := 1 + |(v i).eval t| * (∑ j, |(h j).eval t|)
  have hfactor (i : I) (t : ℝ) : 0 < errorFactor i t := by
    dsimp [errorFactor]
    positivity
  have hfactorc (i : I) : Continuous (errorFactor i) := by
    unfold errorFactor
    fun_prop
  let g (i : I) (t : ℝ) := f i t / errorFactor i t
  have hgc (i : I) : ContinuousOn (g i) (Set.Icc 0 1) :=
    (hfc i).div (hfactorc i).continuousOn (fun t _ => (hfactor i t).ne')
  have hg (i : I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < g i t :=
    div_pos (hf i t ht) (hfactor i t)
  have hmin (i : I) : ∃ μ > 0, ∀ t ∈ Set.Icc (0:ℝ) 1, μ ≤ g i t := by
    obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s,hs⟩ (hgc i)
    exact ⟨g i z,hg i z hz,fun t ht => hmin ht⟩
  choose μ hμ hmin using hmin
  have Hne : (Finset.univ : Finset I).Nonempty := by
    by_contra! hp
    rw [hp,Finset.sum_empty] at hW
    exact zero_ne_one hW
  let δ := Finset.min' (Finset.univ.image μ) (Hne.image μ)
  have hδ : 0 < δ := by
    have hmem : δ ∈ Finset.univ.image μ := Finset.min'_mem _ _
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
    rw [show δ = μ i from hi.symm]
    exact hμ i
  have hδle (i : I) : δ ≤ μ i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hδf (i : I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      δ * errorFactor i t ≤ f i t :=
    (le_div_iff₀ (hfactor i t)).1 ((hδle i).trans (hmin i t ht))
  choose u hu hclose using fun i => polynomial_approx_fixed_value (f i) (hfc i) δ hδ s hs
  let E := 1 - ∑ j, h j * u j
  let r (i : I) := u i + v i * E
  refine ⟨r,?_,?_,?_⟩
  · simp only [r,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,hv,one_mul,E]
    ring
  · intro i
    have hE : E.eval s = 0 := by
      simp only [E,eval_sub,eval_one,eval_finsetSum,eval_mul,hu,hsW s hs,sub_self]
    simp [r,hE,hu,f]
  · intro i t ht
    have hE : E.eval t = ∑ j, (h j).eval t * (f j t - (u j).eval t) := by
      simp only [E,eval_sub,eval_one,eval_finsetSum,eval_mul,mul_sub,Finset.sum_sub_distrib,hsW t ht]
    have hEb : |E.eval t| ≤ δ * (∑ j, |(h j).eval t|) := by
      rw [hE,Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,mul_comm δ]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_sub_comm]
      exact (hclose j t ht).le
    have hbound : |(v i).eval t * E.eval t| ≤ δ * (|(v i).eval t| * ∑ j, |(h j).eval t|) := by
      rw [abs_mul]
      calc
        _ ≤ |(v i).eval t| * (δ * (∑ j, |(h j).eval t|)) := mul_le_mul_of_nonneg_left hEb (abs_nonneg _)
        _ = _ := by ring
    have hclose' := (abs_lt.mp (hclose i t ht)).1
    have hneg := neg_abs_le ((v i).eval t * E.eval t)
    have hδfi := hδf i t ht
    simp only [errorFactor, mul_add, mul_one] at hδfi
    simp only [r,eval_add,eval_mul]
    linarith

#print axioms Vienna46.positive_bezout_fixed_value
end Vienna46

