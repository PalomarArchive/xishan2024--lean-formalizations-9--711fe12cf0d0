module
public import Vienna16.RateIntervalHigh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
@[expose] public section
namespace Vienna16
open scoped BigOperators

theorem cosh_le_exp_sq_half (x : ℝ) : Real.cosh x ≤ Real.exp (x^2/2) := by
  suffices H : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x^2/2) by
    by_cases hx : 0 ≤ x
    · exact H x hx
    · simpa [Real.cosh_neg] using H (-x) (by linarith)
  intro y hy
  let g (t : ℝ) := t * Real.cosh t - Real.sinh t
  have hg (t : ℝ) : HasDerivAt g (t*Real.sinh t) t := by
    convert (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)) using 1
    · funext z; rfl
    · simp
  have hs (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
  have hgm : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg t).deriv]
      exact mul_nonneg (interior_subset ht) (hs t (interior_subset ht))
  have hge (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t := by
    have hh := hgm (show (0 : ℝ) ∈ Set.Ici 0 by exact le_rfl) (show t ∈ Set.Ici 0 from ht) ht
    simpa [g] using hh
  let f (t : ℝ) := t^2/2 - Real.log (Real.cosh t)
  have hf (t : ℝ) : HasDerivAt f (t - Real.sinh t / Real.cosh t) t := by
    have hsq : HasDerivAt (fun s : ℝ => s^2/2) t t := by
      convert ((hasDerivAt_id t).pow 2).div_const (2 : ℝ) using 1 <;> norm_num
    have hl := (Real.hasDerivAt_log (Real.cosh_pos t).ne').comp t (Real.hasDerivAt_cosh t)
    convert hsq.sub hl using 1
    · funext z; rfl
    · rw [div_eq_mul_inv, mul_comm (Real.sinh t)]
  have hfm : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t _ => (hf t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf t).deriv]
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (Real.cosh_pos t)).2
      exact sub_nonneg.mp (hge t (interior_subset ht))
  have hfe := hfm (show (0 : ℝ) ∈ Set.Ici 0 by exact le_rfl) (show y ∈ Set.Ici 0 from hy) hy
  have hzero : f 0 = 0 := by norm_num [f, Real.cosh_zero]
  rw [hzero] at hfe
  have hlog : Real.log (Real.cosh y) ≤ y^2/2 := sub_nonneg.mp hfe
  simpa [Real.exp_log (Real.cosh_pos y)] using Real.exp_le_exp.mpr hlog
def signBit (b : Bool) : ℝ := if b then 1 else -1

noncomputable def signedSum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∑ i, a i * signBit (b i)

theorem sign_exp_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) :
    ∑ b : ι → Bool, Real.exp (t * signedSum a b) ≤
      (2:ℝ)^Fintype.card ι * Real.exp (t^2 * (∑ i, a i ^ 2) / 2) := by
  classical
  have he : (∑ b : ι → Bool, Real.exp (t * signedSum a b)) =
      ∏ i, ∑ j : Bool, Real.exp (t * (a i * signBit j)) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [signedSum, Finset.mul_sum, Real.exp_sum]
  rw [he]
  have hb (i : ι) : (∑ j : Bool, Real.exp (t * (a i * signBit j))) =
      2 * Real.cosh (t*a i) := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp [signBit]
    ring
  simp_rw [hb]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (∏ i, Real.cosh (t*a i)) ≤ ∏ i, Real.exp ((t*a i)^2/2) :=
      Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos (t*a i)).le)
        (fun i _ => cosh_le_exp_sq_half _)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem card_signedSum_ge_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (z t : ℝ)
    (ht : 0 ≤ t) :
    ((Finset.univ.filter (fun b : ι → Bool => z ≤ signedSum a b)).card : ℝ) ≤
      (2:ℝ)^Fintype.card ι * Real.exp (t^2 * (∑ i, a i ^ 2) / 2 - t*z) := by
  classical
  let bad : Finset (ι → Bool) := Finset.univ.filter (fun b => z ≤ signedSum a b)
  have h1 : (bad.card : ℝ) * Real.exp (t*z) ≤ ∑ b ∈ bad, Real.exp (t * signedSum a b) := by
    calc
      _ = ∑ _b ∈ bad, Real.exp (t*z) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun b hb => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hb).2 ht))
  have h2 : (∑ b ∈ bad, Real.exp (t * signedSum a b)) ≤ ∑ b, Real.exp (t * signedSum a b) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
  have hh := (h1.trans h2).trans (sign_exp_sum_le a t)
  have HD := (le_div_iff₀ (Real.exp_pos (t*z))).mpr hh
  rw [mul_div_assoc, ← Real.exp_sub] at HD
  exact HD

/-- Deterministic counting form of the one-sided Rademacher tail bound.
The squared norm of the coefficients is bounded by the positive budget V. -/
theorem card_signedSum_ge_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {z V : ℝ} (hz : 0 ≤ z) (hV : 0 < V) (ha : ∑ i, a i ^ 2 ≤ V) :
    ((Finset.univ.filter (fun b : ι → Bool => z ≤ signedSum a b)).card : ℝ) ≤
      (2:ℝ)^Fintype.card ι * Real.exp (-(z^2)/(2*V)) := by
  have hb := card_signedSum_ge_le a z (z/V) (div_nonneg hz hV.le)
  refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  calc
    (z/V)^2 * (∑ i, a i ^ 2) / 2 - z/V*z ≤ (z/V)^2 * V / 2 - z/V*z :=
      sub_le_sub_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) (by positivity)) _
    _ = _ := by field_simp; ring

end Vienna16

#print axioms Vienna16.card_signedSum_ge_gaussian

