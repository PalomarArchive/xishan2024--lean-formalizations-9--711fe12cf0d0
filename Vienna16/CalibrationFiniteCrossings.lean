module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace Vienna16
open Set

/-- A continuous calibration whose scalar derivative is bounded off a finite
set has the same Lipschitz constant across all those crossings. -/
theorem calibration_crossings_le (f : ℝ → ℝ) (B : Finset ℝ) (K a b : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ B → ∃ d, HasDerivAt f d t ∧ |d| ≤ K) :
    |f b - f a| ≤ K*(b-a) := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    have H (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
        (hder : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ d ≤ K) :
        f b-f a ≤ K*(b-a) := by
      let G := fun t => K*t-f t
      have hh (t : ℝ) (ht : t ∈ interior (Icc a b)) :
          ∃ d, HasDerivAt G d t ∧ 0 ≤ d := by
        rw [interior_Icc] at ht
        obtain ⟨d,h,hh⟩ := hder t ht
        refine ⟨K-d, ?_, sub_nonneg.mpr hh⟩
        convert ((hasDerivAt_id t).const_mul K).sub h using 1
        · rfl
        · simp
      have hGc : ContinuousOn G (Icc a b) := ((continuous_const.mul continuous_id).continuousOn).sub hf
      have hG := monotoneOn_of_deriv_nonneg (convex_Icc a b)
        hGc
        (fun t ht => (hh t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hh t ht).choose_spec.1.deriv]; exact (hh t ht).choose_spec.2)
      have hg := hG (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
      change K*a-f a ≤ K*b-f b at hg
      linarith
    apply abs_le.mpr
    constructor
    · have HH := H (fun t => -f t) hc.neg (fun t ht => by
        obtain ⟨d,h,hh⟩ := hd t ht (by simp)
        exact ⟨-d,h.neg,(neg_le_abs d).trans hh⟩)
      linarith
    · exact H f hc (fun t ht => by
        obtain ⟨d,h,hh⟩ := hd t ht (by simp)
        exact ⟨d,h,(le_abs_self _).trans hh⟩)
  | insert c B hn ih =>
    by_cases H : c ∈ Ioo a b
    · have Ha := ih a c H.1.le (hc.mono (Icc_subset_Icc_right H.2.le)) (fun t ht htb =>
        hd t ⟨ht.1,ht.2.trans H.2⟩ (by simpa only [Finset.mem_insert,not_or] using And.intro ht.2.ne htb))
      have Hb := ih c b H.2.le (hc.mono (Icc_subset_Icc_left H.1.le)) (fun t ht htb =>
        hd t ⟨H.1.trans ht.1,ht.2⟩ (by simpa only [Finset.mem_insert,not_or] using And.intro ht.1.ne' htb))
      calc
        _ = |(f b-f c)+(f c-f a)| := by congr 1; ring
        _ ≤ |f b-f c|+|f c-f a| := abs_add_le ..
        _ ≤ _ := by linarith
    · exact ih a b hab hc (fun t ht htb =>
        hd t ht (by
          rw [Finset.mem_insert,not_or]
          exact ⟨fun e => H (e ▸ ht),htb⟩))

end Vienna16
