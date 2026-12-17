module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Vienna46.Gram

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Filter Topology

/-- Distinct real exponentials on an arbitrary nonempty open set are
linearly independent. Eliminating one exponent at a time by differentiation
avoids any limiting assumptions on that open set. -/
theorem exponential_coeff_eq_zero (s : Finset ℝ) (W : Set ℝ)
    (hW : IsOpen W) (hne : W.Nonempty) (c : ℝ → ℝ)
    (h : ∀ t ∈ W, ∑ z ∈ s, c z * Real.exp (t*z) = 0) :
    ∀ z ∈ s, c z = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | insert a s ha ih =>
    have hd (t : ℝ) (ht : t ∈ W) :
        ∑ z ∈ insert a s, (c z * z) * Real.exp (t*z) = 0 := by
      have hd' : HasDerivAt (fun y => ∑ z ∈ insert a s, c z * Real.exp (y*z))
          (∑ z ∈ insert a s, (c z*z) * Real.exp (t*z)) t := by
        apply HasDerivAt.fun_sum
        intro z _
        have hz := (Real.hasDerivAt_exp (t*z)).comp t ((hasDerivAt_id t).mul_const z)
        convert hz.const_mul (c z) using 1; simp; ring
      have he : (fun y => ∑ z ∈ insert a s, c z * Real.exp (y*z)) =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [hW.eventually_mem ht] with y hy
        exact h y hy
      exact hd'.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)
    have hdiff (t : ℝ) (ht : t ∈ W) :
        ∑ z ∈ s, (c z * (z-a)) * Real.exp (t*z) = 0 := by
      have ht1 := h t ht
      have ht2 := hd t ht
      have ht3 : (∑ z ∈ insert a s, c z * Real.exp (t*z)) * a = 0 := by rw [ht1,zero_mul]
      simp_rw [Finset.sum_mul] at ht3
      have heq : (∑ z ∈ insert a s, (c z * (z-a)) * Real.exp (t*z)) =
          (∑ z ∈ insert a s, (c z * z) * Real.exp (t*z)) -
          (∑ z ∈ insert a s, (c z * Real.exp (t*z))*a) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z _
        ring
      rw [ht2,ht3,sub_self, Finset.sum_insert ha, sub_self,mul_zero,zero_mul,zero_add] at heq
      exact heq
    have hzero (z : ℝ) (hz : z ∈ s) : c z = 0 := by
      have hh := ih (fun z => c z*(z-a)) hdiff z hz
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (fun he => ha (he ▸ hz)))
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · obtain ⟨t,ht⟩ := hne
      have h' := h t ht
      rw [Finset.sum_insert ha] at h'
      rw [Finset.sum_eq_zero (fun x hx => by rw [hzero x hx,zero_mul]),add_zero] at h'
      exact (mul_eq_zero.mp h').resolve_right (Real.exp_ne_zero _)
    · exact hzero z hz

theorem complex_exponential_coeff_eq_zero (s : Finset ℝ) (W : Set ℝ)
    (hW : IsOpen W) (hne : W.Nonempty) (c : ℝ → ℂ)
    (h : ∀ t ∈ W, ∑ z ∈ s, c z * (Real.exp (t*z) : ℂ) = 0) :
    ∀ z ∈ s, c z = 0 := by
  have hr (t : ℝ) (ht : t ∈ W) : ∑ z ∈ s, (c z).re * Real.exp (t*z) = 0 := by
    simpa [Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.mul_im] using congrArg Complex.re (h t ht)
  have hi (t : ℝ) (ht : t ∈ W) : ∑ z ∈ s, (c z).im * Real.exp (t*z) = 0 := by
    simpa [Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.mul_re] using congrArg Complex.im (h t ht)
  intro z hz
  exact Complex.ext (exponential_coeff_eq_zero s W hW hne (fun a => (c a).re) hr z hz)
    (exponential_coeff_eq_zero s W hW hne (fun a => (c a).im) hi z hz)

#print axioms Vienna46.complex_exponential_coeff_eq_zero
end Vienna46
