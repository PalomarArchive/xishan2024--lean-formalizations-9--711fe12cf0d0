module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Int.Interval

@[expose] public section
namespace Vienna16
open Set

theorem finite_cos_level_interval (L U α c : ℝ) :
    {t ∈ Icc L U | Real.cos (2*t-α) = c}.Finite := by
  classical
  by_cases h : ∃ t ∈ Icc L U, Real.cos (2*t-α) = c
  · obtain ⟨t₀,ht₀,hc⟩ := h
    let x := 2*t₀-α
    let p := Real.pi
    have hp : 0 < p := Real.pi_pos
    let M := (|2*L-α| + |2*U-α| + |x|)/(2*p)
    obtain ⟨N,hN⟩ := exists_nat_gt M
    let J : Set ℤ := Icc (-(N:ℤ)) (N:ℤ)
    have hJ : J.Finite := finite_Icc _ _
    refine ((hJ.image (fun k : ℤ => (2*k*p + x + α)/2)).union
      (hJ.image (fun k : ℤ => (2*k*p - x + α)/2))).subset ?_
    intro t ht
    have Hcos : Real.cos x = Real.cos (2*t-α) := hc.trans ht.2.symm
    obtain ⟨k,hk⟩ := Real.cos_eq_cos_iff.mp Hcos
    have hat : |2*t-α| ≤ |2*L-α|+|2*U-α| := by
      rw [abs_le]
      constructor
      · have H := neg_abs_le (2*L-α)
        linarith [ht.1.1,abs_nonneg (2*U-α)]
      · have H := le_abs_self (2*U-α)
        linarith [ht.1.2,abs_nonneg (2*L-α)]
    have hka : |(k:ℝ)| ≤ M := by
      apply (le_div_iff₀ (show 0 < 2*p by positivity)).mpr
      have H : |2*(k:ℝ)*p| ≤ |2*t-α|+|x| := by
        rcases hk with h|h
        · have H1 : 2*(k:ℝ)*p = (2*t-α) - x := by change 2*t-α=2*(k:ℝ)*p+x at h; linarith
          rw [H1]
          exact abs_sub _ _
        · have H1 : 2*(k:ℝ)*p = (2*t-α) + x := by change 2*t-α=2*(k:ℝ)*p-x at h; linarith
          rw [H1]
          exact abs_add_le _ _
      rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (show (0:ℝ)<2 by norm_num)] at H
      linarith
    have hJk : k ∈ J := by
      have H := abs_lt.mp (hka.trans_lt hN)
      change -(N:ℤ) ≤ k ∧ k ≤ N
      exact ⟨by exact_mod_cast H.1.le, by exact_mod_cast H.2.le⟩
    rcases hk with hk|hk
    · left
      refine ⟨k,hJk,?_⟩
      change 2*t-α=2*(k:ℝ)*p+x at hk
      linarith
    · right
      refine ⟨k,hJk,?_⟩
      change 2*t-α=2*(k:ℝ)*p-x at hk
      linarith
  · apply Set.Finite.subset Set.finite_empty
    intro t ht
    exact False.elim (h ⟨t,ht.1,ht.2⟩)

theorem affine_trig_identically_zero_or_finite (L U a b c : ℝ) :
    (∀ t : ℝ, a*Real.cos (2*t)+b*Real.sin (2*t)+c = 0) ∨
      {t ∈ Icc L U | a*Real.cos (2*t)+b*Real.sin (2*t)+c = 0}.Finite := by
  let z := (a:ℂ)+(b:ℂ)*Complex.I
  by_cases hz : z = 0
  · have ha : a = 0 := by simpa [z,Complex.mul_re] using congrArg Complex.re hz
    have hb : b = 0 := by simpa [z,Complex.mul_im] using congrArg Complex.im hz
    by_cases h : c = 0
    · left; simp [ha,hb,h]
    · right; simp [ha,hb,h]
  · right
    let p := ‖z‖
    have hp : 0 < p := norm_pos_iff.mpr hz
    apply (finite_cos_level_interval L U (Complex.arg z) (-c/p)).subset
    intro t ht
    refine ⟨ht.1,?_⟩
    have Hcos : Real.cos (Complex.arg z) = a/p := by simpa [z,p,Complex.mul_re] using Complex.cos_arg hz
    have Hsin : Real.sin (Complex.arg z) = b/p := by simpa [z,p,Complex.mul_im] using Complex.sin_arg z
    rw [Real.cos_sub,Hcos,Hsin]
    field_simp
    linarith [ht.2]

end Vienna16
