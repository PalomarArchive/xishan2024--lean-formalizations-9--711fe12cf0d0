module
public import Vienna16.PaddingHead
public import Vienna16.PaddingConcreteSpeed

@[expose] public section
namespace Vienna16
open scoped BigOperators

noncomputable def normalizedPaddingHead {h : ℕ} (v : State (1+h)) : State 1 :=
  fun b => ((‖projectedCoordinates (zeroAuxCoordinates (auxiliarySuffix h)) v‖⁻¹ : ℝ) : ℂ) *
    restrictPaddingHead v b

noncomputable def normalizedSuffixCoordinates {h : ℕ} (v : State (1+h)) :
    EuclideanSpace ℂ {b // b ∈ zeroAuxCoordinates (auxiliarySuffix h)} :=
  let y := projectedCoordinates (zeroAuxCoordinates (auxiliarySuffix h)) v
  ‖y‖⁻¹ • y

theorem normalizedSuffixCoordinates_norm {h : ℕ} (v : State (1+h))
    (hv : projectedCoordinates (zeroAuxCoordinates (auxiliarySuffix h)) v ≠ 0) :
    ‖normalizedSuffixCoordinates v‖ = 1 := by
  have H := norm_pos_iff.mpr hv
  simp [normalizedSuffixCoordinates, norm_smul, inv_mul_cancel₀ H.ne']

theorem normalizedPaddingHead_energy {h : ℕ} (v : State (1+h))
    (hv : projectedCoordinates (zeroAuxCoordinates (auxiliarySuffix h)) v ≠ 0) :
    energy (normalizedPaddingHead v) = 1 := by
  classical
  have H := congrArg (fun x : ℝ => x^2) (normalizedSuffixCoordinates_norm v hv)
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    one_pow] at H
  unfold energy
  rw [← H]
  apply Fintype.sum_equiv (paddingHeadIndex h)
  intro b
  simp only [Complex.normSq_eq_norm_sq]
  rfl

theorem normalizedPaddingHead_dot {h : ℕ} (v w : State (1+h)) :
    star (normalizedPaddingHead v) ⬝ᵥ normalizedPaddingHead w =
      inner ℂ (normalizedSuffixCoordinates v) (normalizedSuffixCoordinates w) := by
  classical
  rw [PiLp.inner_apply]
  unfold dotProduct
  apply Fintype.sum_equiv (paddingHeadIndex h)
  intro b
  rw [RCLike.inner_apply']
  rfl

theorem normalizedPaddingHead_ray_le_realAngle {h : ℕ} (v w : State (1+h)) :
    Real.arccos ‖star (normalizedPaddingHead v) ⬝ᵥ normalizedPaddingHead w‖ ≤
      Real.arccos (inner ℝ (normalizedSuffixCoordinates v) (normalizedSuffixCoordinates w)) := by
  rw [normalizedPaddingHead_dot]
  apply Real.antitone_arccos
  have H : inner ℝ (normalizedSuffixCoordinates v) (normalizedSuffixCoordinates w) =
      (inner ℂ (normalizedSuffixCoordinates v) (normalizedSuffixCoordinates w)).re := by
    rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.inner,RCLike.inner_apply]
  rw [H]
  exact Complex.re_le_norm _

end Vienna16
