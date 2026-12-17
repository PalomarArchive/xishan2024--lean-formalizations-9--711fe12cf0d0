module
public import Vienna16.ExactCubicCost
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix Matrix.Norms.L2Operator

section Rotation
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Sharp displacement and tangent remainder for a contracting orbit with
generator of norm at most one. Applies also to reverse signed Pauli pulses. -/
theorem contraction_orbit_bounds (U : ℝ → R) (A : R)
    (hU0 : U 0 = 1) (hU : ∀ t, ‖U t‖ ≤ 1) (hA : ‖A‖ ≤ 1)
    (hder : ∀ t, HasDerivAt U (U t * A) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U t - 1‖ ≤ t ∧ ‖U t - 1 - t • A‖ ≤ t^2/2 := by
  have hlin (x : ℝ) (hx : 0 ≤ x) : ‖U x - 1‖ ≤ x := by
    have hb (y : ℝ) (_ : y ∈ Set.Icc (0:ℝ) x) : ‖U y*A‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul (hU y) hA (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hder y).hasDerivWithinAt) hb (convex_Icc (0:ℝ) x)
      (show 0 ∈ Set.Icc (0:ℝ) x from ⟨le_rfl,hx⟩)
      (show x ∈ Set.Icc (0:ℝ) x from ⟨hx,le_rfl⟩)
    simpa only [hU0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx, one_mul] using hh
  refine ⟨hlin t ht, ?_⟩
  let F (x : ℝ) := U x - 1 - x • A
  let dF (x : ℝ) := (U x - 1) * A
  have hF (x : ℝ) : HasDerivAt F (dF x) x := by
    convert (((hder x).sub_const 1).sub ((hasDerivAt_id x).smul_const A)) using 1
    · funext y; rfl
    · simp [dF, sub_mul]
  have hc : Continuous dF :=
    ((continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt).sub continuous_const).mul continuous_const
  have hin := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable 0 t)
  have hz : F 0 = 0 := by simp [F,hU0]
  rw [hz,sub_zero] at hin
  change ‖F t‖ ≤ _
  rw [← hin]
  apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
  have hh : (∫ x in (0:ℝ)..t, x) = t^2/2 := by
    have hder' (x : ℝ) : HasDerivAt (fun y : ℝ => y^2/2) x x := by
      convert ((hasDerivAt_id x).pow 2).div_const (2:ℝ) using 1 <;> norm_num
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder' x)
      (continuous_id.intervalIntegrable 0 t)
  rw [← hh]
  apply intervalIntegral.integral_mono_on ht (hc.norm.intervalIntegrable 0 t) (continuous_id.intervalIntegrable 0 t)
  intro x hx
  exact (norm_mul_le _ _).trans
    ((mul_le_mul (hlin x hx.1) hA (norm_nonneg _) hx.1).trans_eq (mul_one _))

end Rotation

theorem involution_rotation_hasDerivAt {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (A : R) (hA : A*A = -1) (t : ℝ) :
    HasDerivAt (cubicRotation A) (cubicRotation A t * A) t := by
  have hf : HasDerivAt (fun x : ℝ => (1 : R) + (1-Real.cos x) • (A*A) + Real.sin x • A)
      (Real.sin t • (A*A) + Real.cos t • A) t := by
    convert ((((Real.hasDerivAt_cos t).const_sub 1).smul_const (A*A)).const_add (1:R)).add
      ((Real.hasDerivAt_sin t).smul_const A) using 1
    simp
  convert hf using 1
  · rfl
  · unfold cubicRotation
    rw [add_mul, add_mul, one_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hA]
    simp [sub_smul, add_comm]

theorem matrix_involution_rotation_bounds {m : ℕ} (A : MatrixState m)
    (hA : A*A = -1) (hs : star A = -A) {t : ℝ} (ht : 0 ≤ t) :
    ‖cubicRotation A t - 1‖ ≤ t ∧ ‖cubicRotation A t - 1 - t • A‖ ≤ t^2/2 := by
  have hU : star A*A = 1 := by rw [hs, neg_mul, hA, neg_neg]
  have hcube : A*A*A = -A := by rw [hA, neg_mul, one_mul]
  exact contraction_orbit_bounds (cubicRotation A) A (cubicRotation_zero A)
    (fun x => (norm_of_unitary_matrix _ (cubicRotation_unitary A hcube hs x).1).le)
    (norm_of_unitary_matrix A hU).le
    (involution_rotation_hasDerivAt A hA) ht

theorem pauli_rotation_bounds {m : ℕ} (P : PauliWord m) (t : ℝ) :
    ‖cubicRotation (pauliGenerator P) t - 1‖ ≤ |t| ∧
    ‖cubicRotation (pauliGenerator P) t - 1 - t • pauliGenerator P‖ ≤ |t|^2/2 := by
  by_cases h : 0 ≤ t
  · simpa [abs_of_nonneg h] using matrix_involution_rotation_bounds
      (pauliGenerator P) (pauliGenerator_sq P) (pauliGenerator_star P) h
  · have hn : 0 ≤ -t := by linarith
    have hh := matrix_involution_rotation_bounds (-(pauliGenerator P))
      (by simp [pauliGenerator_sq]) (by simp [pauliGenerator_star]) hn
    simpa only [cubicRotation, Real.cos_neg, Real.sin_neg, neg_mul_neg, neg_smul, smul_neg,
      neg_neg, abs_of_nonpos (not_le.mp h).le] using hh

end Vienna16
#print axioms Vienna16.pauli_rotation_bounds

