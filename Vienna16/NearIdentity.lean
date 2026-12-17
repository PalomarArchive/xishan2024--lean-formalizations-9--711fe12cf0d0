module

public import Vienna16.Model
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section
namespace Vienna16

/-- Near the identity, equality of squares fixes the real part of a unitary.
Stated for any real normed algebra with a submultiplicative norm. -/
theorem eq_of_sq_eq_near_one {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {A B : R} (h : A * A = B * B) (hA : ‖A - 1‖ < 1) (hB : ‖B - 1‖ < 1) :
    A = B := by
  let E := A - B
  have hE : E + E = -((A - 1) * E + E * (B - 1)) := by
    calc
      E + E = -((A - 1) * E + E * (B - 1)) + (A * A - B * B) := by
        dsimp [E]
        noncomm_ring
      _ = _ := by rw [h, sub_self, add_zero]
  have hnorm : ‖E + E‖ = 2 * ‖E‖ := by
    rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hineq : 2 * ‖E‖ ≤ (‖A - 1‖ + ‖B - 1‖) * ‖E‖ := by
    calc
      2 * ‖E‖ = ‖E + E‖ := hnorm.symm
      _ = ‖(A - 1) * E + E * (B - 1)‖ := by rw [hE, norm_neg]
      _ ≤ ‖(A - 1) * E‖ + ‖E * (B - 1)‖ := norm_add_le _ _
      _ ≤ ‖A - 1‖ * ‖E‖ + ‖E‖ * ‖B - 1‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = _ := by ring
  by_contra hab
  have hepos : 0 < ‖E‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hlt : (‖A - 1‖ + ‖B - 1‖) * ‖E‖ < 2 * ‖E‖ :=
    mul_lt_mul_of_pos_right (by linarith) hepos
  exact (not_lt_of_ge hineq) hlt

/-- The real part of a unitary is determined by its skew component near
the identity, without invoking a matrix square-root operation. -/
theorem unitary_eq_of_skew_eq_near_one {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [StarRing R] {U V : R}
    (hUl : star U * U = 1) (hUr : U * star U = 1)
    (hVl : star V * V = 1) (hVr : V * star V = 1)
    (hU : ‖(1 / 2 : ℝ) • (U + star U) - 1‖ < 1)
    (hV : ‖(1 / 2 : ℝ) • (V + star V) - 1‖ < 1)
    (hskew : U - star U = V - star V) : U = V := by
  have hf (W : R) (hl : star W * W = 1) (hr : W * star W = 1) :
      ((1 / 2 : ℝ) • (W + star W)) * ((1 / 2 : ℝ) • (W + star W)) =
      (1 / 4 : ℝ) • ((W - star W) * (W - star W) + (4 : R)) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    congr 1
    calc
      _ = (W - star W) * (W - star W) +
          (W * star W + W * star W + star W * W + star W * W) := by noncomm_ring
      _ = _ := by rw [hl, hr]; norm_num
  have hsq := (hf U hUl hUr).trans (by rw [hskew, ← hf V hVl hVr])
  have he := eq_of_sq_eq_near_one hsq hU hV
  have hsum : U + star U = V + star V := by
    have h2 := congrArg (fun a : R => (2 : ℝ) • a) he
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using h2
  have hadd : U + U = V + V := by
    calc
      U + U = (U + star U) + (U - star U) := by abel
      _ = (V + star V) + (V - star V) := by rw [hsum, hskew]
      _ = V + V := by abel
  have h2 := congrArg (fun a : R => (1 / 2 : ℝ) • a) hadd
  simpa only [← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    one_smul] using h2

end Vienna16
#print axioms Vienna16.eq_of_sq_eq_near_one
#print axioms Vienna16.unitary_eq_of_skew_eq_near_one
