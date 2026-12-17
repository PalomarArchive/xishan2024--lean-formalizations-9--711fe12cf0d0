module

public import Vienna16.CopyBounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
namespace Vienna16

theorem energy_le_max_mul_amplitudeOne {m : ℕ} (v : State m) (p : ℝ)
    (hp : ∀ b, ‖v b‖ ≤ p) :
    energy v ≤ p * amplitudeOne v := by
  unfold energy amplitudeOne
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [← Complex.sq_norm, pow_two]
  exact mul_le_mul_of_nonneg_right (hp b) (norm_nonneg _)

/-- Final scalar comparison in the lower-envelope proof. -/
theorem arsinh_div_sqrt_two_pi_le_log (L p δ : ℝ) (hL : 0 < L)
    (hn : 1 ≤ p * L) (hd : δ ≤ Real.pi / Real.sqrt 2 * (L - p)) :
    Real.arsinh (δ / (Real.sqrt 2 * Real.pi)) ≤ Real.log L := by
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hss : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have hp : L⁻¹ ≤ p := by
    rw [inv_eq_one_div, div_le_iff₀ hL]
    exact hn
  rw [← Real.arsinh_sinh (Real.log L), Real.arsinh_le_arsinh, Real.sinh_log hL]
  apply (div_le_iff₀ (mul_pos hs Real.pi_pos)).2
  calc
    δ ≤ Real.pi / Real.sqrt 2 * (L - p) := hd
    _ ≤ Real.pi / Real.sqrt 2 * (L - L⁻¹) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hp L)
        (div_nonneg Real.pi_pos.le hs.le)
    _ = (L - L⁻¹) / 2 * (Real.sqrt 2 * Real.pi) := by
      have hc : Real.pi / Real.sqrt 2 = Real.sqrt 2 * Real.pi / 2 := by
        apply (div_eq_iff hs.ne').2
        calc
          Real.pi = (2 : ℝ) * Real.pi / 2 := by ring
          _ = (Real.sqrt 2 * Real.sqrt 2) * Real.pi / 2 :=
            congrArg (fun x : ℝ => x * Real.pi / 2) hss.symm
          _ = Real.sqrt 2 * Real.pi / 2 * Real.sqrt 2 := by ring
      rw [hc]
      ring

/-- The exact rotation-cost estimate is the remaining input in this reduction;
this is not an unconditional lower-envelope theorem. -/
theorem copy_lower_envelope_of_cost_estimate {m : ℕ} (v : State m)
    (hv : energy v = 1) (p : ℝ) (hp : ∀ b, ‖v b‖ ≤ p)
    (hd : min (prepCost v) |prepCost v - Real.pi / 2| ≤
      Real.pi / Real.sqrt 2 * (amplitudeOne v - p)) (n : ℕ) :
    (n : ℝ) * Real.arsinh
      (min (prepCost v) |prepCost v - Real.pi / 2| / (Real.sqrt 2 * Real.pi))
      ≤ prepCost (copies v n) := by
  have hL := lt_of_lt_of_le zero_lt_one (amplitudeOne_ge_one v hv)
  have hn := energy_le_max_mul_amplitudeOne v p hp
  rw [hv] at hn
  exact (mul_le_mul_of_nonneg_left
    (arsinh_div_sqrt_two_pi_le_log _ _ _ hL hn hd)
    (Nat.cast_nonneg n)).trans (copyCost_bounds v hv n).1

end Vienna16

#print axioms Vienna16.energy_le_max_mul_amplitudeOne
#print axioms Vienna16.copy_lower_envelope_of_cost_estimate
