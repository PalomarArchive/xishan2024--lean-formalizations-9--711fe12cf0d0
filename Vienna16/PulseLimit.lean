module

public import Vienna16.CubicRotation

@[expose] public section
namespace Vienna16
open Filter Topology

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]

omit [NormedAlgebra ℝ R] in
/-- Telescoping inequality for two contractions; commutativity is unnecessary. -/
theorem norm_pow_sub_pow_of_norm_le_one (x y : R) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have hy' : ‖y ^ n‖ ≤ 1 := by
      calc
        ‖y ^ n‖ ≤ ‖y‖ ^ n := norm_pow_le ..
        _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg _) hy n
        _ = 1 := one_pow _
    calc
      _ = ‖(x ^ n - y ^ n) * x + y ^ n * (x - y)‖ := by
        congr 1
        simp only [mul_sub, sub_mul]
        abel
      _ ≤ ‖(x ^ n - y ^ n) * x‖ + ‖y ^ n * (x - y)‖ := norm_add_le _ _
      _ ≤ ‖x ^ n - y ^ n‖ * ‖x‖ + ‖y ^ n‖ * ‖x - y‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ((n : ℝ) + 1) * ‖x - y‖ := by
        rw [add_mul, one_mul]
        exact add_le_add
          ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
          (mul_le_of_le_one_left (norm_nonneg _) hy')

omit [NormOneClass R] in
theorem cubicRotation_pow (A : R) (hA : A * A * A = -A) (t : ℝ) (n : ℕ) :
    cubicRotation A t ^ n = cubicRotation A ((n : ℝ) * t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, cubicRotation_add A hA, Nat.cast_succ, add_mul, one_mul]

/-- First-order matching suffices for norm convergence of the repeated
contractive pulse blocks to the cubic one-parameter group. -/
theorem repeated_block_tendsto_cubicRotation (A : R) (f : ℝ → R) (θ : ℝ)
    (hA : A * A * A = -A) (h0 : f 0 = 1) (hd : HasDerivAt f A 0)
    (hf : ∀ t, ‖f t‖ ≤ 1) (hG : ∀ t, ‖cubicRotation A t‖ ≤ 1) :
    Tendsto (fun n : ℕ => f (θ / (n : ℝ)) ^ n) atTop (𝓝 (cubicRotation A θ)) := by
  have hl : (fun t => f t - cubicRotation A t) =o[𝓝 0] fun t => t := by
    have hh := ((hd.sub (cubicRotation_hasDerivAt_zero A)).isLittleO)
    simpa [Pi.sub_apply, h0] using hh
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hc : 0 < ε / (|θ| + 1) := div_pos hε (by positivity)
  have htol := (tendsto_const_div_atTop_nhds_zero_nat θ).eventually (hl.bound hc)
  obtain ⟨N, hN⟩ := eventually_atTop.1 htol
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hnz : (n : ℝ) ≠ 0 := hnp.ne'
  have hh := hN n ((le_max_left N 1).trans hn)
  rw [dist_eq_norm, ← show cubicRotation A (θ / (n : ℝ)) ^ n = cubicRotation A θ by
    rw [cubicRotation_pow A hA, mul_div_cancel₀ _ hnz]]
  calc
    _ ≤ (n : ℝ) * ‖f (θ / (n : ℝ)) - cubicRotation A (θ / (n : ℝ))‖ :=
      norm_pow_sub_pow_of_norm_le_one _ _ (hf _) (hG _) n
    _ ≤ (n : ℝ) * (ε / (|θ| + 1) * ‖θ / (n : ℝ)‖) :=
      mul_le_mul_of_nonneg_left hh hnp.le
    _ = ε * (|θ| / (|θ| + 1)) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hnp]
      field_simp

    _ < ε := by
      have h : |θ| / (|θ| + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
      simpa using mul_lt_mul_of_pos_left h hε

end Vienna16

#print axioms Vienna16.norm_pow_sub_pow_of_norm_le_one
#print axioms Vienna16.repeated_block_tendsto_cubicRotation

