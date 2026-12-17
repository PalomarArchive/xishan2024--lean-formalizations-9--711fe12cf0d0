module

public import Vienna16.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Vienna16

open scoped BigOperators

noncomputable def amplitudeOne {m : ℕ} (v : State m) : ℝ :=
  ∑ b, ‖v b‖

theorem amplitudeOne_nonneg {m : ℕ} (v : State m) :
    0 ≤ amplitudeOne v := Finset.sum_nonneg fun b _ => norm_nonneg (v b)

theorem amplitudeOne_basis {m : ℕ} (a : Bits m) :
    amplitudeOne (basis a) = 1 := by
  classical
  unfold amplitudeOne basis
  simp_rw [apply_ite (fun z : ℂ => ‖z‖), complex_norm_one, norm_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    exact ite_eq_right (Ne.symm h)
  · simp

theorem amplitudeOne_pauli {m : ℕ} (P : PauliWord m) (v : State m) :
    amplitudeOne (pauli P v) = amplitudeOne v := by
  simp only [amplitudeOne, pauli, Complex.norm_mul, wordPhase_norm, one_mul]
  exact Equiv.sum_comp (flipWord P) (fun b => ‖v b‖)

theorem amplitudeOne_sameRay {m : ℕ} {v w : State m} (h : sameRay v w) :
    amplitudeOne v = amplitudeOne w := by
  obtain ⟨z, hz, hv⟩ := h
  unfold amplitudeOne
  apply Finset.sum_congr rfl
  intro b _
  rw [hv, Complex.norm_mul, hz, one_mul]

theorem amplitudeOne_pulse_le {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) :
    amplitudeOne (pulse P θ v) ≤ Real.exp |θ| * amplitudeOne v := by
  have hs : |Real.cos θ| + |Real.sin θ| ≤ Real.exp |θ| := by
    calc
      |Real.cos θ| + |Real.sin θ| ≤ 1 + |θ| :=
        add_le_add (Real.abs_cos_le_one θ) Real.abs_sin_le_abs
      _ = |θ| + 1 := add_comm _ _
      _ ≤ Real.exp |θ| := Real.add_one_le_exp _
  calc
    amplitudeOne (pulse P θ v) ≤
        ∑ b, (|Real.cos θ| * ‖v b‖ + |Real.sin θ| * ‖pauli P v b‖) := by
      apply Finset.sum_le_sum
      intro b _
      unfold pulse
      exact (norm_add_le _ _).trans_eq (by
        simp only [Complex.norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, one_mul])
    _ = (|Real.cos θ| + |Real.sin θ|) * amplitudeOne v := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change |Real.cos θ| * amplitudeOne v + |Real.sin θ| * amplitudeOne (pauli P v) = _
      rw [amplitudeOne_pauli, add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (amplitudeOne_nonneg v)

theorem amplitudeOne_run_le {m : ℕ} (c : Circuit m) (v : State m) :
    amplitudeOne (run c v) ≤ Real.exp (circuitCost c) * amplitudeOne v := by
  induction c generalizing v with
  | nil => simp [run, circuitCost]
  | cons g gs ih =>
    calc
      amplitudeOne (run (g :: gs) v) ≤
          Real.exp (circuitCost gs) * amplitudeOne (pulse g.1 g.2 v) :=
        ih (pulse g.1 g.2 v)
      _ ≤ Real.exp (circuitCost gs) * (Real.exp |g.2| * amplitudeOne v) :=
        mul_le_mul_of_nonneg_left (amplitudeOne_pulse_le g.1 g.2 v) (Real.exp_nonneg _)
      _ = Real.exp (circuitCost (g :: gs)) * amplitudeOne v := by
        change _ = Real.exp (|g.2| + circuitCost gs) * amplitudeOne v
        rw [Real.exp_add]
        ring

/-- Log-amplitude lower bound for any exactly prepared ray on the given register. -/
theorem log_amplitudeOne_le_prepCost {m : ℕ} (v : State m)
    (hv : 0 < amplitudeOne v) (hne : (attainableCosts v).Nonempty) :
    Real.log (amplitudeOne v) ≤ prepCost v := by
  apply le_csInf hne
  rintro a ⟨c, hc, rfl⟩
  apply (Real.log_le_iff_le_exp hv).2
  have h := amplitudeOne_run_le c (zeroKet m)
  rw [amplitudeOne_sameRay hc, zeroKet, amplitudeOne_basis, mul_one] at h
  exact h

end Vienna16
