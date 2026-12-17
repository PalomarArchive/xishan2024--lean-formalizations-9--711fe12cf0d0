module

public import Vienna16.Reachable

public import Vienna16.Blocks
@[expose] public section

open scoped BigOperators
namespace Vienna16

theorem energy_tensor {m n : ℕ} (v : State m) (w : State n) :
    energy (tensor v w) = energy v * energy w := by
  simp only [energy, tensor, map_mul]
  rw [Equiv.sum_comp (splitBits m n) (fun r => Complex.normSq (v r.1) * Complex.normSq (w r.2))]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]

@[simp] theorem energy_castState {m n : ℕ} (h : m = n) (v : State m) :
    energy (castState h v) = energy v := by
  cases h
  rfl

@[simp] theorem prepCost_castState {m n : ℕ} (h : m = n) (v : State m) :
    prepCost (castState h v) = prepCost v := by
  cases h
  rfl

theorem energy_copies {m : ℕ} (v : State m) (n : ℕ) :
    energy (copies v n) = energy v ^ n := by
  induction n with
  | zero => simp [copies, zeroKet, energy_basis]
  | succ n ih => simp [copies, energy_tensor, ih, pow_succ]

theorem amplitudeOne_ge_one {m : ℕ} (v : State m) (hv : energy v = 1) :
    1 ≤ amplitudeOne v := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun b : Bits m => ‖v b‖) (fun b _ => norm_nonneg (v b))
  simp only [Complex.sq_norm] at h
  change energy v ≤ amplitudeOne v ^ 2 at h
  have hp : 0 ≤ amplitudeOne v := Finset.sum_nonneg fun b _ => norm_nonneg (v b)
  rw [hv] at h
  nlinarith

/-- The manuscript's two finite-copy inequalities, with normalization as the only
state hypothesis. No separate reachability hypothesis remains. -/
theorem copyCost_bounds {m : ℕ} (v : State m) (hv : energy v = 1) (n : ℕ) :
    (n : ℝ) * Real.log (amplitudeOne v) ≤ prepCost (copies v n) ∧
    prepCost (copies v n) ≤ (n : ℝ) * prepCost v := by
  have hreach (k : ℕ) : (attainableCosts (copies v k)).Nonempty :=
    reachable_cost_nonempty _ (by rw [energy_copies, hv, one_pow])
  have hpos : 0 < amplitudeOne v := lt_of_lt_of_le zero_lt_one (amplitudeOne_ge_one v hv)
  refine ⟨copies_log_lower v hpos (hreach n), ?_⟩
  induction n with
  | zero => simp [copies, zeroKet_prepCost]
  | succ n ih =>
    rw [copies, prepCost_castState, Nat.cast_succ, add_mul, one_mul]
    exact (prepCost_tensor_le (hreach n) (reachable_cost_nonempty v hv)).trans (add_le_add_left ih _)

end Vienna16

#print axioms Vienna16.copyCost_bounds
