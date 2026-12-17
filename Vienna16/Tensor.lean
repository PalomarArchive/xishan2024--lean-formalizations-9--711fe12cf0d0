module

public import Vienna16.Lower

@[expose] public section

namespace Vienna16

open scoped BigOperators

def splitBits (m n : ℕ) : Bits (m + n) ≃ Bits m × Bits n where
  toFun b := (fun i => b (Fin.castAdd n i), fun j => b (Fin.natAdd m j))
  invFun p := Fin.addCases p.1 p.2
  left_inv b := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp
    · intro j
      simp
  right_inv p := by
    apply Prod.ext
    · funext i
      simp
    · funext j
      simp

noncomputable def tensor {m n : ℕ} (v : State m) (w : State n) : State (m + n) :=
  fun b => v (splitBits m n b).1 * w (splitBits m n b).2

theorem amplitudeOne_tensor {m n : ℕ} (v : State m) (w : State n) :
    amplitudeOne (tensor v w) = amplitudeOne v * amplitudeOne w := by
  simp only [amplitudeOne, tensor, Complex.norm_mul]
  rw [Equiv.sum_comp (splitBits m n) (fun r => ‖v r.1‖ * ‖w r.2‖)]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]

def castState {m n : ℕ} (h : m = n) (v : State m) : State n := h ▸ v

@[simp] theorem amplitudeOne_castState {m n : ℕ} (h : m = n) (v : State m) :
    amplitudeOne (castState h v) = amplitudeOne v := by
  cases h
  rfl

/-- Left-to-right block order on the output register. -/
noncomputable def copies {m : ℕ} (v : State m) : (n : ℕ) → State (n * m)
  | 0 => castState (Nat.zero_mul m).symm (zeroKet 0)
  | n + 1 => castState (Nat.succ_mul n m).symm (tensor (copies v n) v)

theorem amplitudeOne_copies {m : ℕ} (v : State m) (n : ℕ) :
    amplitudeOne (copies v n) = amplitudeOne v ^ n := by
  induction n with
  | zero => simp [copies, zeroKet, amplitudeOne_basis]
  | succ n ih => simp [copies, amplitudeOne_tensor, ih, pow_succ]

/-- The logarithmic lower bound for n copies, once exact reachability is known. -/
theorem copies_log_lower {m n : ℕ} (v : State m)
    (hv : 0 < amplitudeOne v) (hne : (attainableCosts (copies v n)).Nonempty) :
    (n : ℝ) * Real.log (amplitudeOne v) ≤ prepCost (copies v n) := by
  have hpos : 0 < amplitudeOne (copies v n) := by
    rw [amplitudeOne_copies]
    exact pow_pos hv n
  simpa only [amplitudeOne_copies, Real.log_pow] using
    log_amplitudeOne_le_prepCost (copies v n) hpos hne

end Vienna16
