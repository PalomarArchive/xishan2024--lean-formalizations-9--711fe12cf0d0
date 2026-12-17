module

public import Vienna16.CopyBounds

@[expose] public section

namespace Vienna16

theorem castState_apply {m n : ℕ} (h : m = n) (v : State m) (b : Bits n) :
    castState h v b = v (fun i => b (Fin.cast h i)) := by
  subst n
  rfl

theorem castState_castState {m n k : ℕ} (h : m = n) (g : n = k) (v : State m) :
    castState g (castState h v) = castState (h.trans g) v := by
  subst n k
  rfl

theorem castState_tensor {m m' n n' : ℕ} (h : m = m') (g : n = n')
    (v : State m) (w : State n) :
    tensor (castState h v) (castState g w) =
      castState (congrArg₂ (· + ·) h g) (tensor v w) := by
  subst m' n'
  rfl

theorem tensor_associative_cast {m n k : ℕ} (v : State m) (w : State n) (u : State k) :
    castState (Nat.add_assoc m n k) (tensor (tensor v w) u) = tensor v (tensor w u) := by
  funext b
  simp only [castState_apply, tensor]
  change v (fun i => b (Fin.cast _ (Fin.castAdd k (Fin.castAdd n i)))) *
      w (fun i => b (Fin.cast _ (Fin.castAdd k (Fin.natAdd m i)))) *
      u (fun i => b (Fin.cast _ (Fin.natAdd (m + n) i))) =
    v (fun i => b (Fin.castAdd (n + k) i)) *
      (w (fun i => b (Fin.natAdd m (Fin.castAdd k i))) *
      u (fun i => b (Fin.natAdd m (Fin.natAdd n i))))
  have hv (i : Fin m) : Fin.cast (Nat.add_assoc m n k) (Fin.castAdd k (Fin.castAdd n i)) =
      Fin.castAdd (n + k) i := Fin.ext rfl
  have hw (i : Fin n) : Fin.cast (Nat.add_assoc m n k) (Fin.castAdd k (Fin.natAdd m i)) =
      Fin.natAdd m (Fin.castAdd k i) := Fin.ext rfl
  have hu (i : Fin k) : Fin.cast (Nat.add_assoc m n k) (Fin.natAdd (m + n) i) =
      Fin.natAdd m (Fin.natAdd n i) := Fin.ext (Nat.add_assoc m n i.val)
  simp only [hv, hw, hu, mul_assoc]

theorem tensor_zero_right_cast {m : ℕ} (v : State m) :
    castState (Nat.add_zero m) (tensor v (zeroKet 0)) = v := by
  funext b
  rw [castState_apply]
  change v (fun i => b (Fin.cast (Nat.add_zero m) (Fin.castAdd 0 i))) *
      zeroKet 0 (fun j => b (Fin.cast (Nat.add_zero m) (Fin.natAdd m j))) = v b
  have h (i : Fin m) : Fin.cast (Nat.add_zero m) (Fin.castAdd 0 i) = i := Fin.ext rfl
  have hz (x : Bits 0) : zeroKet 0 x = 1 := by
    have heq : (fun _ : Fin 0 => false) = x := by funext j; exact Fin.elim0 j
    simp [zeroKet, basis, heq]
  simp only [h, hz, mul_one]

theorem tensor_cast_left {m m' n : ℕ} (h : m = m') (v : State m) (w : State n) :
    tensor (castState h v) w = castState (congrArg (· + n) h) (tensor v w) := by
  subst m'
  rfl

theorem tensor_cast_right {m n n' : ℕ} (h : n = n') (v : State m) (w : State n) :
    tensor v (castState h w) = castState (congrArg (m + ·) h) (tensor v w) := by
  subst n'
  rfl

theorem copies_add_cast {m : ℕ} (v : State m) (a b : ℕ) :
    copies v (a + b) = castState (Nat.add_mul a b m).symm
      (tensor (copies v a) (copies v b)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, copies, tensor_cast_right, castState_castState]
    exact (tensor_zero_right_cast (copies v a)).symm
  | succ b ih =>
    change copies v ((a + b) + 1) = _
    rw [copies, ih, copies, tensor_cast_left, tensor_cast_right, castState_castState,
      castState_castState, ← tensor_associative_cast, castState_castState]

theorem copyCost_subadditive {m : ℕ} (v : State m) (hv : energy v = 1)
    (a b : ℕ) :
    prepCost (copies v (a + b)) ≤ prepCost (copies v a) + prepCost (copies v b) := by
  rw [copies_add_cast, prepCost_castState]
  apply prepCost_tensor_le <;> apply reachable_cost_nonempty <;> simp [energy_copies, hv]

end Vienna16

#print axioms Vienna16.tensor_associative_cast

#print axioms Vienna16.copyCost_subadditive
