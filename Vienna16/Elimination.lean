module

public import Vienna16.Givens

@[expose] public section

open scoped BigOperators
namespace Vienna16

def RealCoordinates {m : ℕ} (v : State m) : Prop := ∀ b, (v b).im = 0

theorem realCoordinates_pair_y {m : ℕ} (i : Fin m) (a : Bits m)
    (t : ℝ) {v : State m} (hv : RealCoordinates v) :
    RealCoordinates (run (controlledCircuit (pairControls i a) (singleSite i Axis.y) t) v) := by
  classical
  intro b
  unfold RealCoordinates at hv
  rw [pairPulse_exact]
  split
  · simp only [pulse_singleSite_y_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hv, mul_zero, zero_mul, add_zero]
  · exact hv b

theorem agrees_off_site_neither {m : ℕ} (i : Fin m) (a b : Bits m)
    (ha : a i = true)
    (h₁ : b ≠ a) (h₂ : b ≠ Function.update a i false) :
    ¬ ∀ j, j ≠ i → b j = a j := by
  intro h
  cases hb : b i with
  | false =>
    apply h₂
    funext j
    by_cases hj : j = i
    · subst j
      simpa using hb
    · simpa [Function.update_of_ne hj] using h j hj
  | true =>
    apply h₁
    funext j
    by_cases hj : j = i
    · subst j
      exact hb.trans ha.symm
    · exact h j hj

/-- The exact clearing pulse stays inside the real subspace and changes only the chosen pair. -/
theorem clear_real_coordinate {m : ℕ} (i : Fin m) (a : Bits m)
    (ha : a i = true) (v : State m) (hv : RealCoordinates v) :
    ∃ c : Circuit m, run c v a = 0 ∧ RealCoordinates (run c v) ∧
      ∀ b, b ≠ a → b ≠ Function.update a i false → run c v b = v b := by
  classical
  let p := Function.update a i false
  have hcast (b : Bits m) : v b = ((v b).re : ℂ) := by
    apply Complex.ext
    · exact rfl
    · simpa only [Complex.ofReal_im] using hv b
  obtain ⟨t, ht⟩ := exists_real_givens (v p).re (v a).re
  refine ⟨controlledCircuit (pairControls i a) (singleSite i Axis.y) t, ?_,
    realCoordinates_pair_y i a t hv, ?_⟩
  · rw [pairPulse_exact, ite_eq_left (fun _ _ => rfl), pulse_singleSite_y_apply, ha]
    simp only [Bool.not_true]
    change (Real.cos t : ℂ) * v a + (zSign true : ℂ) * (Real.sin t : ℂ) * v p = 0
    rw [hcast a, hcast p]
    simp only [zSign, ite_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg]
    exact_mod_cast ht
  · intro b h₁ h₂
    rw [pairPulse_exact, ite_eq_right (agrees_off_site_neither i a b ha h₁ h₂)]

def bitWeight {m : ℕ} (a : Bits m) : ℕ :=
  (Finset.univ.filter fun i => a i = true).card

theorem weight_parent_lt {m : ℕ} {i : Fin m} {a : Bits m} (ha : a i = true) :
    bitWeight (Function.update a i false) < bitWeight a := by
  classical
  unfold bitWeight
  have heq : (Finset.univ.filter fun j => Function.update a i false j = true) =
      (Finset.univ.filter fun j => a j = true).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, Function.update_of_ne hj]
  rw [heq]
  exact Finset.card_erase_lt_of_mem (by simp [ha])

end Vienna16

#print axioms Vienna16.clear_real_coordinate
#print axioms Vienna16.weight_parent_lt
