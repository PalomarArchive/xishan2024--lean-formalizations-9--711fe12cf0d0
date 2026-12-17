module

public import Vienna16.PhasePrep

@[expose] public section

namespace Vienna16

/-- The real Givens angle for the true coordinate of a Y pair. -/
theorem exists_real_givens (x y : ℝ) :
    ∃ t : ℝ, Real.cos t * y - Real.sin t * x = 0 := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  refine ⟨Complex.arg z, ?_⟩
  have hx : ‖z‖ * Real.cos (Complex.arg z) = x := by
    simpa [z, Complex.add_re, Complex.mul_re] using Complex.norm_mul_cos_arg z
  have hy : ‖z‖ * Real.sin (Complex.arg z) = y := by
    simpa [z, Complex.add_im, Complex.mul_im] using Complex.norm_mul_sin_arg z
  rw [← hx, ← hy]
  ring

/-- Clear the chosen true-bit coordinate with an actual circuit, when the two inputs are real. -/
theorem exists_clear_true_coordinate {m : ℕ} (i : Fin m) (a : Bits m)
    (ha : a i = true) (v : State m) (x y : ℝ)
    (hx : v (Function.update a i false) = (x : ℂ))
    (hy : v a = (y : ℂ)) :
    ∃ c : Circuit m, run c v a = 0 ∧
      ∀ b : Bits m, (∃ j, j ≠ i ∧ b j ≠ a j) → run c v b = v b := by
  classical
  obtain ⟨t, ht⟩ := exists_real_givens x y
  refine ⟨controlledCircuit (pairControls i a) (singleSite i Axis.y) t, ?_, ?_⟩
  · rw [pairPulse_exact, if_pos (fun _ _ => rfl), pulse_singleSite_y_apply, ha]
    simp only [Bool.not_true, hx, hy, zSign, if_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg]
    exact_mod_cast ht
  · rintro b ⟨j, hji, hbj⟩
    rw [pairPulse_exact, if_neg (fun h => hbj (h j hji))]

end Vienna16

#print axioms Vienna16.exists_clear_true_coordinate
