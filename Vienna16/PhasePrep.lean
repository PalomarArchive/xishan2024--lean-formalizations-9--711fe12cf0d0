module

public import Vienna16.Control
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

namespace Vienna16

/-- Undo the polar phase, including at the zero coordinate. -/
theorem phase_correct_scalar (z : ℂ) :
    Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
  calc
    _ = Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) *
        ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
    _ = (‖z‖ : ℂ) *
        Complex.exp (-((Complex.arg z : ℂ) * Complex.I) + (Complex.arg z : ℂ) * Complex.I) := by
          rw [Complex.ofReal_neg, neg_mul, Complex.exp_add]
          ring
    _ = _ := by simp

/-- Apply the prescribed phase once at each index of a list. -/
noncomputable def phaseCircuitList {m : ℕ} (v : State m) : List (Bits m) → Circuit m
  | [] => []
  | a :: l => coordinatePhaseCircuit a (-Complex.arg (v a)) ++ phaseCircuitList v l

theorem phaseCircuitList_apply {m : ℕ} (v : State m) (l : List (Bits m))
    (hl : l.Nodup) (b : Bits m) :
    run (phaseCircuitList v l) v b = if b ∈ l then (‖v b‖ : ℂ) else v b := by
  classical
  have general (w : State m) (l : List (Bits m)) (hl : l.Nodup) :
      run (phaseCircuitList w l) v b =
        if b ∈ l then Complex.exp (((-Complex.arg (w b) : ℝ) : ℂ) * Complex.I) * v b
        else v b := by
    revert v
    induction l with
    | nil => simp [phaseCircuitList, run]
    | cons a l ih =>
      intro v
      obtain ⟨hna, hnl⟩ := List.nodup_cons.mp hl
      rw [phaseCircuitList, run_append, ih hnl, coordinatePhaseCircuit_apply]
      by_cases h : b = a
      · subst b
        simp [hna]
      · simp [h]
  rw [general v l hl]
  split_ifs
  · exact phase_correct_scalar _
  · rfl

theorem exists_phase_correcting_circuit {m : ℕ} (v : State m) :
    ∃ c : Circuit m, ∀ b, run c v b = (‖v b‖ : ℂ) := by
  classical
  let l := (Finset.univ : Finset (Bits m)).toList
  refine ⟨phaseCircuitList v l, fun b => ?_⟩
  rw [phaseCircuitList_apply v l (Finset.nodup_toList _) b]
  simp [l]

end Vienna16

#print axioms Vienna16.exists_phase_correcting_circuit
