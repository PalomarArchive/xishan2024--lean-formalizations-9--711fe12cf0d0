module

public import Vienna16.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Vienna16

def xWord {m : ℕ} (a : Bits m) : PauliWord m :=
  fun i => if a i then Axis.x else Axis.id

theorem xWord_flip_zero {m : ℕ} (a : Bits m) :
    flipWord (xWord a) (fun _ => false) = a := by
  funext i
  cases h : a i <;> simp [flipWord, xWord, Axis.flip, h]

theorem xWord_phase_one {m : ℕ} (a b : Bits m) :
    wordPhase (xWord a) b = 1 := by
  unfold wordPhase
  apply Finset.prod_eq_one
  intro i _
  cases h : a i <;> cases b i <;> simp [xWord, Axis.phase, h]

theorem pauli_xWord_zeroKet {m : ℕ} (a : Bits m) :
    pauli (xWord a) (zeroKet m) = basis a := by
  classical
  funext b
  have heq : (fun _ : Fin m => false) = flipWord (xWord a) b ↔ a = b := by
    constructor
    · intro h
      have h' := congrArg (flipWord (xWord a)) h
      simpa only [xWord_flip_zero, flipWord_twice] using h'
    · intro h
      subst b
      simpa only [xWord_flip_zero] using
        (flipWord_twice (xWord a) (fun _ => false)).symm
  simp only [pauli, xWord_phase_one, one_mul, zeroKet, basis, heq]

theorem basis_exactCircuit {m : ℕ} (a : Bits m) :
    sameRay (run [(xWord a, Real.pi / 2)] (zeroKet m)) (basis a) := by
  refine ⟨Complex.I, Complex.norm_I, ?_⟩
  intro b
  simp [run, pulse, Real.cos_pi_div_two, Real.sin_pi_div_two, pauli_xWord_zeroKet]

theorem basis_prepCost_le {m : ℕ} (a : Bits m) :
    prepCost (basis a) ≤ Real.pi / 2 := by
  have h := prepCost_le [(xWord a, Real.pi / 2)] (basis_exactCircuit a)
  simpa [circuitCost, abs_of_nonneg (show 0 ≤ Real.pi / 2 from by positivity)] using h

end Vienna16
