module

public import Vienna16.Model
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Vienna16

theorem pauli_add {m : ℕ} (P : PauliWord m) (u v : State m) :
    pauli P (fun b => u b + v b) = fun b => pauli P u b + pauli P v b := by
  funext b
  simp [pauli, mul_add]

theorem pauli_scale {m : ℕ} (P : PauliWord m) (a : ℂ) (v : State m) :
    pauli P (fun b => a * v b) = fun b => a * pauli P v b := by
  funext b
  simp only [pauli]
  ring

theorem pulse_scale {m : ℕ} (P : PauliWord m) (θ : ℝ) (a : ℂ) (v : State m) :
    pulse P θ (fun b => a * v b) = fun b => a * pulse P θ v b := by
  funext b
  simp only [pulse, pauli_scale]
  ring

theorem pauli_pulse {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) :
    pauli P (pulse P θ v) =
      fun b => (Real.cos θ : ℂ) * pauli P v b + Complex.I * (Real.sin θ : ℂ) * v b := by
  unfold pulse
  rw [pauli_add, pauli_scale, pauli_scale, pauli_sq]

theorem pulse_add_angles {m : ℕ} (P : PauliWord m) (s t : ℝ) (v : State m) :
    pulse P s (pulse P t v) = pulse P (s + t) v := by
  funext b
  have hI : Complex.I ^ 2 = -1 := by simpa only [pow_two] using Complex.I_mul_I
  have hc := congrArg ((↑) : ℝ → ℂ) (Real.cos_add s t)
  have hs := congrArg ((↑) : ℝ → ℂ) (Real.sin_add s t)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add] at hc hs
  change _ = (Real.cos (s + t) : ℂ) * v b + Complex.I *
      (Real.sin (s + t) : ℂ) * pauli P v b
  rw [hc, hs]
  change (Real.cos s : ℂ) * pulse P t v b + Complex.I * (Real.sin s : ℂ) *
      pauli P (pulse P t v) b = _
  rw [pauli_pulse]
  unfold pulse
  linear_combination ((Real.sin s : ℂ) * (Real.sin t : ℂ) * v b) * hI

@[simp] theorem pulse_zero {m : ℕ} (P : PauliWord m) (v : State m) :
    pulse P 0 v = v := by
  funext b
  simp [pulse]

theorem pulse_inv {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) :
    pulse P (-θ) (pulse P θ v) = v := by
  rw [pulse_add_angles, neg_add_cancel, pulse_zero]

theorem run_scale {m : ℕ} (c : Circuit m) (z : ℂ) (v : State m) :
    run c (fun b => z * v b) = fun b => z * run c v b := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih => simp only [run, pulse_scale, ih]

end Vienna16
