module
public import Vienna16.Ray

@[expose] public section
namespace Vienna16
open scoped BigOperators

def oneBit (b : Bool) : Bits 1 := fun _ => b

theorem oneBit_eta (b : Bits 1) : oneBit (b 0) = b := by
  funext i
  fin_cases i
  rfl

theorem oneBit_injective : Function.Injective oneBit := fun _ _ h => congrFun h 0

def oneBitEquiv : Bool ≃ Bits 1 where
  toFun := oneBit
  invFun := fun b => b 0
  left_inv _ := rfl
  right_inv := oneBit_eta

noncomputable def blochX (v : State 1) : ℝ :=
  2*((star (v (oneBit false)))*(v (oneBit true))).re

noncomputable def blochY (v : State 1) : ℝ :=
  2*((star (v (oneBit false)))*(v (oneBit true))).im

noncomputable def blochZ (v : State 1) : ℝ :=
  Complex.normSq (v (oneBit false))-Complex.normSq (v (oneBit true))

theorem oneQubit_energy (v : State 1) :
    energy v = Complex.normSq (v (oneBit false)) + Complex.normSq (v (oneBit true)) := by
  unfold energy
  rw [← Fintype.sum_equiv oneBitEquiv _ (fun b => Complex.normSq (v b)) (by intro b; rfl)]
  simp [oneBitEquiv,add_comm]
  rfl

theorem bloch_sphere (v : State 1) (hv : energy v = 1) :
    blochX v^2 + blochY v^2 + blochZ v^2 = 1 := by
  rw [oneQubit_energy] at hv
  unfold blochX blochY blochZ
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply] at *
  have h := congrArg (fun x : ℝ => x^2) hv
  linear_combination h

theorem oneQubit_pulse_apply (a : Axis) (t : ℝ) (v : State 1) (b : Bool) :
    pulse (fun _ => a) t v (oneBit b) =
      (Real.cos t : ℂ) * v (oneBit b) + Complex.I * (Real.sin t : ℂ) *
      (a.phase (a.flip b) * v (oneBit (a.flip b))) := by
  simp [pulse,pauli,flipWord,wordPhase]
  left; rfl

theorem bloch_pulse_X (t : ℝ) (v : State 1) :
    let w := pulse (fun _ => Axis.x) t v
    blochX w = blochX v ∧
      blochY w = Real.cos (2*t)*blochY v + Real.sin (2*t)*blochZ v ∧
      blochZ w = Real.cos (2*t)*blochZ v - Real.sin (2*t)*blochY v := by
  unfold blochX blochY blochZ
  simp only [oneQubit_pulse_apply,Axis.phase,Axis.flip,Bool.not_false,Bool.not_true,
    one_mul,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.normSq_apply,Real.cos_two_mul,Real.sin_two_mul]
  have hs : Real.sin t^2 = 1-Real.cos t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> rw [hs] <;> ring

theorem bloch_pulse_Y (t : ℝ) (v : State 1) :
    let w := pulse (fun _ => Axis.y) t v
    blochX w = Real.cos (2*t)*blochX v - Real.sin (2*t)*blochZ v ∧
      blochY w = blochY v ∧
      blochZ w = Real.cos (2*t)*blochZ v + Real.sin (2*t)*blochX v := by
  unfold blochX blochY blochZ
  simp only [oneQubit_pulse_apply,Axis.phase,Axis.flip,Bool.not_false,Bool.not_true,
    one_mul,Complex.neg_re,Complex.neg_im,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.normSq_apply,Real.cos_two_mul,Real.sin_two_mul]
  have hs : Real.sin t^2 = 1-Real.cos t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> rw [hs] <;> ring

theorem bloch_pulse_Z (t : ℝ) (v : State 1) :
    let w := pulse (fun _ => Axis.z) t v
    blochX w = Real.cos (2*t)*blochX v + Real.sin (2*t)*blochY v ∧
      blochY w = Real.cos (2*t)*blochY v - Real.sin (2*t)*blochX v ∧
      blochZ w = blochZ v := by
  unfold blochX blochY blochZ
  simp only [oneQubit_pulse_apply,Axis.phase,Axis.flip,Bool.not_false,Bool.not_true,
    one_mul,Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.normSq_apply,Real.cos_two_mul,Real.sin_two_mul]
  have hs : Real.sin t^2 = 1-Real.cos t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> rw [hs] <;> ring

end Vienna16
