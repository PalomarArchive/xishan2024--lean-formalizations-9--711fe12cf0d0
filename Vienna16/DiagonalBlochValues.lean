module
public import Vienna16.DiagonalGateCalibration
public import Vienna16.DiagonalBloch
public import Vienna16.RateIntervalLowConditional

@[expose] public section
namespace Vienna16

noncomputable def diagonalLatitude (t : ℝ) : ℝ := Real.sin (2*t) / Real.sqrt 2

private theorem oneBit_false_ne_true : oneBit false ≠ (fun _ : Fin 1 => true) := by
  intro H; exact Bool.noConfusion (congrFun H 0)

theorem diagonalHead_bloch (t : ℝ) :
    blochX (diagonalHead t) = diagonalLatitude t ∧
      blochY (diagonalHead t) = diagonalLatitude t ∧ blochZ (diagonalHead t) = Real.cos (2*t) := by
  unfold blochX blochY blochZ diagonalLatitude
  simp only [diagonalHead_apply, oneBit_false_ne_true, ite_false, show oneBit true = (fun _ => true) from rfl,
    ite_true,angleProduct,Fin.prod_univ_one,bitAmplitude,oneBit, Bool.false_eq_true, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_four,Real.sin_pi_div_four,Complex.star_def,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.normSq_apply,Real.sin_two_mul,Real.cos_two_mul]
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  have htr := Real.sin_sq_add_cos_sq t
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> field_simp <;> try rw [h2] <;> try ring <;> nlinarith

end Vienna16
