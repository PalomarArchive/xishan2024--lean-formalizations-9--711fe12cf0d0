module
public import Vienna16.DiagonalTargetAnalytic
@[expose] public section
namespace Vienna16
open scoped BigOperators

noncomputable def diagonalPhaseAngle (t : ℝ) : ℝ :=
  t^6/8 + Real.sqrt 2/4*t^7 + t^8/4
noncomputable def diagonalActualPhase (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I*(diagonalPhaseAngle t:ℂ))

theorem diagonalActualPhase_norm (t : ℝ) : ‖diagonalActualPhase t‖ = 1 := by
  simp [diagonalActualPhase,Complex.norm_exp,Complex.mul_re]

theorem diagonal_actualPhase_orderTen :
    orderTenNear diagonalActualPhase (jetAt diagonalPhaseJet) := by
  refine ⟨1,1,one_pos,?_⟩
  intro t ht hlt
  change ‖Complex.exp (-Complex.I*(diagonalPhaseAngle t:ℂ)) - jetAt diagonalPhaseJet t‖ ≤ _
  have hθ : 0 ≤ diagonalPhaseAngle t := by unfold diagonalPhaseAngle; positivity
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h6 : t^6 ≤ 1 := pow_le_one₀ ht.le hlt.le
  have hθ₂ : diagonalPhaseAngle t ≤ t^6 := by
    unfold diagonalPhaseAngle
    have h7 := pow_le_pow_of_le_one ht.le hlt.le (show 6 ≤ 7 by decide)
    have h8 := pow_le_pow_of_le_one ht.le hlt.le (show 6 ≤ 8 by decide)
    nlinarith [mul_le_mul_of_nonneg_left h7 (show 0 ≤ Real.sqrt 2/4 by positivity),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ t^6/4 by positivity)]
  let z := -Complex.I*(diagonalPhaseAngle t:ℂ)
  have hz : ‖z‖ = diagonalPhaseAngle t := by
    simp [z, Complex.norm_mul, abs_of_nonneg hθ]
  have h := Complex.exp_bound (x := z) (by rw [hz]; exact hθ₂.trans h6) (n := 2) (by decide)
  have hsimp : (∑ m ∈ Finset.range 2, z ^ m / m.factorial) = 1 + z := by
    simp [Finset.sum_range_succ]
  rw [hsimp,hz] at h
  have hjet : jetAt diagonalPhaseJet t = 1 + z := by
    simp only [diagonalPhaseJet, jetAt_add, jetAt_monomial (by decide : 0 < 10),
      jetAt_monomial (by decide : 6 < 10), jetAt_monomial (by decide : 7 < 10),
      jetAt_monomial (by decide : 8 < 10),QComplex.eval_imag,qOne,QComplex.eval_ofRat,QComplex.eval_rad]
    unfold z diagonalPhaseAngle
    push_cast
    norm_num
    ring
  rw [hjet,one_mul]
  refine h.trans ?_
  norm_num
  calc
    _ ≤ (t^6)^2 * (3/4) := by gcongr
    _ ≤ (t^6)^2 := by nlinarith [sq_nonneg (t^6)]
    _ ≤ t^10 := by rw [← pow_mul]; exact pow_le_pow_of_le_one ht.le hlt.le (by norm_num)

end Vienna16

