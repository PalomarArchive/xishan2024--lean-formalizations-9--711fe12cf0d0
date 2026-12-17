module
public import Vienna16.ShortcutJetOperations
public import Vienna16.DiagonalSeedTarget
public import Vienna16.CubicTrigRemainder
@[expose] public section
namespace Vienna16

theorem diagonal_targetCos_orderTen :
    orderTenNear (fun t => (Real.cos (t^2) : ℂ)) (jetAt diagonalCosJet) := by
  refine ⟨1,1,one_pos,?_⟩
  intro t ht hlt
  have h := (cubic_cos_sin_remainders (r := t^2) (by
    rw [abs_of_nonneg (sq_nonneg t)]
    exact pow_le_one₀ ht.le hlt.le)).1
  rw [abs_of_nonneg (sq_nonneg t)] at h
  simp only [diagonalCosJet,jetAt_add,jetAt_monomial (by decide : 0 < 10),
    jetAt_monomial (by decide : 4 < 10),jetAt_monomial (by decide : 8 < 10),qOne,QComplex.eval_ofRat]
  have Heq : ((1:ℚ):ℂ)*((t:ℂ)^0) + ((-1/2:ℚ):ℂ)*(t:ℂ)^4 +
      ((1/24:ℚ):ℂ)*(t:ℂ)^8 = ((1-(t^2)^2/2+(t^2)^4/24 : ℝ):ℂ) := by push_cast; ring
  rw [← add_assoc,Heq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,one_mul]
  simpa [← pow_mul] using h

theorem diagonal_targetSin_orderTen :
    orderTenNear (fun t => (Real.sin (t^2) : ℂ)) (jetAt diagonalSinJet) := by
  refine ⟨1,1,one_pos,?_⟩
  intro t ht hlt
  have h := (cubic_cos_sin_remainders (r := t^2) (by
    rw [abs_of_nonneg (sq_nonneg t)]
    exact pow_le_one₀ ht.le hlt.le)).2
  rw [abs_of_nonneg (sq_nonneg t)] at h
  simp only [diagonalSinJet,jetAt_add,jetAt_monomial (by decide : 2 < 10),
    jetAt_monomial (by decide : 6 < 10),qOne,QComplex.eval_ofRat]
  have Heq : ((1:ℚ):ℂ)*(t:ℂ)^2 + ((-1/6:ℚ):ℂ)*(t:ℂ)^6 =
      ((t^2-(t^2)^3/6 : ℝ):ℂ) := by push_cast; ring
  rw [Heq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,one_mul]
  simpa [← pow_mul] using h

noncomputable def diagonalTargetProduct (t : ℝ) : Fin 4 → ℂ :=
  let a := (Real.cos (t^2) : ℂ)
  let b := diagonalZeta.eval * (Real.sin (t^2):ℂ)
  ![a*a,a*b,b*a,b*b]

theorem diagonal_targetProduct_orderTen (i : Fin 4) :
    orderTenNear (fun t => diagonalTargetProduct t i) (jetAt (diagonalProductJet i)) := by
  have A := diagonal_targetCos_orderTen
  have B := jetApprox_scale diagonal_targetSin_orderTen diagonalZeta
  fin_cases i
  · exact jetApprox_mul A A
  · exact jetApprox_mul A B
  · exact jetApprox_mul B A
  · exact jetApprox_mul B B

end Vienna16

