module
public import Vienna16.ShortcutNearTwo
public import Vienna16.DiagonalSeedAngles
@[expose] public section
namespace Vienna16


theorem seed_A_eval (t : ℝ) : jetAt aJet t = (diagonalSeedA t : ℂ) := by
  simp only [aJet,diagonalSeedA,jetAt_add,jetAt_monomial (by decide : 2 < 10),
    jetAt_monomial (by decide : 8 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_A_small : nearOrderTwo diagonalSeedA := by
  convert ((nearOrderTwo.monomial (Real.sqrt 2/4) (by decide : 2 ≤ 2)).add (nearOrderTwo.monomial (-(11*(Real.sqrt 2/4)/12)) (by decide : 2 ≤ 8))) using 1
  funext t
  unfold diagonalSeedA
  ring

theorem seed_B_eval (t : ℝ) : jetAt bJet t = (diagonalSeedB t : ℂ) := by
  simp only [bJet,diagonalSeedB,jetAt_add,jetAt_monomial (by decide : 2 < 10),
    jetAt_monomial (by decide : 4 < 10),
    jetAt_monomial (by decide : 8 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_B_small : nearOrderTwo diagonalSeedB := by
  convert (((nearOrderTwo.monomial (Real.sqrt 2/4) (by decide : 2 ≤ 2)).add (nearOrderTwo.monomial (-(Real.sqrt 2/4)) (by decide : 2 ≤ 4))).add (nearOrderTwo.monomial (11*(Real.sqrt 2/4)/12) (by decide : 2 ≤ 8))) using 1
  funext t
  unfold diagonalSeedB
  ring

theorem seed_C_eval (t : ℝ) : jetAt cJet t = (diagonalSeedC t : ℂ) := by
  simp only [cJet,diagonalSeedC,jetAt_add,jetAt_monomial (by decide : 2 < 10),
    jetAt_monomial (by decide : 3 < 10),
    jetAt_monomial (by decide : 5 < 10),
    jetAt_monomial (by decide : 9 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_C_small : nearOrderTwo diagonalSeedC := by
  convert ((((nearOrderTwo.monomial (Real.sqrt 2/2) (by decide : 2 ≤ 2)).add (nearOrderTwo.monomial (-(1/2)) (by decide : 2 ≤ 3))).add (nearOrderTwo.monomial (-(1/2)) (by decide : 2 ≤ 5))).add (nearOrderTwo.monomial (-(3/8)) (by decide : 2 ≤ 9))) using 1
  funext t
  unfold diagonalSeedC
  ring

theorem seed_F_eval (t : ℝ) : jetAt fJet t = (diagonalSeedF t : ℂ) := by
  simp only [fJet,diagonalSeedF,jetAt_add,jetAt_monomial (by decide : 2 < 10),
    jetAt_monomial (by decide : 3 < 10),
    jetAt_monomial (by decide : 9 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_F_small : nearOrderTwo diagonalSeedF := by
  convert (((nearOrderTwo.monomial (Real.sqrt 2/2) (by decide : 2 ≤ 2)).add (nearOrderTwo.monomial (-(1/2)) (by decide : 2 ≤ 3))).add (nearOrderTwo.monomial (-(7/24)) (by decide : 2 ≤ 9))) using 1
  funext t
  unfold diagonalSeedF
  ring
noncomputable def seedAlpha (t : ℝ) : ℝ := (1/2)*t^3

theorem seed_α_eval (t : ℝ) : jetAt αJet t = (seedAlpha t : ℂ) := by
  simp only [αJet,seedAlpha,jetAt_add,jetAt_monomial (by decide : 3 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_α_small : nearOrderTwo seedAlpha := by
  exact nearOrderTwo.monomial (1/2) (by decide : 2 ≤ 3)
noncomputable def seedBeta (t : ℝ) : ℝ := (1/2)*t^5

theorem seed_β_eval (t : ℝ) : jetAt βJet t = (seedBeta t : ℂ) := by
  simp only [βJet,seedBeta,jetAt_add,jetAt_monomial (by decide : 5 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_β_small : nearOrderTwo seedBeta := by
  exact nearOrderTwo.monomial (1/2) (by decide : 2 ≤ 5)
noncomputable def seedEpsilon (t : ℝ) : ℝ := (1/2)*t^2

theorem seed_ε_eval (t : ℝ) : jetAt εJet t = (seedEpsilon t : ℂ) := by
  simp only [εJet,seedEpsilon,jetAt_add,jetAt_monomial (by decide : 2 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_ε_small : nearOrderTwo seedEpsilon := by
  exact nearOrderTwo.monomial (1/2) (by decide : 2 ≤ 2)
noncomputable def seedDelta (t : ℝ) : ℝ := (Real.sqrt 2/4)*t^4

theorem seed_δ_eval (t : ℝ) : jetAt δJet t = (seedDelta t : ℂ) := by
  simp only [δJet,seedDelta,jetAt_add,jetAt_monomial (by decide : 4 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_δ_small : nearOrderTwo seedDelta := by
  exact nearOrderTwo.monomial (Real.sqrt 2/4) (by decide : 2 ≤ 4)
noncomputable def seedKappa (t : ℝ) : ℝ := (Real.sqrt 2/4)*t^9

theorem seed_κ_eval (t : ℝ) : jetAt κJet t = (seedKappa t : ℂ) := by
  simp only [κJet,seedKappa,jetAt_add,jetAt_monomial (by decide : 9 < 10),qSqrtHalf,QComplex.eval_rad,QComplex.eval_ofRat]
  push_cast
  ring

theorem seed_κ_small : nearOrderTwo seedKappa := by
  exact nearOrderTwo.monomial (Real.sqrt 2/4) (by decide : 2 ≤ 9)

end Vienna16

