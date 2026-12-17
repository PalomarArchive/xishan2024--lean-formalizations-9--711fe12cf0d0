module
public import Vienna16.ShortcutMatrixChain
public import Vienna16.DiagonalAnalyticFactors
public import Vienna16.DiagonalPhaseAnalytic
@[expose] public section
namespace Vienna16

def seedInitialVector (i : Fin 4) : ℂ := if i=0 then 1 else 0

theorem seedInitialVector_eq (i : Fin 4) (t : ℝ) :
    jetAt (diagonalJetState0 i) t = seedInitialVector i := by
  fin_cases i
  · change jetAt (jetMonomial 0 qOne) t = _
    simp [jetAt_const,qOne,QComplex.eval_ofRat,seedInitialVector]
  all_goals
    change jetAt jetZero t = _
    simp [jetAt_zero,seedInitialVector]

noncomputable def diagonalAnalyticEndpoint (t : ℝ) : Fin 4 → ℂ :=
  applyShortcutMatrix (seedSingleMatrix seedKappa qXX t)
    (applyShortcutMatrix (seedDoubleMatrix diagonalSeedC diagonalSeedF qIX qIY t)
    (applyShortcutMatrix (seedSingleMatrix seedAlpha qIX t)
    (applyShortcutMatrix (seedSingleMatrix (fun s => -seedDelta s) qYZ t)
    (applyShortcutMatrix (seedSingleMatrix (fun s => -seedAlpha s) qIY t)
    (applyShortcutMatrix (seedSingleMatrix seedEpsilon qHC t)
    (applyShortcutMatrix (seedSingleMatrix seedBeta qIX t)
    (applyShortcutMatrix (seedDoubleMatrix diagonalSeedA diagonalSeedB qXI qYI t)
    seedInitialVector)))))))

theorem diagonalAnalyticEndpoint_orderTen (i : Fin 4) :
    orderTenNear (fun t => diagonalAnalyticEndpoint t i)
      (fun t => diagonalActualPhase t * diagonalTargetProduct t i) := by
  have H : ∀ i, orderTenNear (fun _ => seedInitialVector i) (jetAt (diagonalJetState0 i)) := by
    intro i
    rw [show jetAt (diagonalJetState0 i) = fun _ => seedInitialVector i from funext (seedInitialVector_eq i)]
    exact orderTenNear.refl _
  exact (diagonalSeed_matrixChain _ _ _ _ _ _ _ _ _ H
    seedFactor1_analytic seedFactor2_analytic seedFactor3_analytic seedFactor4_analytic
    seedFactor5_analytic seedFactor6_analytic seedFactor7_analytic seedFactor8_analytic i).trans
    ((diagonalSeed_targetOrderTen diagonal_actualPhase_orderTen diagonal_targetProduct_orderTen i).symm)

end Vienna16

