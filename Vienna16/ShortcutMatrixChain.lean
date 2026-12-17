module
public import Vienna16.ShortcutOrderTen
public import Vienna16.DiagonalSeedTarget
@[expose] public section
namespace Vienna16
open scoped BigOperators

noncomputable def applyShortcutMatrix (M : Fin 4 → Fin 4 → ℂ) (u : Fin 4 → ℂ) (i : Fin 4) :=
  ∑ j : Fin 4, M i j * u j

theorem diagonalSeed_matrixChain
    (M1 M2 M3 M4 M5 M6 M7 M8 : ℝ → Fin 4 → Fin 4 → ℂ)
    (u : ℝ → Fin 4 → ℂ)
    (h0 : ∀ i, orderTenNear (fun t => u t i) (jetAt (diagonalJetState0 i)))
    (h1 : ∀ i j, orderTenNear (fun t => M1 t i j) (jetAt (diagonalJetMatrix1 i j)))
    (h2 : ∀ i j, orderTenNear (fun t => M2 t i j) (jetAt (diagonalJetMatrix2 i j)))
    (h3 : ∀ i j, orderTenNear (fun t => M3 t i j) (jetAt (diagonalJetMatrix3 i j)))
    (h4 : ∀ i j, orderTenNear (fun t => M4 t i j) (jetAt (diagonalJetMatrix4 i j)))
    (h5 : ∀ i j, orderTenNear (fun t => M5 t i j) (jetAt (diagonalJetMatrix5 i j)))
    (h6 : ∀ i j, orderTenNear (fun t => M6 t i j) (jetAt (diagonalJetMatrix6 i j)))
    (h7 : ∀ i j, orderTenNear (fun t => M7 t i j) (jetAt (diagonalJetMatrix7 i j)))
    (h8 : ∀ i j, orderTenNear (fun t => M8 t i j) (jetAt (diagonalJetMatrix8 i j))) :
    ∀ i, orderTenNear (fun t =>
      applyShortcutMatrix (M8 t) (applyShortcutMatrix (M7 t) (applyShortcutMatrix (M6 t)
      (applyShortcutMatrix (M5 t) (applyShortcutMatrix (M4 t) (applyShortcutMatrix (M3 t)
      (applyShortcutMatrix (M2 t) (applyShortcutMatrix (M1 t) (u t)))))))) i)
      (jetAt (diagonalJetState8 i)) := by
  have s1 := fun i => diagonalJetStep1 i ▸ jetApprox_matVec h1 h0 i
  have s2 := fun i => diagonalJetStep2 i ▸ jetApprox_matVec h2 s1 i
  have s3 := fun i => diagonalJetStep3 i ▸ jetApprox_matVec h3 s2 i
  have s4 := fun i => diagonalJetStep4 i ▸ jetApprox_matVec h4 s3 i
  have s5 := fun i => diagonalJetStep5 i ▸ jetApprox_matVec h5 s4 i
  have s6 := fun i => diagonalJetStep6 i ▸ jetApprox_matVec h6 s5 i
  have s7 := fun i => diagonalJetStep7 i ▸ jetApprox_matVec h7 s6 i
  exact fun i => diagonalJetStep8 i ▸ jetApprox_matVec h8 s7 i

theorem diagonalSeed_targetOrderTen {phase : ℝ → ℂ} {p : ℝ → Fin 4 → ℂ}
    (hPhase : orderTenNear phase (jetAt diagonalPhaseJet))
    (hProduct : ∀ i, orderTenNear (fun t => p t i) (jetAt (diagonalProductJet i))) :
    ∀ i, orderTenNear (fun t => phase t * p t i) (jetAt (diagonalJetState8 i)) := by
  intro i
  rw [diagonalJetMatchesRay]
  exact jetApprox_mul hPhase (hProduct i)

end Vienna16

