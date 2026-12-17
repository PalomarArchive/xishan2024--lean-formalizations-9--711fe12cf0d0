module
public import Vienna16.ShortcutAnalyticSeedGeneric
public import Vienna16.ShortcutAngleEvaluation
@[expose] public section
namespace Vienna16

noncomputable def seedSingleMatrix (r : ℝ → ℝ) (P : Fin 4 → Fin 4 → QComplex)
    (t : ℝ) (i j : Fin 4) : ℂ :=
  cubicEntry (r t) (if i=j then 1 else 0) ((r t:ℂ)*(P i j).eval)

noncomputable def seedDoubleMatrix (a b : ℝ → ℝ) (P Q : Fin 4 → Fin 4 → QComplex)
    (t : ℝ) (i j : Fin 4) : ℂ :=
  cubicEntry (Real.sqrt ((a t)^2+(b t)^2)) (if i=j then 1 else 0)
    ((a t:ℂ)*(P i j).eval-(b t:ℂ)*(Q i j).eval)

theorem seed_A_nonzero : ∃ ξ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → diagonalSeedA t ≠ 0 :=
  ⟨1/4,by norm_num,fun t ht hl => (diagonalSeed_parameters_pos ht hl).1.ne'⟩
theorem seed_C_nonzero : ∃ ξ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → diagonalSeedC t ≠ 0 :=
  ⟨1/4,by norm_num,fun t ht hl => (diagonalSeed_parameters_pos ht hl).2.2.1.ne'⟩

theorem seedFactor1_analytic (i j : Fin 4) :
    orderTenNear (fun t => seedDoubleMatrix diagonalSeedA diagonalSeedB qXI qYI t i j)
      (jetAt (diagonalJetMatrix1 i j)) := by
  rw [diagonalJetFactor1]
  exact doubleSeedJet_analytic aJet bJet qXI qYI _ _ seed_A_small seed_B_small
    seed_A_eval seed_B_eval seed_A_nonzero i j

theorem seedFactor2_analytic (i j : Fin 4) :
    orderTenNear (fun t => seedSingleMatrix seedBeta qIX t i j)
      (jetAt (diagonalJetMatrix2 i j)) := by
  rw [diagonalJetFactor2]
  have hn : ∃ ξ : ℝ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → seedBeta t ≠ 0 :=
    ⟨1,one_pos,fun t ht _ => (show 0 < seedBeta t by unfold seedBeta; positivity).ne'⟩
  exact singleSeedJet_analytic βJet qIX seedBeta seed_β_small seed_β_eval hn i j

theorem seedFactor3_analytic (i j : Fin 4) :
    orderTenNear (fun t => seedSingleMatrix seedEpsilon qHC t i j)
      (jetAt (diagonalJetMatrix3 i j)) := by
  rw [diagonalJetFactor3]
  have hn : ∃ ξ : ℝ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → seedEpsilon t ≠ 0 :=
    ⟨1,one_pos,fun t ht _ => (show 0 < seedEpsilon t by unfold seedEpsilon; positivity).ne'⟩
  exact singleSeedJet_analytic εJet qHC seedEpsilon seed_ε_small seed_ε_eval hn i j

theorem seedFactor4_analytic (i j : Fin 4) :
    orderTenNear (fun t => seedSingleMatrix (fun t => -seedAlpha t) qIY t i j)
      (jetAt (diagonalJetMatrix4 i j)) := by
  rw [diagonalJetFactor4]
  have hn : ∃ ξ : ℝ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → seedAlpha t ≠ 0 :=
    ⟨1,one_pos,fun t ht _ => (show 0 < seedAlpha t by unfold seedAlpha; positivity).ne'⟩
  have h := singleSeedJet_analytic (jetNeg αJet) qIY (fun t => -seedAlpha t) seed_α_small.neg
    (fun t => by rw [jetAt_neg,seed_α_eval,Complex.ofReal_neg])
    ⟨1,one_pos,fun t ht _ => neg_ne_zero.mpr (show 0 < seedAlpha t by unfold seedAlpha; positivity).ne'⟩ i j
  rw [show jetPower (jetNeg αJet) 2 = jetPower αJet 2 by decide +kernel] at h
  exact h

theorem seedFactor5_analytic (i j : Fin 4) :
    orderTenNear (fun t => seedSingleMatrix (fun t => -seedDelta t) qYZ t i j)
      (jetAt (diagonalJetMatrix5 i j)) := by
  rw [diagonalJetFactor5]
  have hn : ∃ ξ : ℝ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → seedDelta t ≠ 0 :=
    ⟨1,one_pos,fun t ht _ => (show 0 < seedDelta t by unfold seedDelta; positivity).ne'⟩
  have h := singleSeedJet_analytic (jetNeg δJet) qYZ (fun t => -seedDelta t) seed_δ_small.neg
    (fun t => by rw [jetAt_neg,seed_δ_eval,Complex.ofReal_neg])
    ⟨1,one_pos,fun t ht _ => neg_ne_zero.mpr (show 0 < seedDelta t by unfold seedDelta; positivity).ne'⟩ i j
  rw [show jetPower (jetNeg δJet) 2 = jetPower δJet 2 by decide +kernel] at h
  exact h

theorem seedFactor6_analytic (i j : Fin 4) :
    orderTenNear (fun t => seedSingleMatrix seedAlpha qIX t i j)
      (jetAt (diagonalJetMatrix6 i j)) := by
  rw [diagonalJetFactor6]
  have hn : ∃ ξ : ℝ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → seedAlpha t ≠ 0 :=
    ⟨1,one_pos,fun t ht _ => (show 0 < seedAlpha t by unfold seedAlpha; positivity).ne'⟩
  exact singleSeedJet_analytic αJet qIX seedAlpha seed_α_small seed_α_eval hn i j

theorem seedFactor7_analytic (i j : Fin 4) :
    orderTenNear (fun t => seedDoubleMatrix diagonalSeedC diagonalSeedF qIX qIY t i j)
      (jetAt (diagonalJetMatrix7 i j)) := by
  rw [diagonalJetFactor7]
  exact doubleSeedJet_analytic cJet fJet qIX qIY _ _ seed_C_small seed_F_small
    seed_C_eval seed_F_eval seed_C_nonzero i j

theorem seedFactor8_analytic (i j : Fin 4) :
    orderTenNear (fun t => seedSingleMatrix seedKappa qXX t i j)
      (jetAt (diagonalJetMatrix8 i j)) := by
  rw [diagonalJetFactor8]
  have hn : ∃ ξ : ℝ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → seedKappa t ≠ 0 :=
    ⟨1,one_pos,fun t ht _ => (show 0 < seedKappa t by unfold seedKappa; positivity).ne'⟩
  exact singleSeedJet_analytic κJet qXX seedKappa seed_κ_small seed_κ_eval hn i j

end Vienna16

