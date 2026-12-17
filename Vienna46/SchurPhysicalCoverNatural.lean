module
public import Vienna46.SchurCoverNatural
public import Vienna46.SchurFiniteWork

@[expose] public section
namespace Vienna46

variable {I : Type} [Fintype I] [LinearOrder I]

noncomputable def schurCoverTolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def schurPhysicalGridSize (I : Type) [Fintype I] [LinearOrder I] (n : ℕ) : ℕ :=
  schurCoverGridSize (Fintype.card I * Fintype.card I) n

theorem schurPhysicalGridSize_mesh (I : Type) [Fintype I] [LinearOrder I] (n : ℕ) :
    2 / (schurPhysicalGridSize I n : ℝ) ≤
      schurCoverTolerance n * (1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)) / 4 := by
  have hcard : Fintype.card (schurPairIndex I) ≤ Fintype.card I * Fintype.card I := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  unfold schurPhysicalGridSize schurCoverTolerance
  rw [schurCoverGridSize_exact]
  have hc : (Fintype.card (schurPairIndex I) : ℝ) ≤
      (↑(Fintype.card I * Fintype.card I) : ℝ) := by exact_mod_cast hcard
  have hden : (0 : ℝ) < 2 * (Fintype.card (schurPairIndex I) : ℝ) + 1 := by positivity
  have hfrac := one_div_le_one_div_of_le hden
    (show 2 * (Fintype.card (schurPairIndex I) : ℝ) + 1 ≤
       2 * (↑(Fintype.card I * Fintype.card I) : ℝ) + 1 by linarith)
  gcongr

noncomputable def schurPhysicalFiniteCover
    (keep : ℕ → (I × I → ℂ) → Prop) (n : ℕ) : Set (I × I → ℂ) :=
  ⋃ y ∈ ({y | y ∈ schurPDGrid I (schurPhysicalGridSize I n) ∧ keep n y} : Set (I × I → ℂ)),
    Metric.closedBall y (3 * schurCoverTolerance n)

theorem schurCoverTolerance_pos (n : ℕ) : 0 < schurCoverTolerance n := by
  unfold schurCoverTolerance
  positivity

theorem schurCoverTolerance_le_one (n : ℕ) : schurCoverTolerance n ≤ 1 := by
  unfold schurCoverTolerance
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

theorem schur_physical_work_estimates_cover
    (estimate : ℕ → (I × I → ℂ) → ℝ)
    (he : ∀ n, ∀ F ∈ schurPDGrid I (schurPhysicalGridSize I n),
      |estimate n F - schurPhysicalInfimum F| ≤ schurCoverTolerance n)
    (n : ℕ) :
    let C := schurPhysicalFiniteCover (fun n F => estimate n F ≤ schurCoverTolerance n) n
    schurCorrelationHull I ⊆ C ∧
      ∀ x ∈ C, Metric.infDist x (schurCorrelationHull I) ≤ 7 / ((n : ℝ) + 1) := by
  unfold schurPhysicalFiniteCover
  rw [show (7 : ℝ) / ((n : ℝ) + 1) = 7 * schurCoverTolerance n by
    simp [schurCoverTolerance, div_eq_mul_inv]]
  exact schur_work_oracle_rational_cover _ _ (schurCoverTolerance_pos n)
    (schurCoverTolerance_le_one n) _ (schurCoverGridSize_pos _ _)
    (schurPhysicalGridSize_mesh I n) (he n) (schur_grid_finite_work _)

theorem schur_physical_zero_attainment_cover
    (keep : (I × I → ℂ) → Prop)
    (he : ∀ n, ∀ F ∈ schurPDGrid I (schurPhysicalGridSize I n),
      keep F ↔ Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) 0))
    (n : ℕ) :
    let C := schurPhysicalFiniteCover (fun _ F => keep F) n
    schurCorrelationHull I ⊆ C ∧
      ∀ x ∈ C, Metric.infDist x (schurCorrelationHull I) ≤ 3 / ((n : ℝ) + 1) := by
  unfold schurPhysicalFiniteCover
  rw [show (3 : ℝ) / ((n : ℝ) + 1) = 3 * schurCoverTolerance n by
    simp [schurCoverTolerance, div_eq_mul_inv]]
  exact schur_attainability_oracle_rational_cover _ _ (schurCoverTolerance_pos n)
    (schurCoverTolerance_le_one n) _ (schurCoverGridSize_pos _ _)
    (schurPhysicalGridSize_mesh I n) (he n)

theorem schur_physical_zero_infimum_cover
    (keep : (I × I → ℂ) → Prop)
    (he : ∀ n, ∀ F ∈ schurPDGrid I (schurPhysicalGridSize I n),
      keep F ↔ schurPhysicalInfimum F = 0)
    (n : ℕ) :
    let C := schurPhysicalFiniteCover (fun _ F => keep F) n
    schurCorrelationHull I ⊆ C ∧
      ∀ x ∈ C, Metric.infDist x (schurCorrelationHull I) ≤ 3 / ((n : ℝ) + 1) := by
  unfold schurPhysicalFiniteCover
  rw [show (3 : ℝ) / ((n : ℝ) + 1) = 3 * schurCoverTolerance n by
    simp [schurCoverTolerance, div_eq_mul_inv]]
  exact schur_infimum_zero_oracle_rational_cover _ _ (schurCoverTolerance_pos n)
    (schurCoverTolerance_le_one n) _ (schurCoverGridSize_pos _ _)
    (schurPhysicalGridSize_mesh I n) (he n) (schur_grid_finite_work _)

#print axioms schur_physical_work_estimates_cover
#print axioms schur_physical_zero_attainment_cover
#print axioms schur_physical_zero_infimum_cover
end Vienna46
