module
public import Vienna46.SchurPhysicalCoverNatural
public import Vienna46.SchurGameGapCases

@[expose] public section
namespace Vienna46

open scoped Matrix

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]

local notation "L" => SchurSynchronousLabels X A

/-- The geometric part of the negative semidecision. Positive instances have
no rejecting index; negative instances have at least one rejecting index.
The hypotheses state precisely where the external game gap enters. -/
theorem schur_game_gap_cover_negative (a : A)
    (w : (X×A)×(X×A) → ℝ) (b t : ℝ) (hb : b < t)
    (cover : ℕ → Set (L × L → ℂ)) (K : ℝ)
    (hcov : ∀ n, schurCorrelationHull L ⊆ cover n)
    (herr : ∀ n F, F ∈ cover n → Metric.infDist F (schurCorrelationHull L) ≤ K / ((n : ℝ) + 1)) :
    ( (∃ d : ℕ, 0 < d ∧ ∃ Q : X → A → Matrix (Fin d) (Fin d) ℂ,
        (∀ x i, (Q x i)ᴴ = Q x i ∧ Q x i * Q x i = Q x i) ∧
        (∀ x, ∑ i, Q x i = 1) ∧ t ≤ schurGameTraceScore w (fun e => Q e.1 e.2)) →
      ∀ n, ¬ Disjoint (cover n) (schurSyncConstraints w t)) ∧
    ( (∀ (d : ℕ), 0 < d → ∀ Q : X → A → Matrix (Fin d) (Fin d) ℂ,
        (∀ x i, (Q x i)ᴴ = Q x i ∧ Q x i * Q x i = Q x i) →
        (∀ x i j, i ≠ j → Q x i * Q x j = 0) → (∀ x, ∑ i, Q x i = 1) →
        schurGameTraceScore w (fun e => Q e.1 e.2) ≤ b) →
      ∃ n, Disjoint (cover n) (schurSyncConstraints w t)) := by
  have hHull : (schurCorrelationHull L).Nonempty :=
    ⟨_,subset_closure (subset_convexHull ℝ _ schur_identity_generator)⟩
  have hcover := schur_sequence_cover_disjoint_iff schur_correlation_hull_compact hHull
    (schurSyncConstraints_closed w t) cover K hcov herr
  have hgap := schurSync_gap_cases a w b t hb
  constructor
  · intro h n hn
    exact ((hgap.1 h).not_disjoint) (hcover.mpr ⟨n,hn⟩)
  · intro h
    exact hcover.mp (hgap.2 h)

#print axioms schur_game_gap_cover_negative
end Vienna46
