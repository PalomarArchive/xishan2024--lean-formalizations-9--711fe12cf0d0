module
public import Vienna46.SchurGameHullReverse
@[expose] public section
namespace Vienna46
open scoped Matrix BigOperators
set_option linter.style.haveILetI false
variable {X A : Type} [Fintype X] [Fintype A]
noncomputable def schurSyncConstraints [DecidableEq X] [DecidableEq A]
    (w : (X×A)×(X×A) → ℝ) (t : ℝ) :
    Set (SchurSynchronousLabels X A × SchurSynchronousLabels X A → ℂ) :=
  (⋂ x, ⋂ i, {F | (schurGameGramPair F
    (schurGamePhaseCoeff (schurSyncOrigin X A) (schurSyncU x i) (schurSyncV x i))
    (schurGamePhaseCoeff (schurSyncOrigin X A) (schurSyncU x i) (schurSyncV x i))).re=0}) ∩
    ((⋂ x, {F | (schurGameGramPair F (schurGameSumCoeff (schurSyncOrigin X A) schurSyncU x)
      (schurGameSumCoeff (schurSyncOrigin X A) schurSyncU x)).re=0}) ∩
    {F | t ≤ schurGameGramScore (schurSyncOrigin X A) schurSyncU w F})

theorem schurSyncConstraints_closed [DecidableEq X] [DecidableEq A]
    (w : (X×A)×(X×A) → ℝ) (t : ℝ) :
    IsClosed (schurSyncConstraints w t) := by
  unfold schurSyncConstraints
  apply IsClosed.inter
  · apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro i
    exact isClosed_eq (Complex.continuous_re.comp (schurGameGramPair_continuous _ _)) continuous_const
  · apply IsClosed.inter
    · apply isClosed_iInter
      intro x
      exact isClosed_eq (Complex.continuous_re.comp (schurGameGramPair_continuous _ _)) continuous_const
    · exact isClosed_le continuous_const (schurGameGramScore_continuous _ _ _)

theorem schurSync_gap_cases [DecidableEq X] [DecidableEq A] (a : A)
    (w : (X×A)×(X×A) → ℝ) (b t : ℝ) (hbt : b < t) :
    ( (∃ d : ℕ, 0 < d ∧ ∃ Q : X → A → Matrix (Fin d) (Fin d) ℂ,
        (∀ x i, (Q x i)ᴴ=Q x i ∧ Q x i*Q x i=Q x i) ∧
        (∀ x, ∑ i,Q x i=1) ∧ t ≤ schurGameTraceScore w (fun e => Q e.1 e.2)) →
      (schurCorrelationHull (SchurSynchronousLabels X A) ∩ schurSyncConstraints w t).Nonempty) ∧
    ( (∀ (d : ℕ), 0 < d → ∀ Q : X → A → Matrix (Fin d) (Fin d) ℂ,
        (∀ x i, (Q x i)ᴴ=Q x i ∧ Q x i*Q x i=Q x i) →
        (∀ x i j, i ≠ j → Q x i*Q x j=0) → (∀ x, ∑ i,Q x i=1) →
        schurGameTraceScore w (fun e => Q e.1 e.2) ≤ b) →
      Disjoint (schurCorrelationHull (SchurSynchronousLabels X A)) (schurSyncConstraints w t)) := by
  constructor
  · rintro ⟨d,hd,Q,hQ,hs,hscore⟩
    letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    obtain ⟨F,hF,hp,hsu,hsc⟩ := schurGame_finite_strategy_forward Q hQ hs w
    refine ⟨F,hF,?_⟩
    simpa only [schurSyncConstraints,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq] using
      And.intro hp (And.intro hsu (hsc.symm ▸ hscore))
  · intro hu
    apply Set.disjoint_left.mpr
    intro F hF hC
    simp only [schurSyncConstraints,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq] at hC
    obtain ⟨hp,hsu,hsc⟩ := hC
    obtain ⟨d,Q,hd,hQ,horth,hunit,hscore⟩ := schurGame_hull_reverse_finite_strategy a
      (schurSyncOrigin X A) schurSyncU schurSyncV w F hF hp hsu (t-b) (sub_pos.mpr hbt)
    linarith [hu d hd Q hQ horth hunit]

#print axioms schurSync_gap_cases
end Vienna46
