module
public import Vienna46.SchurGameRationalSystem

@[expose] public section
namespace Vienna46
open scoped BigOperators
noncomputable section

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
local notation "L" => SchurSynchronousLabels X A
local notation "evalAt" => MvPolynomial.eval₂ (Rat.castHom ℝ)
private theorem ratCastHom_real (q : ℚ) : Rat.castHom ℝ q = (q : ℝ) := rfl

def schurPolyGameScore (w : (X×A)×(X×A) → ℚ) : SchurRatPoly L :=
  ∑ e, MvPolynomial.C (w e) * schurPolyGramRe
    (schurPolyEncoded (schurSyncOrigin X A) (schurSyncU e.1.1 e.1.2))
    (schurPolyEncoded (schurSyncOrigin X A) (schurSyncU e.2.1 e.2.2))

theorem schurPolyGameScore_eval (z : SchurRealVar L → ℝ) (w : (X×A)×(X×A) → ℚ) :
    evalAt z (schurPolyGameScore w) =
      schurGameGramScore (schurSyncOrigin X A) schurSyncU (fun e => (w e : ℝ)) (schurRealAssignment z) := by
  unfold schurPolyGameScore schurGameGramScore
  change (MvPolynomial.eval₂Hom (Rat.castHom ℝ) z) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  change evalAt z (_ * _) = _
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, schurPolyGramRe_eval]
  simp only [schurPolyEncoded_eval,ratCastHom_real]

def schurGameBallConstraints (w : (X×A)×(X×A) → ℚ)
    (t r : ℚ) (c : L × L → ℚ × ℚ) (z : SchurRealVar L → ℝ) : Prop :=
  0 < z none ∧ (z none)^2 = 2 ∧
    (∀ x i, evalAt z (schurPolyGramRe
      (schurPolyPhase (schurSyncOrigin X A) (schurSyncU x i) (schurSyncV x i))
      (schurPolyPhase (schurSyncOrigin X A) (schurSyncU x i) (schurSyncV x i))) = 0) ∧
    (∀ x, evalAt z (schurPolyGramRe
      (schurPolySum (schurSyncOrigin X A) schurSyncU x)
      (schurPolySum (schurSyncOrigin X A) schurSyncU x)) = 0) ∧
    0 ≤ evalAt z (schurPolyGameScore w - MvPolynomial.C t) ∧
    (∀ ij, evalAt z (schurPolyBallTest c r ij) ≤ 0)

theorem schurGameBallConstraints_iff
    (w : (X×A)×(X×A) → ℚ) (t r : ℚ) (hr : 0 ≤ r) (c : L × L → ℚ × ℚ)
    (z : SchurRealVar L → ℝ) :
    schurGameBallConstraints w t r c z ↔ z none = Real.sqrt 2 ∧
      schurRealAssignment z ∈ schurSyncConstraints (fun e => (w e : ℝ)) (t : ℝ) ∧
      schurRealAssignment z ∈ Metric.closedBall (fun ij => ⟨(c ij).1,(c ij).2⟩) (r : ℝ) := by
  have hroot : (0 < z none ∧ (z none)^2 = 2) ↔ z none = Real.sqrt 2 := by
    constructor
    · rintro ⟨hp,he⟩
      rw [← Real.sqrt_sq hp.le, he]
    · rintro he
      rw [he, Real.sq_sqrt (by positivity)]
      exact ⟨by positivity,rfl⟩
  unfold schurGameBallConstraints
  rw [← and_assoc, hroot]
  apply and_congr_right
  intro hu
  simp only [schurSyncConstraints,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,
    schurPolyGramRe_eval,schurPolyPhase_eval _ hu,schurPolySum_eval,
    MvPolynomial.eval₂_sub,MvPolynomial.eval₂_C,schurPolyGameScore_eval,ratCastHom_real,
    sub_nonneg,schurPolyBallTest_eval z c r hr]
  tauto

/-- Intersecting one ball with the actual game constraints reduces to
satisfiability of explicit rational polynomials. This is the input to
real-algebraic decision, not an implementation of quantifier elimination. -/
theorem schur_game_ball_intersection_iff_polynomial
    (w : (X×A)×(X×A) → ℚ) (t r : ℚ) (hr : 0 ≤ r) (c : L × L → ℚ × ℚ) :
    (schurSyncConstraints (fun e => (w e : ℝ)) (t : ℝ) ∩
      Metric.closedBall (fun ij => ⟨(c ij).1,(c ij).2⟩) (r : ℝ)).Nonempty ↔
      ∃ z, schurGameBallConstraints w t r c z := by
  constructor
  · rintro ⟨F,hF,hB⟩
    refine ⟨schurComplexAssignment (Real.sqrt 2) F,(schurGameBallConstraints_iff w t r hr c _).mpr ?_⟩
    exact ⟨rfl,by rwa [schurRealAssignment_complex],by rwa [schurRealAssignment_complex]⟩
  · rintro ⟨z,hz⟩
    obtain ⟨_,hF,hB⟩ := (schurGameBallConstraints_iff w t r hr c _).mp hz
    exact ⟨_,hF,hB⟩

def schurRatBallUnion (G : Finset (L × L → ℚ × ℚ)) (r : ℚ) :
    Set (L × L → ℂ) :=
  ⋃ c ∈ (↑G : Set (L × L → ℚ × ℚ)),
    Metric.closedBall (fun ij => ⟨(c ij).1,(c ij).2⟩) (r : ℝ)

theorem schur_rat_ball_union_disjoint_iff
    (w : (X×A)×(X×A) → ℚ) (t r : ℚ) (hr : 0 ≤ r)
    (G : Finset (L × L → ℚ × ℚ)) :
    Disjoint (schurRatBallUnion G r) (schurSyncConstraints (fun e => (w e : ℝ)) (t : ℝ)) ↔
      ∀ c ∈ G, ¬ ∃ z, schurGameBallConstraints w t r c z := by
  constructor
  · intro hd c hc hz
    obtain ⟨x,hA,hB⟩ := (schur_game_ball_intersection_iff_polynomial w t r hr c).mpr hz
    exact Set.disjoint_left.mp hd (Set.mem_iUnion₂.mpr ⟨c,hc,hB⟩) hA
  · intro hn
    apply Set.disjoint_left.mpr
    intro x hx hA
    obtain ⟨c,hc,hB⟩ := Set.mem_iUnion₂.mp hx
    exact hn c hc ((schur_game_ball_intersection_iff_polynomial w t r hr c).mp ⟨x,hA,hB⟩)

#print axioms schur_game_ball_intersection_iff_polynomial
#print axioms schur_rat_ball_union_disjoint_iff
end
end Vienna46
