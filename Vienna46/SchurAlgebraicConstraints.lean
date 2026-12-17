module
public import Vienna46.SchurGameGapCases
public import Vienna46.SchurCoverSeparation
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
namespace Vienna46
noncomputable section

open scoped BigOperators

/-- The extra coordinate is the positive root of u²=2. Every other
coordinate records the real or imaginary part of one Gram entry. -/
abbrev SchurRealVar (I : Type) := Option (Bool × (I × I))
abbrev SchurRatPoly (I : Type) := MvPolynomial (SchurRealVar I) ℚ
abbrev SchurPolyPair (I : Type) := SchurRatPoly I × SchurRatPoly I

def schurPolyPairEval {I : Type} (z : SchurRealVar I → ℝ) (p : SchurPolyPair I) : ℂ :=
  ⟨MvPolynomial.eval₂ (Rat.castHom ℝ) z p.1, MvPolynomial.eval₂ (Rat.castHom ℝ) z p.2⟩

def schurPolyPairMul {I : Type} (p q : SchurPolyPair I) : SchurPolyPair I :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1)

def schurPolyPairStar {I : Type} (p : SchurPolyPair I) : SchurPolyPair I :=
  (p.1,-p.2)

theorem schurPolyPairEval_mul {I : Type} (z : SchurRealVar I → ℝ) (p q : SchurPolyPair I) :
    schurPolyPairEval z (schurPolyPairMul p q) = schurPolyPairEval z p * schurPolyPairEval z q := by
  apply Complex.ext <;> simp [schurPolyPairEval,schurPolyPairMul,Complex.mul_re,Complex.mul_im]

theorem schurPolyPairEval_star {I : Type} (z : SchurRealVar I → ℝ) (p : SchurPolyPair I) :
    schurPolyPairEval z (schurPolyPairStar p) = star (schurPolyPairEval z p) := by
  apply Complex.ext <;> simp [schurPolyPairEval,schurPolyPairStar]

def schurRealAssignment {I : Type} (z : SchurRealVar I → ℝ) (ij : I × I) : ℂ :=
  ⟨z (some (false,ij)),z (some (true,ij))⟩

def schurComplexAssignment {I : Type} (u : ℝ) (F : I×I → ℂ) : SchurRealVar I → ℝ
  | none => u
  | some (false,ij) => (F ij).re
  | some (true,ij) => (F ij).im

theorem schurRealAssignment_complex {I : Type} (u : ℝ) (F : I×I → ℂ) :
    schurRealAssignment (schurComplexAssignment u F) = F := by
  funext i
  apply Complex.ext <;> rfl

def schurPolyEntry {I : Type} (ij : I×I) : SchurPolyPair I :=
  (MvPolynomial.X (some (false,ij)),MvPolynomial.X (some (true,ij)))

/-- The real part of a Gram pairing has explicit polynomial coefficients. -/
def schurPolyGramRe {I : Type} [Fintype I] (c d : I → SchurPolyPair I) : SchurRatPoly I :=
  ∑ i, ∑ j, (schurPolyPairMul (schurPolyPairMul (schurPolyPairStar (c i)) (d j))
    (schurPolyEntry (i,j))).1

theorem schurPolyGramRe_eval {I : Type} [Fintype I] (z : SchurRealVar I → ℝ)
    (c d : I → SchurPolyPair I) :
    MvPolynomial.eval₂ (Rat.castHom ℝ) z (schurPolyGramRe c d) =
      (schurGameGramPair (schurRealAssignment z)
        (fun i => schurPolyPairEval z (c i)) (fun j => schurPolyPairEval z (d j))).re := by
  unfold schurPolyGramRe schurGameGramPair
  change (MvPolynomial.eval₂Hom (Rat.castHom ℝ) z) _ = _
  simp only [map_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (schurPolyPairEval z (schurPolyPairMul
    (schurPolyPairMul (schurPolyPairStar (c i)) (d j)) (schurPolyEntry (i,j)))).re = _
  rw [schurPolyPairEval_mul,schurPolyPairEval_mul,schurPolyPairEval_star]
  congr 2
  apply Complex.ext <;> simp [schurPolyPairEval,schurPolyEntry,schurRealAssignment]

def schurPolyBallTest {I : Type} (c : I×I → ℚ × ℚ) (r : ℚ) (ij : I×I) :
    SchurRatPoly I :=
  (MvPolynomial.X (some (false,ij)) - MvPolynomial.C (c ij).1)^2 +
  (MvPolynomial.X (some (true,ij)) - MvPolynomial.C (c ij).2)^2 - MvPolynomial.C (r^2)

theorem schurPolyBallTest_eval {I : Type} [Fintype I] (z : SchurRealVar I → ℝ)
    (c : I×I → ℚ × ℚ) (r : ℚ) (hr : 0 ≤ r) :
    schurRealAssignment z ∈ Metric.closedBall (fun ij => ⟨(c ij).1,(c ij).2⟩) (r : ℝ) ↔
      ∀ ij, MvPolynomial.eval₂ (Rat.castHom ℝ) z (schurPolyBallTest c r ij) ≤ 0 := by
  rw [schur_closedBall_polynomial _ _ _ (by exact_mod_cast hr)]
  apply forall_congr'
  intro ij
  simp [schurPolyBallTest,schurRealAssignment]

#print axioms schurPolyGramRe_eval
#print axioms schurPolyBallTest_eval
end
end Vienna46
