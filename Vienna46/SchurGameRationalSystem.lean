module
public import Vienna46.SchurAlgebraicConstraints

@[expose] public section
namespace Vienna46
open scoped BigOperators
noncomputable section

variable {I : Type} [DecidableEq I]

def schurPolyDelta (i j : I) : SchurRatPoly I :=
  if j = i then 1 else 0

def schurPolyHalf : SchurRatPoly I := MvPolynomial.C (1/2 : ℚ)

def schurPolyPhase (o i j k : I) : SchurPolyPair I :=
  (schurPolyHalf * MvPolynomial.X none * schurPolyDelta o k - schurPolyDelta j k,
    schurPolyHalf * MvPolynomial.X none * schurPolyDelta i k)

def schurPolyEncoded (o i k : I) : SchurPolyPair I :=
  (schurPolyHalf * (schurPolyDelta o k - schurPolyDelta i k),0)

def schurPolySum {X A : Type} [Fintype A] (o : I) (u : X → A → I) (x : X) (k : I) :
    SchurPolyPair I :=
  ((∑ a, (schurPolyEncoded o (u x a) k).1) - schurPolyDelta o k,0)

theorem schurPolyPhase_eval (z : SchurRealVar I → ℝ) (hu : z none = Real.sqrt 2)
    (o i j k : I) :
    schurPolyPairEval z (schurPolyPhase o i j k) = schurGamePhaseCoeff o i j k := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two,Real.sq_sqrt (by positivity)]
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  have hi : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by field_simp; linarith
  apply Complex.ext <;>
    simp [schurPolyPairEval,schurPolyPhase,schurPolyDelta,schurPolyHalf,hu,
      schurGamePhaseCoeff,Pi.single_apply,Complex.mul_re,Complex.mul_im,
      smul_eq_mul,hi,div_eq_mul_inv] <;>
    split_ifs <;> norm_num <;> rw [hu] <;> ring

theorem schurPolyEncoded_eval (z : SchurRealVar I → ℝ) (o i k : I) :
    schurPolyPairEval z (schurPolyEncoded o i k) = schurGameEncodedCoeff o i k := by
  apply Complex.ext <;>
    simp [schurPolyPairEval,schurPolyEncoded,schurPolyDelta,schurPolyHalf,
      schurGameEncodedCoeff,Pi.single_apply,Complex.mul_re,Complex.mul_im,smul_eq_mul] <;>
    split_ifs <;> norm_num

theorem schurPolySum_eval {X A : Type} [Fintype A] (z : SchurRealVar I → ℝ)
    (o : I) (u : X → A → I) (x : X) (k : I) :
    schurPolyPairEval z (schurPolySum o u x k) = schurGameSumCoeff o u x k := by
  have h (a : A) := congrArg Complex.re (schurPolyEncoded_eval z o (u x a) k)
  apply Complex.ext
  · simp only [schurPolyPairEval,schurPolySum,schurGameSumCoeff,Complex.sub_re,Finset.sum_apply,
      Pi.sub_apply,Complex.re_sum] at *
    change (MvPolynomial.eval₂Hom (Rat.castHom ℝ) z) _ = _
    rw [map_sub,map_sum]
    change (∑ a, MvPolynomial.eval₂ (Rat.castHom ℝ) z (schurPolyEncoded o (u x a) k).1) -
      MvPolynomial.eval₂ (Rat.castHom ℝ) z (schurPolyDelta o k) = _
    simp only [h,schurPolyDelta,Pi.single_apply]
    split_ifs <;> simp
  · simp [schurPolyPairEval,schurPolySum,schurGameSumCoeff,schurGameEncodedCoeff, Pi.single_apply,
      Complex.mul_im, smul_eq_mul, Finset.sum_apply, apply_ite (Complex.im), Complex.im_sum]

end
end Vienna46
