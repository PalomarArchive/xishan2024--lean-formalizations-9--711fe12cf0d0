module
public import Vienna46.ClockSDPFiniteFactors
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type} [Fintype ι]
noncomputable section

abbrev ClockSDPVariable (e : ι → ℝ) (A : Finset ℝ) :=
    ↥A ⊕ (↥(clockEnvSupport e A) × ClockRow ι × Fin (Fintype.card (ClockRow ι)) × Bool)
abbrev ClockSDPPoly (e : ι → ℝ) (A : Finset ℝ) :=
    MvPolynomial (ClockSDPVariable e A) ℝ

def clockPolyPopulation (e : ι → ℝ) (A : Finset ℝ) (a : ℝ) : ClockSDPPoly e A := by
  classical
  exact if h : a ∈ A then MvPolynomial.X (.inl ⟨a,h⟩) else 0

def clockPolyFactor (e : ι → ℝ) (A : Finset ℝ)
    (z : ↥(clockEnvSupport e A)) (r : ClockRow ι) (k : Fin (Fintype.card (ClockRow ι)))
    (b : Bool) : ClockSDPPoly e A :=
  MvPolynomial.X (.inr (z,r,k,b))

def clockPolyGramRe (e : ι → ℝ) (A : Finset ℝ) (z : ℝ)
    (r s : ClockRow ι) : ClockSDPPoly e A := by
  classical
  exact if h : z ∈ clockEnvSupport e A then ∑ k, (
    clockPolyFactor e A ⟨z,h⟩ r k false * clockPolyFactor e A ⟨z,h⟩ s k false +
    clockPolyFactor e A ⟨z,h⟩ r k true * clockPolyFactor e A ⟨z,h⟩ s k true) else 0

def clockPolyGramIm (e : ι → ℝ) (A : Finset ℝ) (z : ℝ)
    (r s : ClockRow ι) : ClockSDPPoly e A := by
  classical
  exact if h : z ∈ clockEnvSupport e A then ∑ k, (
    clockPolyFactor e A ⟨z,h⟩ r k true * clockPolyFactor e A ⟨z,h⟩ s k false -
    clockPolyFactor e A ⟨z,h⟩ r k false * clockPolyFactor e A ⟨z,h⟩ s k true) else 0

def clockDecodePopulation (e : ι → ℝ) (A : Finset ℝ)
    (v : ClockSDPVariable e A → ℝ) (a : ↥A) : ℝ :=
  v (.inl a)

def clockDecodeFactors (e : ι → ℝ) (A : Finset ℝ)
    (v : ClockSDPVariable e A → ℝ) : FiniteClockFactors e A :=
  fun z r k => ⟨v (.inr (z,r,k,false)), v (.inr (z,r,k,true))⟩

def clockEncodeVariables (e : ι → ℝ) (A : Finset ℝ)
    (p : ↥A → ℝ) (B : FiniteClockFactors e A) : ClockSDPVariable e A → ℝ
  | .inl a => p a
  | .inr (z,r,k,b) => if b then (B z r k).im else (B z r k).re

theorem clockDecodePopulation_encode (e : ι → ℝ) (A : Finset ℝ)
    (p : ↥A → ℝ) (B : FiniteClockFactors e A) :
    clockDecodePopulation e A (clockEncodeVariables e A p B) = p := rfl

theorem clockDecodeFactors_encode (e : ι → ℝ) (A : Finset ℝ)
    (p : ↥A → ℝ) (B : FiniteClockFactors e A) :
    clockDecodeFactors e A (clockEncodeVariables e A p B) = B := by
  funext z r k
  apply Complex.ext <;> rfl

theorem clockEvalPopulation (e : ι → ℝ) (A : Finset ℝ)
    (v : ClockSDPVariable e A → ℝ) (a : ℝ) :
    MvPolynomial.eval v (clockPolyPopulation e A a) =
      finiteClockPopulation A (clockDecodePopulation e A v) a := by
  classical
  by_cases h : a ∈ A <;> simp [clockPolyPopulation,finiteClockPopulation,h,clockDecodePopulation]

theorem clockEvalGramRe (e : ι → ℝ) (A : Finset ℝ)
    (v : ClockSDPVariable e A → ℝ) (z : ℝ) (r s : ClockRow ι) :
    MvPolynomial.eval v (clockPolyGramRe e A z r s) =
      (finiteClockFactorFamily e A (clockDecodeFactors e A v) z r s).re := by
  classical
  by_cases h : z ∈ clockEnvSupport e A
  · simp [clockPolyGramRe,finiteClockFactorFamily,h,clockPolyFactor,clockDecodeFactors,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,
      sub_neg_eq_add, mul_neg]
  · simp [clockPolyGramRe,finiteClockFactorFamily,h]

theorem clockEvalGramIm (e : ι → ℝ) (A : Finset ℝ)
    (v : ClockSDPVariable e A → ℝ) (z : ℝ) (r s : ClockRow ι) :
    MvPolynomial.eval v (clockPolyGramIm e A z r s) =
      (finiteClockFactorFamily e A (clockDecodeFactors e A v) z r s).im := by
  classical
  by_cases h : z ∈ clockEnvSupport e A
  · simp [clockPolyGramIm,finiteClockFactorFamily,h,clockPolyFactor,clockDecodeFactors,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.im_sum,Complex.mul_im,
      sub_eq_add_neg, mul_neg]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [clockPolyGramIm,finiteClockFactorFamily,h]

#print axioms Vienna46.clockEvalGramRe
#print axioms Vienna46.clockEvalGramIm
end
end Vienna46
