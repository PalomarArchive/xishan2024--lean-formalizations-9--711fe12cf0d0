module
public import Vienna46.ClockSDPPolynomialEntries

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type} [Fintype ι]
noncomputable section

def clockPopulationNormPoly (e : ι → ℝ) (A : Finset ℝ) : ClockSDPPoly e A :=
  (∑ a : ↥A, MvPolynomial.X (.inl a)) - 1

def clockIsoRealPoly (e : ι → ℝ) (A : Finset ℝ) (g : ℝ)
    (b b' : Branch ι Unit Unit) : ClockSDPPoly e A := by
  classical
  exact (∑ j, clockPolyGramRe e A (g-e j) (b,j) (b',j)) -
    if b.1 = b'.1 then clockPolyPopulation e A (g-e b.1) else 0

def clockIsoImagPoly (e : ι → ℝ) (A : Finset ℝ) (g : ℝ)
    (b b' : Branch ι Unit Unit) : ClockSDPPoly e A :=
  ∑ j, clockPolyGramIm e A (g-e j) (b,j) (b',j)

def clockChoiRealPoly (e : ι → ℝ) (A : Finset ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (x y : ι × ι) : ClockSDPPoly e A :=
  (∑ z ∈ clockEnvSupport e A, clockPolyGramRe e A z
    (row x.1 () () x.2) (row y.1 () () y.2)) - MvPolynomial.C (J x y).re

def clockChoiImagPoly (e : ι → ℝ) (A : Finset ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (x y : ι × ι) : ClockSDPPoly e A :=
  (∑ z ∈ clockEnvSupport e A, clockPolyGramIm e A z
    (row x.1 () () x.2) (row y.1 () () y.2)) - MvPolynomial.C (J x y).im

/-- Literal finite real polynomial feasibility system. The only noninteger
coefficients are entries of the input Choi matrix; energies index the
equations via finite equality and membership tests. -/
def FiniteClockPolynomialFeasible (e : ι → ℝ) (A : Finset ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) : Prop :=
  ∃ v : ClockSDPVariable e A → ℝ,
    (∀ a : ↥A, 0 ≤ MvPolynomial.eval v (MvPolynomial.X (.inl a))) ∧
    MvPolynomial.eval v (clockPopulationNormPoly e A) = 0 ∧
    (∀ g : ↥(clockIsoSupport e A), ∀ b b',
      MvPolynomial.eval v (clockIsoRealPoly e A g.val b b') = 0 ∧
      MvPolynomial.eval v (clockIsoImagPoly e A g.val b b') = 0) ∧
    (∀ x y, MvPolynomial.eval v (clockChoiRealPoly e A J x y) = 0 ∧
      MvPolynomial.eval v (clockChoiImagPoly e A J x y) = 0)

omit [Fintype ι] in
private theorem clockInputParts (e : ι → ℝ) (p : ℝ → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (g : ℝ) (b b' : Branch ι Unit Unit) :
    let w := projectedInputGram (oneLevelClock e p J) g b b'
    w.re = (by classical exact if b.1 = b'.1 then p (g-e b.1) else 0) ∧ w.im = 0 := by
  classical
  obtain ⟨i,⟨⟩,⟨⟩⟩ := b
  obtain ⟨j,⟨⟩,⟨⟩⟩ := b'
  by_cases h : i = j <;> simp [projectedInputGram,oneLevelClock,h]

theorem clockIsoPoly_iff (e : ι → ℝ) (A : Finset ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (v : ClockSDPVariable e A → ℝ) (g : ℝ) (b b' : Branch ι Unit Unit) :
    (MvPolynomial.eval v (clockIsoRealPoly e A g b b') = 0 ∧
      MvPolynomial.eval v (clockIsoImagPoly e A g b b') = 0) ↔
      (∑ j, finiteClockFactorFamily e A (clockDecodeFactors e A v) (g-e j) (b,j) (b',j)) =
        projectedInputGram (oneLevelClock e (finiteClockPopulation A (clockDecodePopulation e A v)) J) g b b' := by
  classical
  rw [Complex.ext_iff]
  obtain ⟨hR,hI⟩ := clockInputParts e (finiteClockPopulation A (clockDecodePopulation e A v)) J g b b'
  simp only [clockIsoRealPoly,clockIsoImagPoly,map_sub,map_sum,Complex.re_sum,Complex.im_sum,
    clockEvalGramRe,clockEvalGramIm,hR,hI,sub_eq_zero]
  by_cases h : b.1 = b'.1 <;> simp [h,clockEvalPopulation]

theorem clockChoiPoly_iff (e : ι → ℝ) (A : Finset ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (v : ClockSDPVariable e A → ℝ) (x y : ι × ι) :
    (MvPolynomial.eval v (clockChoiRealPoly e A J x y) = 0 ∧
      MvPolynomial.eval v (clockChoiImagPoly e A J x y) = 0) ↔
    outputChoi (oneLevelClock e (finiteClockPopulation A (clockDecodePopulation e A v)) J)
      (clockEnvSupport e A) (finiteClockFactorFamily e A (clockDecodeFactors e A v)) x y = J x y := by
  classical
  rw [Complex.ext_iff]
  simp [clockChoiRealPoly,clockChoiImagPoly,clockEvalGramRe,clockEvalGramIm,
    outputChoi,oneLevelClock,Complex.re_sum,Complex.im_sum,sub_eq_zero]

/-- Exact real polynomial formulation of a fixed candidate of the
manuscript's finite family of semidefinite tests. No executable
quantifier-elimination result is asserted. -/
theorem fixedClockSDP_iff_polynomial_feasible (e : ι → ℝ) (A : Finset ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    Nonempty (FixedClockSDP e A J) ↔ FiniteClockPolynomialFeasible e A J := by
  classical
  rw [fixedClockSDP_iff_finite_factors]
  constructor
  · rintro ⟨p,B,hp,hn,hI,hJ⟩
    let v := clockEncodeVariables e A p B
    have hvp : clockDecodePopulation e A v = p := clockDecodePopulation_encode e A p B
    have hvB : clockDecodeFactors e A v = B := clockDecodeFactors_encode e A p B
    refine ⟨v,?_,?_,?_,?_⟩
    · intro a
      simpa [v,clockEncodeVariables] using hp a
    · simp only [clockPopulationNormPoly,map_sub,map_sum,map_one,MvPolynomial.eval_X,v,clockEncodeVariables,hn,sub_self]
    · intro g b b'
      apply (clockIsoPoly_iff e A J v _ b b').mpr
      rw [hvp,hvB]
      exact hI g b b'
    · intro x y
      apply (clockChoiPoly_iff e A J v x y).mpr
      rw [hvp,hvB,hJ]
  · rintro ⟨v,hp,hn,hI,hJ⟩
    refine ⟨clockDecodePopulation e A v,clockDecodeFactors e A v,?_,?_,?_,?_⟩
    · intro a
      simpa [clockDecodePopulation] using hp a
    · simpa [clockPopulationNormPoly,clockDecodePopulation,sub_eq_zero] using hn
    · intro g b b'
      exact (clockIsoPoly_iff e A J v _ b b').mp (hI g b b')
    · ext x y
      exact (clockChoiPoly_iff e A J v x y).mp (hJ x y)

#print axioms Vienna46.fixedClockSDP_iff_polynomial_feasible
end
end Vienna46
