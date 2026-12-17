module
public import Vienna46.ClockPencilVectorTest

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]

/-- All tests are real scalar ring equalities and inequalities. The formula
contains quantified real vectors, rather than a spectral oracle. -/
def ClockMatrixRealPositive (H : Matrix J J ℂ) : Prop :=
  (∀ i j, (H i j).re = (H j i).re ∧ (H i j).im = -(H j i).im) ∧
  (∀ u v : J → ℝ, (∃ i, u i ≠ 0 ∨ v i ≠ 0) →
    let x : J → ℂ := fun i => ⟨u i,v i⟩
    let q := star x ⬝ᵥ H.mulVec x
    0 < q.re ∧ 0 = q.im)

omit [DecidableEq J] in
theorem clockMatrixRealPositive_iff (H : Matrix J J ℂ) :
    ClockMatrixRealPositive H ↔ H.PosDef := by
  rw [ClockMatrixRealPositive,Matrix.posDef_iff_dotProduct_mulVec]
  have Hherm : (∀ i j, (H i j).re = (H j i).re ∧ (H i j).im = -(H j i).im) ↔ H.IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff]
    constructor
    · intro h i j
      apply Complex.ext
      · simpa [Complex.star_def] using (h i j).1.symm
      · simpa [Complex.star_def] using (h i j).2.symm
    · intro h i j
      exact ⟨by simpa [Complex.star_def] using congrArg Complex.re (h i j).symm,
        by simpa [Complex.star_def] using congrArg Complex.im (h i j).symm⟩
  rw [Hherm]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    have hh : ∃ i, (x i).re ≠ 0 ∨ (x i).im ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hx
      funext i
      exact Complex.ext (hn i).1 (hn i).2
    exact Complex.pos_iff.mpr (h (fun i => (x i).re) (fun i => (x i).im) hh)
  · intro h u v huv
    apply Complex.pos_iff.mp
    apply h
    rintro hz
    obtain ⟨i,hi⟩ := huv
    exact hi.elim (fun hni => hni (congrArg Complex.re (congrFun hz i)))
      (fun hni => hni (congrArg Complex.im (congrFun hz i)))

def ClockRealEndpointTest (H : ℕ → Matrix J J ℂ) (D : ℕ)
    (U V : Matrix J J ℂ) (d : J → Fin (D+1)) : Prop :=
  U * V = 1 ∧
  (∀ (n : Fin (D+1)) i j, n.val < max (d i).val (d j).val →
    (Uᴴ * H n.val * U) i j = 0) ∧
  ClockMatrixRealPositive
    (Matrix.of (endpointLeadingEntry (fun n => Uᴴ * H n * U) (fun i => (d i).val)))

theorem clockRealEndpointTest_iff (H : ℕ → Matrix J J ℂ) (D : ℕ)
    (U V : Matrix J J ℂ) (d : J → Fin (D+1)) :
    ClockRealEndpointTest H D U V d ↔ bernsteinEndpointFlag H D U V (fun i => (d i).val) := by
  rw [ClockRealEndpointTest,bernsteinEndpointFlag,clockMatrixRealPositive_iff]
  constructor
  · rintro ⟨hUV,hz,hP⟩
    refine ⟨hUV,fun i => (Nat.le_of_lt_succ (d i).isLt),?_,hP⟩
    intro n i j hn
    have hl : n < D+1 := hn.trans (max_lt (d i).isLt (d j).isLt)
    exact hz ⟨n,hl⟩ i j hn
  · rintro ⟨hUV,_,hz,hP⟩
    exact ⟨hUV,fun n i j hn => hz n.val i j hn,hP⟩

omit [Fintype A] in
theorem clockPencilKernel_coeff_iff (T : Matrix A I ℝ[X]) (p : I → ℝ[X]) (d L : ℕ)
    (hT : ∀ a x, (T a x).natDegree ≤ d) (hp : ∀ x, (p x).natDegree ≤ L) :
    T *ᵥ p = 0 ↔ ∀ a (j : Fin (d+L+1)), ((T *ᵥ p) a).coeff j.val = 0 := by
  constructor
  · simp +contextual
  · intro h
    funext a
    apply (clockPolynomial_eq_iff_boundedCoeffs _ 0 (d+L) ?_ (by simp)).mpr
    · simp [h]
    · simp only [Matrix.mulVec,dotProduct]
      apply natDegree_sum_le_of_forall_le
      intro x _
      exact natDegree_mul_le.trans (Nat.add_le_add (hT _ _) (hp _))

omit [Fintype I] [Fintype A] [Fintype J] [DecidableEq J] in
theorem clockPencilNormalizer_coeff_iff {K : Type} [Fintype K] (g : K → I → ℝ[X])
    (c : K → ℝ[X]) (i₀ : I) (L B : ℕ)
    (hg : ∀ k, (g k i₀).natDegree ≤ L) (hc : ∀ k, (c k).natDegree ≤ B) :
    pencilPolyCombo g c i₀ = 1 ↔ ∀ j : Fin (B+L+1),
      (pencilPolyCombo g c i₀).coeff j.val = if j.val = 0 then 1 else 0 := by
  rw [clockPolynomial_eq_iff_boundedCoeffs _ 1 (B+L) ?_ (by simp)]
  · simp [Polynomial.coeff_one]
  · rw [pencilPolyCombo_apply]
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact natDegree_mul_le.trans (Nat.add_le_add (hc _) (hg _))

#print axioms clockMatrixRealPositive_iff
#print axioms clockRealEndpointTest_iff
#print axioms clockPencilKernel_coeff_iff
#print axioms clockPencilNormalizer_coeff_iff
end Vienna46
