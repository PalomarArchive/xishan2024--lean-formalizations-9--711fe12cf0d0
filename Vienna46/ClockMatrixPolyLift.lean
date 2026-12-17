module
public import Vienna46.MatrixBernsteinEventualPSD
public import Vienna46.PlusClockPolynomialKernel

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def matrixPolyLift (V : Matrix I J ℂ) (F : Matrix J J ℂ[X]) : Matrix I I ℂ[X] :=
  V.map C * F * Vᴴ.map C

omit [Fintype I] in
theorem matrixPolyTaylor_lift (V : Matrix I J ℂ) (F : Matrix J J ℂ[X]) (j : ℕ) :
    matrixPolyTaylor (matrixPolyLift V F) j = V * matrixPolyTaylor F j * Vᴴ := by
  ext i i'
  simp [matrixPolyTaylor,matrixPolyLift,Matrix.mul_apply,coeff_mul_C,finsetSum_coeff,coeff_C_mul]

omit [Fintype I] in
theorem endpointBernMatrix_lift (V : Matrix I J ℂ) (F : Matrix J J ℂ[X]) (D N k : ℕ) :
    endpointBernMatrix (matrixPolyTaylor (matrixPolyLift V F)) D N k =
      V * endpointBernMatrix (matrixPolyTaylor F) D N k * Vᴴ := by
  simp [endpointBernMatrix,matrixPolyTaylor_lift,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

omit [Fintype I] in
theorem matrixPolyLift_degree_le (V : Matrix I J ℂ) (F : Matrix J J ℂ[X]) (D : ℕ)
    (hF : ∀ i i', (F i i').natDegree≤D) (i i' : I) :
    (matrixPolyLift V F i i').natDegree≤D := by
  classical
  simp only [matrixPolyLift,Matrix.mul_apply,Matrix.map_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  have h : ((∑ j', C (V i j') * F j' j) * C (Vᴴ j i')).natDegree≤D := by
    apply (Polynomial.natDegree_mul_le).trans
    rw [Polynomial.natDegree_C,Nat.add_zero]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j' _
    exact (Polynomial.natDegree_mul_le).trans (by simpa using hF j' j)
  exact h

variable {ι A : Type} [Fintype ι]

omit [Fintype ι] in
theorem clockBernsteinPoly_of_Taylor (H : A → Matrix (ClockRow ι) (ClockRow ι) ℂ[X])
    (D N : ℕ) (hD : ∀ a i i', (H a i i').natDegree≤D) (hN : D≤N) :
    clockBernsteinPoly N (fun a k => endpointBernMatrix (matrixPolyTaylor (H a)) D N k.val) =
      fun a i i' => H a i i' := by
  funext a i i'
  simp only [clockBernsteinPoly,endpointBernMatrix_poly_apply]
  have E := complexBernCoeff_expand (H a i i') D N (hD a i i') hN
  rw [Finset.sum_range] at E
  conv_rhs => rw [← E]
  apply Finset.sum_congr rfl
  intro k _
  simp only [bernsteinPolynomial,C_mul,map_natCast]
  ring

#print axioms Vienna46.clockBernsteinPoly_of_Taylor
end Vienna46

