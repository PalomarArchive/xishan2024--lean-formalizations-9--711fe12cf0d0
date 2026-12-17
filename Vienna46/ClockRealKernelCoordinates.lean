module
public import Vienna46.ClockComplexKernelCoordinates
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
open Polynomial
variable {ι A T : Type} [Fintype ι] [Fintype A] {s : A → ℕ}
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

abbrev ClockRealEquation (ι T : Type) := ClockEquation ι T × Bool

noncomputable def clockPencilRealify (v : ClockPencilCoord ι A s → ℝ[X]) :
    ClockPencilCoord ι A s → ℂ[X] := fun k => (v k).map Complex.ofRealHom

noncomputable def clockRealPencil (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) :
    Matrix (ClockRealEquation ι T) (ClockPencilCoord ι A s) ℝ[X] :=
  Matrix.of fun r k => clockPolyPart r.2 (clockPencilComplex Q P J W r.1 k)

theorem clockRealPencil_apply (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (v : ClockPencilCoord ι A s → ℝ[X]) (r : ClockRealEquation ι T) :
    (Matrix.mulVec (clockRealPencil Q P J W) v) r =
      clockPolyPart r.2 (clockPencilResidual Q P J W r.1 (clockPencilRealify v)) := by
  rw [clockPencilResidual_eq_sum]
  simp only [clockPolyPart_sum,clockPencilRealify,clockPolyPart_mul_map_real,clockRealPencil,
    Matrix.mulVec,Matrix.of_apply,dotProduct]

theorem clockRealPencil_kernel_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (v : ClockPencilCoord ι A s → ℝ[X]) :
    Matrix.mulVec (clockRealPencil Q P J W) v = 0 ↔ PlusClockPolynomialKernel Q P J
      ((v clockScalarCoord).map Complex.ofRealHom) (clockPencilLift W (clockPencilRealify v))
      (clockPencilTail (clockPencilRealify v)) := by
  change _ ↔ PlusClockPolynomialKernel Q P J (clockPencilRealify v clockScalarCoord)
    (clockPencilLift W (clockPencilRealify v)) (clockPencilTail (clockPencilRealify v))
  rw [← clockPencilResidual_zero_iff Q P J W (clockPencilRealify v)]
  constructor
  · intro h r
    apply (clockPolyParts_zero_iff _).1
    intro b
    rw [← clockRealPencil_apply Q P J W v (r,b),h]
    rfl
  · intro h
    funext r
    rw [clockRealPencil_apply,h,clockPolyPart_zero]
    rfl

omit [Fintype ι] [Fintype A] in
theorem clockSupportedPoly_realify (v : ClockPencilCoord ι A s → ℝ[X]) (a : A) :
    clockSupportedPoly (clockPencilRealify v) a =
      polynomialHermitianPencil clockHermBasis (fun k => v (clockBlockCoord a k)) := rfl

omit [Fintype ι] [Fintype A] in
theorem clockSupportedPoly_realify_hermitian (v : ClockPencilCoord ι A s → ℝ[X]) (a : A) (n : ℕ) :
    (matrixPolyTaylor (clockSupportedPoly (clockPencilRealify v) a) n).IsHermitian := by
  rw [clockSupportedPoly_realify,polynomialHermitianPencil_taylor]
  exact hermitianPencil_isHermitian _ clockHermBasis_hermitian _

noncomputable def clockEncodePolynomials (p : ℝ[X])
    (F : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ[X]) (D : ClockKernelTail ι) :
    ClockPencilCoord ι A s → ℝ[X]
  | Sum.inl none => p
  | Sum.inl (some ⟨a,k⟩) => clockPolyPart k.2.2 (F a k.1 k.2.1)
  | Sum.inr (x,y,b) => clockPolyPart b (D x y)

omit [Fintype ι] [Fintype A] in
theorem clockEncodePolynomials_block (p : ℝ[X])
    (F : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ[X]) (D : ClockKernelTail ι)
    (hF : ∀ a n, (matrixPolyTaylor (F a) n).IsHermitian) (a : A) :
    clockSupportedPoly (clockPencilRealify (clockEncodePolynomials p F D)) a = F a := by
  rw [clockSupportedPoly_realify]
  exact clockHermBasis_poly_reassemble (F a) (hF a)

omit [Fintype ι] [Fintype A] in
theorem clockEncodePolynomials_tail (p : ℝ[X])
    (F : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ[X]) (D : ClockKernelTail ι) :
    clockPencilTail (clockPencilRealify (clockEncodePolynomials p F D)) = D := by
  funext x y
  exact clockPolyParts_reassemble (D x y)

theorem exists_normalized_clockRealPencil_iff
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) :
    (∃ v : ClockPencilCoord ι A s → ℝ[X], v clockScalarCoord=1 ∧ Matrix.mulVec (clockRealPencil Q P J W) v=0) ↔
      ∃ F : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ[X], ∃ D,
        (∀ a n, (matrixPolyTaylor (F a) n).IsHermitian) ∧
        PlusClockPolynomialKernel Q P J 1 (fun a => matrixPolyLift (W a) (F a)) D := by
  constructor
  · rintro ⟨v,hv,hK⟩
    refine ⟨clockSupportedPoly (clockPencilRealify v), clockPencilTail (clockPencilRealify v),
      clockSupportedPoly_realify_hermitian v,?_⟩
    have H := (clockRealPencil_kernel_iff Q P J W v).mp hK
    rw [hv,Polynomial.map_one] at H
    exact H
  · rintro ⟨F,D,hF,hK⟩
    let v := clockEncodePolynomials 1 F D
    have hv : v clockScalarCoord=1 := rfl
    refine ⟨v,hv,(clockRealPencil_kernel_iff Q P J W v).2 ?_⟩
    rw [hv,Polynomial.map_one,show clockPencilLift W (clockPencilRealify v) = fun a => matrixPolyLift (W a) (F a) by
      funext a
      change matrixPolyLift (W a) (clockSupportedPoly (clockPencilRealify v) a) = _
      rw [clockEncodePolynomials_block _ _ _ hF],
      clockEncodePolynomials_tail]
    exact hK

end Vienna46

