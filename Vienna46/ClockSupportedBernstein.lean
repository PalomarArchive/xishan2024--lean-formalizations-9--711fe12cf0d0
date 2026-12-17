module
public import Vienna46.ClockGlobalPsdBlock
public import Vienna46.PsdBernsteinEndpointFlag
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial

noncomputable def clockBernsteinWeight (N : ℕ) (k : Fin (N+1)) : ℂ[X] :=
  C (N.choose k.val : ℂ) * X^k.val*(1-X)^(N-k.val)

theorem psdBernsteinPoly_matrix_sum {I : Type} (N : ℕ) (F : Fin (N+1) → Matrix I I ℂ) :
    psdBernsteinPoly N F = ∑ k, clockBernsteinWeight N k • (F k).map C := by
  apply Matrix.ext
  intro i j
  simp only [psdBernsteinPoly,Matrix.of_apply,clockBernsteinWeight,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.map_apply,smul_eq_mul,map_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem psdBernsteinPoly_lift {I J : Type} [Fintype J] (N : ℕ) (W : Matrix I J ℂ)
    (F : Fin (N+1) → Matrix J J ℂ) :
    matrixPolyLift W (psdBernsteinPoly N F) = psdBernsteinPoly N (fun k => W * F k * Wᴴ) := by
  simp only [psdBernsteinPoly_matrix_sum,matrixPolyLift,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.map_mul]

theorem psdBernsteinPoly_hermitian_coeff {I : Type} (N : ℕ) (F : Fin (N+1) → Matrix I I ℂ)
    (hF : ∀ k, (F k).IsHermitian) (n : ℕ) :
    (matrixPolyTaylor (psdBernsteinPoly N F) n).IsHermitian := by
  classical
  rw [psdBernsteinPoly_taylor_formula]
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  simp only [Matrix.sum_apply,star_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k.val≤n
  · simp only [h,ite_true,Matrix.smul_apply,smul_eq_mul,star_mul,hF k |>.apply]
    have H : (1-X:ℂ[X])^(N-k.val) =
        (((1-X:ℝ[X])^(N-k.val)).map Complex.ofRealHom) := by simp
    rw [H,coeff_map]
    simp only [show ∀ x : ℝ, Complex.ofRealHom x = (x:ℂ) from fun _ => rfl,
      Complex.star_def,Complex.conj_ofReal,map_natCast]
    ring
  · simp [h]

theorem clockBernsteinWeight_sum (N : ℕ) : (∑ k, clockBernsteinWeight N k) = 1 := by
  have H := add_pow (X:ℂ[X]) (1-X) N
  rw [show (X:ℂ[X])+(1-X)=1 by ring,one_pow,Finset.sum_range] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro k _
  simp only [clockBernsteinWeight,map_natCast]
  ring

theorem clockGlobalBernstein_of_encoded {ι A : Type} [Fintype ι] [Fintype A]
    {s : A → ℕ} (N : ℕ) (G : ∀ a, Fin (N+1) → Matrix (Fin (s a)) (Fin (s a)) ℂ)
    (hG : ∀ a k, (G a k).PosSemidef) (D : ClockKernelTail ι) :
    polynomialHermitianPencil clockPathBasis (clockEncodePolynomials 1
      (fun a => psdBernsteinPoly N (G a)) D) =
      psdBernsteinPoly N (fun k => clockGlobalBlock (fun a => G a k)) := by
  classical
  let w := clockEncodePolynomials 1 (fun a => psdBernsteinPoly N (G a)) D
  have hF (a : A) (n : ℕ) : (matrixPolyTaylor (psdBernsteinPoly N (G a)) n).IsHermitian :=
    psdBernsteinPoly_hermitian_coeff N (G a) (fun k => (hG a k).isHermitian) n
  change polynomialHermitianPencil clockPathBasis w = _
  apply Matrix.ext
  rintro (u | ⟨a,i⟩) (v | ⟨b,j⟩)
  · cases u; cases v
    rw [clockPath_scalar,show w clockScalarCoord=1 from rfl,Polynomial.map_one]
    rw [psdBernsteinPoly_matrix_sum]
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,clockGlobalBlock,
      Matrix.fromBlocks_apply₁₁,Matrix.one_apply_eq,map_one,smul_eq_mul,mul_one,clockBernsteinWeight_sum]
  · rw [(clockPath_off_scalar_block w u b j).1]
    simp [psdBernsteinPoly,clockGlobalBlock]
  · rw [(clockPath_off_scalar_block w v a i).2]
    simp [psdBernsteinPoly,clockGlobalBlock]
  · by_cases h : a=b
    · subst b
      rw [clockPath_supported,clockEncodePolynomials_block _ _ _ hF]
      simp [psdBernsteinPoly,clockGlobalBlock,Matrix.blockDiagonal'_apply_eq]
    · rw [clockPath_off_supported w h]
      simp [psdBernsteinPoly,clockGlobalBlock,Matrix.blockDiagonal'_apply_ne _ _ _ h]

end Vienna46

