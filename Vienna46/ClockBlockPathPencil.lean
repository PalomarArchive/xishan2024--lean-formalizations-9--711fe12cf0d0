module
public import Vienna46.ClockRealKernelCoordinates
public import Mathlib.Data.Matrix.Block
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
open Polynomial
variable {ι A : Type} [Fintype ι] [Fintype A] {s : A → ℕ}

abbrev ClockPencilSupport (A : Type) (s : A → ℕ) := Unit ⊕ (Σ a : A, Fin (s a))

noncomputable def clockLocalPathBasis (k : ClockPencilCoord ι A s) (a : A) :
    Matrix (Fin (s a)) (Fin (s a)) ℂ := by
  classical
  exact hermitianPencil clockHermBasis (fun l => if k=clockBlockCoord a l then 1 else 0)

noncomputable def clockPathBasis (k : ClockPencilCoord ι A s) :
    Matrix (ClockPencilSupport A s) (ClockPencilSupport A s) ℂ := by
  classical
  exact Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => if k=clockScalarCoord then 1 else 0)
    0 0 (Matrix.blockDiagonal' (clockLocalPathBasis k))

omit [Fintype ι] [Fintype A] in
theorem clockLocalPathBasis_hermitian (k : ClockPencilCoord ι A s) (a : A) :
    (clockLocalPathBasis k a).IsHermitian := by
  classical
  exact hermitianPencil_isHermitian _ clockHermBasis_hermitian _

omit [Fintype ι] [Fintype A] in
theorem clockPathBasis_hermitian (k : ClockPencilCoord ι A s) :
    (clockPathBasis k).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext_iff.mpr
  rintro (⟨⟩|⟨a,i⟩) (⟨⟩|⟨b,j⟩)
  · simp [clockPathBasis,Matrix.fromBlocks_apply₁₁,apply_ite star]
  · simp [clockPathBasis]
  · simp [clockPathBasis]
  · by_cases h : a=b
    · subst b
      simp only [clockPathBasis,Matrix.fromBlocks_apply₂₂,Matrix.blockDiagonal'_apply_eq]
      exact (clockLocalPathBasis_hermitian k a).apply i j
    · simp [clockPathBasis,Matrix.blockDiagonal'_apply_ne _ _ _ h,
        Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]

theorem clockPath_scalar (v : ClockPencilCoord ι A s → ℝ[X]) :
    polynomialHermitianPencil clockPathBasis v (Sum.inl ()) (Sum.inl ()) =
      (v clockScalarCoord).map Complex.ofRealHom := by
  classical
  simp only [polynomialHermitianPencil,Matrix.of_apply,clockPathBasis, Matrix.fromBlocks_apply₁₁]
  rw [Finset.sum_eq_single clockScalarCoord]
  · simp
  · intro k _ hk; simp [hk]
  · simp

theorem clockPath_supported (v : ClockPencilCoord ι A s → ℝ[X]) (a : A) (i j : Fin (s a)) :
    polynomialHermitianPencil clockPathBasis v (Sum.inr ⟨a,i⟩) (Sum.inr ⟨a,j⟩) =
      clockSupportedPoly (clockPencilRealify v) a i j := by
  classical
  simp only [polynomialHermitianPencil,Matrix.of_apply,clockPathBasis, Matrix.fromBlocks_apply₂₂,
    Matrix.blockDiagonal'_apply_eq,clockSupportedPoly,clockPencilRealify,clockLocalPathBasis,
    hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (clockBlockCoord a k)]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem clockPath_off_scalar_block (v : ClockPencilCoord ι A s → ℝ[X]) (u : Unit)
    (a : A) (i : Fin (s a)) :
    polynomialHermitianPencil clockPathBasis v (Sum.inl u) (Sum.inr ⟨a,i⟩)=0 ∧
      polynomialHermitianPencil clockPathBasis v (Sum.inr ⟨a,i⟩) (Sum.inl u)=0 := by
  classical
  simp [polynomialHermitianPencil,clockPathBasis]

theorem clockPath_off_supported (v : ClockPencilCoord ι A s → ℝ[X]) {a b : A} (h : a ≠ b)
    (i : Fin (s a)) (j : Fin (s b)) :
    polynomialHermitianPencil clockPathBasis v (Sum.inr ⟨a,i⟩) (Sum.inr ⟨b,j⟩)=0 := by
  classical
  simp [polynomialHermitianPencil,clockPathBasis,Matrix.blockDiagonal'_apply_ne _ _ _ h]

end Vienna46

