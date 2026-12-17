module
public import Vienna46.ClockBlockPathPencil
public import Mathlib.Data.Matrix.Block
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {A : Type} [Fintype A] {s : A → ℕ}

noncomputable def clockGlobalBlock (G : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ) :
    Matrix (ClockPencilSupport A s) (ClockPencilSupport A s) ℂ := by
  classical
  exact Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (Matrix.blockDiagonal' G)

theorem clockGlobalBlock_mulVec_scalar (G : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ)
    (z : ClockPencilSupport A s → ℂ) (i : Unit) :
    (clockGlobalBlock G *ᵥ z) (.inl i) = z (.inl i) := by
  cases i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,clockGlobalBlock]

theorem clockGlobalBlock_mulVec_block (G : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ)
    (z : ClockPencilSupport A s → ℂ) (a : A) (i : Fin (s a)) :
    (clockGlobalBlock G *ᵥ z) (.inr ⟨a,i⟩) = (G a *ᵥ fun j => z (.inr ⟨a,j⟩)) i := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,clockGlobalBlock, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,Fintype.sum_sigma]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro b _ hb
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb)]
  · simp

theorem clockGlobalBlock_psd (G : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ)
    (hG : ∀ a, (G a).PosSemidef) : (clockGlobalBlock G).PosSemidef := by
  classical
  have hH : (clockGlobalBlock G).IsHermitian := by
    apply (Matrix.isHermitian_fromBlocks_iff).2
    exact ⟨Matrix.isHermitian_one, by simp, by simp, Matrix.isHermitian_blockDiagonal'_iff.2 (fun a => (hG a).1)⟩
  apply (Matrix.posSemidef_iff_dotProduct_mulVec).2 ⟨hH,?_⟩
  intro z
  simp only [dotProduct,Fintype.sum_sum_type,Pi.star_apply,clockGlobalBlock_mulVec_scalar,
    clockGlobalBlock_mulVec_block,Fintype.sum_sigma]
  apply add_nonneg
  · exact Finset.sum_nonneg (fun i _ => star_mul_self_nonneg (z (.inl i)))
  · exact Finset.sum_nonneg (fun a _ => (hG a).dotProduct_mulVec_nonneg (fun j => z (.inr ⟨a,j⟩)))

omit [Fintype A] in
theorem clockGlobalBlock_nonzero (G : ∀ a, Matrix (Fin (s a)) (Fin (s a)) ℂ) :
    clockGlobalBlock G ≠ 0 := by
  intro h
  have H := congrFun (congrFun h (Sum.inl ())) (Sum.inl ())
  simp [clockGlobalBlock] at H

theorem clockGlobalBlock_common_kernel {N : ℕ} (G : ∀ a, Fin (N+1) → Matrix (Fin (s a)) (Fin (s a)) ℂ)
    (hG : ∀ a (z : Fin (s a) → ℂ), (∀ k, G a k *ᵥ z=0) → z=0)
    (z : ClockPencilSupport A s → ℂ) (hz : ∀ k, clockGlobalBlock (fun a => G a k) *ᵥ z=0) :
    z=0 := by
  funext i
  rcases i with ⟨⟩|⟨a,i⟩
  · rw [← clockGlobalBlock_mulVec_scalar (fun a => G a 0) z (),hz 0]
  · have h : ∀ k, G a k *ᵥ (fun j => z (.inr ⟨a,j⟩))=0 := by
      intro k
      funext j
      rw [← clockGlobalBlock_mulVec_block (fun a => G a k) z a j,hz k]
      rfl
    exact congrFun (hG a _ h) i

end Vienna46

