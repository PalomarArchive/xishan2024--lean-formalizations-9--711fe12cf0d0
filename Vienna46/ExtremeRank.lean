module
public import Vienna46.ExtremeUnique
public import Vienna46.Factorization

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {m n : Type} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem matrix_rank_full_iff (A : Matrix m n ℂ) :
    A.rank = Fintype.card n ↔ Function.Injective A.mulVec := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  change A.rank + Module.finrank ℂ ↥A.mulVecLin.ker = Fintype.card n at h
  rw [show Function.Injective A.mulVec ↔ Function.Injective A.mulVecLin from Iff.rfl,
    ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

theorem blockDiagonal'_mulVec_coordinate {L : Type} [Fintype L] [DecidableEq L]
    {m' n' : L → Type} [∀ l, Fintype (n' l)]
    (B : ∀ l, Matrix (m' l) (n' l) ℂ) (x : Sigma n' → ℂ)
    (l : L) (i : m' l) :
    ((Matrix.blockDiagonal' B).mulVec x) ⟨l,i⟩ =
      (B l).mulVec (fun j => x ⟨l,j⟩) i := by
  classical
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sigma,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · simp [Matrix.blockDiagonal'_apply,Matrix.mulVec_apply_eq_sum]
  · intro l' _ hn
    apply Finset.sum_eq_zero
    intro j _
    simp [Matrix.blockDiagonal'_apply,Ne.symm hn]

/-- Exact sum of ranks for positive semidefinite blocks, even when
their physical energy translates coincide. -/
theorem psd_blockDiagonal'_rank {L : Type} [Fintype L] [DecidableEq L]
    {n' : L → Type} [∀ l, Fintype (n' l)]
    (A : ∀ l, Matrix (n' l) (n' l) ℂ) (hA : ∀ l, (A l).PosSemidef) :
    (Matrix.blockDiagonal' A).rank = ∑ l, (A l).rank := by
  classical
  choose B hB using fun l => exists_gram_factor_width (A l) (hA l) _ (Nat.le_refl (A l).rank)
  have hbinj (l : L) : Function.Injective (B l).mulVec := by
    apply (matrix_rank_full_iff _).mp
    rw [Fintype.card_fin]
    exact (Matrix.rank_self_mul_conjTranspose (B l)).symm.trans (congrArg Matrix.rank (hB l))
  have hfull : Function.Injective (Matrix.blockDiagonal' B).mulVec := by
    intro x y he
    funext p
    obtain ⟨l,j⟩ := p
    have h (i : n' l) := congrFun he ⟨l,i⟩
    simp only [blockDiagonal'_mulVec_coordinate] at h
    exact congrFun (hbinj l (funext h)) j
  have hprod : Matrix.blockDiagonal' B * (Matrix.blockDiagonal' B)ᴴ =
      Matrix.blockDiagonal' A := by
    rw [Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
    congr 1
    funext l
    exact hB l
  rw [← hprod,Matrix.rank_self_mul_conjTranspose,
    (matrix_rank_full_iff _).mpr hfull,Fintype.card_sigma]
  simp

#print axioms Vienna46.psd_blockDiagonal'_rank
end Vienna46
