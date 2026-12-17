module
public import Vienna46.SchurBoxRejection

@[expose] public section
namespace Vienna46
open Matrix
open scoped Matrix ComplexOrder

/-- Strict Schur-complement criterion, obtained by coupling Mathlib's
semidefinite criterion with its exact block determinant formula. -/
theorem schur_posDef_fromBlocks {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℂ}
    (hA : A.PosDef) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    (fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  letI := hA.isUnit.invertible
  have h := Matrix.PosDef.fromBlocks₁₁ B D hA
  have hd : (fromBlocks A B Bᴴ D).det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
    rw [Matrix.det_fromBlocks₁₁,invOf_eq_nonsing_inv]
  constructor
  · intro hp
    have hs := h.mp hp.posSemidef
    refine hs.posDef_iff_det_ne_zero.mpr ?_
    have hpos : (fromBlocks A B Bᴴ D).det ≠ 0 := ne_of_gt hp.det_pos
    rw [hd] at hpos
    exact (mul_ne_zero_iff.mp hpos).2
  · intro hp
    have hs := h.mpr hp.posSemidef
    apply hs.posDef_iff_det_ne_zero.mpr
    rw [hd]
    exact mul_ne_zero (ne_of_gt hA.det_pos) (ne_of_gt hp.det_pos)

def SchurRatComplex := ℚ × ℚ

namespace SchurRatComplex
def plus (w z : SchurRatComplex) : SchurRatComplex := (w.1+z.1,w.2+z.2)
def minus (w z : SchurRatComplex) : SchurRatComplex := (w.1-z.1,w.2-z.2)
def times (w z : SchurRatComplex) : SchurRatComplex :=
  (w.1*z.1-w.2*z.2,w.1*z.2+w.2*z.1)
def conj (z : SchurRatComplex) : SchurRatComplex := (z.1,-z.2)
def realInv (x : SchurRatComplex) : SchurRatComplex := (x.1⁻¹,0)
noncomputable def realize (z : SchurRatComplex) : ℂ := ⟨z.1,z.2⟩

@[simp] theorem realize_minus (w z : SchurRatComplex) :
    (minus w z).realize = w.realize-z.realize := by
  apply Complex.ext <;> simp [realize,minus]
@[simp] theorem realize_times (w z : SchurRatComplex) :
    (times w z).realize = w.realize*z.realize := by
  apply Complex.ext <;> simp [realize,times,Complex.mul_re,Complex.mul_im]
@[simp] theorem realize_conj (z : SchurRatComplex) :
    (conj z).realize = star z.realize := by
  apply Complex.ext <;> simp [realize,conj]
@[simp] theorem realize_realInv (z : SchurRatComplex) (h : z.2 = 0) :
    (realInv z).realize = z.realize⁻¹ := by
  have hz : z.realize = ((z.1 : ℚ) : ℂ) := by apply Complex.ext <;> simp [realize,h]
  rw [hz,← Rat.cast_inv]
  apply Complex.ext <;> simp [realize,realInv]
end SchurRatComplex

abbrev SchurRatMatrix (n : ℕ) := Fin n → Fin n → SchurRatComplex

noncomputable def ratMatrixRealize (M : SchurRatMatrix n) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => (M i j).realize

def schurPDStep (M : SchurRatMatrix (n+1)) : SchurRatMatrix n :=
  fun i j => SchurRatComplex.minus (M i.succ j.succ) (SchurRatComplex.times
    (SchurRatComplex.times (SchurRatComplex.conj (M 0 i.succ))
      (SchurRatComplex.realInv (M 0 0))) (M 0 j.succ))

def schurPDTest : (n : ℕ) → SchurRatMatrix n → Bool
  | 0,_ => true
  | n+1,M => decide (0 < (M 0 0).1) && schurPDTest n (schurPDStep M)

private def pdSplit (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

@[simp] private theorem pdSplit_left (i : Fin 1) :
    pdSplit n (.inl i) = 0 := by
  fin_cases i
  rfl

@[simp] private theorem pdSplit_right (i : Fin n) :
    pdSplit n (.inr i) = i.succ := by
  apply Fin.ext
  simp [pdSplit,finSumFinEquiv_apply_right,Nat.add_comm]

private theorem posDef_reindex {α β : Type} (A : Matrix α α ℂ) (e : β ≃ α) :
    (A.submatrix e e).PosDef ↔ A.PosDef := by
  constructor
  · intro h
    convert h.submatrix e.symm.injective using 1
    ext i j
    simp [Matrix.submatrix_submatrix,Function.comp_def]
  · exact fun h => h.submatrix e.injective

private theorem schurPDStep_reflect (M : SchurRatMatrix (n+1))
    (hM : (ratMatrixRealize M).IsHermitian) :
    (ratMatrixRealize (schurPDStep M)).IsHermitian ∧
      ((ratMatrixRealize M).PosDef ↔ 0 < (M 0 0).1 ∧
        (ratMatrixRealize (schurPDStep M)).PosDef) := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal fun _ => (M 0 0).realize
  let B : Matrix (Fin 1) (Fin n) ℂ := of fun _ j => (M 0 j.succ).realize
  let C : Matrix (Fin n) (Fin n) ℂ := of fun i j => (M i.succ j.succ).realize
  have hz : (M 0 0).2 = 0 := by
    have h := hM.apply 0 0
    change star (M 0 0).realize = (M 0 0).realize at h
    have h' := Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using h)
    change ((M 0 0).2 : ℝ) = 0 at h'
    exact_mod_cast h'
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    have h := hM.apply 0 0
    simpa [A,Subsingleton.elim i j,ratMatrixRealize] using h
  have hblocks : (ratMatrixRealize M).submatrix (pdSplit n) (pdSplit n) =
      fromBlocks A B Bᴴ C := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [ratMatrixRealize,A,Subsingleton.elim i j]
    · simp [ratMatrixRealize,B]
    · simp [ratMatrixRealize,B,conjTranspose_apply,hM.apply i.succ 0]
      exact (hM.apply i.succ 0).symm
    · simp [ratMatrixRealize,C]
  have hstep : ratMatrixRealize (schurPDStep M) = C - Bᴴ * A⁻¹ * B := by
    ext i j
    simp [ratMatrixRealize,schurPDStep,SchurRatComplex.realize_realInv _ hz,
      C,B,A,Matrix.inv_diagonal,Matrix.mul_apply,Fin.sum_univ_one,Ring.inverse_eq_inv]
  have him := hM.submatrix (pdSplit n)
  rw [hblocks] at him
  refine ⟨hstep ▸ ?_,?_⟩
  · exact (Matrix.IsHermitian.fromBlocks₁₁ B C hA).mp him
  · rw [← posDef_reindex _ (pdSplit n),hblocks,hstep]
    have h₀ : A.PosDef ↔ 0 < (M 0 0).1 := by
      rw [posDef_diagonal_iff]
      simp [A,Complex.lt_def,SchurRatComplex.realize,hz]
    constructor
    · intro hp
      have hpA : A.PosDef := by
        convert hp.submatrix (@Sum.inl_injective (Fin 1) (Fin n)) using 1
        ext i j
        rfl
      exact ⟨h₀.mp hpA,(schur_posDef_fromBlocks hpA B C).mp hp⟩
    · rintro ⟨hpos,hp⟩
      exact (schur_posDef_fromBlocks (h₀.mpr hpos) B C).mpr hp

theorem schurPDTest_correct (n : ℕ) (M : SchurRatMatrix n)
    (hM : (ratMatrixRealize M).IsHermitian) :
    schurPDTest n M = true ↔ (ratMatrixRealize M).PosDef := by
  induction n with
  | zero =>
    simp only [schurPDTest,true_iff,Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨hM,fun {_} h => (h (Subsingleton.elim _ _)).elim⟩
  | succ n ih =>
    rw [schurPDTest,Bool.and_eq_true,decide_eq_true_eq,ih _ (schurPDStep_reflect M hM).1]
    exact (schurPDStep_reflect M hM).2.symm

#print axioms schurPDTest_correct
#print axioms schur_posDef_fromBlocks
end Vienna46
