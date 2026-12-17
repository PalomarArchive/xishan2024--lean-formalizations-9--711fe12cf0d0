module
public import Vienna46.PsdBernsteinEndpointFlag

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
open Polynomial
variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem psdBernsteinPoly_flip (N : ℕ) (F : Fin (N+1) → Matrix J J ℂ) :
    matrixPolyFlip (psdBernsteinPoly N F) = psdBernsteinPoly N (fun k=>F k.rev) := by
  apply Matrix.ext
  intro x y
  simp only [matrixPolyFlip,psdBernsteinPoly,Matrix.of_apply,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,sub_comp,one_comp]
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro k _
  change C (↑(N.choose k.rev.val)*F k.rev x y)*(1-X)^k.rev.val*(1-(1-X))^(N-k.rev.val) =
    C (↑(N.choose k.val)*F k.rev x y)*X^k.val*(1-X)^(N-k.val)
  have hk : k.val≤N := Nat.lt_succ_iff.mp k.isLt
  have hrev : k.rev.val=N-k.val := by rw [Fin.val_rev]; omega
  rw [hrev,Nat.choose_symm hk,show N-(N-k.val)=k.val by omega,sub_sub_cancel]
  ring

omit [DecidableEq J] in
theorem psdBernsteinPoly_posDef_interior (N : ℕ) (F : Fin (N+1) → Matrix J J ℂ)
    (hF : ∀ k, (F k).PosSemidef)
    (hcommon : ∀ z : J → ℂ, (∀ k, F k *ᵥ z=0) → z=0)
    (t : ℝ) (ht : 0<t) (ht' : t<1) :
    (matrixPolyEval (psdBernsteinPoly N F) t).PosDef := by
  classical
  let c (k : Fin (N+1)) : ℝ := (N.choose k.val : ℝ)*t^k.val*(1-t)^(N-k.val)
  have hc (k : Fin (N+1)) : 0<c k := by
    have H : (0:ℝ) < (N.choose k.val : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    exact mul_pos (mul_pos H (pow_pos ht _)) (pow_pos (sub_pos.mpr ht') _)
  let G (k : Fin (N+1)) := c k • F k
  have hG (k : Fin (N+1)) : (G k).PosSemidef := (hF k).smul (hc k).le
  have HE : matrixPolyEval (psdBernsteinPoly N F) t = ∑ k, G k := by
    ext x y
    simp only [matrixPolyEval,psdBernsteinPoly,Matrix.of_apply,eval_finsetSum,
      eval_mul, eval_pow, eval_X, eval_sub,eval_one,eval_C,Matrix.sum_apply,
      G,c, Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]
    exact Finset.sum_congr rfl (fun k _=>by ring)
  rw [HE]
  apply Matrix.posDef_iff_dotProduct_mulVec.2
  have hpos := Matrix.posSemidef_sum Finset.univ (fun k _=>hG k)
  refine ⟨hpos.isHermitian,fun z hz=>lt_of_le_of_ne' (hpos.dotProduct_mulVec_nonneg z) ?_⟩
  intro hnull
  have hsum : ∑ k, star z ⬝ᵥ (G k *ᵥ z) = 0 := by
    simpa only [Matrix.sum_mulVec,dotProduct_sum] using hnull
  apply hz (hcommon z (fun k=>?_))
  have H := (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>(hG k).dotProduct_mulVec_nonneg z)).1 hsum k (Finset.mem_univ k)
  have HC := (hG k).dotProduct_mulVec_zero_iff.1 H
  change (c k • F k) *ᵥ z=0 at HC
  rw [Matrix.smul_mulVec] at HC
  exact (smul_eq_zero.mp HC).resolve_left (hc k).ne'

#print axioms Vienna46.psdBernsteinPoly_flip
#print axioms Vienna46.psdBernsteinPoly_posDef_interior

end Vienna46

