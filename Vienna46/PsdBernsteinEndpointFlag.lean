module
public import Vienna46.EndpointFlagFromPSD

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
open Polynomial
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def psdBernsteinPoly (N : ℕ) (F : Fin (N+1) → Matrix J J ℂ) :
    Matrix J J ℂ[X] :=
  Matrix.of fun x y => ∑ k : Fin (N+1),
    C ((N.choose k.val : ℂ) * F k x y)*X^k.val*(1-X)^(N-k.val)

omit [Fintype J] [DecidableEq J] in
theorem psdBernsteinPoly_taylor_formula (N q : ℕ) (F : Fin (N+1) → Matrix J J ℂ) :
    matrixPolyTaylor (psdBernsteinPoly N F) q =
      ∑ k : Fin (N+1), if k.val≤q then
        ((N.choose k.val : ℂ)*((1-X:ℂ[X])^(N-k.val)).coeff (q-k.val)) • F k else 0 := by
  classical
  ext x y
  simp only [matrixPolyTaylor,psdBernsteinPoly,Matrix.of_apply,Matrix.sum_apply,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases hk : k.val≤q
  · simp [hk,Matrix.smul_apply,smul_eq_mul]
    ring
  · simp [hk]

omit [DecidableEq J] in
theorem psdBernsteinPoly_taylor_on_kernel (N : ℕ) (q : Fin (N+1))
    (F : Fin (N+1) → Matrix J J ℂ) (z : J → ℂ)
    (hz : ∀ k : Fin (N+1), k.val<q.val → F k *ᵥ z=0) :
    matrixPolyTaylor (psdBernsteinPoly N F) q.val *ᵥ z =
      (N.choose q.val : ℂ) • (F q *ᵥ z) := by
  classical
  rw [psdBernsteinPoly_taylor_formula]
  simp only [Matrix.sum_mulVec]
  rw [Finset.sum_eq_single q]
  · simp only [le_refl,ite_true,Nat.sub_self,coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_one,eval_X,
      sub_zero,one_pow,mul_one,Matrix.smul_mulVec]
  · intro k _ hk
    by_cases h : k.val≤q.val
    · have hlt : k.val<q.val := lt_of_le_of_ne h (fun he => hk (Fin.ext he))
      rw [ite_eq_left h,Matrix.smul_mulVec,hz k hlt,smul_zero]
    · simp [h]
  · simp

omit [Fintype J] [DecidableEq J] in
theorem psdBernsteinPoly_taylor_hermitian (N q : ℕ)
    (F : Fin (N+1) → Matrix J J ℂ) (hF : ∀ k, (F k).IsHermitian) :
    (matrixPolyTaylor (psdBernsteinPoly N F) q).IsHermitian := by
  rw [psdBernsteinPoly_taylor_formula]
  apply Matrix.IsHermitian.ext_iff.mpr
  intro x y
  simp only [Matrix.sum_apply,star_sum]
  refine Finset.sum_congr rfl (fun k _=>?_ )
  by_cases H : k.val≤q
  · rw [ite_eq_left H,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,star_mul,(hF k).apply]
    have HE : (1-X : ℂ[X])^(N-k.val) = (((1-X:ℝ[X])^(N-k.val)).map Complex.ofRealHom) := by simp
    rw [HE,coeff_map]
    simp [mul_comm]
  · simp [H]

theorem psdBernsteinPoly_endpointFlag (N : ℕ) (F : Fin (N+1) → Matrix J J ℂ)
    (hF : ∀ k, (F k).PosSemidef) (h0 : F 0≠0)
    (hcommon : ∀ z : J → ℂ, (∀ k, F k *ᵥ z=0) → z=0) :
    ∃ (U : Matrix J J ℂ) (d : J → ℕ),
      bernsteinEndpointFlag (matrixPolyTaylor (psdBernsteinPoly N F)) N U Uᴴ d ∧
      (∃ x, d x=0) := by
  classical
  let B (k : ℕ) : Matrix J J ℂ := if hk : k<N+1 then
    (N.choose k : ℝ) • F ⟨k,hk⟩ else 0
  have hb (k : Fin (N+1)) : B k.val = (N.choose k.val : ℝ) • F k := by
    change (if hk : k.val<N+1 then (N.choose k.val : ℝ) • F ⟨k.val,hk⟩ else 0) = _
    rw [dite_eq_left k.isLt]
  have hbmul (k : Fin (N+1)) (z : J → ℂ) : B k.val *ᵥ z =
      (N.choose k.val : ℂ) • (F k *ᵥ z) := by
    rw [hb,Matrix.smul_mulVec]
    funext x
    change (N.choose k.val:ℝ) • ((F k *ᵥ z) x) = (N.choose k.val:ℂ) • ((F k *ᵥ z) x)
    rw [Complex.real_smul,Complex.ofReal_natCast]; rfl
  have hcancel (k : Fin (N+1)) (z : J → ℂ) (hz : B k.val *ᵥ z=0) : F k *ᵥ z=0 := by
    rw [hbmul] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne')
  refine endpointFlag_of_psdTaylor B _ N ?_ (fun q=>psdBernsteinPoly_taylor_hermitian N q F fun k=>(hF k).isHermitian) ?_ ?_ ?_
  · intro k hk
    have H := hb ⟨k,Nat.lt_succ_of_le hk⟩
    change (B (show ℕ from k)).PosSemidef
    rw [H]
    exact (hF _).smul (by positivity : (0:ℝ)≤_)
  · simpa [B] using h0
  · intro z hz
    exact hcommon z (fun k=>hcancel k z (hz k.val (Nat.le_of_lt_succ k.isLt)))
  · intro q hq z hz
    let k : Fin (N+1) := ⟨q,Nat.lt_succ_of_le hq⟩
    change matrixPolyTaylor (psdBernsteinPoly N F) k.val *ᵥ z = B k.val *ᵥ z
    rw [hbmul]
    exact psdBernsteinPoly_taylor_on_kernel N k F z (fun j hj=>hcancel j z (hz j.val hj))

#print axioms Vienna46.psdBernsteinPoly_endpointFlag
end Vienna46

