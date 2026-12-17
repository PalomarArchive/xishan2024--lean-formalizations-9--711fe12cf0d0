module
public import Vienna46.PsdBernsteinEndpointFlag

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Compress a finite PSD family to the orthogonal complement of its
common kernel. Each matrix lifts back exactly, and the compressed
family has no common null vector. -/
theorem psdFamily_support_compression (N : ℕ) (F : Fin (N+1) → Matrix J J ℂ)
    (hF : ∀ k, (F k).PosSemidef) :
    ∃ (r : ℕ) (W : Matrix J (Fin r) ℂ),
      r≤Fintype.card J ∧ Wᴴ*W=1 ∧
      (∀ k, (Wᴴ*F k*W).PosSemidef) ∧
      (∀ k, W*(Wᴴ*F k*W)*Wᴴ=F k) ∧
      (∀ z : Fin r → ℂ, (∀ k, (Wᴴ*F k*W) *ᵥ z=0) → z=0) := by
  classical
  let B (k : ℕ) : Matrix J J ℂ := if hk : k<N+1 then F ⟨k,hk⟩ else 0
  have hB (k : Fin (N+1)) : B k.val=F k := by
    change (if h : k.val<N+1 then F ⟨k.val,h⟩ else 0) = _
    rw [dite_eq_left k.isLt]
  let K := endpointCommonKernel B (N+1)
  let S := Kᗮ
  let r := Module.finrank ℂ S
  let b := stdOrthonormalBasis ℂ S
  let u (a : Fin r) : EuclideanSpace ℂ J := (b a).val
  let W : Matrix J (Fin r) ℂ := Matrix.of fun x a => (u a).ofLp x
  have hUS (a : Fin r) : u a∈S := (b a).property
  have hU (a c : Fin r) : inner ℂ (u a) (u c) = if a=c then 1 else 0 := by
    exact (orthonormal_iff_ite.mp b.orthonormal) a c
  have hWW : Wᴴ*W=1 := by
    ext a c
    rw [Matrix.one_apply]
    change star (u a).ofLp ⬝ᵥ (u c).ofLp = _
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,hU]
  have hsum (z : Fin r → ℂ) : (∑ a, z a • u a).ofLp = W *ᵥ z := by
    funext x
    change ((WithLp.linearEquiv 2 ℂ (J → ℂ)) (∑ a, z a • u a)) x = _
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl (fun a _=>by rw [mul_comm]; rfl)
  have hproj (y : EuclideanSpace ℂ J) : (S.starProjection y).ofLp = (W*Wᴴ) *ᵥ y.ofLp := by
    let v : S := S.orthogonalProjectionOnto y
    have hv : S.starProjection y = ∑ a, inner ℂ (b a) v • u a := by
      change v.val = _
      have H := congrArg Subtype.val (b.sum_repr v)
      simpa only [Submodule.coe_sum,Submodule.coe_smul,OrthonormalBasis.repr_apply_apply] using H.symm
    rw [hv,hsum,← Matrix.mulVec_mulVec]
    congr 1
    funext a
    change inner ℂ (b a) v = star (u a).ofLp ⬝ᵥ y.ofLp
    rw [dotProduct_comm (star (u a).ofLp) y.ofLp,← EuclideanSpace.inner_eq_star_dotProduct]
    exact S.inner_orthogonalProjectionOnto_eq_of_mem_left (b a) y
  have hKP (k : Fin (N+1)) : F k * (W*Wᴴ) = F k := by
    ext x y
    let z : EuclideanSpace ℂ J := WithLp.toLp 2 (Pi.single y (1:ℂ))
    have H : z-S.starProjection z ∈ K := by
      have hz := S.sub_starProjection_mem_orthogonal z
      change _ ∈ Kᗮᗮ at hz
      rwa [Submodule.orthogonal_orthogonal] at hz
    have Hzero := (mem_endpointCommonKernel B _ _).1 H k.val k.isLt
    rw [hB] at Hzero
    have HO : (z-S.starProjection z).ofLp=z.ofLp-(S.starProjection z).ofLp := rfl
    rw [HO,Matrix.mulVec_sub,hproj,Matrix.mulVec_mulVec,sub_eq_zero] at Hzero
    have hh := congrFun Hzero x
    simpa [z,Matrix.mulVec_single_one] using hh.symm
  have hr : r≤Fintype.card J := S.finrank_le.trans_eq
    (Module.finrank_eq_card_basis (EuclideanSpace.basisFun J ℂ).toBasis)
  refine ⟨r,W,hr,hWW,fun k=>(hF k).conjTranspose_mul_mul_same _,?_,?_⟩
  · intro k
    have H := congrArg Matrix.conjTranspose (hKP k)
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,(hF k).isHermitian.eq] at H
    calc
      W*(Wᴴ*F k*W)*Wᴴ=(W*Wᴴ)*F k*(W*Wᴴ) := by simp only [Matrix.mul_assoc]
      _=F k := by rw [H,hKP]
  · intro z hz
    let y : EuclideanSpace ℂ J := ∑ a, z a • u a
    have hyS : y∈S := S.sum_mem (fun a _=>S.smul_mem _ (hUS a))
    have hyK : y∈K := by
      apply (mem_endpointCommonKernel B _ y).2
      intro k hk
      rw [hB ⟨k,hk⟩,hsum]
      apply (hF ⟨k,hk⟩).dotProduct_mulVec_zero_iff.1
      have HE : star z ⬝ᵥ ((Wᴴ*F ⟨k,hk⟩*W) *ᵥ z) =
          star (W *ᵥ z) ⬝ᵥ F ⟨k,hk⟩ *ᵥ (W *ᵥ z) := by
        simp only [Matrix.mul_assoc,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
      rw [← HE,hz,dotProduct_zero]
    have hy0 : y=0 := (inner_self_eq_zero (𝕜:=ℂ)).1 ((Submodule.mem_orthogonal _ _).1 hyS _ hyK)
    have hW0 : W *ᵥ z=0 := by
      rw [← hsum]
      change y.ofLp=0
      rw [hy0]; rfl
    have H := congrArg Wᴴ.mulVec hW0
    rw [Matrix.mulVec_mulVec,hWW,Matrix.one_mulVec,Matrix.mulVec_zero] at H
    exact H

#print axioms Vienna46.psdFamily_support_compression
end Vienna46

