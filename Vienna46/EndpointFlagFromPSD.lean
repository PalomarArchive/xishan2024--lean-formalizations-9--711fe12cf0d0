module
public import Vienna46.OrthogonalFlagBasis
public import Vienna46.GradedLeadingPosDef

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def euclideanMatrix (A : Matrix J J ℂ) :
    EuclideanSpace ℂ J →ₗ[ℂ] EuclideanSpace ℂ J :=
  (WithLp.linearEquiv 2 ℂ (J → ℂ)).symm.toLinearMap.comp
    (A.mulVecLin.comp (WithLp.linearEquiv 2 ℂ (J → ℂ)).toLinearMap)

noncomputable def endpointCommonKernel (B : ℕ → Matrix J J ℂ) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ J) := ⨅ j : Fin k, (euclideanMatrix (B j.val)).ker

omit [DecidableEq J] in
theorem mem_endpointCommonKernel (B : ℕ → Matrix J J ℂ) (k : ℕ) (x : EuclideanSpace ℂ J) :
    x ∈ endpointCommonKernel B k ↔ ∀ j<k, (B j) *ᵥ x.ofLp = 0 := by
  rw [endpointCommonKernel,Submodule.mem_iInf]
  constructor
  · intro H j hj
    exact congrArg WithLp.ofLp (show euclideanMatrix (B j) x = 0 from H ⟨j,hj⟩)
  · intro H j
    change WithLp.toLp 2 ((B j.val) *ᵥ x.ofLp)=0
    rw [H j.val j.isLt]
    rfl

omit [DecidableEq J] in
theorem endpointCommonKernel_antitone (B : ℕ → Matrix J J ℂ) :
    Antitone (endpointCommonKernel B) := by
  intro i j hij x hx
  rw [mem_endpointCommonKernel] at hx ⊢
  exact fun k hk=>hx k (hk.trans_le hij)

theorem euclidean_orthonormal_columns (b : OrthonormalBasis J ℂ (EuclideanSpace ℂ J)) :
    ∃ U : Matrix J J ℂ, U * Uᴴ=1 ∧ Uᴴ * U=1 ∧ ∀ x y, U x y=(b y).ofLp x := by
  let a := EuclideanSpace.basisFun J ℂ
  let U := a.toBasis.toMatrix b
  have hU := a.toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨U,Matrix.mem_unitaryGroup_iff.1 hU,Matrix.mem_unitaryGroup_iff'.1 hU,?_⟩
  intro x y
  rw [show U x y = (a.toBasis.repr (b y)) x by exact Module.Basis.toMatrix_apply ..]
  exact EuclideanSpace.basisFun_repr J ℂ (b y) x

theorem exists_endpointGradedBasis (B : ℕ → Matrix J J ℂ) (N : ℕ)
    (hcommon : ∀ z : J → ℂ, (∀ k≤N, B k *ᵥ z=0) → z=0) :
    ∃ (U : Matrix J J ℂ) (d : J → ℕ),
      U*Uᴴ=1 ∧ Uᴴ*U=1 ∧ (∀ x, d x≤N) ∧
      (∀ x k, k<d x → B k *ᵥ (fun y=>U y x)=0) ∧
      (∀ k≤N, ∀ z, B k *ᵥ (U *ᵥ (endpointGradeMask d k *ᵥ z))=0 →
        endpointGradeMask d k *ᵥ z=0) := by
  classical
  let W := endpointCommonKernel B
  have h0 : W 0 = ⊤ := by ext x; simp [W,mem_endpointCommonKernel]
  have hN : W (N+1)=⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change z=0
    have H := (mem_endpointCommonKernel B _ z).1 hz
    exact (WithLp.equiv 2 _).injective (hcommon _ fun k hk=>H k (Nat.lt_succ_of_le hk))
  have hr : Module.finrank ℂ (EuclideanSpace ℂ J) = Fintype.card J :=
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun J ℂ).toBasis
  obtain ⟨b,e,hb⟩ := exists_orthonormalBasis_chain W N (Fintype.card J)
    (endpointCommonKernel_antitone B) h0 hN hr
  let E := Fintype.equivFin J
  let b' := b.reindex E.symm
  let d (x : J) := (e (E x)).val
  obtain ⟨U,hUL,hUR,hU⟩ := euclidean_orthonormal_columns b'
  have hlayer (x : J) : b' x ∈ endpointDropLayer W (d x) := by
    rw [OrthonormalBasis.reindex_apply,Equiv.symm_symm]
    exact hb (E x)
  refine ⟨U,d,hUL,hUR,fun x=>Nat.le_of_lt_succ (e (E x)).isLt,?_,?_⟩
  · intro x k hk
    have h : (fun y=>U y x) = (b' x).ofLp := funext (fun y=>hU y x)
    rw [h]
    exact (mem_endpointCommonKernel B (d x) _).1 (hlayer x).1 k hk
  intro k hk z hz
  let v := endpointGradeMask d k *ᵥ z
  let y : EuclideanSpace ℂ J := ∑ x, v x • b' x
  have hy : y.ofLp = U *ᵥ v := by
    funext j
    change ((WithLp.linearEquiv 2 ℂ (J → ℂ)) (∑ x, v x • b' x)) j = _
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl (fun x _=>by rw [mul_comm,hU]; rfl)
  have hyW : y ∈ endpointDropLayer W k := by
    apply Submodule.sum_mem
    intro x _
    by_cases hx : d x=k
    · apply Submodule.smul_mem
      exact hx ▸ hlayer x
    · have hv : v x=0 := by simp [v,endpointGradeMask_apply,hx]
      simp [hv]
  have hyW' : y∈W (k+1) := by
    apply (mem_endpointCommonKernel B _ y).2
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with H|rfl
    · exact (mem_endpointCommonKernel B _ y).1 hyW.1 j H
    · exact hy ▸ hz
  have hy0 : y=0 := by
    apply (inner_self_eq_zero (𝕜:=ℂ)).1
    exact (Submodule.mem_orthogonal _ _).1 hyW.2 _ hyW'
  have hUv : U *ᵥ v=0 := by rw [← hy,hy0]; rfl
  have H := congrArg Uᴴ.mulVec hUv
  rw [Matrix.mulVec_mulVec,hUR,Matrix.one_mulVec,Matrix.mulVec_zero] at H
  exact H

#print axioms Vienna46.exists_endpointGradedBasis

theorem endpointFlag_of_psdTaylor (B H : ℕ → Matrix J J ℂ) (N : ℕ)
    (hB : ∀ k≤N, (B k).PosSemidef) (hH : ∀ k, (H k).IsHermitian) (hB0 : B 0≠0)
    (hcommon : ∀ z : J → ℂ, (∀ k≤N, B k *ᵥ z=0) → z=0)
    (hTaylor : ∀ q≤N, ∀ z : J → ℂ, (∀ k<q, B k *ᵥ z=0) → H q *ᵥ z = B q *ᵥ z) :
    ∃ (U : Matrix J J ℂ) (d : J → ℕ),
      bernsteinEndpointFlag H N U Uᴴ d ∧ (∃ x, d x=0) := by
  classical
  obtain ⟨U,d,hUL,hUR,hd,hcols,hker⟩ := exists_endpointGradedBasis B N hcommon
  have hTcol (q : ℕ) (y : J) (hq : q≤d y) :
      ((H q) * U).col y = ((B q) * U).col y := by
    change H q *ᵥ (fun x=>U x y) = B q *ᵥ (fun x=>U x y)
    apply hTaylor q (hq.trans (hd y)) _ (fun k hk=>hcols y k (hk.trans_le hq))
  have hcong (q : ℕ) (x y : J) (hq : q≤d y) :
      (Uᴴ*H q*U) x y=(Uᴴ*B q*U) x y := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _=> by rw [show (H q*U) k y=(B q*U) k y from congrFun (hTcol q y hq) k])
  have hvanish (q : ℕ) (x y : J) (hq : q<d y) : (Uᴴ*H q*U) x y=0 := by
    rw [hcong q x y hq.le,Matrix.mul_assoc,Matrix.mul_apply]
    have hcol := hcols y q hq
    exact Finset.sum_eq_zero (fun k _=> by rw [show (B q*U) k y=0 from congrFun hcol k,mul_zero])
  refine ⟨U,d,⟨hUL,hd,?_,?_⟩,?_⟩
  · intro q x y hq
    by_cases Hy : q<d y
    · exact hvanish q x y Hy
    · have Hx : q<d x := by omega
      rw [← (Matrix.isHermitian_conjTranspose_mul_mul U (hH q)).apply x y,hvanish q y x Hx,star_zero]
  · apply graded_leading_posDef B _ U d N hd hB _ hker
    intro x y he
    exact hcong (d x) x y he.le
  · by_contra! H
    have hBU : B 0 * U = 0 := by
      ext x y
      exact congrFun (hcols y 0 (Nat.pos_of_ne_zero (H y))) x
    apply hB0
    calc
      B 0 = (B 0*U)*Uᴴ := by rw [Matrix.mul_assoc,hUL,Matrix.mul_one]
      _ = 0 := by rw [hBU,Matrix.zero_mul]

#print axioms Vienna46.endpointFlag_of_psdTaylor

end Vienna46

