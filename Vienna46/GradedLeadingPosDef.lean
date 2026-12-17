module
public import Vienna46.BernsteinEndpointPolynomial

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def endpointGradeMask (d : J → ℕ) (k : ℕ) : Matrix J J ℂ :=
  Matrix.diagonal fun x => if d x=k then 1 else 0

theorem endpointGradeMask_apply (d : J → ℕ) (k : ℕ) (z : J → ℂ) (x : J) :
    (endpointGradeMask d k *ᵥ z) x = if d x=k then z x else 0 := by
  classical
  simp [endpointGradeMask,Matrix.mulVec, dotProduct,Matrix.diagonal]

/-- If the nonzero vectors in each drop layer have strictly positive
quadratic form for the corresponding PSD block, those blocks form the
positive definite leading matrix required by the endpoint test. -/
theorem graded_leading_posDef
    (B H : ℕ → Matrix J J ℂ) (U : Matrix J J ℂ) (d : J → ℕ) (N : ℕ)
    (hd : ∀ x, d x≤N) (hB : ∀ k≤N, (B k).PosSemidef)
    (hdiag : ∀ x y, d x=d y → H (d x) x y=(Uᴴ * B (d x)*U) x y)
    (hker : ∀ k≤N, ∀ z, B k *ᵥ (U *ᵥ (endpointGradeMask d k *ᵥ z))=0 →
      endpointGradeMask d k *ᵥ z=0) :
    (Matrix.of (endpointLeadingEntry H d)).PosDef := by
  classical
  let M (k : ℕ) := U*endpointGradeMask d k
  let Q (k : ℕ) := (M k)ᴴ * B k * M k
  have hQ (k : ℕ) (hk : k≤N) : (Q k).PosSemidef :=
    (hB k hk).conjTranspose_mul_mul_same _
  have hEq (k : ℕ) (x y : J) :
      Q k x y = if d x=k ∧ d y=k then (Uᴴ * B k*U) x y else 0 := by
    have Hm : (endpointGradeMask d k)ᴴ=endpointGradeMask d k := by
      ext a b
      by_cases e : a=b
      · subst b; simp [endpointGradeMask]
      · simp [endpointGradeMask,Matrix.diagonal_apply_ne,e,Ne.symm e]
    have HQ : Q k = endpointGradeMask d k * (Uᴴ * B k * U) * endpointGradeMask d k := by
      simp only [Q,M,Matrix.conjTranspose_mul,Hm]
      noncomm_ring
    rw [HQ,endpointGradeMask,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases hx : d x=k <;> by_cases hy : d y=k <;> simp [hx,hy]
  have HE : Matrix.of (endpointLeadingEntry H d) = ∑ k ∈ Finset.range (N+1), Q k := by
    ext x y
    simp only [Matrix.of_apply,endpointLeadingEntry,Matrix.sum_apply,hEq]
    by_cases e : d x=d y
    · rw [ite_eq_left e,Finset.sum_eq_single (d x)]
      · rw [ite_eq_left ⟨rfl,e.symm⟩,hdiag x y e]
      · intro k _ hk; simp [Ne.symm hk]
      · exact fun h => (h (Finset.mem_range.2 (Nat.lt_succ_of_le (hd x)))).elim
    · rw [ite_eq_right e]
      symm
      apply Finset.sum_eq_zero
      exact fun k _ => ite_eq_right (fun ⟨h₁,h₂⟩=>e (h₁.trans h₂.symm))
  rw [HE]
  apply Matrix.posDef_iff_dotProduct_mulVec.2
  have hpos := Matrix.posSemidef_sum (Finset.range (N+1)) (fun k hk=>hQ k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)))
  refine ⟨hpos.isHermitian,fun z hz=>?_⟩
  refine lt_of_le_of_ne' (hpos.dotProduct_mulVec_nonneg z) ?_
  intro hnull
  have hsum : ∑ k ∈ Finset.range (N+1), star z ⬝ᵥ (Q k *ᵥ z) = 0 := by
    simpa only [Matrix.sum_mulVec,dotProduct_sum] using hnull
  have hnonneg (k : ℕ) (hk : k∈Finset.range (N+1)) :
      0 ≤ star z ⬝ᵥ (Q k *ᵥ z) := (hQ k (Nat.le_of_lt_succ (Finset.mem_range.1 hk))).dotProduct_mulVec_nonneg _
  have hzMask (k : ℕ) (hk : k≤N) : endpointGradeMask d k *ᵥ z = 0 := by
    have ht := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have hform : star z ⬝ᵥ Q k *ᵥ z = star (M k *ᵥ z) ⬝ᵥ B k *ᵥ (M k *ᵥ z) := by
      simp only [Q,Matrix.mul_assoc,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
    have hMz : M k *ᵥ z = U *ᵥ (endpointGradeMask d k *ᵥ z) := (Matrix.mulVec_mulVec z _ _).symm
    rw [hform,hMz,(hB k hk).dotProduct_mulVec_zero_iff] at ht
    exact hker k hk z ht
  apply hz
  funext x
  have Hx := congrFun (hzMask (d x) (hd x)) x
  simpa [endpointGradeMask_apply] using Hx

#print axioms Vienna46.graded_leading_posDef
end Vienna46

