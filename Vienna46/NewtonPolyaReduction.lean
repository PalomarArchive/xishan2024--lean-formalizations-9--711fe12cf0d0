module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Vienna46.NewtonToricBoundary
public import Vienna46.NewtonCompactPenalty
public import Vienna46.NewtonEnergySpecialization

@[expose] public section
namespace Vienna46
open scoped BigOperators
open MvPolynomial
/-- Positive real-valued homogeneous polynomial data is the only input
of Pólya's coefficient-positivity theorem needed in the endpoint proof. -/
def EndpointPolya (I : Type*) [Fintype I] : Prop :=
  ∀ (P : MvPolynomial I ℝ) (d : ℕ), P.IsHomogeneous d →
    (∀ y : I → ℝ, (∀ i, 0≤y i) → (∑ i,y i=1) → 0 < eval y P) →
    ∃ N : ℕ, ∀ p, 0 ≤ (((∑ i, X i)^N)*P).coeff p

def endpointNullBinomial {I : Type*} [Fintype I] {n : ℕ} (a : I → Fin n → ℤ) :=
  {pq : (I → ℕ) × (I → ℕ) // EndpointToricRelations a pq.1 pq.2}

noncomputable def endpointBinomialPoly {I : Type*} [Fintype I] {n : ℕ}
    {a : I → Fin n → ℤ} (t : endpointNullBinomial a) : MvPolynomial I ℝ :=
  (∏ i, X i ^ t.val.1 i) - ∏ i, X i ^ t.val.2 i

@[simp] theorem endpointBinomialPoly_eval {I : Type*} [Fintype I] {n : ℕ}
    {a : I → Fin n → ℤ} (t : endpointNullBinomial a) (y : I → ℝ) :
    eval y (endpointBinomialPoly t) = (∏ i, y i ^ t.val.1 i) - ∏ i, y i ^ t.val.2 i := by
  simp [endpointBinomialPoly,map_prod,map_pow]

theorem endpointBinomialPoly_homogeneous {I : Type*} [Fintype I] {n : ℕ}
    {a : I → Fin n → ℤ} (t : endpointNullBinomial a) :
    (endpointBinomialPoly t).IsHomogeneous (∑ i,t.val.1 i) := by
  have h := t.property 0
  have H : ∑ i,t.val.1 i = ∑ i,t.val.2 i := by
    simp [endpointHomog] at h
    exact_mod_cast h
  have H₁ (p : I → ℕ) : (∏ i, (X i : MvPolynomial I ℝ)^p i).IsHomogeneous (∑ i,p i) :=
    IsHomogeneous.prod _ _ _ (fun i _ => by simpa using (isHomogeneous_X ℝ i).pow (p i))
  exact (H₁ _).sub (H.symm ▸ H₁ _)

theorem endpointBinomialPoly_energy_zero {I : Type*} [Fintype I] {n : ℕ}
    {a : I → Fin n → ℤ} (E : (Fin n → ℚ) →ₗ[ℚ] ℝ) (t : endpointNullBinomial a) :
    endpointEnergySubst (fun i => E (fun d => a i d)) (endpointBinomialPoly t) = 0 := by
  classical
  let e (i : I) := E (fun d => a i d)
  have H (s : Finset I) (p : I → ℕ) :
      (∏ i ∈ s, (AddMonoidAlgebra.single (e i) (1 : ℝ)) ^ p i) =
        AddMonoidAlgebra.single (∑ i ∈ s, p i • e i) 1 := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert i s hi IH =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,IH,AddMonoidAlgebra.single_pow,
          AddMonoidAlgebra.single_mul_single,one_pow,one_mul]
  have He : ∑ i, t.val.1 i • e i = ∑ i, t.val.2 i • e i := by
    have H' : ∑ i, t.val.1 i • (fun d => (a i d : ℚ)) =
        ∑ i, t.val.2 i • (fun d => (a i d : ℚ)) := by
      ext d
      have h := t.property d.succ
      simp only [endpointHomog, Fin.cons_succ] at h
      simpa [Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul] using
        (show (∑ i, (t.val.1 i : ℚ)*(a i d : ℚ)) =
          ∑ i, (t.val.2 i : ℚ)*(a i d : ℚ) from by exact_mod_cast h)
    simpa only [e,map_sum,map_nsmul] using congrArg E H'
  simp only [endpointBinomialPoly,endpointEnergySubst,map_sub,map_prod,map_pow,eval₂Hom_X']
  rw [H,H,He,sub_self]

theorem endpoint_polya_lift {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) (c : I → ℝ) (E : (Fin n → ℚ) →ₗ[ℚ] ℝ)
    (hface : EndpointFacePositive a c) :
    ∃ k : ℕ, ∃ Q : MvPolynomial I ℝ,
      endpointEnergySubst (fun i => E (fun j => a i j)) Q = 0 ∧
      let P := (∑ i, C (c i)*X i) * (∑ i, X i)^k + Q
      P.IsHomogeneous (1+k) ∧
      (∀ y : I → ℝ, (∀ i, 0≤y i) → (∑ i, y i=1) → 0<eval y P) := by
  classical
  let K : Set (I → ℝ) := {y | (∀ i, 0≤y i) ∧ ∑ i,y i=1}
  have hK : IsCompact K := by
    have H : K = Set.Icc 0 1 ∩ {y : I → ℝ | ∑ i,y i=1} := by
      ext y
      constructor
      · intro h
        refine ⟨⟨h.1,fun i => ?_⟩,h.2⟩
        have he := Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ i)
        simpa [h.2] using he
      · intro h
        exact ⟨h.1.1,h.2⟩
    rw [H]
    exact isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ (fun i _ =>
      continuous_apply i)) continuous_const)
  let f (y : I → ℝ) := ∑ i, c i*y i
  let q (t : endpointNullBinomial a) (y : I → ℝ) := eval y (endpointBinomialPoly t)
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hq (t : endpointNullBinomial a) : Continuous (q t) := by
    simp only [q,endpointBinomialPoly_eval]
    exact (continuous_finsetProd _ (fun i _ => (continuous_apply i).pow _)).sub
      (continuous_finsetProd _ (fun i _ => (continuous_apply i).pow _))
  obtain ⟨T,M,hM,HM⟩ := endpoint_compact_square_penalty K hK f hf q hq (fun y hy h =>
    endpoint_face_positive_on_toric_zero a c y hface hy.1 hy.2 (fun p r hrel =>
      sub_eq_zero.mp (by simpa [q] using h ⟨(p,r),hrel⟩)))
  let S : MvPolynomial I ℝ := ∑ i, X i
  let d (t : endpointNullBinomial a) := (∑ i,t.val.1 i)*2
  let k := T.sup d
  let Q := C M * ∑ t ∈ T, (endpointBinomialPoly t)^2 * S^(1+k-d t)
  have hS : S.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X ℝ _)
  have hS' (m : ℕ) : (S^m).IsHomogeneous m := by simpa using hS.pow m
  refine ⟨k,Q,?_,?_⟩
  · simp [Q,map_sum,map_mul,map_pow,endpointBinomialPoly_energy_zero]
  · constructor
    · have H : (∑ i, C (c i)*X i).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X ℝ i).C_mul _)
      apply (H.mul (hS' k)).add
      apply IsHomogeneous.C_mul
      apply IsHomogeneous.sum
      intro t ht
      have ht' : d t ≤ 1+k := (Finset.le_sup ht : d t ≤ k).trans (Nat.le_add_left _ _)
      have Ht : ((endpointBinomialPoly t)^2).IsHomogeneous (d t) :=
        (endpointBinomialPoly_homogeneous t).pow 2
      have hd : d t+(1+k-d t)=1+k := Nat.add_sub_of_le ht'
      simpa only [hd] using Ht.mul (hS' (1+k-d t))
    · intro y hy hyw
      have hSy : eval y S=1 := by simpa [S,map_sum] using hyw
      simpa [S,Q,f,q,map_sum,map_mul,map_pow,hSy] using HM y ⟨hy,hyw⟩

theorem endpoint_face_positive_implies_multiplier_of_polya
    {I : Type*} [Fintype I] [Nonempty I] {n : ℕ}
    (a : I → Fin n → ℤ) (c : I → ℝ) (E : (Fin n → ℚ) →ₗ[ℚ] ℝ)
    (hface : EndpointFacePositive a c) (hPolya : EndpointPolya I) :
    ∃ A : RationalEnergyTable, A ≠ 0 ∧ (∀ z, ∃ b : ℕ, A.coeff z = b) ∧
      Nonneg ((∑ i, AddMonoidAlgebra.single (E (fun j => a i j)) (c i)) * rationalCastTable A) := by
  obtain ⟨k,Q,hQ,hP,hPpos⟩ := endpoint_polya_lift a c E hface
  obtain ⟨N,hN⟩ := hPolya _ _ hP hPpos
  exact endpoint_energy_specialization_integral (fun i => E (fun j => a i j)) c Q hQ k N _ rfl hN

#print axioms endpoint_face_positive_implies_multiplier_of_polya
end Vienna46
