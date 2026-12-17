module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Topology
public import Vienna46.PolyaCoefficient
public import Vienna46.PolyaBounds

@[expose] public section
namespace Vienna46
open scoped BigOperators
open MvPolynomial

theorem polya_eval_eq {I : Type*} [Fintype I] (P : MvPolynomial I ℝ) (y : I → ℝ) :
    eval y P = ∑ a ∈ P.support, P.coeff a * ∏ i, (y i)^(a i) := by
  classical
  change eval₂ (RingHom.id ℝ) y P = _
  rw [eval₂_eq]
  simp only [RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem polya_normalization {I : Type*} [Fintype I] (m a : I →₀ ℕ) (t : ℝ)
    (hd : a.degree=d) :
    ∏ i, ((m i).descFactorial (a i) : ℝ)/t^(a i) =
    (polyaDescWeight m a : ℝ)/t^d := by
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,← a.degree_eq_sum,hd]
  simp [polyaDescWeight]

theorem polya_nonnegative_coefficients {I : Type*} [Fintype I] (P : MvPolynomial I ℝ) (d : ℕ)
    (hP : P.IsHomogeneous d)
    (hpos : ∀ y : I → ℝ, (∀ i, 0≤y i) → (∑ i,y i=1) → 0 < eval y P) :
    ∃ N : ℕ, ∀ m, 0 ≤ (((∑ i, X i)^N)*P).coeff m := by
  classical
  let K : Set (I → ℝ) := {y | (∀ i, 0≤y i) ∧ ∑ i,y i=1}
  let f (y : I → ℝ) := eval y P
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
  have hf : Continuous f := by
    simp only [f,polya_eval_eq]
    exact continuous_finsetSum _ (fun a _ => continuous_const.mul
      (continuous_finsetProd _ (fun i _ => (continuous_apply i).pow _)))
  let D := ∑ a ∈ P.support, |P.coeff a| * ∑ i, (a i : ℝ)^2
  by_cases hk : K.Nonempty
  · obtain ⟨y₀,hy₀,hmin⟩ := hK.exists_isMinOn hk hf.continuousOn
    let δ := f y₀
    have hδ : 0<δ := hpos y₀ hy₀.1 hy₀.2
    obtain ⟨n,hn⟩ := exists_nat_gt (max (D/δ) 0)
    refine ⟨n,fun m => ?_⟩
    let S : MvPolynomial I ℝ := ∑ i, X i
    have hS : S.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X ℝ i)
    have hSP : (S^n * P).IsHomogeneous (n+d) := by simpa using (hS.pow n).mul hP
    by_cases hm : m.degree=n+d
    · change 0 ≤ (S^n*P).coeff m
      let t : ℝ := m.degree
      have htn : (n : ℝ) ≤ t := by
        change (n : ℝ) ≤ (m.degree : ℝ)
        exact_mod_cast (show n≤m.degree by omega)
      have ht : 0<t := (lt_of_le_of_lt (le_max_right _ _) hn).trans_le htn
      have htδ : D/t < δ := by
        have H := (lt_of_le_of_lt (le_max_left _ _) hn).trans_le htn
        exact (div_lt_iff₀ ht).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp H)
      have Hm (i : I) : (m i : ℝ) ≤ t := by
        have H : m i ≤ m.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        change ((m i : ℕ) : ℝ) ≤ (m.degree : ℝ)
        exact_mod_cast H
      let y (i : I) : ℝ := (m i : ℝ)/t
      have hy : y ∈ K := by
        refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) ht.le,?_⟩
        change ∑ i, (m i : ℝ)/t = 1
        rw [← Finset.sum_div,← Nat.cast_sum,← Finsupp.degree_eq_sum]
        exact div_self ht.ne'
      have Hlower : δ ≤ f y := hmin hy
      let C := ∑ a ∈ P.support, P.coeff a * (polyaDescWeight m a : ℝ)
      have HD : f y - C/t^d ≤ D/t := by
        simp only [f,polya_eval_eq,C,D]
        rw [Finset.sum_div,← Finset.sum_sub_distrib,Finset.sum_div]
        apply Finset.sum_le_sum
        intro a ha
        have hd : a.degree=d := (hP.degree_eq_sum_deg_support ha).symm
        let u (i : I) := ((m i).descFactorial (a i):ℝ)/t^(a i)
        let v (i : I) := (y i)^(a i)
        let e (i : I) := (a i : ℝ)^2/t
        have HE (i : I) : 0≤u i ∧ u i≤v i ∧ v i≤1 ∧ v i-u i≤e i :=
          polya_normalized_descFactorial t ht (m i) (Hm i) (a i)
        obtain ⟨_,hUV,_,hE⟩ := polya_product_difference Finset.univ u v e
          (fun i _ => (HE i).1) (fun i _ => (HE i).2.1)
          (fun i _ => (HE i).2.2.1) (fun i _ => (HE i).2.2.2)
        have HC := mul_le_mul_of_nonneg_right (le_abs_self (P.coeff a)) (sub_nonneg.mpr hUV)
        have HD' := mul_le_mul_of_nonneg_left hE (abs_nonneg (P.coeff a))
        have Hu : (∏ i,u i)=(polyaDescWeight m a : ℝ)/t^d := polya_normalization _ _ _ hd
        have He : ∑ i,e i=(∑ i,(a i : ℝ)^2)/t := (Finset.sum_div _ _ _).symm
        rw [Hu] at HC
        rw [Hu,He] at HD'
        rw [mul_div_assoc, ← mul_sub, mul_div_assoc]
        exact HC.trans HD'
      have hC : 0 < C := (div_pos_iff_of_pos_right (pow_pos ht _)).mp (by
        have H : D/t < f y := htδ.trans_le Hlower
        have Hp : 0 < f y-D/t := sub_pos.mpr H
        exact Hp.trans_le (sub_le_comm.mp HD))
      have Hscale := polya_scaled_coeff P d n hP m hm
      change ((∏ i, (m i).factorial : ℕ) : ℝ) * (S^n*P).coeff m =
        (n.factorial : ℝ)*C at Hscale
      have Hsc : 0 < (n.factorial : ℝ)*C := mul_pos (by exact_mod_cast Nat.factorial_pos n) hC
      rw [← Hscale] at Hsc
      exact (pos_of_mul_pos_right Hsc (Nat.cast_nonneg _)).le
    · change 0 ≤ (S^n*P).coeff m
      by_contra! h
      have hs : m ∈ (S^n*P).support := mem_support_iff.mpr h.ne
      exact hm (hSP.degree_eq_sum_deg_support hs).symm
  · refine ⟨1,fun m => ?_⟩
    have he : IsEmpty I := by
      refine ⟨fun i => hk ?_⟩
      refine ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
      by_cases h : j=i <;> simp [h]
    simp

#print axioms polya_nonnegative_coefficients
end Vienna46
