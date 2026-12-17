module
public import Vienna46.NewtonToricChart
public import Vienna46.NewtonRationalCone
public import Vienna46.NewtonExposingAlternative

@[expose] public section
namespace Vienna46
open scoped BigOperators
/-- A real support-obstruction relation can be chosen integrally with
nonnegative coefficients on the missing columns and one strictly positive. -/
theorem endpoint_integer_support_obstruction {I D : Type*} [Fintype I]
    (V : I → D → ℤ) (S : Finset I)
    (J : Type) [Fintype J] (j : J → I) (w : J → ℝ) (v : S → ℝ)
    (hj : ∀ k, j k ∉ S) (hw : ∀ k, 0≤w k) (hs : ∑ k, w k=1)
    (he : ∑ k, w k • (fun d => (V (j k) d : ℝ)) =
      ∑ i : S, v i • (fun d => (V i d : ℝ))) :
    ∃ z : I → ℤ, (∀ d, ∑ i, z i * V i d=0) ∧
      (∀ i ∉ S, 0≤z i) ∧ (∃ i ∉ S, 0<z i) := by
  classical
  let col : J ⊕ (S ⊕ S) → D ⊕ Unit → ℚ := Sum.elim
    (fun k => Sum.elim (fun d => V (j k) d) (fun _ => 1))
    (Sum.elim
      (fun i : S => Sum.elim (fun d => -(V i d : ℚ)) (fun _ => 0))
      (fun i : S => Sum.elim (fun d => V i d) (fun _ => 0)))
  let x : D ⊕ Unit → ℚ := Sum.elim (fun _=>0) (fun _=>1)
  let t : J ⊕ (S ⊕ S) → ℝ := Sum.elim w (Sum.elim (fun i => max (v i) 0) (fun i => max (-v i) 0))
  have ht (l : J ⊕ (S ⊕ S)) : 0 ≤ t l := by
    rcases l with k | (i | i)
    · exact hw k
    · exact le_max_right _ _
    · exact le_max_right _ _
  have hx (d : D ⊕ Unit) : ∑ l, t l * (col l d : ℝ) = x d := by
    cases d with
    | inr d => simpa [Fintype.sum_sum_type,t,col,x] using hs
    | inl d =>
      have H := congrFun he d
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
      simp only [Fintype.sum_sum_type,t,col,x,Sum.elim_inl,Sum.elim_inr,Rat.cast_neg,
        Rat.cast_intCast,Rat.cast_zero]
      rw [H,← add_assoc,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases H' : 0≤v i
      · simp [max_eq_left H',max_eq_right (neg_nonpos.mpr H')]
      · simp [max_eq_right (le_of_not_ge H'),max_eq_left (neg_nonneg.mpr (le_of_not_ge H'))]
  obtain ⟨p,hp,Hp⟩ := endpoint_rational_conic_solution col x t ht hx
  have hmass : ∑ k, p (.inl k)=1 := by
    simpa [Fintype.sum_sum_type,col,x] using Hp (.inr ())
  let r (i : I) : ℚ :=
    (∑ k, if j k=i then p (.inl k) else 0) -
      if h : i ∈ S then p (.inr (.inl ⟨i,h⟩)) - p (.inr (.inr ⟨i,h⟩)) else 0
  have hr (d : D) : ∑ i, r i * (V i d : ℚ)=0 := by
    have Hp' := Hp (.inl d)
    simp only [Fintype.sum_sum_type,col,x,Sum.elim_inl,Sum.elim_inr] at Hp'
    simp only [r,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
    have H₁ : ∑ i, ∑ k, (if j k=i then p (.inl k) else 0) * (V i d : ℚ) =
        ∑ k, p (.inl k) * (V (j k) d : ℚ) := by
      rw [Finset.sum_comm]
      simp [ite_mul]
    have H₂ : ∑ i, (if h : i ∈ S then p (.inr (.inl ⟨i,h⟩)) -
          p (.inr (.inr ⟨i,h⟩)) else 0) * (V i d : ℚ) =
        ∑ i : S, (p (.inr (.inl i)) - p (.inr (.inr i))) * (V i d : ℚ) := by
      let H (i : I) := (if h : i ∈ S then p (.inr (.inl ⟨i,h⟩)) -
          p (.inr (.inr ⟨i,h⟩)) else 0) * (V i d : ℚ)
      change ∑ i, H i = _
      have hH : ∑ i, H i = ∑ i ∈ S, H i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i hi hn
        simp [H,hn]
      rw [hH, Finset.sum_subtype S (fun i => Iff.rfl)]
      exact Finset.sum_congr rfl (fun i hi => by simp [H,i.property])
    rw [H₁,H₂]
    simp only [sub_mul,Finset.sum_sub_distrib] 
    simp only [mul_neg,Finset.sum_neg_distrib] at Hp'
    linarith
  have hr₀ (i : I) (hi : i ∉ S) : 0 ≤ r i := by
    simp only [r,dite_eq_right hi,sub_zero]
    exact Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hp])
  have hex : ∃ i ∉ S, 0 < r i := by
    have H : ∃ k, 0 < p (.inl k) := by
      by_contra! H
      have Hle : ∑ k, p (.inl k) ≤ 0 := Finset.sum_nonpos (fun k _ => H k)
      rw [hmass] at Hle
      norm_num at Hle
    obtain ⟨k,hk⟩ := H
    refine ⟨j k,hj k,?_⟩
    simp only [r,dite_eq_right (hj k),sub_zero]
    exact Finset.sum_pos' (fun l _ => by split_ifs <;> simp [hp]) ⟨k,Finset.mem_univ _,by simpa⟩
  obtain ⟨q,hq,z,hz⟩ := endpoint_clear_rational_denominators r
  -- Clear denominators with a positive scale, replacing a negative one by its opposite.
  let t : ℚ := if 0 < q then q else -q
  let b : I → ℤ := if 0 < q then z else -z
  have ht : 0<t := by
    dsimp [t]
    split_ifs with H
    · exact H
    · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt H) hq)
  have hb (i : I) : (b i : ℚ) = t * r i := by
    have H := congrFun hz i
    change (z i : ℚ) = q * r i at H
    by_cases Hq : 0<q
    · simpa [t,b,Hq] using H
    · simp [t,b,Hq,H]
  refine ⟨b,fun d=>?_,fun i hi=>?_,?_⟩
  · have H : ∑ i, (b i : ℚ)*(V i d : ℚ)=0 := by
      simp only [hb,mul_assoc,← Finset.mul_sum,hr,mul_zero]
    exact_mod_cast H
  · have H : 0 ≤ (b i : ℚ) := by rw [hb]; exact mul_nonneg ht.le (hr₀ i hi)
    exact_mod_cast H
  · obtain ⟨i,hi,h⟩ := hex
    refine ⟨i,hi,?_⟩
    have H : 0 < (b i : ℚ) := by rw [hb]; exact mul_pos ht h
    exact_mod_cast H

#print axioms endpoint_integer_support_obstruction
/-- Every toric binomial zero has exactly the support exposed by a single
linear functional on the homogenized exponent columns. -/
theorem endpoint_toric_support_exposed {I D : Type*} [Fintype I] [Fintype D]
    (V : I → D → ℤ) (y : I → ℝ)
    (h : ∀ p q : I → ℕ, (∀ d, ∑ i, (p i : ℤ)*V i d = ∑ i, (q i : ℤ)*V i d) →
      ∏ i, (y i)^(p i) = ∏ i, (y i)^(q i)) :
    ∃ L : (D → ℝ) →ₗ[ℝ] ℝ,
      (∀ i, y i≠0 → L (fun d => V i d)=0) ∧
      (∀ i, y i=0 → 0<L (fun d => V i d)) := by
  classical
  let S := Finset.univ.filter (fun i => y i ≠ 0)
  rcases endpoint_exposing_alternative (fun i d => (V i d : ℝ)) S with H | H
  · obtain ⟨L,hL,hL'⟩ := H
    exact ⟨L,fun i hi => hL i (by simp [S,hi]),fun i hi => hL' i (by simp [S,hi])⟩
  · obtain ⟨J,hJ,j,w,v,hj,hw,hs,he⟩ := H
    obtain ⟨z,hz,hz₀,i,hi,hiz⟩ := endpoint_integer_support_obstruction V S J j w v hj hw hs he
    let p (i : I) := (z i).toNat
    let q (i : I) := (-z i).toNat
    have HP (i : I) : (p i : ℤ)-(q i : ℤ)=z i := Int.toNat_sub_toNat_neg _
    have Hrel (d : D) : ∑ i,(p i : ℤ)*V i d = ∑ i,(q i : ℤ)*V i d := by
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      simpa only [← sub_mul,HP] using hz d
    have H := h p q Hrel
    have Hy : y i=0 := by simpa [S] using hi
    have Hip : p i≠0 := by
      intro hh
      have hcast := Int.toNat_of_nonneg hiz.le
      change (p i : ℤ) = z i at hcast
      rw [hh,Nat.cast_zero] at hcast
      exact hiz.ne' hcast.symm
    have Hpzero : ∏ k,y k ^ p k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Hy,Hip])
    have Hqne : ∏ k,y k ^ q k ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      by_cases Hyk : y k=0
      · have hkS : k ∉ S := by simp [S,Hyk]
        have hq : q k=0 := Int.toNat_of_nonpos (neg_nonpos.mpr (hz₀ k hkS))
        simp [hq]
      · exact pow_ne_zero _ Hyk
    exact False.elim (Hqne (H.symm.trans Hpzero))

#print axioms endpoint_toric_support_exposed
end Vienna46
