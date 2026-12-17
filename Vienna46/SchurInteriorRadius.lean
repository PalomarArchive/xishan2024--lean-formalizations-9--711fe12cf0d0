module
public import Vienna46.SchurPairGenerators
@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {I : Type} [Fintype I] [LinearOrder I]

noncomputable def schurSignedAxis (realPart : Bool) (p : ℝ) : ℂ :=
  (if 0 ≤ p then 1 else -1) * (if realPart then 1 else Complex.I)

theorem schurSignedAxis_unit (t : Bool) (p : ℝ) :
    star (schurSignedAxis t p) * schurSignedAxis t p = 1 := by
  unfold schurSignedAxis
  by_cases hp : 0 ≤ p <;> cases t <;> simp [hp, Complex.I_mul_I]

theorem schurSignedAxis_coe (t : Bool) (p : ℝ) :
    ((|p| : ℝ) : ℂ) * schurSignedAxis t p = (p : ℂ) * (if t then 1 else Complex.I) := by
  unfold schurSignedAxis
  by_cases hp : 0 ≤ p
  · simp [hp, abs_of_nonneg hp]
  · simp [hp, abs_of_neg (lt_of_not_ge hp)]

omit [Fintype I] in
theorem schur_pairDelta_decompose (a b : I) (z : ℂ) :
    |z.re| • schurPairDelta a b (schurSignedAxis true z.re) +
      |z.im| • schurPairDelta a b (schurSignedAxis false z.im) = schurPairDelta a b z := by
  funext ij
  have hh : ((|z.re| : ℝ) : ℂ) * schurSignedAxis true z.re +
      ((|z.im| : ℝ) : ℂ) * schurSignedAxis false z.im = z := by
    rw [schurSignedAxis_coe,schurSignedAxis_coe]
    simp
  have hstar := congrArg (star : ℂ → ℂ) hh
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal] at hstar
  simp only [schurPairDelta,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  by_cases h₁ : ij.1 = a ∧ ij.2 = b
  · simpa only [ite_eq_left h₁] using hh
  · simp only [ite_eq_right h₁]
    by_cases h₂ : ij.1 = b ∧ ij.2 = a
    · simpa only [ite_eq_left h₂,Complex.star_def,mul_comm] using hstar
    · simp [h₂]

def schurPairIndex (I : Type) [LT I] := {p : I × I // p.1 < p.2}

noncomputable instance schurPairIndexFintype : Fintype (schurPairIndex I) := inferInstanceAs
  (Fintype {p : I × I // p.1 < p.2})

theorem schur_pair_expansion (F : I × I → ℂ)
    (hdiag : ∀ i, F (i,i) = 1) (hherm : ∀ i j, star (F (i,j)) = F (j,i)) :
    F = schurIdentity + ∑ p : schurPairIndex I, schurPairDelta p.val.1 p.val.2 (F p.val) := by
  classical
  funext ⟨i,j⟩
  simp only [Pi.add_apply, Finset.sum_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · let p : schurPairIndex I := ⟨(i,j),h⟩
    rw [Finset.sum_eq_single p]
    · simp [p,schurIdentity,schurPairDelta,h.ne]
    · intro q _ hq
      have h1 : ¬ (i = q.val.1 ∧ j = q.val.2) := by
        rintro ⟨h1,h2⟩
        exact hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      have h2 : ¬ (i = q.val.2 ∧ j = q.val.1) := by
        rintro ⟨h1,h2⟩
        have := q.property
        change q.val.1 < q.val.2 at this
        rw [← h1,← h2] at this
        exact lt_asymm this h
      simp [schurPairDelta,h1,h2]
    · simp
  · simp only [schurIdentity, hdiag, ite_true]
    rw [eq_comm, add_eq_left]
    apply Finset.sum_eq_zero
    intro q _
    have hq : q.val.1 ≠ q.val.2 := ne_of_lt q.property
    have h1 : ¬ (i = q.val.1 ∧ i = q.val.2) := fun ⟨h1,h2⟩ => hq (h1.symm.trans h2)
    have h2 : ¬ (i = q.val.2 ∧ i = q.val.1) := fun ⟨h2,h1⟩ => hq (h1.symm.trans h2)
    simp [schurPairDelta,h1,h2]
  · let p : schurPairIndex I := ⟨(j,i),h⟩
    rw [Finset.sum_eq_single p]
    · simp [p,schurIdentity,schurPairDelta,h.ne,Ne.symm h.ne,hherm]
    · intro q _ hq
      have h1 : ¬ (i = q.val.1 ∧ j = q.val.2) := by
        rintro ⟨h1,h2⟩
        have := q.property
        change q.val.1 < q.val.2 at this
        rw [← h1,← h2] at this
        exact lt_asymm this h
      have h2 : ¬ (i = q.val.2 ∧ j = q.val.1) := by
        rintro ⟨h1,h2⟩
        exact hq (Subtype.ext (Prod.ext h2.symm h1.symm))
      simp [schurPairDelta,h1,h2]
    · simp

theorem schur_cross_polytope_mem (F : I × I → ℂ)
    (hdiag : ∀ i, F (i,i) = 1) (hherm : ∀ i j, star (F (i,j)) = F (j,i))
    (hbudget : (∑ p : schurPairIndex I, (|(F p.val).re| + |(F p.val).im|)) ≤ 1) :
    F ∈ convexHull ℝ (schurTracialGenerators I) := by
  classical
  let L := Option (schurPairIndex I × Bool)
  let value (p : schurPairIndex I) (t : Bool) : ℝ :=
    if t then (F p.val).re else (F p.val).im
  let mass (p : schurPairIndex I × Bool) := |value p.1 p.2|
  let V (p : schurPairIndex I × Bool) := schurPairDelta p.1.val.1 p.1.val.2
    (schurSignedAxis p.2 (value p.1 p.2))
  let w : L → ℝ := fun o => o.elim (1 - ∑ p, mass p) mass
  let v : L → (I × I → ℂ) := fun o => schurIdentity + o.elim 0 V
  have hm : (∑ p, mass p) ≤ 1 := by
    simpa [mass,value,Fintype.sum_prod_type,Fintype.sum_bool] using hbudget
  have hs : ∑ o, w o = 1 := by
    change (∑ o : Option (schurPairIndex I × Bool), w o) = 1
    rw [Fintype.sum_option]
    simp [w]
  have hcomb : (∑ o, w o • v o) = F := by
    have hv (o : L) : v o = schurIdentity + o.elim 0 V := rfl
    simp_rw [hv,smul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hs,one_smul]
    rw [Fintype.sum_option]
    simp only [Option.elim,smul_zero,zero_add]
    change schurIdentity + (∑ p, mass p • V p) = F
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hp (p : schurPairIndex I) :
        mass (p,true) • V (p,true) + mass (p,false) • V (p,false) =
          schurPairDelta p.val.1 p.val.2 (F p.val) := by
      simpa [mass,V,value] using schur_pairDelta_decompose p.val.1 p.val.2 (F p.val)
    simp_rw [hp]
    exact (schur_pair_expansion F hdiag hherm).symm
  rw [← hcomb]
  refine (convex_convexHull ℝ _).sum_mem ?_ hs ?_
  · intro o _
    cases o with
    | none => exact sub_nonneg.mpr hm
    | some p => exact abs_nonneg _
  · intro o _
    apply subset_convexHull ℝ _
    cases o with
    | none => simpa [v] using (schur_identity_generator (I := I))
    | some p => exact schur_pair_generator _ _ (ne_of_lt p.1.property) _ (schurSignedAxis_unit _ _)

/-- A concrete rational-radius ball in the Hermitian, unit-diagonal affine
space. The stated radius deliberately leaves slack for a rational mesh. -/
theorem schur_correlation_inner_radius (F : I × I → ℂ)
    (hdiag : ∀ i, F (i,i) = 1) (hherm : ∀ i j, star (F (i,j)) = F (j,i))
    (hball : ‖F - schurIdentity‖ ≤ 1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)) :
    F ∈ convexHull ℝ (schurTracialGenerators I) := by
  apply schur_cross_polytope_mem F hdiag hherm
  let r := 1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)
  have hb (p : schurPairIndex I) : ‖F p.val‖ ≤ r := by
    have hp := norm_le_pi_norm (F - schurIdentity) p.val
    exact (by simpa [schurIdentity,ne_of_lt p.property] using hp : ‖F p.val‖ ≤ ‖F - schurIdentity‖).trans hball
  calc
    _ ≤ ∑ _ : schurPairIndex I, (2 * r) := Finset.sum_le_sum (fun p _ => by
      linarith [(Complex.abs_re_le_norm (F p.val)).trans (hb p),
        (Complex.abs_im_le_norm (F p.val)).trans (hb p)])
    _ ≤ 1 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [r]
      have hpos : 0 < 2 * (Fintype.card (schurPairIndex I) : ℝ) + 1 := by positivity
      rw [← mul_assoc, mul_comm (Fintype.card (schurPairIndex I) : ℝ) 2,
        mul_one_div,div_le_iff₀ hpos]
      linarith

#print axioms Vienna46.schur_correlation_inner_radius
#print axioms Vienna46.schur_pairDelta_decompose
#print axioms Vienna46.schur_pair_expansion
end Vienna46

