module
public import Vienna46.ClockGrid
public import Vienna46.ClockBernstein

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]

/-- Chosen representatives for total-energy congruence classes, together
with the exact integer coordinates of every relevant term. -/
structure TotalClockGrid (e : ι → ℝ) (Δ : ℝ) {M : ℕ}
    (Q : ClockGrid e Δ A M) (T : Type) where
  rep : T → ℝ
  outLoc : A → ι → T
  outQuot : A → ι → ℤ
  inLoc : ι → T
  inQuot : ι → ℤ
  outRep : ∀ a j, Q.rep a + e j = rep (outLoc a j) + (outQuot a j : ℝ)*Δ
  inRep : ∀ i, e i = rep (inLoc i) + (inQuot i : ℝ)*Δ
  distinct : ∀ a b, (∃ n : ℤ, rep a - rep b = (n : ℝ)*Δ) → a = b

omit [Fintype ι] [Fintype A] [Fintype T] in
theorem translatedGridEnergy_iff {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : Δ ≠ 0)
    (a : A) (j : ι) (k : Fin (m+2*M+1)) (t : T) (n : ℤ) :
    gridEnergy Q a k = P.rep t + (n : ℝ)*Δ - e j ↔
      P.outLoc a j = t ∧ P.outQuot a j + (k.val : ℤ) - M = n := by
  have E := P.outRep a j
  change Q.rep a + ((k.val : ℤ)-M : ℤ)*Δ = _ ↔ _
  constructor
  · intro h
    have H : P.rep (P.outLoc a j) - P.rep t =
        ((n - (P.outQuot a j + (k.val : ℤ) - M) : ℤ) : ℝ)*Δ := by
      push_cast at h ⊢
      linear_combination h - E
    have hl := P.distinct _ _ ⟨_,H⟩
    rw [hl, sub_self] at H
    have hh := (mul_eq_zero.mp H.symm).resolve_right hΔ
    have hh' : n - (P.outQuot a j + (k.val : ℤ) - M) = 0 := by exact_mod_cast hh
    exact ⟨hl, (sub_eq_zero.mp hh').symm⟩
  · rintro ⟨hl,hq⟩
    rw [hl] at E
    have hq' : (P.outQuot a j : ℝ) + k.val - M = (n : ℝ) := by exact_mod_cast hq
    push_cast
    rw [← hq']
    linear_combination E

/-- Laurent polynomial over complex numbers, with a coefficient extraction
lemma used to prove exact equivalence rather than a heuristic transform. -/
abbrev ClockSeries := AddMonoidAlgebra ℂ ℤ

omit [Fintype ι] [Fintype A] [Fintype T] in
theorem clockSeries_sum_coeff {K : Type} [Fintype K] (idx : K → ℤ) (c : K → ℂ) (n : ℤ) :
    (∑ k, AddMonoidAlgebra.single (idx k) (c k) : ClockSeries).coeff n =
      ∑ k, if idx k = n then c k else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

noncomputable def clockGridLHS {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (m : ℕ)
    (G : GramFamily ι Unit Unit) (t : T) (i i' : ι) : ClockSeries := by
  classical
  exact ∑ x : ι × A × Fin (m+2*M+1), AddMonoidAlgebra.single
    (P.outQuot x.2.1 x.1 + x.2.2.val - M)
    (if P.outLoc x.2.1 x.1 = t then
      G (gridEnergy Q x.2.1 x.2.2) (row i () () x.1) (row i' () () x.1) else 0)

omit [Fintype T] in
theorem clockGridLHS_coeff {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : Δ ≠ 0)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (G : GramFamily ι Unit Unit)
    (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e (plusPop m Δ) J) G)
    (t : T) (n : ℤ) (i i' : ι) :
    (clockGridLHS Q P m G t i i').coeff n =
      ∑ j, G (P.rep t + (n : ℝ)*Δ - e j) (row i () () j) (row i' () () j) := by
  classical
  rw [clockGridLHS, clockSeries_sum_coeff, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [grid_gram_expand Q hΔ J G hG hiso]
  apply Finset.sum_congr rfl
  rintro ⟨a,k⟩ _
  simp only [translatedGridEnergy_iff Q P hΔ]
  by_cases ha : P.outLoc a j = t <;> by_cases hn : P.outQuot a j + (k.val : ℤ) - M = n <;>
    simp [ha,hn]


omit [Fintype ι] [Fintype A] [Fintype T] in
theorem plusPop_sum (m : ℕ) (Δ z : ℝ) (hΔ : 0 < Δ) :
    (plusPop m Δ z : ℂ) =
      ∑ k : Fin (m+1), if (k.val : ℝ)*Δ = z then (2⁻¹ ^ m : ℂ) * (m.choose k.val : ℂ) else 0 := by
  classical
  by_cases h : ∃ k : Fin (m+1), (k.val : ℝ)*Δ = z
  · obtain ⟨k,hk⟩ := h
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left hk, ← hk]
      unfold plusPop
      rw [plusClock_population m k.val Δ hΔ, Complex.ofReal_re]
      push_cast
      simp
    · intro l _ hl
      apply ite_eq_right
      intro hh
      have he := mul_right_cancel₀ hΔ.ne' (hh.trans hk.symm)
      exact hl (Fin.ext (by exact_mod_cast he))
    · simp
  · have hh : ¬∃ k : Fin (m+1), z = (k.val : ℝ)*Δ := by simpa [eq_comm] using h
    simp [plusPop, plusClock_population_zero m Δ z hh, Finset.sum_eq_zero (fun k _ =>
      ite_eq_right (fun hk => h ⟨k,hk⟩))]

omit [Fintype ι] [Fintype A] [Fintype T] in
theorem inputGridEnergy_iff {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : Δ ≠ 0)
    (i : ι) (k : Fin (m+1)) (t : T) (n : ℤ) :
    (k.val : ℝ)*Δ = P.rep t + (n : ℝ)*Δ - e i ↔
      P.inLoc i = t ∧ P.inQuot i + (k.val : ℤ) = n := by
  have E := P.inRep i
  constructor
  · intro h
    have H : P.rep (P.inLoc i) - P.rep t =
        ((n - (P.inQuot i + (k.val : ℤ)) : ℤ) : ℝ)*Δ := by
      push_cast
      linear_combination h - E
    have hl := P.distinct _ _ ⟨_,H⟩
    rw [hl, sub_self] at H
    have hh := (mul_eq_zero.mp H.symm).resolve_right hΔ
    have hh' : n - (P.inQuot i + (k.val : ℤ)) = 0 := by exact_mod_cast hh
    exact ⟨hl, (sub_eq_zero.mp hh').symm⟩
  · rintro ⟨hl,hq⟩
    rw [hl] at E
    have hq' : (P.inQuot i : ℝ) + k.val = (n : ℝ) := by exact_mod_cast hq
    rw [← hq']
    linear_combination E

noncomputable def clockGridRHS {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (m : ℕ)
    (t : T) (i i' : ι) : ClockSeries := by
  classical
  exact ∑ k : Fin (m+1), AddMonoidAlgebra.single (P.inQuot i + k.val)
    (if i=i' ∧ P.inLoc i=t then (2⁻¹ ^ m : ℂ) * (m.choose k.val : ℂ) else 0)

omit [Fintype ι] [Fintype A] [Fintype T] in
theorem clockGridRHS_coeff {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (t : T) (n : ℤ) (i i' : ι) :
    (clockGridRHS Q P m t i i').coeff n =
      projectedInputGram (oneLevelClock e (plusPop m Δ) J)
        (P.rep t + n*Δ) (i,(),()) (i',(),()) := by
  classical
  rw [clockGridRHS, clockSeries_sum_coeff]
  by_cases hi : i=i'
  · subst i'
    simp only [projectedInputGram, oneLevelClock, eq_self, true_and, sub_zero, ite_true]
    rw [plusPop_sum _ _ _ hΔ]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hl : P.inLoc i = t <;> by_cases hq : P.inQuot i + (k.val : ℤ) = n <;>
      simp [inputGridEnergy_iff Q P hΔ.ne',hl,hq]
  · simp [projectedInputGram, hi]

omit [Fintype T] in
/-- The Laurent identity is exact at every coefficient for a physical clock
Gram solution. No positivity is inferred from mere evaluations. -/
theorem clockGridLaurent_identity {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (G : GramFamily ι Unit Unit)
    (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e (plusPop m Δ) J) G)
    (t : T) (i i' : ι) :
    clockGridLHS Q P m G t i i' = clockGridRHS Q P m t i i' := by
  ext n
  rw [clockGridLHS_coeff Q P hΔ.ne' J G hG hiso, clockGridRHS_coeff Q P hΔ J]
  exact hiso (P.rep t + (n : ℝ)*Δ) (i,(),()) (i',(),())

#print axioms Vienna46.clockGridLaurent_identity
#print axioms Vienna46.clockGridLHS_coeff
end Vienna46

