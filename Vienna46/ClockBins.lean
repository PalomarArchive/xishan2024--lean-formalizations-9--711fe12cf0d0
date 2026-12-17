module
public import Vienna46.ClockSeries

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}

abbrev ClockBins (ι A : Type) (M m : ℕ) :=
  A × Fin (m+2*M+1) → Matrix (ClockRow ι) (ClockRow ι) ℂ

noncomputable def gramFromBins (Q : ClockGrid e Δ A M) (B : ClockBins ι A M m) :
    GramFamily ι Unit Unit := by
  classical
  exact fun z => ∑ x, if gridEnergy Q x.1 x.2 = z then B x else 0

omit [Fintype ι] in
theorem gramFromBins_sample (Q : ClockGrid e Δ A M) (hΔ : Δ ≠ 0)
    (B : ClockBins ι A M m) (x : A × Fin (m+2*M+1)) :
    gramFromBins Q B (gridEnergy Q x.1 x.2) = B x := by
  classical
  unfold gramFromBins
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    exact ite_eq_right (fun E => hy (gridEnergy_injective Q hΔ E))
  · simp

omit [Fintype ι] [Fintype T] in
theorem gramFromBins_positive (Q : ClockGrid e Δ A M) (B : ClockBins ι A M m)
    (hB : ∀ x, (B x).PosSemidef) (z : ℝ) : (gramFromBins Q B z).PosSemidef := by
  classical
  unfold gramFromBins
  generalize (Finset.univ : Finset (A × Fin (m+2*M+1))) = S
  induction S using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    by_cases he : gridEnergy Q x.1 x.2 = z
    · rw [ite_eq_left he]
      exact (hB x).add ih
    · simpa [he] using ih

omit [Fintype T] in
theorem clockGridLHS_coeff_bins (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : Δ ≠ 0)
    (B : ClockBins ι A M m) (t : T) (n : ℤ) (i i' : ι) :
    (clockGridLHS Q P m (gramFromBins Q B) t i i').coeff n =
      ∑ j, (gramFromBins Q B) (P.rep t + (n : ℝ)*Δ - e j) (row i () () j) (row i' () () j) := by
  classical
  rw [clockGridLHS, clockSeries_sum_coeff, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  change _ = (∑ x : A × Fin (m+2*M+1),
    if gridEnergy Q x.1 x.2 = P.rep t + (n : ℝ)*Δ - e j then B x else 0)
      (row i () () j) (row i' () () j)
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨a,k⟩ _
  rw [gramFromBins_sample Q hΔ B (a,k)]
  by_cases ha : P.outLoc a j = t <;> by_cases hn : P.outQuot a j + (k.val : ℤ) - M = n <;>
    simp [translatedGridEnergy_iff Q P hΔ,ha,hn]

omit [Fintype T] in
theorem gramFromBins_isometry (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (B : ClockBins ι A M m)
    (hB : ∀ t i i', clockGridLHS Q P m (gramFromBins Q B) t i i' = clockGridRHS Q P m t i i') :
    IsometryEquation (oneLevelClock e (plusPop m Δ) J) (gramFromBins Q B) := by
  classical
  rintro g ⟨i,u,v⟩ ⟨i',u',v'⟩
  cases u; cases v; cases u'; cases v'
  by_cases hg : ∃ t : T, ∃ n : ℤ, g = P.rep t + (n : ℝ)*Δ
  · obtain ⟨t,n,rfl⟩ := hg
    have H := congrArg (fun X : ClockSeries => X.coeff n) (hB t i i')
    rw [clockGridLHS_coeff_bins Q P hΔ.ne' B, clockGridRHS_coeff Q P hΔ J] at H
    exact H
  · have H (j : ι) : ∀ x : A × Fin (m+2*M+1), gridEnergy Q x.1 x.2 ≠ g-e j := by
      rintro ⟨a,k⟩ h
      apply hg
      refine ⟨P.outLoc a j,P.outQuot a j + (k.val : ℤ)-M,?_⟩
      have he := P.outRep a j
      unfold gridEnergy at h
      push_cast at h ⊢
      linear_combination he - h
    have Hp : plusPop m Δ (g-e i) = 0 := by
      by_contra hn
      obtain ⟨k,hk⟩ := plusPop_ne_zero m Δ _ hn
      apply hg
      refine ⟨P.inLoc i,P.inQuot i+(k.val : ℤ),?_⟩
      have he := P.inRep i
      push_cast
      linear_combination hk + he
    have Hsum (j : ι) : gramFromBins Q B (g-e j) = 0 := by
      unfold gramFromBins
      exact Finset.sum_eq_zero fun x _ => ite_eq_right (H j x)
    simp [projectedInputGram, oneLevelClock, Hsum, Hp]


#print axioms Vienna46.gramFromBins_isometry
#print axioms Vienna46.gramFromBins_positive
end Vienna46

