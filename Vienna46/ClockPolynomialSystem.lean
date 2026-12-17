module
public import Vienna46.ClockOdds

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι A T : Type} [Fintype ι] [Fintype A]
variable {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}

abbrev BernsteinFamily (ι A : Type) (N : ℕ) :=
  A → Fin (N+1) → Matrix (ClockRow ι) (ClockRow ι) ℂ

noncomputable def bernsteinFamilyValue (N : ℕ) (B : BernsteinFamily ι A N) (a : A) (t : ℝ) :
    Matrix (ClockRow ι) (ClockRow ι) ℂ :=
  ∑ k : Fin (N+1), ((N.choose k.val : ℝ) * bernsteinMonomial N k.val t) • B a k

noncomputable def bernsteinCondition (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (N : ℕ) (B : BernsteinFamily ι A N) (τ : T) (i i' : ι) (t : ℝ) : Prop := by
  classical
  exact (∑ j, ∑ a, if P.outLoc a j = τ then
      ((t/(1-t) : ℝ) : ℂ)^(P.outQuot a j) *
        bernsteinFamilyValue N B a t (row i () () j) (row i' () () j)
      else 0) =
    if i=i' ∧ P.inLoc i=τ then
      ((t/(1-t) : ℝ) : ℂ)^(P.inQuot i) * ((t^M * (1-t)^M : ℝ) : ℂ)
    else 0

noncomputable def bernsteinFromBins (B : ClockBins ι A M m) :
    BernsteinFamily ι A (m+2*M) := fun a => gramToBernsteinCoeff m M (fun k => B (a,k))

noncomputable def binsFromBernstein (B : BernsteinFamily ι A (m+2*M)) :
    ClockBins ι A M m := fun x => bernsteinCoeffToGram m M (B x.1) x.2

omit [Fintype ι] [Fintype A] in
theorem bernsteinFromBins_inv (B : BernsteinFamily ι A (m+2*M)) :
    bernsteinFromBins (binsFromBernstein B) = B := by
  funext a
  exact gramToBernsteinCoeff_roundtrip m M (B a)

omit [Fintype ι] [Fintype A] in
theorem binsFromBernstein_inv (B : ClockBins ι A M m) :
    binsFromBernstein (bernsteinFromBins B) = B := by
  funext x
  exact congrFun (bernsteinCoeffToGram_roundtrip m M (fun k => B (x.1,k))) x.2

omit [Fintype ι] in
theorem bernsteinFromBins_value (Q : ClockGrid e Δ A M) (hΔ : Δ ≠ 0)
    (B : ClockBins ι A M m) (a : A) (t : ℝ) :
    bernsteinFamilyValue (m+2*M) (bernsteinFromBins B) a t =
      clockBernstein m M (fun k => gramFromBins Q B (gridEnergy Q a k)) t := by
  have H : (fun k : Fin (m+2*M+1) => gramFromBins Q B (gridEnergy Q a k)) =
      fun k => B (a,k) := by
    funext k
    exact gramFromBins_sample Q hΔ B (a,k)
  rw [H, clockBernstein_eq_normalized]
  rfl

theorem bernsteinFromBins_condition (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : Δ ≠ 0)
    (B : ClockBins ι A M m) (τ : T) (i i' : ι) (t : ℝ) :
    bernsteinCondition Q P (m+2*M) (bernsteinFromBins B) τ i i' t ↔
      clockOddsEquation Q P m (gramFromBins Q B) τ i i' t := by
  unfold bernsteinCondition clockOddsEquation
  simp_rw [bernsteinFromBins_value Q hΔ]

omit [Fintype ι] [Fintype A] in
theorem bernsteinFromBins_half (B : ClockBins ι A M m) (a : A) :
    bernsteinFamilyValue (m+2*M) (bernsteinFromBins B) a (1/2) =
      ((1 / (4^M) : ℝ) : ℂ) • ∑ k : Fin (m+2*M+1), B (a,k) := by
  rw [← clockBernstein_half]
  exact (clockBernstein_eq_normalized m M (fun k => B (a,k)) _).symm

omit [Fintype ι] in
theorem bernsteinFromBins_choi (B : ClockBins ι A M m)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    (∀ x y, (∑ a, bernsteinFamilyValue (m+2*M) (bernsteinFromBins B) a (1/2)
        (row x.1 () () x.2) (row y.1 () () y.2)) = ((1/(4^M) : ℝ) : ℂ) * J x y) ↔
    (∀ x y, (∑ a, B a (row x.1 () () x.2) (row y.1 () () y.2)) = J x y) := by
  have hc : (((1/(4^M) : ℝ) : ℂ)) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  simp_rw [bernsteinFromBins_half, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ← Finset.mul_sum, (mul_right_injective₀ hc).eq_iff]
  constructor <;> intro H x y <;> simpa only [Fintype.sum_prod_type] using H x y

/-- This lemma gives the Gram–Bernstein correspondence at a fixed copy count.
The finite feasibility criterion for a fixed positive gap, without fixing the copy count,
is proved separately. -/
theorem plusClock_gram_iff_bernstein (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    (∃ S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)) ↔
    (∃ B : BernsteinFamily ι A (m+2*M),
      (∀ a k, (B a k).PosSemidef) ∧
      (∀ τ i i' t, 0 < t → t < 1 → bernsteinCondition Q P (m+2*M) B τ i i' t) ∧
      (∀ x y, (∑ a, bernsteinFamilyValue (m+2*M) B a (1/2)
        (row x.1 () () x.2) (row y.1 () () y.2)) = ((1/(4^M) : ℝ) : ℂ) * J x y)) := by
  rw [plusClock_gram_iff_bins Q P hΔ]
  constructor
  · rintro ⟨B, hPos, hEq, hChoi⟩
    refine ⟨bernsteinFromBins B, fun a k => (gramToBernsteinCoeff_posSemidef_iff
      m M (fun k => B (a,k)) k).2 (hPos (a,k)), ?_, (bernsteinFromBins_choi B J).2 hChoi⟩
    intro τ i i' t ht ht₁
    exact (bernsteinFromBins_condition Q P hΔ.ne' B τ i i' t).2
      ((clockOdds_iff_series Q P m (gramFromBins Q B) hΔ τ i i').2 (hEq τ i i') t ht ht₁)
  · rintro ⟨B,hPos,hEq,hChoi⟩
    let G := binsFromBernstein B
    have H : bernsteinFromBins G = B := bernsteinFromBins_inv B
    rw [← H] at hPos hEq hChoi
    refine ⟨G, ?_, ?_, (bernsteinFromBins_choi G J).1 hChoi⟩
    · rintro ⟨a,k⟩
      exact (gramToBernsteinCoeff_posSemidef_iff m M (fun j => G (a,j)) k).1 (hPos a k)
    · intro τ i i'
      apply (clockOdds_iff_series Q P m (gramFromBins Q G) hΔ τ i i').1
      intro t ht ht₁
      exact (bernsteinFromBins_condition Q P hΔ.ne' G τ i i' t).1
        (hEq τ i i' t ht ht₁)


/-- Eliminating the copy count gives a single fixed functional system with
a PSD Bernstein expansion of some degree at least 2M. -/
theorem exists_plusClock_iff_some_bernstein (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (hΔ : 0 < Δ) (J : Matrix (ι × ι) (ι × ι) ℂ) :
    (∃ m S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)) ↔
    (∃ N, 2*M ≤ N ∧ ∃ B : BernsteinFamily ι A N,
      (∀ a k, (B a k).PosSemidef) ∧
      (∀ τ i i' t, 0 < t → t < 1 → bernsteinCondition Q P N B τ i i' t) ∧
      (∀ x y, (∑ a, bernsteinFamilyValue N B a (1/2)
        (row x.1 () () x.2) (row y.1 () () y.2)) = ((1/(4^M) : ℝ) : ℂ) * J x y)) := by
  constructor
  · rintro ⟨m,S,dim,G⟩
    exact ⟨m+2*M,by omega,(plusClock_gram_iff_bernstein (m := m) Q P hΔ J).1 ⟨S,dim,G⟩⟩
  · rintro ⟨N,hN,H⟩
    have he : N - 2*M + 2*M = N := by omega
    refine ⟨N-2*M, (plusClock_gram_iff_bernstein Q P hΔ J).2 ?_⟩
    rwa [he]

#print axioms Vienna46.exists_plusClock_iff_some_bernstein
#print axioms Vienna46.plusClock_gram_iff_bernstein
end Vienna46

