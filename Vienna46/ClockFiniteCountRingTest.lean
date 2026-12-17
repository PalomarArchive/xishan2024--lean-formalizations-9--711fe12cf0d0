module
public import Vienna46.ClockDiscreteExactGrid
public import Vienna46.ClockLeastCopySearch
public import Vienna46.ClockBinsEquivalence

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {I : Type} [Fintype I]

def ClockMatrixRealNonnegative (H : Matrix I I ℂ) : Prop :=
  (∀ i j, (H i j).re = (H j i).re ∧ (H i j).im = -(H j i).im) ∧
  (∀ u v : I → ℝ,
    let x : I → ℂ := fun i => ⟨u i,v i⟩
    let q := star x ⬝ᵥ H.mulVec x
    0 ≤ q.re ∧ 0 = q.im)

theorem clockMatrixRealNonnegative_iff (H : Matrix I I ℂ) :
    ClockMatrixRealNonnegative H ↔ H.PosSemidef := by
  rw [ClockMatrixRealNonnegative,Matrix.posSemidef_iff_dotProduct_mulVec]
  have Hherm : (∀ i j, (H i j).re = (H j i).re ∧ (H i j).im = -(H j i).im) ↔ H.IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff]
    constructor
    · intro h i j
      apply Complex.ext
      · simpa [Complex.star_def] using (h i j).1.symm
      · simpa [Complex.star_def] using (h i j).2.symm
    · intro h i j
      exact ⟨by simpa [Complex.star_def] using congrArg Complex.re (h i j).symm,
        by simpa [Complex.star_def] using congrArg Complex.im (h i j).symm⟩
  rw [Hherm]
  apply and_congr_right
  intro _
  exact ⟨fun h x => Complex.nonneg_iff.mpr (h (fun i => (x i).re) (fun i => (x i).im)),
    fun h u v => Complex.nonneg_iff.mp (h (fun i => ⟨u i,v i⟩))⟩

variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

def clockBinOutIndex (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (x : ι × A × Fin (m+2*M+1)) : ℤ :=
  P.outQuot x.2.1 x.1 + (x.2.2.val : ℤ) - M

def clockBinInIndex (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (i : ι) (k : Fin (m+1)) : ℤ :=
  P.inQuot i + (k.val : ℤ)

def clockBinExponentSupport (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (m : ℕ) :
    Finset ℤ :=
  (Finset.univ.image (clockBinOutIndex Q P m)) ∪
    (Finset.univ.image fun x : ι × Fin (m+1) => clockBinInIndex Q P m x.1 x.2)

noncomputable def clockBinLeft (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (B : ClockBins ι A M m) (t : T) (i i' : ι) (n : ℤ) : ℂ := by
  classical
  exact ∑ x : ι × A × Fin (m+2*M+1), if clockBinOutIndex Q P m x = n ∧ P.outLoc x.2.1 x.1 = t then
    B (x.2.1,x.2.2) (row i () () x.1) (row i' () () x.1) else 0

noncomputable def clockBinRight (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (t : T) (i i' : ι) (n : ℤ) : ℂ := by
  classical
  exact ∑ k : Fin (m+1), if clockBinInIndex Q P m i k = n ∧ (i=i' ∧ P.inLoc i=t) then
    (2⁻¹ ^ m : ℂ) * (m.choose k.val : ℂ) else 0

omit [Fintype T] in
theorem clockGridLHS_coeff_ring (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : Δ ≠ 0)
    (m : ℕ) (B : ClockBins ι A M m) (t : T) (i i' : ι) (n : ℤ) :
    (clockGridLHS Q P m (gramFromBins Q B) t i i').coeff n = clockBinLeft Q P m B t i i' n := by
  classical
  rw [clockGridLHS,clockSeries_sum_coeff]
  apply Finset.sum_congr rfl
  intro x _
  rw [gramFromBins_sample Q hΔ B]
  by_cases h : clockBinOutIndex Q P m x = n <;> by_cases h' : P.outLoc x.2.1 x.1 = t <;>
    simp [clockBinOutIndex] at h <;> simp [clockBinOutIndex,h,h']

omit [Fintype A] [Fintype T] in
theorem clockGridRHS_coeff_ring (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (t : T) (i i' : ι) (n : ℤ) :
    (clockGridRHS Q P m t i i').coeff n = clockBinRight Q P m t i i' n := by
  classical
  rw [clockGridRHS,clockSeries_sum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  simp only [clockBinInIndex]
  exact (ite_and ..).symm

omit [Fintype T] in
theorem clockBinEq_iff_finite_exponents (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : Δ ≠ 0)
    (m : ℕ) (B : ClockBins ι A M m) (t : T) (i i' : ι) :
    clockGridLHS Q P m (gramFromBins Q B) t i i' = clockGridRHS Q P m t i i' ↔
    ∀ n ∈ clockBinExponentSupport Q P m, clockBinLeft Q P m B t i i' n = clockBinRight Q P m t i i' n := by
  classical
  constructor
  · intro h n _
    rw [← clockGridLHS_coeff_ring Q P hΔ, ← clockGridRHS_coeff_ring,h]
  · intro h
    ext n
    rw [clockGridLHS_coeff_ring Q P hΔ, clockGridRHS_coeff_ring]
    by_cases hn : n ∈ clockBinExponentSupport Q P m
    · exact h n hn
    · have hOut (x : ι × A × Fin (m+2*M+1)) : clockBinOutIndex Q P m x ≠ n := by
        intro he
        exact hn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,he⟩))
      have hIn (k : Fin (m+1)) : clockBinInIndex Q P m i k ≠ n := by
        intro he
        exact hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,k),Finset.mem_univ _,he⟩))
      simp [clockBinLeft,clockBinRight,hOut,hIn]

def ClockFiniteCopyRingTest (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (J : Matrix (ι × ι) (ι × ι) ℂ) : Prop :=
    ∃ BR : A × Fin (m+2*M+1) → ClockRealMatrix (ClockRow ι) (ClockRow ι),
      let B := fun x => clockMatrixFromReIm (BR x)
      (∀ x, ClockMatrixRealNonnegative (B x)) ∧
      (∀ t i i' n, n ∈ clockBinExponentSupport Q P m →
        clockBinLeft Q P m B t i i' n = clockBinRight Q P m t i i' n) ∧
      (∀ x y, (∑ a, B a (row x.1 () () x.2) (row y.1 () () y.2)) = J x y)

omit [Fintype T] in
theorem plusClock_iff_finiteCopyRingTest (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (m : ℕ) (J : Matrix (ι × ι) (ι × ι) ℂ) :
    PlusClockFeasible e J m Δ ↔ ClockFiniteCopyRingTest Q P m J := by
  rw [PlusClockFeasible,plusClock_gram_iff_bins Q P hΔ J]
  constructor
  · rintro ⟨B,hP,hL,hJ⟩
    exact ⟨fun x => clockMatrixToReIm (B x),fun x => (clockMatrixRealNonnegative_iff _).mpr (hP x),
      fun t i i' => (clockBinEq_iff_finite_exponents Q P hΔ.ne' m B t i i').mp (hL t i i'),hJ⟩
  · rintro ⟨BR,hP,hL,hJ⟩
    refine ⟨fun x => clockMatrixFromReIm (BR x),fun x => (clockMatrixRealNonnegative_iff _).mp (hP x),?_,hJ⟩
    intro t i i'
    exact (clockBinEq_iff_finite_exponents Q P hΔ.ne' m _ t i i').mpr (hL t i i')

theorem leastFixedGapClock_of_ringTests (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (any : Bool) (test : ℕ → Bool)
    (hAny : any = true ↔ ClockFixedGapRingTest Q P J)
    (hEach : ∀ n, test n = true ↔ ClockFiniteCopyRingTest Q P n J) :
    let ans := leastPlusClockCopy any test fun h =>
      ((plusClock_iff_fixedGapRingTest Q P hΔ J).mpr (hAny.mp h)).imp (fun n p =>
        (hEach n).mpr ((plusClock_iff_finiteCopyRingTest Q P hΔ n J).mp p))
    (ans = none ↔ ∀ n, ¬ PlusClockFeasible e J n Δ) ∧
      ∀ n, ans = some n ↔ PlusClockFeasible e J n Δ ∧
        ∀ m < n, ¬ PlusClockFeasible e J m Δ :=
  leastPlusClockCopy_correct (fun n => PlusClockFeasible e J n Δ) any test
    (hAny.trans (plusClock_iff_fixedGapRingTest Q P hΔ J).symm)
    (fun n => (hEach n).trans (plusClock_iff_finiteCopyRingTest Q P hΔ n J).symm)

#print axioms plusClock_iff_finiteCopyRingTest
#print axioms leastFixedGapClock_of_ringTests
end Vienna46
