module
public import Vienna46.ClockBoundedPhysicalDecision
public import Vienna46.ClockFiniteCountRingTest

@[expose] public section
namespace Vienna46
open scoped Matrix

def clockLeastFromSentences (any : ClockRingFormula 0) (each : ℕ → ClockRingFormula 0)
    (h : any.Holds Fin.elim0 → ∃ n, (each n).Holds Fin.elim0) : Option ℕ :=
  leastPlusClockCopy (clockDecideClosedRealFast any) (fun n => clockDecideClosedRealFast (each n))
    (fun ha => (h ((clockDecideClosedRealFast_correct any).mp ha)).imp fun n =>
      (clockDecideClosedRealFast_correct (each n)).mpr)

theorem clockLeastFromSentences_fixedGap_correct
    {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
    {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (any : ClockRingFormula 0) (each : ℕ → ClockRingFormula 0)
    (ha : any.Holds Fin.elim0 ↔ ClockFixedGapRingTest Q P J)
    (he : ∀ n, (each n).Holds Fin.elim0 ↔ ClockFiniteCopyRingTest Q P n J) :
    let ans := clockLeastFromSentences any each fun h =>
      ((plusClock_iff_fixedGapRingTest Q P hΔ J).mpr (ha.mp h)).imp fun n hn =>
        (he n).mpr ((plusClock_iff_finiteCopyRingTest Q P hΔ n J).mp hn)
    (ans = none ↔ ∀ n, ¬ PlusClockFeasible e J n Δ) ∧
      ∀ n, ans = some n ↔ PlusClockFeasible e J n Δ ∧
        ∀ m < n, ¬ PlusClockFeasible e J m Δ := by
  exact leastFixedGapClock_of_ringTests Q P hΔ J _ _
    ((clockDecideClosedRealFast_correct any).trans ha)
    (fun n => (clockDecideClosedRealFast_correct (each n)).trans (he n))

end Vienna46
