module
public import Vienna46.ClockPerCopyIndex
public import Vienna46.ClockFoundationRCFDecision

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable [DecidableEq ι] [DecidableEq A] [DecidableEq T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

def clockDecidePerCopy (G : ClockCopyGridData ι A T) (L : ClockCopyLists ι A T)
    (hL : L.Exact) (M m : ℕ) (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode) :
    Bool :=
  clockDecideClosedReal (clockCopySentenceOfLists G L hL M m dJ)

theorem clockDecidePerCopy_correct (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y)) :
    clockDecidePerCopy (.ofGrid Q P) L hL M m dJ = true ↔ ClockFiniteCopyRingTest Q P m J :=
  (clockDecideClosedReal_correct _).trans
    ((ClockRingFormula.holdsInReal_eq _ _).trans
      (clockCopySentenceOfLists_correct Q P L hL m dJ J hJ))

theorem clockDecidePerCopy_physical (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (hΔ : 0 < Δ) (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y)) :
    clockDecidePerCopy (.ofGrid Q P) L hL M m dJ = true ↔ PlusClockFeasible e J m Δ :=
  (clockDecidePerCopy_correct Q P L hL m dJ J hJ).trans
    (plusClock_iff_finiteCopyRingTest Q P hΔ m J).symm

end Vienna46
