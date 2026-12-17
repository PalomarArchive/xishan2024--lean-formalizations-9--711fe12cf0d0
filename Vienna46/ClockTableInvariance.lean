module
public import Vienna46.ClockFiniteCountRingTest

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
open Polynomial

variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e e' : ι → ℝ} {Δ Δ' : ℝ} {M : ℕ}

def exactClockClearingBound (outQ : A → ι → ℤ) (inQ : ι → ℤ) : ℕ :=
  max (Finset.univ.sup fun a : A × ι => (outQ a.1 a.2).natAbs)
    (Finset.univ.sup fun i => (inQ i).natAbs)

omit [Fintype T] in
theorem clockClearingBound_table (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) :
    clockClearingBound Q P = exactClockClearingBound P.outQuot P.inQuot := rfl

/-- Only the exact quotient matrices and their target labels enter the
algebraic tests once the grids themselves have been checked. -/
def ClockTotalTablesAgree (Q : ClockGrid e Δ A M) (Q' : ClockGrid e' Δ' A M)
    (P : TotalClockGrid e Δ Q T) (P' : TotalClockGrid e' Δ' Q' T) : Prop :=
  P.outLoc = P'.outLoc ∧ P.outQuot = P'.outQuot ∧ P.inLoc = P'.inLoc ∧ P.inQuot = P'.inQuot

omit [Fintype T] in
theorem clockRealPencil_table_invariant
    (Q : ClockGrid e Δ A M) (Q' : ClockGrid e' Δ' A M)
    (P : TotalClockGrid e Δ Q T) (P' : TotalClockGrid e' Δ' Q' T)
    (h : ClockTotalTablesAgree Q Q' P P')
    (J : Matrix (ι×ι) (ι×ι) ℂ) {s : A → ℕ}
    (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) :
    clockRealPencil Q P J W = clockRealPencil Q' P' J W := by
  classical
  obtain ⟨hOL,hOQ,hIL,hIQ⟩ := h
  have hB : clockClearingBound Q P = clockClearingBound Q' P' := by
    rw [clockClearingBound_table,clockClearingBound_table,hOQ,hIQ]
  ext r k n
  simp only [clockRealPencil,Matrix.of_apply,clockPolyPart_coeff]
  apply congrArg (fun p : ℂ[X] => clockPart r.2 (p.coeff n))
  change clockPencilResidual Q P J W r.1 (Pi.single k 1) =
    clockPencilResidual Q' P' J W r.1 (Pi.single k 1)
  rcases r.1 with ⟨t,i,j⟩ | ⟨x,y⟩
  · simp [clockPencilResidual,clockClearedLHS,clockClearedRHS,hB,hOL,hOQ,hIL,hIQ]
  · rfl

omit [Fintype T] in
theorem clockFixedGapRingTest_table_invariant
    (Q : ClockGrid e Δ A M) (Q' : ClockGrid e' Δ' A M)
    (P : TotalClockGrid e Δ Q T) (P' : TotalClockGrid e' Δ' Q' T)
    (h : ClockTotalTablesAgree Q Q' P P')
    (J : Matrix (ι×ι) (ι×ι) ℂ) :
    ClockFixedGapRingTest Q P J ↔ ClockFixedGapRingTest Q' P' J := by
  classical
  have hD : clockUniformPencilDegree Q P = clockUniformPencilDegree Q' P' := by
    simp [clockUniformPencilDegree,clockClearingBound_table,h.2.1,h.2.2.2]
  simp only [ClockFixedGapRingTest,hD,clockRealPencil_table_invariant Q Q' P P' h]

omit [Fintype T] in
theorem clockFiniteCopyRingTest_table_invariant
    (Q : ClockGrid e Δ A M) (Q' : ClockGrid e' Δ' A M)
    (P : TotalClockGrid e Δ Q T) (P' : TotalClockGrid e' Δ' Q' T)
    (h : ClockTotalTablesAgree Q Q' P P') (m : ℕ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) :
    ClockFiniteCopyRingTest Q P m J ↔ ClockFiniteCopyRingTest Q' P' m J := by
  classical
  obtain ⟨hOL,hOQ,hIL,hIQ⟩ := h
  have hOut : clockBinOutIndex Q P m = clockBinOutIndex Q' P' m := by
    funext x
    simp only [clockBinOutIndex,hOQ]
  simp only [ClockFiniteCopyRingTest,clockBinExponentSupport,clockBinLeft,clockBinRight,
    hOut,clockBinInIndex,clockBinOutIndex,hOL,hOQ,hIL,hIQ]
  rfl

#print axioms clockFixedGapRingTest_table_invariant
#print axioms clockFiniteCopyRingTest_table_invariant
end Vienna46
