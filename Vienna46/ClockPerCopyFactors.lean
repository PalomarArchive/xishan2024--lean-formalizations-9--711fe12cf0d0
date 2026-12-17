module
public import Vienna46.ClockFiniteCountRingTest
public import Vienna46.ClockSDPFiniteFactors
public import Vienna46.ClockIntegerAtomSound

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

abbrev ClockCopyBox (A : Type) (M m : ℕ) := A × Fin (m+2*M+1)

abbrev ClockCopyFactorFamily (ι A : Type) [Fintype ι] (M m : ℕ) :=
  ClockCopyBox A M m → Matrix (ClockRow ι) (FactorColumn ι) ℂ

noncomputable def clockCopyFactoredBins (m : ℕ) (F : ClockCopyFactorFamily ι A M m) :
    ClockBins ι A M m := fun a => F a * (F a)ᴴ

def ClockFiniteCopyFactorTest (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (J : Matrix (ι × ι) (ι × ι) ℂ) : Prop :=
  ∃ F : ClockCopyFactorFamily ι A M m,
    let B := clockCopyFactoredBins m F
    (∀ t i i' n, n ∈ clockBinExponentSupport Q P m →
      clockBinLeft Q P m B t i i' n = clockBinRight Q P m t i i' n) ∧
    (∀ x y, (∑ a, B a (row x.1 () () x.2) (row y.1 () () y.2)) = J x y)

theorem finiteCopyRingTest_iff_factors (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (J : Matrix (ι × ι) (ι × ι) ℂ) :
    ClockFiniteCopyRingTest Q P m J ↔ ClockFiniteCopyFactorTest Q P m J := by
  classical
  constructor
  · rintro ⟨BR,hP,hL,hJ⟩
    let B : ClockBins ι A M m := fun a => clockMatrixFromReIm (BR a)
    have h (a : ClockCopyBox A M m) :
        ∃ F : Matrix (ClockRow ι) (FactorColumn ι) ℂ, F * Fᴴ = B a := by
      apply exists_gram_factor_width _ ((clockMatrixRealNonnegative_iff _).mp (hP a))
      exact Matrix.rank_le_card_width _
    choose F hF using h
    have he : clockCopyFactoredBins m F = B := funext hF
    exact ⟨F,by rw [he]; exact ⟨hL,hJ⟩⟩
  · rintro ⟨F,hL,hJ⟩
    let B := clockCopyFactoredBins m F
    refine ⟨fun a => clockMatrixToReIm (B a),fun a => (clockMatrixRealNonnegative_iff _).mpr ?_,
      hL,hJ⟩
    change (F a * (F a)ᴴ).PosSemidef
    exact Matrix.posSemidef_self_mul_conjTranspose _

#print axioms finiteCopyRingTest_iff_factors
end Vienna46
