module
public import Vienna46.ClockPhysicalFiniteNecessity
public import Vienna46.ClockPhysicalFiniteSufficiency

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
open Polynomial
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

/-- Exact finite coefficient test at a fixed positive gap. The finite
support dimensions are bounded by the physical row dimension, the
frames are orthonormal, and the choice of copy number is eliminated. -/
theorem plusClock_iff_fixedGapFiniteCoefficientTest
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0<Δ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) :
    (∃ m S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)) ↔
      ∃ (s : A → ℕ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ),
        (∀ a, s a≤Fintype.card (ClockRow ι)) ∧ (∀ a, (W a)ᴴ*W a=1) ∧
          ClockFixedGapFiniteCoefficientTest Q P J W := by
  classical
  constructor
  · intro h
    obtain ⟨s,W,hs,hW,hTests⟩ := finitePencilEndpointTests_of_physical_plusClock Q P hΔ J h
    refine ⟨s,W,hs,hW,(clockFixedGapFiniteCoefficientTest_iff_endpointTests Q P J W).mpr ?_⟩
    simpa only [clockEndpointOrderBudget] using
      hTests (clockRealPencilDegree Q P J W) (clockRealPencilDegree_le Q P J W)
  · rintro ⟨s,W,_,_,H⟩
    exact plusClock_of_fixedGapFiniteCoefficientTest Q P hΔ J W H

#print axioms Vienna46.plusClock_iff_fixedGapFiniteCoefficientTest
end Vienna46

