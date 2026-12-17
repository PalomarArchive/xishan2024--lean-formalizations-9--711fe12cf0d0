module
public import Vienna46.ClockFixedGapFiniteTest
public import Vienna46.ClockFiniteSearch

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {b : ℝ} {M : ℕ}

/-- For a nonzero cyclic gap group, it is enough to apply the exact
fixed-gap finite test at the positive cyclic generator. -/
theorem plusClock_cyclic_iff_fixedGapFiniteCoefficientTest
    (Q : ClockGrid e b A M) (P : TotalClockGrid e b Q T) (hb : 0<b)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (hgen : requiredGapGroup e J=energyLattice b) :
    (∃ m Δ, 0<Δ ∧ PlusClockFeasible e J m Δ) ↔
      ∃ (s : A → ℕ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ),
        (∀ a, s a≤Fintype.card (ClockRow ι)) ∧ (∀ a, (W a)ᴴ*W a=1) ∧
          ClockFixedGapFiniteCoefficientTest Q P J W :=
  (plusClock_cyclic_generator_iff e J b hb hgen).trans
    (plusClock_iff_fixedGapFiniteCoefficientTest Q P hb J)

/-- If the finite test at the generator succeeds, a globally minimal feasible copy count
among all positive gaps is attained by one of the finitely many candidate copy-count
and submultiple-gap pairs. -/
theorem plusClock_cyclic_optimum_of_fixedGapFiniteCoefficientTest {s : A → ℕ}
    (Q : ClockGrid e b A M) (P : TotalClockGrid e b Q T) (hb : 0<b)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (hgen : requiredGapGroup e J=energyLattice b)
    (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (hTest : ClockFixedGapFiniteCoefficientTest Q P J W) :
    ∃ (N : ℕ) (m : Fin (N+1)), (∃ k : Fin m.val, PlusClockFeasible e J m.val (b/(k.val+1:ℕ))) ∧
      (∀ m' < m.val, ∀ Δ, 0<Δ → ¬PlusClockFeasible e J m' Δ) := by
  obtain ⟨N,hN⟩ := plusClock_of_fixedGapFiniteCoefficientTest Q P hb J W hTest
  exact ⟨N,plusClock_cyclic_finite_search e J b hb hgen N hN⟩

#print axioms Vienna46.plusClock_cyclic_iff_fixedGapFiniteCoefficientTest
#print axioms Vienna46.plusClock_cyclic_optimum_of_fixedGapFiniteCoefficientTest
end Vienna46

