module
public import Vienna46.ConcreteClockGrids
public import Vienna46.ClockCyclicFiniteTest

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
variable {ι : Type} [Fintype ι]

/-- The fixed-gap finite coefficient test using the canonical finite
quotient grids constructed directly from the system energies. -/
def CanonicalClockFiniteCoefficientTest (e : ι → ℝ) (J : Matrix (ι×ι) (ι×ι) ℂ) (Δ : ℝ) : Prop :=
  let Q := concreteClockGrid e Δ
  let P := concreteTotalClockGrid Q
  ∃ (s : ConcreteClockClasses e Δ → ℕ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ),
    (∀ a, s a≤Fintype.card (ClockRow ι)) ∧ (∀ a, (W a)ᴴ * W a=1) ∧
      ClockFixedGapFiniteCoefficientTest Q P J W

theorem plusClock_iff_canonicalFiniteCoefficientTest (e : ι → ℝ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (Δ : ℝ) (hΔ : 0<Δ) :
    (∃ m, PlusClockFeasible e J m Δ) ↔ CanonicalClockFiniteCoefficientTest e J Δ :=
  plusClock_iff_fixedGapFiniteCoefficientTest (concreteClockGrid e Δ) (concreteTotalClockGrid _) hΔ J

theorem plusClock_cyclic_iff_canonicalFiniteCoefficientTest (e : ι → ℝ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (b : ℝ) (hb : 0<b)
    (hgen : requiredGapGroup e J=energyLattice b) :
    (∃ m Δ, 0<Δ ∧ PlusClockFeasible e J m Δ) ↔ CanonicalClockFiniteCoefficientTest e J b :=
  plusClock_cyclic_iff_fixedGapFiniteCoefficientTest (concreteClockGrid e b) (concreteTotalClockGrid _) hb J hgen

/-- A successful test has a first feasible copy count at the fixed gap. -/
theorem plusClock_least_copy_of_canonicalFiniteCoefficientTest (e : ι → ℝ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (Δ : ℝ) (hΔ : 0<Δ)
    (h : CanonicalClockFiniteCoefficientTest e J Δ) :
    ∃ m, PlusClockFeasible e J m Δ ∧ ∀ m'<m, ¬PlusClockFeasible e J m' Δ := by
  classical
  have H := (plusClock_iff_canonicalFiniteCoefficientTest e J Δ hΔ).2 h
  exact ⟨Nat.find H,Nat.find_spec H,fun m' hm=>Nat.find_min H hm⟩

/-- In the cyclic case a successful generator test bounds the finite
search over smaller copy counts and all their candidate submultiples. -/
theorem plusClock_cyclic_optimum_of_canonicalFiniteCoefficientTest (e : ι → ℝ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (b : ℝ) (hb : 0<b)
    (hgen : requiredGapGroup e J=energyLattice b)
    (h : CanonicalClockFiniteCoefficientTest e J b) :
    ∃ (N : ℕ) (m : Fin (N+1)), (∃ k : Fin m.val, PlusClockFeasible e J m.val (b/(k.val+1:ℕ))) ∧
      (∀ m' < m.val, ∀ Δ, 0<Δ → ¬PlusClockFeasible e J m' Δ) := by
  obtain ⟨N,hN⟩ := (plusClock_iff_canonicalFiniteCoefficientTest e J b hb).2 h
  exact ⟨N,plusClock_cyclic_finite_search e J b hb hgen N hN⟩

#print axioms Vienna46.plusClock_iff_canonicalFiniteCoefficientTest
#print axioms Vienna46.plusClock_cyclic_iff_canonicalFiniteCoefficientTest
#print axioms Vienna46.plusClock_least_copy_of_canonicalFiniteCoefficientTest
#print axioms Vienna46.plusClock_cyclic_optimum_of_canonicalFiniteCoefficientTest
end Vienna46

