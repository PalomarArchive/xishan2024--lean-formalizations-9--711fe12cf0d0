module
public import Vienna16.RateIntervalUnconditional
public import Vienna16.AKSSortingAdapter
public import Vienna46.ClockGapClassification
public import Vienna46.ExtremeEndpointNewtonTest

@[expose] public section
open scoped Matrix ComplexOrder BigOperators

namespace Vienna16.Palomar
theorem fixed_cost_interval :
    (∀ c : ℝ, 0 < c → ∃ a : ℝ, a < c ∧
      (Real.pi/2 ≤ c → a = Real.log (1+Real.exp c-Real.exp (Real.pi/2))) ∧
      ∀ x ∈ Set.Ioo a c, RatesOnLargeRegisters c x) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) (Real.pi/2), RatesOnLargeRegisters (Real.pi/2) x) ∧
    closure (ratesAtCost (Real.pi/2)) = Set.Icc 0 (Real.pi/2) := by
  exact Vienna16.rate_interval_manuscript

theorem fixed_register_separation :
    ∀ c ≥ (20000:ℝ),
      (∃ φ ψ : State (Nat.ceil (c^2)), energy φ = 1 ∧ energy ψ = 1 ∧
        prepCost φ = c ∧ prepCost ψ = c ∧ c-1 ≤ stateCopyRate φ ∧
        stateCopyRate ψ ≤ separationRateCoefficient (aksComparatorConstant:ℝ)*(Real.log c)^2) ∧
      ∀ x, separationRateCoefficient (aksComparatorConstant:ℝ)*(Real.log c)^2 < x → x < c-2 →
        ∃ v : State (Nat.ceil (c^2)), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x := by
  exact Vienna16.fixed_register_separation

end Vienna16.Palomar

namespace Vienna46.Palomar
variable {ι : Type} [Fintype ι]

theorem fixed_gap_clock (e : ι → ℝ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (Δ : ℝ) (hΔ : 0<Δ) :
    (∃ m, PlusClockFeasible e J m Δ) ↔ CanonicalClockFiniteCoefficientTest e J Δ := by
  exact Vienna46.plusClock_iff_canonicalFiniteCoefficientTest e J Δ hΔ

theorem clock_gap_classification (e : ι → ℝ) (J : Matrix (ι×ι) (ι×ι) ℂ)
    (hJ : J.PosSemidef)
    (htr : by classical exact ∀ i i', (∑ j, J (i,j) (i',j)) = (if i=i' then 1 else 0)) :
    (∃ m Δ, 0<Δ ∧ PlusClockFeasible e J m Δ) ↔
      requiredGapGroup e J=⊥ ∨
        ∃ b>0, requiredGapGroup e J=energyLattice b ∧ CanonicalClockFiniteCoefficientTest e J b := by
  exact Vienna46.plusClock_exists_iff_gapGroup_cases e J hJ htr

theorem extreme_thermal_endpoint
    {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]
    (T : ThermalTarget ι κ) (a : ε → ℝ) (u : κ → ε → ℂ)
    (hu : T.clockOverlap=spectralOverlap a u) (β : ℝ) (hβ : β≠0)
    (hExt : ClockChoiExtreme T.choi) (hκ : ∀ h, 0<T.clockWeight h)
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀) :
    PhysicalBudget T a β (sInf {c | PhysicalBudget T a β c}) ↔
      EndpointNewtonFiniteTest (extremeEndpointSignedTable β (eigenbasisTable a)
        (extremeRankEnergyTable G₀.family S₀)) := by
  exact Vienna46.intrinsic_extreme_endpoint_attainment_iff_newton T a u hu β hβ hExt hκ S₀ dim₀ G₀

end Vienna46.Palomar

