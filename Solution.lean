module
public import Vienna46.SchurRationalPrograms
public import Vienna46.SchurMIPREMainTheorem
public import Vienna46.ClockMinimum
public import Vienna16.Manuscript
public import Vienna46.ManuscriptFixedClock
public import Vienna46.ClockGapClassification
public import Vienna46.ExtremeEndpointNewtonTest

@[expose] public section
open scoped Matrix ComplexOrder BigOperators Asymptotics
open Filter Topology

namespace Vienna16.Palomar
theorem copy_growth :
    (∀ (m n : ℕ) (v : State m), energy v = 1 → 0 < n →
      (n : ℝ) * Real.log (amplitudeOne v) ≤ prepCost (copies v n) ∧
        prepCost (copies v n) ≤ (n : ℝ) * prepCost v) ∧
    (∀ (m n : ℕ), prepCost (copies (zeroKet m) n) = 0) ∧
    (∀ (m n : ℕ) (a : Bits m), (a ≠ fun _ => false) → 0 < n →
      prepCost (copies (basis a) n) = Real.pi / 2) ∧
    (∀ (m : ℕ) (v : State m), energy v = 1 →
      (∃ p q : Bits m, p ≠ q ∧ v p ≠ 0 ∧ v q ≠ 0) →
      0 < Real.log (amplitudeOne v) ∧
      Real.log (amplitudeOne v) ≤ stateCopyRate v ∧ stateCopyRate v ≤ prepCost v ∧
      (fun n : ℕ => prepCost (copies v n) - (n : ℝ) * stateCopyRate v)
        =o[atTop] (fun n : ℕ => (n : ℝ))) := by
  exact Vienna16.Manuscript.growth
theorem basis_ray_copy_cost (m n : ℕ) (a : Bits m) (z : ℂ)
    (hz : ‖z‖ = 1) (hn : 0 < n) :
    prepCost (copies (fun b => z * basis a b) n) =
      if a = (fun _ => false) then 0 else Real.pi / 2 := by
  exact Vienna16.Manuscript.basis_ray_copy_cost m n a z hz hn
theorem nonbasis_growth {m : ℕ} (v : State m) (hv : energy v = 1)
    (h : ¬ ∃ (a : Bits m) (z : ℂ), ‖z‖ = 1 ∧ v = fun b => z * basis a b) :
      0 < Real.log (amplitudeOne v) ∧
      Real.log (amplitudeOne v) ≤ stateCopyRate v ∧ stateCopyRate v ≤ prepCost v ∧
      (fun n : ℕ => prepCost (copies v n) - (n : ℝ) * stateCopyRate v)
        =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  exact Vienna16.Manuscript.nonbasis_growth v hv h
theorem no_common_growth_profile (f : ℕ → ℕ → ℝ → ℝ) :
    ¬ ∀ (m : ℕ) (v : State m), energy v = 1 →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ N : ℕ, ∀ n ≥ N,
        A * f n m (prepCost v) ≤ prepCost (copies v n) ∧
        prepCost (copies v n) ≤ B * f n m (prepCost v) := by
  exact Vienna16.Manuscript.no_common_growth_profile f
theorem exact_upper_envelope (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 0 < n) :
    sSup (costsAt n c) = (n : ℝ) * c := by
  exact Vienna16.Manuscript.upper c hc n hn
theorem exact_lower_envelope (m n : ℕ) (v : State m) (hv : energy v = 1) :
    (n : ℝ) * Real.arsinh
      (min (prepCost v) |prepCost v - Real.pi / 2| / (Real.sqrt 2 * Real.pi))
      ≤ prepCost (copies v n) := by
  exact Vienna16.Manuscript.lower m n v hv
theorem fixed_cost_interval :
    (∀ c : ℝ, 0 < c → ∃ a : ℝ, a < c ∧
      (Real.pi/2 ≤ c → a = Real.log (1 + Real.exp c - Real.exp (Real.pi/2))) ∧
      ∀ x ∈ Set.Ioo a c, RatesOnLargeRegisters c x) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) (Real.pi/2), RatesOnLargeRegisters (Real.pi/2) x) ∧
    closure (ratesAtCost (Real.pi/2)) = Set.Icc 0 (Real.pi/2) := by
  exact Vienna16.Manuscript.interval
theorem fixed_register_separation :
    ∃ A B c₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < c₀ ∧ ∀ c ≥ c₀,
      (∃ φ ψ : State (Nat.ceil (c^2)), energy φ = 1 ∧ energy ψ = 1 ∧
        prepCost φ = c ∧ prepCost ψ = c ∧ c - 1 ≤ stateCopyRate φ ∧
        stateCopyRate ψ ≤ A * (Real.log c)^2) ∧
      ∀ x ∈ Set.Ioo (A * (Real.log c)^2) (c - B),
        ∃ v : State (Nat.ceil (c^2)), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x := by
  exact Vienna16.Manuscript.separation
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

section
variable {κ ε : Type} [Fintype κ] [Fintype ε] [Nonempty ε]
theorem fixed_clock_work_and_endpoints (T : ThermalTarget ι κ)
    (a : ε → ℝ) (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    (β : ℝ) (hβ : 0 < β) :
    ({c | PhysicalBudget T a β c}.Nonempty ↔ {t | ThermalRatio T a β t}.Nonempty) ∧
    ({t | ThermalRatio T a β t}.Nonempty →
      sInf {c | PhysicalBudget T a β c} = max 1 (sInf {t | ThermalRatio T a β t})) ∧
    (PhysicalBudget T a β 1 ↔
      ∃ (η : Type) (_ : Fintype η) (_ : Nonempty η) (d : GramData ι κ η)
        (G : GramFamily ι κ η) (S : Finset ℝ),
        T.matches d ∧ d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy ∧
        (∀ z, ¬ @Membership.mem ℝ (Finset ℝ) SetLike.instMembership S z → G z = 0) ∧ (∀ z, (G z).PosSemidef) ∧
        IsometryEquation d G ∧ outputChoi d S G = d.choi ∧
        ∀ z, (G z).rank ≤ jointEnvDim a d.auxiliaryEnergy z) ∧
    (∀ c, {t | ThermalRatio T a β t}.Nonempty →
      c = sInf {b | PhysicalBudget T a β b} → 1 < c →
      (PhysicalBudget T a β c ↔ ThermalSaturated T a β c)) ∧
    (∀ c, {t | ThermalRatio T a β t}.Nonempty →
      sInf {b | PhysicalBudget T a β b} < c → PhysicalBudget T a β c) := by
  exact Vienna46.Manuscript.fixed_clock_work_and_endpoints T a u hu β hβ
theorem extreme_fixed_clock_work (T : ThermalTarget ι κ)
    (a : ε → ℝ) (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    (β : ℝ) (hβ : 0 < β) (hExt : ClockChoiExtreme T.choi)
    (hκ : ∀ l, 0 < T.clockWeight l) :
    ((∃ c, PhysicalBudget T a β c) ↔
      ∃ S dim, Nonempty (GramCertificate T.unitData S dim)) ∧
    (∀ S S' dim dim' (G : GramCertificate T.unitData S dim)
      (G' : GramCertificate T.unitData S' dim'), G.family = G'.family) ∧
    (∀ S dim (G : GramCertificate T.unitData S dim),
      sInf {c | PhysicalBudget T a β c} =
        max 1 (gramRankPartition β G.family S / partition β (eigenbasisTable a))) := by
  exact Vienna46.Manuscript.extreme_fixed_clock_work T a u hu β hβ hExt hκ
end
end Vienna46.Palomar


namespace Vienna46.Palomar
theorem fixed_gap_minimum :
    ∃ solve : ∀ {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T]
      (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι), G.Valid M dJ → Option ℕ,
    ∀ {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T]
      {e : ι → ℝ} {Δ : ℝ} {M : ℕ} (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
      (hΔ : 0 < Δ) (J : Matrix (ι×ι) (ι×ι) ℂ),
      (∀ b x y, IsAlgebraic ℚ (clockRealPart b (J x y))) →
      (∃ dJ : ClockChoiCode ι, dJ.Represents J) ∧
      ∀ (dJ : ClockChoiCode ι) (hJ : dJ.Represents J),
        let ans := solve (.ofGrid Q P) M dJ ⟨e,Δ,Q,P,J,hΔ,rfl,hJ⟩
        (ans = none ↔ ∀ n, ¬ PlusClockFeasible e J n Δ) ∧
          ∀ n, ans = some n ↔ PlusClockFeasible e J n Δ ∧
            ∀ m < n, ¬ PlusClockFeasible e J m Δ := by
  refine ⟨fun G M dJ hv => clockMinimum G M dJ hv, ?_⟩
  intro ι A T _ _ _ e Δ M Q P hΔ J h
  exact fixedGap_algebraic_minimum Q P hΔ J h
end Vienna46.Palomar

namespace Vienna46.Palomar
theorem no_clock_work_approximation :
    ¬ ∃ f : RawWorkInput → Part SchurRawRat, Partrec f ∧ RationalWorkProgram f := by
  rintro ⟨f,hf,h⟩
  exact noClock_uniform_work_approximation (h.total hf)
theorem no_clock_zero_attainment :
    ¬ ∃ f : RawZeroInput → Part Bool, Partrec f ∧ RationalZeroProgram false f := by
  rintro ⟨f,hf,h⟩
  exact noClock_uniform_zero_attainment (h.total hf)
theorem no_clock_zero_infimum :
    ¬ ∃ f : RawZeroInput → Part Bool, Partrec f ∧ RationalZeroProgram true f := by
  rintro ⟨f,hf,h⟩
  exact noClock_uniform_zero_infimum (h.total hf)
end Vienna46.Palomar
