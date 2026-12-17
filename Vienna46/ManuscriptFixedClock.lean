module
public import Vienna46.ThermalEndpoints
public import Vienna46.ChoiExtremality

@[expose] public section
namespace Vienna46
namespace Manuscript
open scoped BigOperators Matrix ComplexOrder
variable {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]

/-- The fixed-clock work and endpoint theorems in the dimensionless budget
variable c = exp (β W), preserving the nonexistence case. -/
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
        (∀ z ∉ S, G z = 0) ∧ (∀ z, (G z).PosSemidef) ∧
        IsometryEquation d G ∧ outputChoi d S G = d.choi ∧
        ∀ z, (G z).rank ≤ jointEnvDim a d.auxiliaryEnergy z) ∧
    (∀ c, {t | ThermalRatio T a β t}.Nonempty →
      c = sInf {b | PhysicalBudget T a β b} → 1 < c →
      (PhysicalBudget T a β c ↔ ThermalSaturated T a β c)) ∧
    (∀ c, {t | ThermalRatio T a β t}.Nonempty →
      sInf {b | PhysicalBudget T a β b} < c → PhysicalBudget T a β c) :=
  ⟨physicalBudget_nonempty_iff u hu hβ.ne',
    physicalBudget_infimum u hu hβ.ne', physicalBudget_one_iff T a β,
    fun _ => physical_optimal_budget_iff_saturated u hu hβ.ne',
    fun _ => physicalBudget_of_gt_infimum u hu hβ.ne'⟩

/-- Single-occupied-level feasibility, uniqueness upon Choi extremality and
the rank-partition formula, for a general fixed clock. -/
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
  refine ⟨finite_work_iff_unit_certificate T a u hu β hβ.ne', ?_, ?_⟩
  · intro S S' dim dim' G G'
    exact intrinsic_extreme_gram_unique T.unitData hExt hκ
      (fun _ => by simp [ThermalTarget.unitData]) S S' dim dim' G G'
  · exact intrinsic_extreme_work_infimum T a u hu hExt hκ β hβ.ne'

#print axioms Vienna46.Manuscript.fixed_clock_work_and_endpoints
#print axioms Vienna46.Manuscript.extreme_fixed_clock_work
end Manuscript
end Vienna46
