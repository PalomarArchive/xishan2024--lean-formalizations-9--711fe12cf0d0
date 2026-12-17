module
public import Vienna46.NewtonEndpointTest
public import Vienna46.ExtremeEndpointMultiplier

@[expose] public section
namespace Vienna46
open scoped BigOperators

/-- All the distinct nonempty exposed index sets of a finite exponent list,
including its full index set. These finite sets are independent of the
strict positivity queries over the positive orthant. -/
noncomputable def endpointExposedIndexSets {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) : Finset (Finset I) := by
  classical
  exact (Finset.univ : Finset (Finset I)).filter fun F =>
    F.Nonempty ∧ ∃ L : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ,
      (∀ i, 0 ≤ L (fun d => endpointHomog (a i) d)) ∧
      ∀ i, i ∈ F ↔ L (fun d => endpointHomog (a i) d)=0

theorem endpointFacePositive_iff_finite_faces {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) (c : I → ℝ) :
    EndpointFacePositive a c ↔
      ∀ F ∈ endpointExposedIndexSets a, ∀ x : Fin n → ℝ, (∀ j, 0<x j) →
        0 < ∑ i ∈ F, c i * ∏ j, x j ^ (a i j) := by
  classical
  constructor
  · intro h F hF x hx
    obtain ⟨hF, L, hn, hL⟩ := (Finset.mem_filter.mp hF).2
    have he : F = Finset.univ.filter (fun i => L (fun d => endpointHomog (a i) d)=0) := by
      ext i
      simpa using hL i
    obtain ⟨i,hi⟩ := hF
    simpa only [he] using h L hn ⟨i, (hL i).mp hi⟩ x hx
  · intro h L hn hex x hx
    let F := Finset.univ.filter (fun i => L (fun d => endpointHomog (a i) d)=0)
    apply h F _ x hx
    obtain ⟨i,hi⟩ := hex
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, by simp [F,hi]⟩, L, hn,
      fun j => by simp [F]⟩

/-- The finite-face criterion applied to the signed physical endpoint table. -/
def EndpointNewtonFiniteTest (f : EnergyTable) : Prop :=
  f=0 ∨ ∃ n : ℕ, ∃ E : (Fin n → ℚ) →ₗ[ℚ] ℝ, Function.Injective E ∧
    ∃ a : EndpointEnergySupport f → Fin n → ℤ,
      (∀ i, E (fun j => a i j) = i.val) ∧
      ∀ F ∈ endpointExposedIndexSets a, ∀ x : Fin n → ℝ, (∀ j, 0<x j) →
        0 < ∑ i ∈ F, f.coeff i.val * ∏ j, x j ^ (a i j)

theorem endpointNewtonFiniteTest_iff_multiplier (f : EnergyTable) :
    EndpointNewtonFiniteTest f ↔
      ∃ A : RationalEnergyTable, A ≠ 0 ∧ (∀ z, ∃ b : ℕ, A.coeff z = b) ∧
        Nonneg (f*rationalCastTable A) := by
  simpa only [EndpointNewtonFiniteTest, endpointFacePositive_iff_finite_faces] using
    endpointNewton_iff_integral_multiplier f

theorem intrinsic_extreme_endpoint_attainment_iff_newton
    {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]
    (T : ThermalTarget ι κ) (a : ε → ℝ) (u : κ → ε → ℂ)
    (hu : T.clockOverlap=spectralOverlap a u) (β : ℝ) (hβ : β≠0)
    (hExt : ClockChoiExtreme T.choi) (hκ : ∀ h, 0<T.clockWeight h)
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀) :
    PhysicalBudget T a β (sInf {c | PhysicalBudget T a β c}) ↔
      EndpointNewtonFiniteTest (extremeEndpointSignedTable β (eigenbasisTable a)
        (extremeRankEnergyTable G₀.family S₀)) :=
  (intrinsic_extreme_endpoint_attainment_iff T a u hu β hβ hExt hκ S₀ dim₀ G₀).trans
    (endpointNewtonFiniteTest_iff_multiplier _).symm

#print axioms Vienna46.intrinsic_extreme_endpoint_attainment_iff_newton
end Vienna46
