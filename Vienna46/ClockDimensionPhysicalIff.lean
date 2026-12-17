module
public import Vienna46.ClockDimensionPhysical
public import Vienna46.ClockSDPPolynomialSystem

@[expose] public section
namespace Vienna46

open scoped BigOperators Matrix ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι]

/-- The bounded dimension is the spectrum's physical register size.
The finite bath/auxiliary register dimension is not bounded here. -/
def BoundedPhysicalClock (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) (r : ℕ) : Prop :=
  ∃ (κ η ε D : Type) (_ : Fintype κ) (_ : Fintype η) (_ : Fintype ε) (_ : Fintype D),
    ∃ (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ),
      d.systemEnergy = e ∧ d.choi = J ∧ Fintype.card ε ≤ r ∧
      d.clockOverlap = spectralOverlap a u ∧
      (∀ h, b (occ h) = d.auxiliaryEnergy h) ∧
      (∀ l, 0 ≤ d.clockWeight l) ∧ (∑ l, d.clockWeight l) = 1 ∧
      (∀ l, (∑ x, Complex.normSq (u l x)) = 1) ∧
      (∀ h, 0 ≤ d.auxiliaryWeight h) ∧ (∑ h, d.auxiliaryWeight h) = 1 ∧
      ∃ U : PhysicalJoint d a b ≃ₗ[ℂ] PhysicalJoint d a b,
        (∀ x, U (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
          fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • U x g) ∧
        (∀ x y : PhysicalJoint d a b,
          (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
          ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ) ∧
        physicalReducedChoi d a b (readGlobalOutput d a b occ u U.toLinearMap) = J

theorem boundedPhysicalClock_iff_sdp (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) (r : ℕ) :
    BoundedPhysicalClock e J r ↔
      ∃ A ∈ clockDimensionCandidates e r, Nonempty (FixedClockSDP e A J) := by
  classical
  constructor
  · rintro ⟨κ,η,ε,D,kI,hI,eI,dI,d,a,b,occ,u,he,hJ,hr,hc,ho,hp,hq,hu,ha,hn,U,hcom,hpres,hout⟩
    rw [← hJ] at hout
    rw [← he,← hJ]
    exact finiteClockDynamics_sdp d a b occ u r hr hc ho hp hq hu ha hn U hcom hpres hout
  · rintro ⟨A,hA,⟨F⟩⟩
    obtain ⟨q,S,dim,U,hcom,hpres,hout⟩ := F.physical
    let a : {z // z ∈ A} → ℝ := Subtype.val
    refine ⟨Unit,Unit,{z // z ∈ A},_,inferInstance,inferInstance,inferInstance,inferInstance,
      oneLevelClock e F.p J,a,extraAncillaEnergy (a q) S dim,extraAncillaOccupied S dim,
      sdpClockVector A F.p,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,U,hcom,hpres,hout⟩
    · simpa using (Finset.mem_filter.mp hA).2
    · funext z u v
      cases u; cases v
      exact (sdpClock_overlap A F.p F.pop_nonneg F.pop_support z).symm
    · intro h
      cases h
      rfl
    · intro l
      exact zero_le_one
    · simp [oneLevelClock]
    · intro l
      cases l
      exact F.clock_normalized
    · intro h
      exact zero_le_one
    · simp [oneLevelClock]

theorem boundedPhysicalClock_iff_polynomial (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) (r : ℕ) :
    BoundedPhysicalClock e J r ↔
      ∃ A ∈ clockDimensionCandidates e r, FiniteClockPolynomialFeasible e A J := by
  simp only [boundedPhysicalClock_iff_sdp, fixedClockSDP_iff_polynomial_feasible]

#print axioms boundedPhysicalClock_iff_sdp
#print axioms boundedPhysicalClock_iff_polynomial

end Vienna46
