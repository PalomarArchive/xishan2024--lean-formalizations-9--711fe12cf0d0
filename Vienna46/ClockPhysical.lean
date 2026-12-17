module
public import Vienna46.ZeroClock
public import Vienna46.ExtraAncilla
public import Vienna46.PlusPopulation

@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem zeroClock_spectralOverlap :
    (oneLevelClock (ι := ι) (fun _ => 0) zeroClockPop 0).clockOverlap =
      spectralOverlap (ε := Unit) (fun _ => 0) (fun _ _ : Unit => 1) := by
  classical
  funext z r r'
  change ((zeroClockPop z : ℝ) : ℂ) = spectralOverlap (ε := Unit) (fun _ => 0) (fun _ _ : Unit => 1) z r r'
  by_cases h : z = 0
  · simp [spectralOverlap, zeroClockPop, h]
  · simp [spectralOverlap, zeroClockPop, h, Ne.symm h]

theorem finiteZeroClockPhysical_of_covariance (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (hJ : J.PosSemidef)
    (htr : by classical exact ∀ i i', (∑ j, J (i,j) (i',j)) = (if i=i' then 1 else 0))
    (hcov : ∀ x y, e x.1 - e x.2 ≠ e y.1 - e y.2 → J x y = 0) :
    let d := oneLevelClock e zeroClockPop J
    let a : Unit → ℝ := fun _ => 0
    ∃ S dim,
      let b := extraAncillaEnergy 0 S dim
      ∃ U : PhysicalJoint d a b ≃ₗ[ℂ] PhysicalJoint d a b,
        (∀ x, U (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
          fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • U x g) ∧
        (∀ x y : PhysicalJoint d a b,
          (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
          ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ) ∧
        physicalReducedChoi d a b (readGlobalOutput d a b (extraAncillaOccupied S dim)
          (fun _ _ : Unit => 1) U.toLinearMap) = J := by
  obtain ⟨S,dim,⟨G⟩⟩ := (zeroClock_iff_bohr_covariance e J hJ htr).mpr hcov
  exact ⟨S,dim,finitePhysical_of_oneLevelGram (oneLevelClock e zeroClockPop J)
    (fun _ : Unit => 0) () (fun _ _ => 1) (zeroClock_spectralOverlap (ι := ι)) rfl G⟩

noncomputable def plusPop (m : ℕ) (Δ a : ℝ) : ℝ :=
  (spectralOverlap (plusEnergy (m := m) Δ) (plusState m) a () ()).re

theorem plusPop_ne_zero (m : ℕ) (Δ a : ℝ) (ha : plusPop m Δ a ≠ 0) :
    ∃ k : Fin (m+1), a = (k.val : ℝ) * Δ := by
  by_contra hh
  exact ha (by simp [plusPop, plusClock_population_zero m Δ a hh])

/-- If the (m,Δ) plus-clock has a Gram certificate, every nonzero Choi
coordinate has a Bohr-gap difference nΔ with |n|≤m. -/
theorem plusClock_bounded_difference (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (m : ℕ) (Δ : ℝ) {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)
    (x y : ι × ι) (hxy : J x y ≠ 0) :
    ∃ n : ℤ, |n| ≤ (m : ℤ) ∧
      (e x.1 - e x.2) - (e y.1 - e y.2) = (n : ℝ)*Δ := by
  obtain ⟨k,l,h⟩ := choi_nonzero_requires_equal_gap_indices e _ J G.family S
    G.positive G.isometry G.channel m Δ (plusPop_ne_zero m Δ) x y hxy
  refine ⟨(l.val : ℤ) - k.val, ?_, ?_⟩
  · have hk := k.isLt
    have hl := l.isLt
    rw [abs_le]
    omega
  · push_cast
    exact h

#print axioms Vienna46.finiteZeroClockPhysical_of_covariance
#print axioms Vienna46.plusClock_bounded_difference
end Vienna46

