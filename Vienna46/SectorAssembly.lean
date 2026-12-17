module
public import Vienna46.Gram
public import Vienna46.SectorUnitary

@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace

variable {ι κ η ε : Type} [Fintype ι] [Fintype ε] [Fintype η]
variable (d : GramData ι κ η) (envDim : ℝ → ℕ)

abbrev SectorIndex (g : ℝ) := Σ j : ι, Fin (envDim (g - d.systemEnergy j))
abbrev SectorSpace (g : ℝ) := EuclideanSpace ℂ (SectorIndex d envDim g)

/-- The output column at total energy g uses environment energy g-e_j. -/
noncomputable def assembleOutput (A : Amplitudes ι κ η envDim)
    (g : ℝ) (r : Branch ι κ η) : SectorSpace d envDim g :=
  WithLp.toLp 2 fun x => A (g - d.systemEnergy x.1) (r,x.1) x.2

omit [Fintype η] in
theorem assembleOutput_inner (A : Amplitudes ι κ η envDim)
    (g : ℝ) (r r' : Branch ι κ η) :
    ⟪assembleOutput d envDim A g r', assembleOutput d envDim A g r⟫_ℂ =
      ∑ j, amplitudeGram A (g - d.systemEnergy j) (r,j) (r',j) := by
  rw [PiLp.inner_apply, Fintype.sum_sigma]
  simp [assembleOutput, amplitudeGram_apply, RCLike.inner_apply]

/-- A clock/auxiliary input at energy g, represented in the product basis.
Energy projection retains only the coordinates with clock energy g-e_i-xi_h. -/
noncomputable def projectInput (a : ε → ℝ) (u : κ → ε → ℂ)
    (g : ℝ) (r : Branch ι κ η) : EuclideanSpace ℂ (ι × ε × η) := by
  classical
  exact WithLp.toLp 2 fun x =>
    if x.1 = r.1 ∧ x.2.2 = r.2.2 ∧ a x.2.1 =
      g - d.systemEnergy r.1 - d.auxiliaryEnergy r.2.2 then u r.2.1 x.2.1 else 0

theorem projectInput_inner (a : ε → ℝ) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (g : ℝ) (r r' : Branch ι κ η) :
    ⟪projectInput d a u g r', projectInput d a u g r⟫_ℂ =
      projectedInputGram d g r r' := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, projectInput]
  rw [projectedInputGram, hclock]
  by_cases hj : r.1 = r'.1
  · by_cases hh : r.2.2 = r'.2.2
    · simp [hj, hh, spectralOverlap, Fintype.sum_prod_type, ite_and, apply_ite, ite_mul]
      exact Finset.sum_congr rfl fun q _ => by split <;> simp_all
    · simp [hj, hh, Ne.symm hh, Fintype.sum_prod_type, ite_and, apply_ite, ite_mul]
  · simp [hj, Ne.symm hj, Fintype.sum_prod_type, ite_and, apply_ite, ite_mul]

/-- With the input sector represented in the same ambient sector space,
the original isometry equation gives a unitary matching the actual columns. -/
theorem assembleOutput_unitary (A : Amplitudes ι κ η envDim)
    [Fintype κ] (g : ℝ) (v : Branch ι κ η → SectorSpace d envDim g)
    (hv : ∀ r r', ⟪v r', v r⟫_ℂ = projectedInputGram d g r r')
    (hA : IsometryEquation d (amplitudeGram A)) :
    ∃ U : SectorSpace d envDim g ≃ₗᵢ[ℂ] SectorSpace d envDim g,
      ∀ r, U (v r) = assembleOutput d envDim A g r := by
  apply exists_unitary_of_gram_eq
  intro r r'
  exact (hv r' r).trans ((assembleOutput_inner d envDim A g r' r).trans (hA g r' r)).symm

/-- In a common sector representation, the isometry equations are
equivalent to existence of a sector unitary carrying the projected input
to the prescribed output. The embedding represents the choice of
coordinates for the projected input in that sector. -/
theorem sectorUnitary_iff_gram_at_energy (A : Amplitudes ι κ η envDim)
    [Fintype κ] (a : ε → ℝ) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (g : ℝ)
    (v : Branch ι κ η → SectorSpace d envDim g)
    (hv : ∀ r r', ⟪v r', v r⟫_ℂ =
      ⟪projectInput d a u g r', projectInput d a u g r⟫_ℂ) :
    (∃ U : SectorSpace d envDim g ≃ₗᵢ[ℂ] SectorSpace d envDim g,
      ∀ r, U (v r) = assembleOutput d envDim A g r) ↔
      (∀ r r', (∑ j, amplitudeGram A (g - d.systemEnergy j) (r,j) (r',j)) =
        projectedInputGram d g r r') := by
  constructor
  · rintro ⟨U, hU⟩ r r'
    rw [← assembleOutput_inner, ← hU r, ← hU r', U.inner_map_map, hv]
    exact projectInput_inner d a u hclock g r r'
  · intro hA
    apply exists_unitary_of_gram_eq
    intro r r'
    exact ((hv r' r).trans (projectInput_inner d a u hclock g r' r)).trans
      ((assembleOutput_inner d envDim A g r' r).trans (hA r' r)).symm

#print axioms Vienna46.sectorUnitary_iff_gram_at_energy
#print axioms Vienna46.projectInput_inner
#print axioms Vienna46.assembleOutput_unitary
end Vienna46
