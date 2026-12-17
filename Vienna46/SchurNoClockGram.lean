module
public import Vienna46.SchurEnvironmentalGram
@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace
variable {I D H : Type} [Fintype I] [Fintype D] [Fintype H]

/-- For a zero-energy, one-dimensional clock factor, the environmental
columns in each occupied energy sector have Kronecker Gram entries. -/
theorem schur_no_clock_environment_gram
    (d : GramData I Unit H) (b : D → ℝ) (occ : H ↪ D)
    (hclock : d.clockOverlap = spectralOverlap (fun _ : Unit => 0) (fun _ _ => 1))
    (hweight : d.clockWeight () = 1)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (hpos : ∀ h, 0 < d.auxiliaryWeight h)
    (A : Amplitudes I Unit H (jointEnvDim (fun _ : Unit => 0) b))
    (hc : physicalReducedChoi d (fun _ : Unit => 0) b A = d.choi)
    (hfix : ∀ i j : I, j ≠ i → d.choi (i,j) (i,j) = 0)
    (U : ∀ g, SectorSpace d (jointEnvDim (fun _ : Unit => 0) b) g ≃ₗᵢ[ℂ]
      SectorSpace d (jointEnvDim (fun _ : Unit => 0) b) g)
    (hU : ∀ g r, U g (physicalProjectedInput d (fun _ : Unit => 0) b occ (fun _ _ => 1) g r) =
      assembleOutput d (jointEnvDim (fun _ : Unit => 0) b) A g r)
    (i : I) (z : ℝ) (h h' : H) (hh : d.auxiliaryEnergy h = z) :
    amplitudeGram A z ((i,(),h),i) ((i,(),h'),i) = (by classical exact if h = h' then 1 else 0) := by
  classical
  have H' := schur_sector_environment_gram d (fun _ : Unit => 0) b occ (fun _ _ => 1) hclock hocc A
    (fun z i j h k hj => schur_sector_amplitude_supported d (fun _ : Unit => 0) b A hweight hpos hc hfix z i j h k hj)
    U hU i (d.systemEnergy i + z) h h'
  rw [add_sub_cancel_left] at H'
  rw [H',projectedInputGram,hclock,spectralOverlap]
  by_cases hhh : h = h'
  · subst h'
    simp [hh]
  · simp [hhh]

#print axioms Vienna46.schur_no_clock_environment_gram
end Vienna46

