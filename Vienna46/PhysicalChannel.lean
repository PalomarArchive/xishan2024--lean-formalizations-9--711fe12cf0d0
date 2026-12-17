module
public import Vienna46.PhysicalSector

@[expose] public section
namespace Vienna46
open scoped BigOperators

variable {ι κ η ε D : Type} [Fintype ε] [Fintype D]

noncomputable def physicalEnvSupport (a : ε → ℝ) (b : D → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun x : ε × D => a x.1 + b x.2)

noncomputable def physicalEnvEquiv (a : ε → ℝ) (b : D → ℝ) :
    ε × D ≃ Σ z : (physicalEnvSupport a b : Set ℝ), Fin (jointEnvDim a b z.val) := by
  classical
  let e₁ : ε × D ≃ Σ z : (physicalEnvSupport a b : Set ℝ),
    {x : ε × D // a x.1 + b x.2 = z.val} :=
    { toFun := fun x => ⟨⟨a x.1 + b x.2, by
        change a x.1 + b x.2 ∈ physicalEnvSupport a b
        simp only [physicalEnvSupport, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨x,rfl⟩⟩, x, rfl⟩
      invFun := fun x => x.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨z, hz⟩, ⟨x, hx⟩⟩
        change a x.1 + b x.2 = z at hx
        subst z
        rfl }
  exact e₁.trans (Equiv.sigmaCongrRight fun z => Fintype.equivFin _)

/-- State amplitudes after collecting the total-energy sectors in the
physical system-environment product basis. -/
noncomputable def physicalAmplitude (a : ε → ℝ) (b : D → ℝ)
    (A : Amplitudes ι κ η (jointEnvDim a b))
    (r : Branch ι κ η) (j : ι) (x : ε × D) : ℂ :=
  let v := physicalEnvEquiv a b x
  A v.1.val (r,j) v.2

/-- Partial trace of the outer product of two output columns. -/
noncomputable def traceOutputMatrixUnit (a : ε → ℝ) (b : D → ℝ)
    (A : Amplitudes ι κ η (jointEnvDim a b))
    (r r' : Branch ι κ η) (j j' : ι) : ℂ :=
  ∑ x, physicalAmplitude a b A r j x *
    star (physicalAmplitude a b A r' j' x)

theorem traceOutputMatrixUnit_eq_gram (a : ε → ℝ) (b : D → ℝ)
    (A : Amplitudes ι κ η (jointEnvDim a b))
    (r r' : Branch ι κ η) (j j' : ι) :
    traceOutputMatrixUnit a b A r r' j j' =
      ∑ z ∈ physicalEnvSupport a b, amplitudeGram A z (r,j) (r',j') := by
  classical
  let F (v : Σ z : (physicalEnvSupport a b : Set ℝ), Fin (jointEnvDim a b z.val)) :=
    A v.1.val (r,j) v.2 * star (A v.1.val (r',j') v.2)
  change (∑ x, F (physicalEnvEquiv a b x)) = _
  rw [Equiv.sum_comp (physicalEnvEquiv a b) F, Fintype.sum_sigma]
  rw [Finset.sum_subtype (p := fun z => z ∈ physicalEnvSupport a b)
    (F := inferInstance) (physicalEnvSupport a b) (fun _ => Iff.rfl)
    (fun z => amplitudeGram A z (r,j) (r',j'))]
  simp only [amplitudeGram_apply, F]
  apply Finset.sum_congr
  · ext z
    simp
  · intro z _
    rfl

variable [Fintype κ] [Fintype η]

/-- Clock and auxiliary populations weight the corresponding partial trace.
The two system input labels identify the input matrix unit. -/
noncomputable def physicalReducedChoi (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (A : Amplitudes ι κ η (jointEnvDim a b)) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  fun x y => ∑ l, ∑ h,
    ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
      traceOutputMatrixUnit a b A (x.1,l,h) (y.1,l,h) x.2 y.2

/-- Exact match of the manuscript's Gram-family Choi equation with the
physical partial trace, including repeated environment energies. -/
theorem physicalReducedChoi_eq_outputChoi (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (A : Amplitudes ι κ η (jointEnvDim a b)) :
    physicalReducedChoi d a b A =
      outputChoi d (physicalEnvSupport a b) (amplitudeGram A) := by
  ext x y
  change (∑ l, ∑ h, ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
      traceOutputMatrixUnit a b A (x.1,l,h) (y.1,l,h) x.2 y.2) =
    ∑ z ∈ physicalEnvSupport a b, ∑ l, ∑ h,
      ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
        amplitudeGram A z ((x.1,l,h), x.2) ((y.1,l,h), y.2)
  simp_rw [traceOutputMatrixUnit_eq_gram, Finset.mul_sum]
  conv_lhs =>
    enter [2, l]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]


omit [Fintype κ] [Fintype η] in
/-- The same resolved amplitudes are read from a sector output column at
the appropriate total energy. -/
theorem physicalAmplitude_from_sector [Fintype ι]
    (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ)
    (A : Amplitudes ι κ η (jointEnvDim a b))
    (r : Branch ι κ η) (j : ι) (x : ε × D) :
    let v := physicalEnvEquiv a b x
    let g := d.systemEnergy j + v.1.val
    let h : g - d.systemEnergy j = v.1.val := add_sub_cancel_left _ _
    assembleOutput d (jointEnvDim a b) A g r
      (⟨j, Fin.cast (congrArg (jointEnvDim a b) h.symm) v.2⟩) =
      physicalAmplitude a b A r j x := by
  dsimp only [assembleOutput, physicalAmplitude]
  generalize physicalEnvEquiv a b x = v
  have Q (w : ℝ) (hw : w = v.1.val) :
      A w (r,j) (Fin.cast (congrArg (jointEnvDim a b) hw.symm) v.2) =
        A v.1.val (r,j) v.2 := by
    subst w
    rfl
  exact Q _ (add_sub_cancel_left _ _)

/-- A feasible Gram family on the physical environment support has
energy-sector dynamics and the exact specified reduced Choi coefficients. -/
theorem physical_dynamics_and_channel_of_amplitudes [Fintype ι]
    (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D)
    (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (C : AmplitudeCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) :
    (∃ U : ∀ g, SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ]
          SectorSpace d (jointEnvDim a b) g,
      ∀ g r, U g (physicalProjectedInput d a b occ u g r) =
        assembleOutput d (jointEnvDim a b) C.amplitude g r) ∧
    physicalReducedChoi d a b C.amplitude = d.choi := by
  exact ⟨exists_physical_sector_dynamics d a b occ u hclock hocc _ C.toGram.isometry,
    (physicalReducedChoi_eq_outputChoi d a b C.amplitude).trans C.toGram.channel⟩

#print axioms Vienna46.physicalAmplitude_from_sector
#print axioms Vienna46.physical_dynamics_and_channel_of_amplitudes
#print axioms Vienna46.traceOutputMatrixUnit_eq_gram
#print axioms Vienna46.physicalReducedChoi_eq_outputChoi
end Vienna46

