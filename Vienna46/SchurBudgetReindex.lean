module
public import Vienna46.SchurRationalOuterCover

@[expose] public section
namespace Vienna46
open scoped Matrix
variable {I J : Type} [Fintype I] [Fintype J]

theorem schurBudget_reindex (e : J ≃ I) (F : I × I → ℂ) (w : ℝ)
    (h : Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w)) :
    Nonempty (SchurPhysicalBudget J (schurPhysicalChoi (fun x => F (e x.1,e x.2))) w) := by
  classical
  obtain ⟨B⟩ := h
  let d : GramData J Unit B.Occupied :=
    ⟨fun j => B.data.systemEnergy (e j), B.data.auxiliaryEnergy, B.data.clockOverlap,
     B.data.clockWeight, B.data.auxiliaryWeight, schurPhysicalChoi (fun x => F (e x.1,e x.2))⟩
  suffices hc : Nonempty (GramCertificate d (physicalEnvSupport (fun _ : Unit => 0) B.energy)
      (jointEnvDim (fun _ : Unit => 0) B.energy)) by
    obtain ⟨C⟩ := hc
    exact ⟨{ Occupied := B.Occupied
             Physical := B.Physical
             data := d
             system_zero := fun j => B.system_zero (e j)
             clock_zero := B.clock_zero
             clock_weight := B.clock_weight
             target := rfl
             energy := B.energy
             occ := B.occ
             occupied_energy := B.occupied_energy
             occupied_pos := B.occupied_pos
             occupied_sum := B.occupied_sum
             work_nonneg := B.work_nonneg
             dominance := B.dominance
             certificate := C }⟩
  obtain ⟨A,_⟩ := B.certificate.exists_amplitudes
  let b : Branch J Unit B.Occupied → Branch I Unit B.Occupied := fun r => (e r.1,r.2)
  refine ⟨AmplitudeCertificate.toGram
    { amplitude := fun z r k => A.amplitude z (b r.1,e r.2) k
      offSupport := ?_
      isometry := ?_
      channel := ?_ }⟩
  · intro z hz
    ext r k
    simp [A.offSupport z hz]
  · intro g r s
    refine Eq.trans ?_ (Eq.trans (A.isometry g (b r) (b s)) ?_)
    · exact Fintype.sum_equiv e _ _ (fun j => rfl)
    simp [projectedInputGram,b,d]
  · intro x y
    refine Eq.trans (A.channel (e x.1,e x.2) (e y.1,e y.2)) ?_
    rw [B.target]
    simp [schurPhysicalChoi,d]

theorem schurBudget_reindex_iff (e : J ≃ I) (F : I × I → ℂ) (w : ℝ) :
    Nonempty (SchurPhysicalBudget J (schurPhysicalChoi (fun x => F (e x.1,e x.2))) w) ↔
    Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w) := by
  refine ⟨fun h => ?_,schurBudget_reindex e F w⟩
  simpa using schurBudget_reindex e.symm (fun x => F (e x.1,e x.2)) w h

theorem schurInfimum_reindex (e : J ≃ I) (F : I × I → ℂ) :
    schurPhysicalInfimum (fun x => F (e x.1,e x.2)) = schurPhysicalInfimum F := by
  exact congrArg sInf (Set.ext (schurBudget_reindex_iff e F))

end Vienna46
