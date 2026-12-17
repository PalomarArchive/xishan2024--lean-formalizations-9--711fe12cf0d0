module
public import Vienna46.LayeredCapacity

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η L : Type}
  [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η] [Fintype L]
variable {w : η → ℝ} {θ : ℝ}

noncomputable def gramRankPartition (β : ℝ) (G : GramFamily ι κ η) (S : Finset ℝ) : ℝ :=
  ∑ z ∈ S, (G z).rank * Real.exp (-β * z)

theorem layer_rankPartition_bound (β : ℝ) (hβ : β ≠ 0)
    (C : ThermalLayers (L := L) w θ) (G : GramFamily ι κ η) (S : Finset ℝ)
    (hG : ∀ z, (G z).PosSemidef) (hS : ∀ z ∉ S, G z = 0) :
    gramRankPartition β (layeredGram G β C) (layeredSupport β C S) ≤
      θ * gramRankPartition β G S := by
  classical
  unfold gramRankPartition
  calc
    _ ≤ ∑ z ∈ layeredSupport β C S, ∑ l,
        ((G (z-thermalLayerShift β C l)).rank : ℝ) * Real.exp (-β*z) := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast layeredGram_rank G β C hG z) (Real.exp_nonneg _)
    _ = _ := by
      rw [Finset.sum_comm]
      have H (l : L) :
          (∑ z ∈ layeredSupport β C S,
            ((G (z-thermalLayerShift β C l)).rank : ℝ) * Real.exp (-β*z)) =
          C.increment l * ∑ z ∈ S, ((G z).rank : ℝ) * Real.exp (-β*z) := by
        calc
          _ = ∑ z ∈ S.image (fun z => z + thermalLayerShift β C l),
              ((G (z-thermalLayerShift β C l)).rank : ℝ) * Real.exp (-β*z) := by
            symm
            apply Finset.sum_subset
            · intro z hz
              exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hz⟩
            · intro z _ hz
              have hh : z - thermalLayerShift β C l ∉ S :=
                fun h => hz (Finset.mem_image.mpr ⟨_,h,sub_add_cancel _ _⟩)
              simp [hS _ hh]
          _ = _ := by
            rw [Finset.sum_image (by intro x _ y _ he; linarith), Finset.mul_sum]
            simp only [add_sub_cancel_right, mul_add, Real.exp_add, exp_thermalLayerShift β hβ]
            exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [H]
      rw [← Finset.sum_mul, C.mass]


theorem physicalEnvDim_partition {ε D : Type} [Fintype ε] [Fintype D]
    (β : ℝ) (a : ε → ℝ) (b : D → ℝ) :
    (∑ z ∈ physicalEnvSupport a b, (jointEnvDim a b z : ℝ) * Real.exp (-β*z)) =
      partition β (eigenbasisTable a) * partition β (eigenbasisTable b) := by
  classical
  rw [← partition_convolution, ← eigenbasisTable_prod, partition_eigenbasisTable]
  let F (v : Σ z : (physicalEnvSupport a b : Set ℝ), Fin (jointEnvDim a b z.val)) :=
    Real.exp (-β*v.1.val)
  have hf (x : ε × D) :
      F (physicalEnvEquiv a b x) = Real.exp (-β*(a x.1+b x.2)) := rfl
  simp_rw [← hf, Equiv.sum_comp (physicalEnvEquiv a b) F, Fintype.sum_sigma]
  simp only [F, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

omit [DecidableEq η] in
theorem physicalGram_rankPartition_bound {ε D : Type} [Fintype ε] [Fintype D]
    (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ) (β : ℝ)
    (G : GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) :
    gramRankPartition β G.family (physicalEnvSupport a b) ≤
      partition β (eigenbasisTable a) * partition β (eigenbasisTable b) := by
  rw [← physicalEnvDim_partition]
  unfold gramRankPartition
  exact Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast G.rank_le z) (Real.exp_nonneg _)

theorem physical_layer_rankPartition_bound {ε D : Type} [Fintype ε] [Fintype D]
    (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ) (β : ℝ) (hβ : β ≠ 0)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (C : ThermalLayers (L := L) (fun h => d.auxiliaryWeight h *
      Real.exp (β*d.auxiliaryEnergy h)) θ)
    (G : GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) :
    gramRankPartition β (layeredGram G.family β C) (physicalEnvSupport a (copiedAuxEnergy b β C))
      ≤ partition β (eigenbasisTable a) * (θ * partition β (eigenbasisTable b)) := by
  calc
    _ = gramRankPartition β (layeredGram G.family β C)
          (layeredSupport β C (physicalEnvSupport a b)) := by
      unfold gramRankPartition
      symm
      apply Finset.sum_subset (copiedAux_has_shifted_energy a b β C _ (by rfl))
      intro z _ hz
      simp [layeredGram_offSupport G.family β C _ G.offSupport z hz]
    _ ≤ θ * gramRankPartition β G.family (physicalEnvSupport a b) :=
      layer_rankPartition_bound β hβ C G.family _ G.positive G.offSupport
    _ ≤ θ * (partition β (eigenbasisTable a) * partition β (eigenbasisTable b)) :=
      mul_le_mul_of_nonneg_left (physicalGram_rankPartition_bound d a b β G) hθ
    _ = _ := by ring


/-- Thermalization at no increase in stationary charge and with the lower-bound
rank inequality, for the actual sorted layers. -/
theorem physical_thermalization {ε D : Type} [Fintype ε] [Fintype D] [Nonempty η] [Nonempty D]
    (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (β budget : ℝ) (hβ : β ≠ 0) (hbudget : 0 ≤ budget)
    (hp : ∀ h, 0 < d.auxiliaryWeight h) (hsum : (∑ h, d.auxiliaryWeight h) = 1)
    (hcharge : ∀ j, occupiedPopulation occ d.auxiliaryWeight j ≤ budget * gibbsPopulation β b j)
    (G : GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) :
    ∃ k, ∃ C : ThermalLayers (L := Fin k) (fun h => d.auxiliaryWeight h *
      Real.exp (β*d.auxiliaryEnergy h)) (stationaryTheta β d.auxiliaryEnergy d.auxiliaryWeight),
      let d' := layeredData d β C
      let b' := copiedAuxEnergy b β C
      Nonempty (GramCertificate d' (physicalEnvSupport a b') (jointEnvDim a b')) ∧
      partition β (eigenbasisTable d'.auxiliaryEnergy) = 1 ∧
      (∀ j, occupiedPopulation (layeredOccupied occ C) d'.auxiliaryWeight j ≤
        budget * gibbsPopulation β b' j) ∧
      gramRankPartition β (layeredGram G.family β C) (physicalEnvSupport a b') ≤
        partition β (eigenbasisTable a) * budget := by
  classical
  let τ := stationaryTheta β d.auxiliaryEnergy d.auxiliaryWeight
  have hτ : 0 ≤ τ := by
    let h : η := Classical.choice inferInstance
    exact (mul_pos (hp h) (Real.exp_pos (β*d.auxiliaryEnergy h))).le.trans
      (Finset.le_sup' (fun h => d.auxiliaryWeight h * Real.exp (β*d.auxiliaryEnergy h)) (Finset.mem_univ h))
  have hc : τ * partition β (eigenbasisTable b) ≤ budget :=
    (budget_iff_stationaryTheta β budget hbudget b occ d.auxiliaryEnergy d.auxiliaryWeight hocc).mp hcharge
  obtain ⟨k,⟨C⟩⟩ := exists_thermalLayers
    (fun h => d.auxiliaryWeight h * Real.exp (β*d.auxiliaryEnergy h))
    (fun h => mul_pos (hp h) (Real.exp_pos _))
  let d' := layeredData d β C
  let b' := copiedAuxEnergy b β C
  refine ⟨k,C,⟨layerPhysicalCertificate d a b β hβ τ C G⟩,
    refined_partition_is_one β hβ d.auxiliaryEnergy d.auxiliaryWeight τ C hsum, ?_, ?_⟩
  · intro j
    have : Nonempty (Fin k × D) := ⟨j⟩
    apply (charge_bound_iff_occupied β budget hbudget b' (layeredOccupied occ C)
      d'.auxiliaryWeight).2 _ j
    intro h
    have HE : b' (layeredOccupied occ C h) = d'.auxiliaryEnergy h :=
      layeredOccupied_energy d b occ β C hocc h
    rw [HE]
    change Real.exp (-β*d'.auxiliaryEnergy h) * Real.exp (β*d'.auxiliaryEnergy h) *
      partition β (eigenbasisTable b') ≤ budget
    rw [← Real.exp_add, show -β*d'.auxiliaryEnergy h + β*d'.auxiliaryEnergy h=0 by ring,
      Real.exp_zero, one_mul]
    exact (refined_full_partition β hβ C b).trans_le hc
  · exact (physical_layer_rankPartition_bound d a b β hβ τ hτ C G).trans
      (mul_le_mul_of_nonneg_left hc (by rw [partition_eigenbasisTable]; positivity))

#print axioms Vienna46.physical_thermalization
#print axioms Vienna46.physical_layer_rankPartition_bound
#print axioms Vienna46.layer_rankPartition_bound
end Vienna46

