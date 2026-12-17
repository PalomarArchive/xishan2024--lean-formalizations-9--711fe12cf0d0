module
public import Vienna46.SchurCoverSeparation
@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I]

noncomputable def schurPDGrid (I : Type) [Fintype I] [LinearOrder I] (N : ℕ) :
    Finset (I × I → ℂ) := by
  classical
  exact (Finset.univ.filter (fun k : SchurMeshCode I N =>
    (schurMatrix (schurMeshMatrix N k)).PosDef)).image (schurMeshMatrix N)

noncomputable def schurPhysicalInfimum (F : I × I → ℂ) : ℝ :=
  sInf {w | Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w)}

omit [LinearOrder I] in
theorem schurPhysicalInfimum_zero (F : I × I → ℂ)
    (h : Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) 0)) :
    schurPhysicalInfimum F = 0 := by
  apply le_antisymm
  · exact csInf_le ⟨0,fun _ ⟨M⟩ => M.work_nonneg⟩ h
  · exact le_csInf ⟨0,h⟩ (fun _ ⟨M⟩ => M.work_nonneg)

omit [LinearOrder I] in
theorem schurPhysicalInfimum_distance (F : I × I → ℂ)
    (he : ({w | Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w)} : Set ℝ).Nonempty) :
    Metric.infDist F (schurCorrelationHull I) ≤ 2 * (1 - Real.exp (-schurPhysicalInfimum F)) := by
  have hd := schur_physical_work_infimum_distance (schurPhysicalChoi F)
    (fun i j hn => by simp [schurPhysicalChoi,Ne.symm hn]) he
  have hF : (fun ik : I × I => schurPhysicalChoi F (ik.1,ik.1) (ik.2,ik.2)) = F := by
    funext ik
    simp [schurPhysicalChoi]
  rw [hF] at hd
  exact hd

theorem schur_work_oracle_rational_cover
    (estimate : (I × I → ℂ) → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (N : ℕ) (hN : 0 < N)
    (hmesh : 2 / (N : ℝ) ≤ δ * (1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)) / 4)
    (he : ∀ F ∈ schurPDGrid I N, |estimate F - schurPhysicalInfimum F| ≤ δ)
    (hw : ∀ F ∈ schurPDGrid I N,
      ({w | Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w)} : Set ℝ).Nonempty) :
    let cover := ⋃ y ∈ ({y | y ∈ schurPDGrid I N ∧ estimate y ≤ δ} : Set (I × I → ℂ)),
      Metric.closedBall y (3 * δ)
    schurCorrelationHull I ⊆ cover ∧
      ∀ x ∈ cover, Metric.infDist x (schurCorrelationHull I) ≤ 7 * δ := by
  apply schur_work_oracle_outer_cover _ _ _ _ _ he ?_ (fun F hf => schurPhysicalInfimum_distance F (hw F hf))
  intro x hx
  obtain ⟨k,hpd,hz,hd⟩ := schur_grid_inward_witness x hx δ hδ hδ' N hN hmesh
  refine ⟨schurMeshMatrix N k,?_,schurPhysicalInfimum_zero _ hz,hd⟩
  simp only [schurPDGrid,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨k,hpd,rfl⟩

theorem schur_attainability_oracle_rational_cover
    (yes : (I × I → ℂ) → Prop) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (N : ℕ) (hN : 0 < N)
    (hmesh : 2 / (N : ℝ) ≤ δ * (1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)) / 4)
    (he : ∀ F ∈ schurPDGrid I N, yes F ↔ Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) 0)) :
    let cover := ⋃ y ∈ ({y | y ∈ schurPDGrid I N ∧ yes y} : Set (I × I → ℂ)),
      Metric.closedBall y (3 * δ)
    schurCorrelationHull I ⊆ cover ∧
      ∀ x ∈ cover, Metric.infDist x (schurCorrelationHull I) ≤ 3 * δ := by
  apply schur_zero_oracle_outer_cover
  · intro x hx
    obtain ⟨k,hpd,hz,hd⟩ := schur_grid_inward_witness x hx δ hδ hδ' N hN hmesh
    have hg : schurMeshMatrix N k ∈ schurPDGrid I N := by
      simp only [schurPDGrid,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨k,hpd,rfl⟩
    exact ⟨_,hg,(he _ hg).mpr hz,hd⟩
  · intro F hF hyes
    have hz := (he F hF).mp hyes
    have h := schurPhysicalInfimum_distance F ⟨0,hz⟩
    rw [schurPhysicalInfimum_zero F hz] at h
    simp at h
    exact le_antisymm h Metric.infDist_nonneg

theorem schur_infimum_zero_oracle_rational_cover
    (yes : (I × I → ℂ) → Prop) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (N : ℕ) (hN : 0 < N)
    (hmesh : 2 / (N : ℝ) ≤ δ * (1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)) / 4)
    (he : ∀ F ∈ schurPDGrid I N, yes F ↔ schurPhysicalInfimum F = 0)
    (hw : ∀ F ∈ schurPDGrid I N,
      ({w | Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w)} : Set ℝ).Nonempty) :
    let cover := ⋃ y ∈ ({y | y ∈ schurPDGrid I N ∧ yes y} : Set (I × I → ℂ)),
      Metric.closedBall y (3 * δ)
    schurCorrelationHull I ⊆ cover ∧
      ∀ x ∈ cover, Metric.infDist x (schurCorrelationHull I) ≤ 3 * δ := by
  apply schur_zero_oracle_outer_cover
  · intro x hx
    obtain ⟨k,hpd,hz,hd⟩ := schur_grid_inward_witness x hx δ hδ hδ' N hN hmesh
    have hg : schurMeshMatrix N k ∈ schurPDGrid I N := by
      simp only [schurPDGrid,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨k,hpd,rfl⟩
    exact ⟨_,hg,(he _ hg).mpr (schurPhysicalInfimum_zero _ hz),hd⟩
  · intro F hF hyes
    have h := schurPhysicalInfimum_distance F (hw F hF)
    rw [(he F hF).mp hyes] at h
    simp at h
    exact le_antisymm h Metric.infDist_nonneg

#print axioms Vienna46.schur_infimum_zero_oracle_rational_cover
#print axioms Vienna46.schur_attainability_oracle_rational_cover
#print axioms Vienna46.schur_work_oracle_rational_cover
end Vienna46

