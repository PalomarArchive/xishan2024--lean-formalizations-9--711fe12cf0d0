module
public import Vienna46.SchurRawOracleEndpoint

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open SchurRawGame

/-- Inputs actually sent to the work and zero-decision algorithms are
positive-definite rational correlation matrices. Their Schur channels are
completely positive, trace preserving and unital (hence Gibbs preserving
at zero system Hamiltonian), and admit finite-work implementations. -/
theorem SchurCodeGame.rawGrid_channel_valid (g : SchurCodeGame) (n : ℕ) (M : SchurRawMatrix)
    (hm : M ∈ gridLevel g.questions g.answers n) :
    let F := schurRatRealize (g.reflectRawMatrix M)
    let J := schurPhysicalChoi F
    (schurMatrix F).PosDef ∧ (∀ i, F (i,i) = 1) ∧ J.PosSemidef ∧
    (∀ i i' : g.L, (∑ j, J (i,j) (i',j)) = if i = i' then 1 else 0) ∧
    (∀ i i' : g.L, (∑ j, J (j,i) (j,i')) = if i = i' then 1 else 0) ∧
    ∃ w, Nonempty (SchurPhysicalBudget g.L J w) := by
  classical
  have hp := (g.gridLevel_match n (g.reflectRawMatrix M)).mp ⟨M,hm,rfl⟩
  have hr := schurPDGridRat_realized hp
  simp only [schurPDGrid,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at hr
  obtain ⟨k,hk,he⟩ := hr
  rw [← he]
  have hdiag := schur_mesh_diag _ k
  refine ⟨hk,hdiag,schurPhysicalChoi_posSemidef _ hk.posSemidef,
    ?_,?_,schur_finite_pure_work _ hk.posSemidef hdiag⟩
  · intro i i'
    have ht := schurPhysicalChoi_tracePreserving _ hdiag i i'
    by_cases he : i = i' <;> simpa [he] using ht
  · intro i i'
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = i'
      · subst i'; simp [schurPhysicalChoi,hdiag]
      · simp [schurPhysicalChoi,hi]
    · intro j _ hj
      simp [schurPhysicalChoi,hj]
    · simp

#print axioms Vienna46.SchurCodeGame.rawGrid_channel_valid
end Vienna46
