module
public import Vienna46.SchurInwardMesh
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I]

def SchurMeshCoord (N : ℕ) := Set.Icc (-(N : ℤ)) (N : ℤ)

instance schurMeshCoordFinite (N : ℕ) : Fintype (SchurMeshCoord N) :=
  inferInstanceAs (Fintype (Set.Icc (-(N : ℤ)) (N : ℤ)))

def schurGridValue (N : ℕ) (k : SchurMeshCoord N) : ℚ := (k.val : ℚ) / N

theorem schur_real_mesh (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ k : SchurMeshCoord N, |((schurGridValue N k : ℚ) : ℝ) - x| ≤ 1 / N := by
  let k := ⌊(N : ℝ) * x⌋
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk₁ : -(N : ℤ) ≤ k := Int.le_floor.mpr (by
    push_cast
    nlinarith [(abs_le.mp hx).1])
  have hk₂ : k ≤ (N : ℤ) := by
    have h := Int.floor_le_floor (show (N : ℝ) * x ≤ ((N : ℤ) : ℝ) by
      push_cast; nlinarith [(abs_le.mp hx).2])
    simpa only [Int.floor_intCast] using h
  refine ⟨⟨k, hk₁,hk₂⟩,?_⟩
  change |((((k : ℚ) / N : ℚ) : ℝ)) - x| ≤ 1 / (N : ℝ)
  push_cast
  have hl := Int.floor_le ((N : ℝ) * x)
  have hu := Int.lt_floor_add_one ((N : ℝ) * x)
  have h1 : (k : ℝ) / N ≤ x := (div_le_iff₀ hN').mpr (by linarith [hl])
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  rw [neg_sub,sub_le_iff_le_add, ← add_div]
  exact (le_div_iff₀ hN').mpr (by linarith [hu])

def SchurMeshCode (I : Type) [LT I] (N : ℕ) :=
  schurPairIndex I → SchurMeshCoord N × SchurMeshCoord N

instance schurMeshCodeFinite (N : ℕ) : Fintype (SchurMeshCode I N) :=
  by unfold SchurMeshCode schurPairIndex; infer_instance

noncomputable def schurMeshMatrix (N : ℕ) (k : SchurMeshCode I N) (ij : I × I) : ℂ :=
  if h : ij.1 < ij.2 then
    let (a,b) := k ⟨ij,h⟩
    (schurGridValue N a : ℂ) + (schurGridValue N b : ℂ) * Complex.I
  else if h' : ij.2 < ij.1 then
    let (a,b) := k ⟨(ij.2,ij.1),h'⟩
    star ((schurGridValue N a : ℂ) + (schurGridValue N b : ℂ) * Complex.I)
  else 1

omit [Fintype I] in
theorem schur_mesh_diag (N : ℕ) (k : SchurMeshCode I N) (i : I) :
    schurMeshMatrix N k (i,i) = 1 := by simp [schurMeshMatrix]

omit [Fintype I] in
theorem schur_mesh_herm (N : ℕ) (k : SchurMeshCode I N) (i j : I) :
    star (schurMeshMatrix N k (i,j)) = schurMeshMatrix N k (j,i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [schurMeshMatrix,h,not_lt_of_gt h]
  · simp [schurMeshMatrix]
  · simp [schurMeshMatrix,h,not_lt_of_gt h]

theorem schur_mesh_approximates (F : I × I → ℂ)
    (hdiag : ∀ i, F (i,i) = 1) (hherm : ∀ i j, star (F (i,j)) = F (j,i))
    (hF : ‖F‖ ≤ 1) (N : ℕ) (hN : 0 < N) :
    ∃ k : SchurMeshCode I N, ‖schurMeshMatrix N k - F‖ ≤ 2 / N := by
  classical
  have hA (p : schurPairIndex I) := schur_real_mesh N hN (F p.val).re
    ((Complex.abs_re_le_norm _).trans ((norm_le_pi_norm F p.val).trans hF))
  have hB (p : schurPairIndex I) := schur_real_mesh N hN (F p.val).im
    ((Complex.abs_im_le_norm _).trans ((norm_le_pi_norm F p.val).trans hF))
  choose a ha using hA
  choose b hb using hB
  let k : SchurMeshCode I N := fun p => (a p,b p)
  have hq (i j : I) (hij : i < j) : ‖schurMeshMatrix N k (i,j) - F (i,j)‖ ≤ 2 / N := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [schurMeshMatrix, dite_eq_left hij, k,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ratCast_re,Complex.ratCast_im,mul_zero,mul_one,sub_zero,zero_add,add_zero]
    have h1 := ha ⟨(i,j),hij⟩
    have h2 := hb ⟨(i,j),hij⟩
    change |(schurGridValue N (a ⟨(i,j),hij⟩) : ℝ) - (F (i,j)).re| ≤ 1 / N at h1
    change |(schurGridValue N (b ⟨(i,j),hij⟩) : ℝ) - (F (i,j)).im| ≤ 1 / N at h2
    exact (add_le_add h1 h2).trans (by ring_nf; exact le_rfl)
  refine ⟨k,(pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 2/N)).mpr ?_⟩
  rintro ⟨i,j⟩
  change ‖schurMeshMatrix N k (i,j) - F (i,j)‖ ≤ 2/N
  rcases lt_trichotomy i j with h | rfl | h
  · exact hq i j h
  · simp [schur_mesh_diag,hdiag]; positivity
  · rw [← schur_mesh_herm N k j i, ← hherm j i, ← star_sub,norm_star]
    exact hq j i h

omit [LinearOrder I] in
theorem schurHull_diag (F : I × I → ℂ) (hF : F ∈ schurCorrelationHull I) (i : I) :
    F (i,i) = 1 :=
  closure_minimal (fun G h => schurConvex_diag G h i)
    (isClosed_eq (continuous_apply (i,i)) continuous_const) hF

omit [LinearOrder I] in
theorem schurHull_herm (F : I × I → ℂ) (hF : F ∈ schurCorrelationHull I) (i j : I) :
    star (F (i,j)) = F (j,i) :=
  closure_minimal (fun G h => schurConvex_herm G h i j)
    (isClosed_eq (continuous_star.comp (continuous_apply (i,j))) (continuous_apply (j,i))) hF

theorem schur_grid_inward_witness (F : I × I → ℂ) (hF : F ∈ schurCorrelationHull I)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (N : ℕ) (hN : 0 < N)
    (hmesh : 2 / (N : ℝ) ≤ δ * (1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)) / 4) :
    ∃ k : SchurMeshCode I N,
      (schurMatrix (schurMeshMatrix N k)).PosDef ∧
      Nonempty (SchurPhysicalBudget I (schurPhysicalChoi (schurMeshMatrix N k)) 0) ∧
      dist F (schurMeshMatrix N k) ≤ 3 * δ := by
  let C := (1-δ) • F + δ • schurIdentity
  have hCdiag (i : I) : C (i,i) = 1 := by
    change ((1-δ : ℝ) : ℂ) * F (i,i) + (δ : ℂ) * schurIdentity (i,i) = 1
    rw [schurHull_diag F hF i]
    simp [schurIdentity]
  have hCherm (i j : I) : star (C (i,j)) = C (j,i) := by
    change star (((1-δ : ℝ) : ℂ) * F (i,j) + (δ : ℂ) * schurIdentity (i,j)) =
      ((1-δ : ℝ) : ℂ) * F (j,i) + (δ : ℂ) * schurIdentity (j,i)
    have he : star (schurIdentity (i,j) : ℂ) = schurIdentity (j,i) := by
      by_cases h : i = j <;> simp [schurIdentity,h,eq_comm]
    rw [star_add,star_mul,star_mul,schurHull_herm F hF i j,he]
    simp [mul_comm]
  have hId : ‖(schurIdentity : I × I → ℂ)‖ ≤ 1 :=
    schur_generator_norm_le_one _ schur_identity_generator
  have hF1 := schur_correlation_hull_norm_le_one F hF
  have hC1 : ‖C‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hδ'),Real.norm_of_nonneg hδ.le]
    have h1 := mul_le_mul_of_nonneg_left hF1 (sub_nonneg.mpr hδ')
    have h2 := mul_le_mul_of_nonneg_left hId hδ.le
    linarith
  obtain ⟨k,hk⟩ := schur_mesh_approximates C hCdiag hCherm hC1 N hN
  obtain ⟨hz,hpd⟩ := schur_inward_mesh_point F (schurMeshMatrix N k) hF
    (schur_mesh_diag N k) (schur_mesh_herm N k) δ hδ hδ' (hk.trans hmesh)
  refine ⟨k,hpd,hz,?_⟩
  have hd : dist F C ≤ 2 * δ := by
    rw [dist_eq_norm]
    change ‖F - ((1-δ) • F + δ • schurIdentity)‖ ≤ _
    rw [show F - ((1-δ) • F + δ • schurIdentity) = δ • (F - schurIdentity) by module]
    rw [norm_smul,Real.norm_of_nonneg hδ.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) hδ.le
  have hr : 1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    norm_num
  have he := mul_le_mul_of_nonneg_left hr hδ.le
  have hk' : dist C (schurMeshMatrix N k) ≤ 2/N := by
    rw [dist_comm,dist_eq_norm]
    exact hk
  have htri := dist_triangle F C (schurMeshMatrix N k)
  linarith

#print axioms Vienna46.schur_grid_inward_witness
#print axioms Vienna46.schur_mesh_approximates
end Vienna46

