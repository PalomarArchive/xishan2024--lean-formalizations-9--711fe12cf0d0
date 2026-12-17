module
public import Vienna46.SchurInteriorRadius
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I]

def schurMatrix : (I × I → ℂ) →ₗ[ℝ] Matrix I I ℂ where
  toFun F i j := F (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LinearOrder I] in
theorem schurGenerator_posSemidef (F : I × I → ℂ) (hf : F ∈ schurTracialGenerators I) :
    (schurMatrix F).PosSemidef := by
  classical
  obtain ⟨d,hd,U,hU,hF⟩ := hf
  let B : Matrix (Fin d × Fin d) I ℂ := fun ab i => U i ab.2 ab.1
  have he : schurMatrix F = ((d : ℝ)⁻¹) • (Bᴴ * B) := by
    ext i j
    change F (i,j) = _
    rw [hF,schurBlockCorrelation,Matrix.smul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
    have hB (x y : Fin d) : Bᴴ i (x,y) = star (U i y x) := rfl
    simp only [hB, B, Fintype.card_fin, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv,mul_comm]
  rw [he]
  exact (Matrix.posSemidef_conjTranspose_mul_self B).smul (by positivity)

omit [LinearOrder I] in
theorem schurConvex_posSemidef (F : I × I → ℂ)
    (hf : F ∈ convexHull ℝ (schurTracialGenerators I)) : (schurMatrix F).PosSemidef := by
  apply convexHull_min (fun f hf => schurGenerator_posSemidef f hf) ?_ hf
  intro x hx y hy a b ha hb _
  change (schurMatrix (a • x + b • y)).PosSemidef
  rw [map_add,map_smul,map_smul]
  exact (Matrix.PosSemidef.smul hx ha).add (Matrix.PosSemidef.smul hy hb)

omit [Fintype I] in
theorem schurIdentity_matrix : schurMatrix (schurIdentity : I × I → ℂ) = 1 := by
  ext i j
  exact Matrix.one_apply.symm

theorem schur_inward_PD_of_convex (F : I × I → ℂ)
    (hF : F ∈ convexHull ℝ (schurTracialGenerators I))
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (schurMatrix ((1-δ) • F + δ • schurIdentity)).PosDef := by
  rw [map_add,map_smul,map_smul,schurIdentity_matrix,add_comm]
  exact (Matrix.PosDef.one.smul hδ).add_posSemidef ((schurConvex_posSemidef F hF).smul (sub_nonneg.mpr hδ'))

omit [Fintype I] [LinearOrder I] in
theorem schurConvex_diag (F : I × I → ℂ)
    (hF : F ∈ convexHull ℝ (schurTracialGenerators I)) (i : I) : F (i,i) = 1 := by
  have hS : schurTracialGenerators I ⊆ {G | G (i,i) = 1} := by
    intro G hg
    obtain ⟨d,hd,U,hU,hG⟩ := hg
    change G (i,i) = 1
    rw [hG,schur_block_correlation_eq_trace,hU,Fintype.card_fin,Matrix.trace_one,Fintype.card_fin]
    exact div_self (by exact_mod_cast hd.ne')
  have hc : Convex ℝ ({G : I × I → ℂ | G (i,i) = 1} : Set (I × I → ℂ)) := by
    intro x hx y hy a b ha hb hab
    change x (i,i) = 1 at hx
    change y (i,i) = 1 at hy
    change (a : ℂ) * x (i,i) + (b : ℂ) * y (i,i) = 1
    rw [hx,hy,mul_one,mul_one,← Complex.ofReal_add,hab,Complex.ofReal_one]
  exact convexHull_min hS hc hF

omit [LinearOrder I] in
theorem schurConvex_herm (F : I × I → ℂ)
    (hF : F ∈ convexHull ℝ (schurTracialGenerators I)) (i j : I) :
    star (F (i,j)) = F (j,i) := by
  have hh := (schurConvex_posSemidef F hF).1
  exact congrFun (congrFun hh j) i

theorem schur_inward_mesh_point (F Q : I × I → ℂ)
    (hF : F ∈ schurCorrelationHull I)
    (hdiag : ∀ i, Q (i,i) = 1) (hherm : ∀ i j, star (Q (i,j)) = Q (j,i))
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hmesh : ‖Q - ((1-δ) • F + δ • schurIdentity)‖ ≤
      δ * (1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)) / 4) :
    Nonempty (SchurPhysicalBudget I (schurPhysicalChoi Q) 0) ∧ (schurMatrix Q).PosDef := by
  classical
  let r := 1 / (2 * (Fintype.card (schurPairIndex I) : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨F',hF',ha⟩ := Metric.mem_closure_iff.mp hF (δ * r / 4) (by positivity)
  let C := (1-δ) • F' + δ • schurIdentity
  let P := schurIdentity + (2/δ) • (Q - C)
  have hb : ‖F - F'‖ ≤ δ * r / 4 := by simpa [dist_eq_norm] using ha.le
  have hB : ‖Q - C‖ ≤ δ * r / 2 := by
    have he : Q - C = (Q - ((1-δ) • F + δ • schurIdentity)) + (1-δ) • (F - F') := by
      dsimp [C]
      rw [smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hδ')]
    have hu := mul_le_of_le_one_left (norm_nonneg (F-F')) (by linarith : 1-δ ≤ 1)
    linarith
  have hPnorm : ‖P - schurIdentity‖ ≤ r := by
    dsimp only [P]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2 / δ)]
    calc
      _ ≤ (2/δ) * (δ*r/2) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by field_simp
  have hCdiag (i : I) : C (i,i) = 1 := by
    change ((1-δ : ℝ) : ℂ) * F' (i,i) + (δ : ℂ) * schurIdentity (i,i) = 1
    rw [schurConvex_diag F' hF' i]
    simp [schurIdentity]
  have hCherm (i j : I) : star (C (i,j)) = C (j,i) := by
    change star (((1-δ : ℝ) : ℂ) * F' (i,j) + (δ : ℂ) * schurIdentity (i,j)) = _
    change _ = ((1-δ : ℝ) : ℂ) * F' (j,i) + (δ : ℂ) * schurIdentity (j,i)
    have he : star (schurIdentity (i,j) : ℂ) = schurIdentity (j,i) := by
      by_cases h : i = j <;> simp [schurIdentity,h,eq_comm]
    rw [star_add,star_mul,star_mul,schurConvex_herm F' hF' i j,he]
    simp [mul_comm]
  have hP : P ∈ convexHull ℝ (schurTracialGenerators I) := by
    apply schur_correlation_inner_radius P ?_ ?_ hPnorm
    · intro i
      simp [P,schurIdentity,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,hdiag,hCdiag]
    · intro i j
      have hid : star (schurIdentity (i,j) : ℂ) = schurIdentity (j,i) := by
        by_cases h : i = j <;> simp [schurIdentity,h,eq_comm]
      simp only [P,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,star_add,Complex.real_smul,
        star_mul,star_sub,hherm,hCherm,hid]
      simp [mul_comm]
  let B := (1-δ) • F' + (δ/2) • P
  have hQ : Q = B + (δ/2) • schurIdentity := by
    dsimp [B,P,C]
    rw [smul_add,smul_smul,show δ / 2 * (2 / δ) = 1 by field_simp,one_smul]
    rw [show δ • (schurIdentity : I × I → ℂ) =
      (δ/2 : ℝ) • schurIdentity + (δ/2 : ℝ) • schurIdentity by rw [← add_smul]; congr 1; ring]
    abel
  have hmem : Q ∈ convexHull ℝ (schurTracialGenerators I) := by
    let w (i : Fin 3) : ℝ := if i = 0 then 1-δ else δ/2
    let z (i : Fin 3) := if i = 0 then F' else if i = 1 then P else schurIdentity
    have hs : ∑ i, w i = 1 := by simp [w,Fin.sum_univ_succ]; ring
    have hh : ∑ i, w i • z i = Q := by
      rw [hQ]
      simp [w,z,Fin.sum_univ_succ,B,add_assoc]
    rw [← hh]
    refine (convex_convexHull ℝ _).sum_mem ?_ hs ?_
    · intro i _
      by_cases hi : i = 0
      · simpa [w,hi] using sub_nonneg.mpr hδ'
      · simpa [w,hi] using (by positivity : 0 ≤ δ / 2)
    · intro i _
      by_cases hi : i = 0
      · simpa [z,hi] using hF'
      · by_cases hj : i = 1
        · simpa [z,hi,hj] using hP
        · simpa [z,hi,hj] using subset_convexHull ℝ _ (schur_identity_generator (I := I))
  exact ⟨schur_convex_hull_zero_work Q hmem,by
    rw [hQ,map_add,map_smul,schurIdentity_matrix,add_comm]
    apply (Matrix.PosDef.one.smul (by positivity : 0 < δ/2)).add_posSemidef
    dsimp [B]
    rw [map_add,map_smul,map_smul]
    exact ((schurConvex_posSemidef F' hF').smul (sub_nonneg.mpr hδ')).add
      ((schurConvex_posSemidef P hP).smul (by positivity : 0 ≤ δ/2))⟩

#print axioms Vienna46.schur_inward_mesh_point
#print axioms Vienna46.schur_inward_PD_of_convex
#print axioms Vienna46.schurConvex_diag
#print axioms Vienna46.schurConvex_herm
end Vienna46

