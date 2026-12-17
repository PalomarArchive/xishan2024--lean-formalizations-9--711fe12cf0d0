module
public import Vienna46.SchurRawGrid

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder

namespace SchurCodeGame
local instance (g : SchurCodeGame) : LT g.L :=
  (schurLabelsLinearOrder (q := g.questions) (a := g.answers)).toLT

abbrev labelSize (g : SchurCodeGame) := 1 + (g.questions*g.answers+g.questions*g.answers)

theorem labelSize_card (g : SchurCodeGame) : Fintype.card g.L = g.labelSize := by
  rw [← Fintype.card_congr g.labelEquiv,Fintype.card_fin]

@[simp] theorem label_lt_iff (g : SchurCodeGame) (i j : Fin g.labelSize) :
    g.labelEquiv i < g.labelEquiv j ↔ i < j := by
  change g.labelEquiv.symm (g.labelEquiv i) < g.labelEquiv.symm (g.labelEquiv j) ↔ _
  simp

def reflectRawMatrix (g : SchurCodeGame) (M : SchurRawMatrix) (ij : g.L × g.L) :
    ℚ × ℚ :=
  M.value g.labelSize (g.labelEquiv.symm ij.1) (g.labelEquiv.symm ij.2)

private theorem readUpper_grid (g : SchurCodeGame) {N : ℕ} (k : SchurMeshCode g.L N)
    (v : List SchurRawC)
    (h : ∀ (i j : Fin g.labelSize) (h₁ : i < j),
      (v.getD (i.val*g.labelSize+j.val) SchurRawC.zero).value =
        (schurGridValue N (k ⟨(g.labelEquiv i,g.labelEquiv j),(g.label_lt_iff i j).mpr h₁⟩).1,
         schurGridValue N (k ⟨(g.labelEquiv i,g.labelEquiv j),(g.label_lt_iff i j).mpr h₁⟩).2)) :
    g.reflectRawMatrix (SchurRawMatrix.fromUpper g.labelSize v) = schurRatMesh N k := by
  funext ij
  obtain ⟨i,j⟩ := ij
  obtain ⟨i,rfl⟩ := g.labelEquiv.surjective i
  obtain ⟨j,rfl⟩ := g.labelEquiv.surjective j
  unfold reflectRawMatrix
  rw [g.labelEquiv.symm_apply_apply,g.labelEquiv.symm_apply_apply,SchurRawMatrix.codeMesh_reflect_entry]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have he := (g.label_lt_iff i j).mpr hij
    have hn : i.val ≠ j.val := fun e => hij.ne (Fin.ext e)
    simpa [schurRatMesh,SchurRawMatrix.readUpper,hn,hij,he,SchurRatComplex] using h i j hij
  · simp [schurRatMesh,SchurRawMatrix.readUpper,SchurRawC.one,SchurRawC.value]
  · have he := (g.label_lt_iff j i).mpr hji
    have hn : i.val ≠ j.val := fun e => hji.ne (Fin.ext e.symm)
    have hne : ¬ g.labelEquiv i < g.labelEquiv j :=
      fun h => hji.not_gt ((g.label_lt_iff i j).mp h)
    have hs := Prod.mk.inj (congrArg SchurRatComplex.conj (h j i hji))
    simpa [schurRatMesh,SchurRawMatrix.readUpper,hn,not_lt.mpr hji.le,he,hne,
      SchurRatComplex.conj,SchurRatComplex] using hs

theorem codedMesh_reflect (g : SchurCodeGame) (N : ℕ) (hN : 0 < N)
    (F : g.L × g.L → ℚ × ℚ) :
    (∃ M ∈ SchurRawMatrix.codedMesh g.labelSize N, g.reflectRawMatrix M = F) ↔
      ∃ k : SchurMeshCode g.L N, schurRatMesh N k = F := by
  classical
  constructor
  · rintro ⟨M,hM,rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hM
    have H (ij : schurPairIndex g.L) :
        ∃ k : SchurMeshCoord N × SchurMeshCoord N,
          (schurGridValue N k.1,schurGridValue N k.2) =
          (v.getD ((g.labelEquiv.symm ij.val.1).val*g.labelSize+
            (g.labelEquiv.symm ij.val.2).val) SchurRawC.zero).value := by
      apply (SchurRawMatrix.value_complexMesh_iff N hN _).mp
      refine ⟨_,?_ ,rfl⟩
      apply SchurRawMatrix.getD_mem_vector _ _ _ _ hv
      let i := g.labelEquiv.symm ij.val.1
      let j := g.labelEquiv.symm ij.val.2
      have hv := (finProdFinEquiv (i,j)).isLt
      simpa only [i,j,finProdFinEquiv,Equiv.coe_fn_mk,Nat.mul_comm,Nat.add_comm] using hv
    choose k hk using H
    refine ⟨k,(g.readUpper_grid k v ?_).symm⟩
    intro i j hij
    simpa [SchurRatComplex] using (hk ⟨(g.labelEquiv i,g.labelEquiv j),(g.label_lt_iff i j).mpr hij⟩).symm
  · rintro ⟨k,rfl⟩
    have H (ij : Fin g.labelSize × Fin g.labelSize) :
      ∃ z ∈ SchurRawMatrix.complexMesh N, ∀ h : ij.1 < ij.2,
        z.value = (schurGridValue N (k ⟨(g.labelEquiv ij.1,g.labelEquiv ij.2),
          (g.label_lt_iff _ _).mpr h⟩).1,
          schurGridValue N (k ⟨(g.labelEquiv ij.1,g.labelEquiv ij.2),
          (g.label_lt_iff _ _).mpr h⟩).2) := by
      by_cases h : ij.1 < ij.2
      · let z := k ⟨(g.labelEquiv ij.1,g.labelEquiv ij.2),(g.label_lt_iff _ _).mpr h⟩
        obtain ⟨c,hc,he⟩ := (SchurRawMatrix.value_complexMesh_iff N hN _).mpr ⟨z,rfl⟩
        exact ⟨c,hc,fun _ => he⟩
      · have hz : (0 : ℤ) ∈ Set.Icc (-(N : ℤ)) (N : ℤ) := by
          change -(N : ℤ) ≤ 0 ∧ 0 ≤ (N : ℤ)
          omega
        obtain ⟨c,hc,_⟩ := (SchurRawMatrix.value_complexMesh_iff N hN _).mpr
          ⟨(⟨0,hz⟩,⟨0,hz⟩),rfl⟩
        exact ⟨c,hc,fun h' => (h h').elim⟩
    choose w hw hval using H
    let e : Fin g.labelSize × Fin g.labelSize ≃ Fin (g.labelSize*g.labelSize) := finProdFinEquiv
    let v : List SchurRawC := List.ofFn fun z => w (e.symm z)
    have hv : v ∈ SchurRawMatrix.vectors (SchurRawMatrix.complexMesh N) (g.labelSize*g.labelSize) :=
      SchurRawMatrix.vector_covers _ _ (fun _ => hw _)
    refine ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,g.readUpper_grid k v ?_⟩
    intro i j hij
    have hi : (e (i,j)).val = i.val*g.labelSize+j.val := by
      change j.val+g.labelSize*i.val = i.val*g.labelSize+j.val
      rw [Nat.mul_comm,Nat.add_comm]
    have hidx : i.val*g.labelSize+j.val < g.labelSize*g.labelSize := hi ▸ (e (i,j)).isLt
    have he : v.getD (i.val*g.labelSize+j.val) SchurRawC.zero = w (i,j) := by
      simp only [v,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hidx,↓reduceDIte,Option.getD_some]
      rw [show (⟨i.val*g.labelSize+j.val,hidx⟩ : Fin (g.labelSize*g.labelSize)) = e (i,j) by exact Fin.ext hi.symm]
      exact congrArg w (e.symm_apply_apply (i,j))
    rw [he]
    exact hval (i,j) hij

theorem codedPDGrid_reflect (g : SchurCodeGame) (n : ℕ) (F : g.L × g.L → ℚ × ℚ) :
    (∃ M ∈ SchurRawMatrix.codedPDGrid g.labelSize (schurCoverGridSize
      (g.labelSize*g.labelSize) n), g.reflectRawMatrix M = F) ↔ F ∈ g.PDGrid n := by
  classical
  let N := schurCoverGridSize (g.labelSize*g.labelSize) n
  have hN : 0 < N := schurCoverGridSize_pos _ _
  have hN' : schurPhysicalGridSize g.L n = N := by
    simp [schurPhysicalGridSize,g.labelSize_card,N]
  have reindex (M : SchurRawMatrix) :
      (ratMatrixRealize (M.value g.labelSize)).submatrix g.labelEquiv.symm g.labelEquiv.symm =
        schurMatrix (schurRatRealize (g.reflectRawMatrix M)) := by ext i j; rfl
  have hp (M : SchurRawMatrix) (k : SchurMeshCode g.L N)
      (hk : schurRatMesh N k = g.reflectRawMatrix M) :
      M.posDef g.labelSize = true ↔ (schurMatrix (schurMeshMatrix N k)).PosDef := by
    -- reindex the Hermitian matrix into the exact raw ordering
    have hR : schurMatrix (schurMeshMatrix N k) =
        (ratMatrixRealize (M.value g.labelSize)).submatrix g.labelEquiv.symm g.labelEquiv.symm := by
      rw [reindex,← hk,schurRatMesh_realize]
    have hSinv :
        (schurMatrix (schurMeshMatrix N k)).submatrix g.labelEquiv g.labelEquiv =
          ratMatrixRealize (M.value g.labelSize) := by
      rw [hR]
      ext i j
      simp [Matrix.submatrix_apply]
    have hh : (ratMatrixRealize (M.value g.labelSize)).IsHermitian :=
      hSinv ▸ (Matrix.IsHermitian.ext (fun i j => schur_mesh_herm N k j i)).submatrix g.labelEquiv
    rw [SchurRawMatrix.posDef_reflect,schurPDTest_correct _ _ hh]
    exact ⟨fun h => hR ▸ h.submatrix g.labelEquiv.symm.injective,
      fun h => hSinv ▸ h.submatrix g.labelEquiv.injective⟩
  unfold PDGrid
  rw [hN']
  simp only [schurPDGridRat,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
    SchurRawMatrix.codedPDGrid,List.mem_filter]
  constructor
  · rintro ⟨M,⟨hM,hpM⟩,rfl⟩
    obtain ⟨k,hk⟩ := (g.codedMesh_reflect N hN _).mp ⟨M,hM,rfl⟩
    exact ⟨k,(hp M k hk).mp hpM,hk⟩
  · rintro ⟨k,hpk,rfl⟩
    obtain ⟨M,hM,hFM⟩ := (g.codedMesh_reflect N hN _).mpr ⟨k,rfl⟩
    exact ⟨M,⟨hM,(hp M k hFM.symm).mpr hpk⟩,hFM⟩

#print axioms Vienna46.SchurCodeGame.codedPDGrid_reflect
end SchurCodeGame
end Vienna46
