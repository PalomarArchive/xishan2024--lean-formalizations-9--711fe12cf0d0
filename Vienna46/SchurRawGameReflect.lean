module
public import Vienna46.SchurRawGameRows

@[expose] public section
namespace Vienna46
namespace SchurRawGame

private theorem idx0 (g : SchurCodeGame) :
    (g.labelEquiv.symm (schurSyncOrigin (Fin g.questions) (Fin g.answers))).val = 0 := rfl

private theorem idxU (g : SchurCodeGame) (x : Fin g.questions) (i : Fin g.answers) :
    (g.labelEquiv.symm (schurSyncU x i)).val = labelU g.answers x.val i.val := by
  simp [SchurCodeGame.labelEquiv,schurFinLabelEquiv,schurSyncU,finSumFinEquiv,
    finProdFinEquiv,labelU]
  omega

private theorem idxV (g : SchurCodeGame) (x : Fin g.questions) (i : Fin g.answers) :
    (g.labelEquiv.symm (schurSyncV x i)).val = labelV g.questions g.answers x.val i.val := by
  simp [SchurCodeGame.labelEquiv,schurFinLabelEquiv,schurSyncV,finSumFinEquiv,
    finProdFinEquiv,labelV]
  omega

private theorem coord_idx (g : SchurCodeGame) (b : Bool) (i j : Fin g.labelSize) :
    (g.coordEquiv.symm (b,(g.labelEquiv i,g.labelEquiv j))).val =
      j.val + g.labelSize*i.val + (if b then g.labelSize*g.labelSize else 0) := by
  change (g.labelEquiv.symm (g.labelEquiv j)).val +
      g.labelSize*(g.labelEquiv.symm (g.labelEquiv i)).val +
      (g.labelSize*g.labelSize)*(finTwoEquiv.symm b).val = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases b <;> simp [finTwoEquiv]

private theorem coord_idx_I (g : SchurCodeGame) (b : Bool) (i j : Fin g.labelSize) :
    coordI g.labelSize (g.coordEquiv.symm (b,(g.labelEquiv i,g.labelEquiv j))).val = i.val := by
  have hpos : 0 < g.labelSize := by simp [SchurCodeGame.labelSize]
  rw [coord_idx,coordI]
  cases b
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    rw [Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt j.isLt,zero_add,
      Nat.mod_eq_of_lt i.isLt]
  · simp only [ite_true]
    rw [ Nat.add_assoc,← Nat.mul_add,Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt j.isLt,zero_add,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

private theorem coord_idx_J (g : SchurCodeGame) (b : Bool) (i j : Fin g.labelSize) :
    coordJ g.labelSize (g.coordEquiv.symm (b,(g.labelEquiv i,g.labelEquiv j))).val = j.val := by
  rw [coord_idx,coordJ]
  cases b
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  · simp only [ite_true]
    rw [Nat.add_assoc,← Nat.mul_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

private theorem coord_idx_Im (g : SchurCodeGame) (b : Bool) (i j : Fin g.labelSize) :
    coordIm g.labelSize (g.coordEquiv.symm (b,(g.labelEquiv i,g.labelEquiv j))).val = b := by
  have hlt : j.val+g.labelSize*i.val < g.labelSize*g.labelSize :=
    (finProdFinEquiv (i,j)).isLt
  rw [coord_idx,coordIm]
  cases b
  · simp [not_le.mpr hlt]
  · simp

private theorem ldelta (g : SchurCodeGame) (i j : g.L) :
    (qdelta (g.labelEquiv.symm i).val (g.labelEquiv.symm j).val).value = qDelta i j := by
  rw [qdelta_value]
  simp [qDelta,Equiv.apply_eq_iff_eq]

private theorem phase_value (g : SchurCodeGame) (x : Fin g.questions) (i : Fin g.answers)
    (j : g.L) :
    ((phase g.questions g.answers x.val i.val (g.labelEquiv.symm j).val).1.value,
     (phase g.questions g.answers x.val i.val (g.labelEquiv.symm j).val).2.value) =
      qStagePhase x i j := by
  simp only [phase,SchurRawQuad.value_sub,SchurRawQuad.value_mul,qinvSqrt_value,
    ← idx0 g,← idxU g x i,← idxV g x i,ldelta]
  rfl

private theorem proj_value (g : SchurCodeGame) (x : Fin g.questions) (i : Fin g.answers)
    (j : g.L) :
    ((proj g.answers x.val i.val (g.labelEquiv.symm j).val).1.value,
     (proj g.answers x.val i.val (g.labelEquiv.symm j).val).2.value) =
      qStageProj x i j := by
  simp only [proj,SchurRawQuad.value_sub,SchurRawQuad.value_mul,qhalf_value,qzero_value,
    ← idx0 g,← idxU g x i,ldelta]
  rfl

private theorem sumProj_value (g : SchurCodeGame) (x : Fin g.questions) (j : g.L) :
    ((sumProj g.answers x.val (g.labelEquiv.symm j).val).1.value,
     (sumProj g.answers x.val (g.labelEquiv.symm j).val).2.value) =
      qStageSum x j := by
  have h (i : Fin g.answers) :
      (proj g.answers x.val i.val (g.labelEquiv.symm j).val).1.value =
        (qStageProj x i j).1 := congrArg Prod.fst (proj_value g x i j)
  simp only [sumProj,SchurRawQuad.value_sub,qzero_value,qsum_value,← idx0 g,ldelta,h,
    qStageSum,qSumB,qStageProj,List.sum]

private theorem gramCoeff_value (g : SchurCodeGame) (j : Fin g.coordSize)
    (p q : ℕ → QPair) (fp fq : g.L → SchurQuad × SchurQuad)
    (hp : ∀ i : Fin g.labelSize,
      ((p i.val).1.value,(p i.val).2.value) = fp (g.labelEquiv i))
    (hq : ∀ i : Fin g.labelSize,
      ((q i.val).1.value,(q i.val).2.value) = fq (g.labelEquiv i)) :
    (gramCoeff g.labelSize j.val p q).value = qGramCoeff fp fq (g.coordEquiv j) := by
  obtain ⟨⟨b,i,j⟩,rfl⟩ := g.coordEquiv.symm.surjective j
  obtain ⟨i,rfl⟩ := g.labelEquiv.surjective i
  obtain ⟨j,rfl⟩ := g.labelEquiv.surjective j
  have hp₁ := congrArg Prod.fst (hp i)
  have hp₂ := congrArg Prod.snd (hp i)
  have hq₁ := congrArg Prod.fst (hq j)
  have hq₂ := congrArg Prod.snd (hq j)
  simp only [Prod.fst,Prod.snd] at hp₁ hp₂ hq₁ hq₂
  cases b <;>
    simp only [gramCoeff,qGramCoeff,qPairMulStar,Equiv.apply_symm_apply,coord_idx_I,coord_idx_J,
      coord_idx_Im,pairStar,↓reduceIte,SchurRawQuad.value_negated,SchurRawQuad.value_add,
      SchurRawQuad.value_sub,SchurRawQuad.value_mul,Prod.fst,Prod.snd] <;>
    simp [hp₁,hp₂,hq₁,hq₂] <;> rfl

private theorem gramPhase_value (g : SchurCodeGame) (x : Fin g.questions)
    (i : Fin g.answers) (j : Fin g.coordSize) :
    (gramCoeff g.labelSize j.val (phase g.questions g.answers x.val i.val)
      (phase g.questions g.answers x.val i.val)).value =
        qGramCoeff (qStagePhase x i) (qStagePhase x i) (g.coordEquiv j) := by
  apply gramCoeff_value
  all_goals
    intro k
    simpa only [Equiv.symm_apply_apply] using phase_value g x i (g.labelEquiv k)

private theorem gramSum_value (g : SchurCodeGame) (x : Fin g.questions) (j : Fin g.coordSize) :
    (gramCoeff g.labelSize j.val (sumProj g.answers x.val) (sumProj g.answers x.val)).value =
        qGramCoeff (qStageSum x) (qStageSum x) (g.coordEquiv j) := by
  apply gramCoeff_value
  all_goals
    intro k
    simpa only [Equiv.symm_apply_apply] using sumProj_value g x (g.labelEquiv k)

private theorem gramProj_value (g : SchurCodeGame) (x y : Fin g.questions)
    (i k : Fin g.answers) (j : Fin g.coordSize) :
    (gramCoeff g.labelSize j.val (proj g.answers x.val i.val) (proj g.answers y.val k.val)).value =
      qGramCoeff (qStageProj x i) (qStageProj y k) (g.coordEquiv j) := by
  apply gramCoeff_value
  · intro l; simpa only [Equiv.symm_apply_apply] using proj_value g x i (g.labelEquiv l)
  · intro l; simpa only [Equiv.symm_apply_apply] using proj_value g y k (g.labelEquiv l)

theorem scoreCoeff_value (g : SchurCodeGame) (w : WeightTable)
    (hw : ∀ (x y : Fin g.questions) (i k : Fin g.answers),
      (w x.val i.val y.val k.val).value = g.weight ((x,i),(y,k)))
    (j : Fin g.coordSize) :
    (scoreCoeff g.questions g.answers g.labelSize j.val w).value =
      qScoreCoeff g.weight (g.coordEquiv j) := by
  simp only [scoreCoeff,qScoreCoeff,qsum_value,List.sum,SchurRawQuad.value_mul,
    SchurRawQuad.value_rat,hw,gramProj_value]

private theorem eqRows_reflect (N : ℕ) (f : ℕ → SchurRawQuad)
    (k : Fin N → SchurQuad) (h : ∀ i : Fin N, (f i.val).value = k i) :
    (eqRows N f).map (SchurRawRow.reflect N) = qEqRows k := by
  have hget (f' : ℕ → SchurRawQuad) (i : Fin N) :
      ((List.range N).map f').getD i.val SchurRawQuad.zero = f' i.val := by
    simp [List.getD_eq_getElem?_getD,i.isLt]
  simp only [eqRows,qEqRows,List.map_cons,List.map_nil,SchurRawRow.reflect,qzero_value,hget,h,
    SchurRawQuad.value_negated]

private theorem range_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  simpa [List.ofFn_eq_map] using map_range_eq_ofFn n (id : ℕ → ℕ)

theorem gameRows_reflect (g : SchurCodeGame) (w : WeightTable)
    (hw : ∀ (x y : Fin g.questions) (i k : Fin g.answers),
      (w x.val i.val y.val k.val).value = g.weight ((x,i),(y,k))) :
    (gameRows g.questions g.answers g.labelSize w).map (SchurRawRow.reflect g.coordSize) =
      schurGameLinearRows g.coordEquiv g.weight (3/4 : ℚ) := by
  have hs : SchurRawRow.reflect g.coordSize
      (SchurRawQuad.rat (SchurRawRat.mk 0 3 4),
        (List.range (2*(g.labelSize*g.labelSize))).map fun j =>
          scoreCoeff g.questions g.answers g.labelSize j w) =
      (⟨SchurQuad.ofRat (-(3/4) : ℚ),fun j => qScoreCoeff g.weight (g.coordEquiv j)⟩ :
        SchurLinRow SchurQuad g.coordSize) := by
    unfold SchurRawRow.reflect
    simp only [SchurRawQuad.value_rat,SchurRawRat.value_mk _ _ _ (by decide : 0 < 4),
      Nat.cast_ofNat,Nat.cast_zero,zero_sub,neg_div]
    congr 1
    funext j
    have hj : j.val < 2*(g.labelSize*g.labelSize) := j.isLt
    simp [List.getD_eq_getElem?_getD,hj,scoreCoeff_value g w hw]
  have heq {f : ℕ → SchurRawQuad} (a : Fin g.coordSize → SchurQuad)
      (h : ∀ i : Fin g.coordSize, (f i.val).value = a i) :
      (eqRows (2*(g.labelSize*g.labelSize)) f).map (SchurRawRow.reflect g.coordSize) =
        qEqRows a := eqRows_reflect _ f a h
  have hᵤ (x : Fin g.questions) (i : Fin g.answers) :=
    heq (f := fun j => gramCoeff g.labelSize j (phase g.questions g.answers x.val i.val)
      (phase g.questions g.answers x.val i.val)) _ (gramPhase_value g x i)
  have hₛ (x : Fin g.questions) := heq (f := fun j => gramCoeff g.labelSize j
    (sumProj g.answers x.val) (sumProj g.answers x.val)) _ (gramSum_value g x)
  unfold gameRows schurGameLinearRows
  dsimp only
  conv_lhs => simp only [range_finRange g.questions,range_finRange g.answers]
  simp only [List.map_append,List.flatMap_map,List.map_flatMap,Function.comp_apply,
    hᵤ,hₛ,List.map_cons,List.map_nil,hs]

private theorem matCoord_reflect (g : SchurCodeGame) (M : SchurRawMatrix) (j : Fin g.coordSize) :
    (matCoord g.labelSize j.val M).value =
      schurRatCoord (g.reflectRawMatrix M) (g.coordEquiv j) := by
  obtain ⟨⟨b,i,j⟩,rfl⟩ := g.coordEquiv.symm.surjective j
  obtain ⟨i,rfl⟩ := g.labelEquiv.surjective i
  obtain ⟨j,rfl⟩ := g.labelEquiv.surjective j
  cases b <;>
    simp [matCoord,coord_idx_I,coord_idx_J,coord_idx_Im,schurRatCoord,
      SchurCodeGame.reflectRawMatrix,SchurRawMatrix.value,SchurRawC.value]

theorem boxRows_reflect (g : SchurCodeGame) (M : SchurRawMatrix) (r : SchurRawRat) :
    (boxRows g.labelSize r M).map (SchurRawRow.reflect g.coordSize) =
      schurBoxRows g.coordEquiv (g.reflectRawMatrix M) r.value := by
  have hget (f : ℕ → SchurRawQuad) (i : Fin g.coordSize) :
      ((List.range (2*(g.labelSize*g.labelSize))).map f).getD i.val SchurRawQuad.zero = f i.val := by
    have hi : i.val < 2*(g.labelSize*g.labelSize) := i.isLt
    simp [List.getD_eq_getElem?_getD,hi]
  unfold boxRows schurBoxRows
  dsimp only
  conv_lhs =>
    arg 2
    arg 2
    rw [range_finRange (2*(g.labelSize*g.labelSize))]
  simp only [List.map_flatMap,List.flatMap_map,Function.comp_apply,List.map_cons,List.map_nil,
    SchurRawRow.reflect,SchurRawQuad.value_rat,SchurRawRat.value_sub,SchurRawRat.value_add,
    matCoord_reflect,hget,qdelta_value,SchurRawQuad.value_negated]
  apply List.flatMap_congr
  intro i _
  let i' : Fin g.coordSize := i
  have hm := matCoord_reflect g M i'
  have hd (j : Fin g.coordSize) := qdelta_value _ i' j
  simpa [i'] using (show
    [({ constant := SchurQuad.ofRat (r.value - (matCoord g.labelSize i'.val M).value),
        coeff := fun j : Fin g.coordSize => (qdelta i'.val j.val).value } :
          SchurLinRow SchurQuad g.coordSize),
      { constant := SchurQuad.ofRat (r.value + (matCoord g.labelSize i'.val M).value),
        coeff := fun j => -(qdelta i'.val j.val).value }] =
    [{ constant := SchurQuad.ofRat (r.value - schurRatCoord (g.reflectRawMatrix M) (g.coordEquiv i')),
        coeff := fun j => qDelta i' j },
      { constant := SchurQuad.ofRat (r.value + schurRatCoord (g.reflectRawMatrix M) (g.coordEquiv i')),
        coeff := fun j => -qDelta i' j }] by simp [hm,hd])

theorem boxFeasible_reflect (g : SchurCodeGame) (w : WeightTable)
    (hw : ∀ (x y : Fin g.questions) (i k : Fin g.answers),
      (w x.val i.val y.val k.val).value = g.weight ((x,i),(y,k)))
    (n : ℕ) (M : SchurRawMatrix) :
    boxFeasible g.questions g.answers g.labelSize w n M = true ↔
      schurBoxGameFeasible g.coordEquiv g.weight (3/4 : ℚ) (SchurCodeGame.rationalRadius n)
        (g.reflectRawMatrix M) = true := by
  unfold boxFeasible schurBoxGameFeasible
  have he := SchurRawRow.feasible_reflect g.coordSize
    (gameRows g.questions g.answers g.labelSize w ++ boxRows g.labelSize (radiusRaw n) M)
  change SchurRawRow.feasible g.coordSize _ = true ↔ _
  rw [he,List.map_append,gameRows_reflect g w hw,boxRows_reflect g M,radiusRaw_value]

#print axioms Vienna46.SchurRawGame.boxFeasible_reflect
#print axioms gramCoeff_value
end SchurRawGame
end Vienna46
