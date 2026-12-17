module
public import Vienna46.ClockComplexRingExpr

@[expose] public section
namespace Vienna46.ClockComplexExpr
open scoped Matrix
open ClockRingFormula
variable {J : Type} [DecidableEq J] {n k : ℕ}

def matrixEndpoint (js : List J) (coords : J × Bool ≃ Fin k)
    (H : ℕ → Matrix J J (ClockComplexExpr (Fin n))) (D : ℕ)
    (U V : Matrix J J (ClockComplexExpr (Fin n))) (d : J → Fin (D+1)) :
    ClockRingFormula n :=
  let B := fun l => mulMat js (mulMat js (starMat U) (H l)) U
  .conj (allPairs js fun i j => eq (mulMat js U V i j) (if i = j then one else zero))
    (.conj (allList (List.finRange (D+1)) fun l =>
      allPairs js fun i j =>
        if l.val < max (d i).val (d j).val then eq (B l.val i j) zero else .truth)
      (matrixPositive js coords fun i j =>
        if (d i).val = (d j).val then B (d i).val i j else zero))

theorem matrixEndpoint_holds [Fintype J] (js : List J) (hn : js.Nodup) (hc : ListComplete js)
    (coords : J × Bool ≃ Fin k) (H : ℕ → Matrix J J (ClockComplexExpr (Fin n)))
    (D : ℕ) (U V : Matrix J J (ClockComplexExpr (Fin n))) (d : J → Fin (D+1))
    (v : Fin n → ℝ) :
    (matrixEndpoint js coords H D U V d).Holds v ↔
      ClockRealEndpointTest (fun l => evalMat v (H l)) D (evalMat v U) (evalMat v V) d := by
  let B := fun l => mulMat js (mulMat js (starMat U) (H l)) U
  let R := fun l => (evalMat v U)ᴴ * evalMat v (H l) * evalMat v U
  have hb (l i j) : eval v (B l i j) = R l i j := by
    change evalMat v (B l) i j = _
    unfold B
    rw [eval_mulMat v js hn hc,eval_mulMat v js hn hc,eval_starMat]
  unfold matrixEndpoint ClockRealEndpointTest
  rw [Holds,allPairs_holds js hc,Holds,allList_holds]
  erw [matrixPositive_holds js hn hc coords _ v]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← Matrix.ext_iff]
    apply forall_congr'; intro i
    apply forall_congr'; intro j
    rw [eq_holds,← eval_mulMat v js hn hc,Matrix.one_apply]
    split <;> simp [evalMat]
  · simp only [List.mem_finRange,true_implies,allPairs_holds js hc]
    apply forall_congr'; intro l
    apply forall_congr'; intro i
    apply forall_congr'; intro j
    split
    · rename_i ht
      simp only [eq_holds,eval_zero,ht,true_implies]
      exact iff_of_eq (congrArg (· = 0) (hb l.val i j))
    · rename_i ht
      simp [Holds,ht]
  · apply iff_of_eq
    congr 1
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply,endpointLeadingEntry,evalMat]
    split
    · exact hb _ _ _
    · exact eval_zero _
end Vienna46.ClockComplexExpr
