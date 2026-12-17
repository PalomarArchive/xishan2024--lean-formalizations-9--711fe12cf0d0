module
public import Vienna46.ClockPerCopySyntax

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable [DecidableEq ι] [DecidableEq T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

def clockCopyLeftExpr (G : ClockCopyGridData ι A T) (L : ClockCopyLists ι A T) (M m : ℕ)
    (b : Bool) (t : T) (i j : ι) (n : ℤ) :
    ClockRingExpr (ClockCopySyntaxVar ι A M m) :=
  ClockRingExpr.sum (L.outs M m) fun x =>
    if clockCopyOutIndex G M m x = n ∧ G.outLoc x.2.1 x.1 = t then
      clockCopyGramExpr m b x.2 (row i () () x.1) (row j () () x.1) else 0

theorem clockCopyLeftExpr_eval (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (v : ClockCopySyntaxVar ι A M m → ℝ) (b : Bool) (t : T) (i j : ι) (n : ℤ) :
    (clockCopyLeftExpr (.ofGrid Q P) L M m b t i j n).eval v =
      clockRealPart b (clockBinLeft Q P m (clockCopyFactoredBins m (clockCopyFactorsOfVal m v)) t i j n) := by
  rw [clockCopyLeftExpr,ClockRingExpr.eval_sum_complete _ _ _ (L.outs_exact hL m).1 (L.outs_exact hL m).2]
  cases b <;> simp only [clockBinLeft, clockRealPart, Bool.false_eq_true, ↓reduceIte, Complex.re_sum, Complex.im_sum]
  all_goals
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : clockBinOutIndex Q P m x = n ∧ P.outLoc x.2.1 x.1 = t
    · have h' : clockCopyOutIndex (.ofGrid Q P) M m x = n ∧
          (ClockCopyGridData.ofGrid Q P).outLoc x.2.1 x.1 = t := h
      simp [h,h',clockCopyGramExpr_eval,clockRealPart]
    · have h' : ¬(clockCopyOutIndex (.ofGrid Q P) M m x = n ∧
          (ClockCopyGridData.ofGrid Q P).outLoc x.2.1 x.1 = t) := h
      simp [h,h']

def clockCopyInputNat (G : ClockCopyGridData ι A T) (m : ℕ)
    (t : T) (i j : ι) (n : ℤ) : ℕ :=
  ((List.finRange (m+1)).map fun k =>
    if clockCopyInIndex G m i k = n ∧ (i=j ∧ G.inLoc i=t) then m.choose k.val else 0).sum

theorem clockCopyInputNat_sum (G : ClockCopyGridData ι A T) (m : ℕ)
    (t : T) (i j : ι) (n : ℤ) :
    clockCopyInputNat G m t i j n =
      ∑ k : Fin (m+1), if clockCopyInIndex G m i k = n ∧ (i=j ∧ G.inLoc i=t)
        then m.choose k.val else 0 := by
  classical
  unfold clockCopyInputNat
  rw [← List.sum_toFinset _ (List.nodup_finRange (m+1))]
  congr 1
  exact Finset.eq_univ_of_forall fun k => List.mem_toFinset.mpr (List.mem_finRange k)

theorem clockCopyInputNat_scale (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (t : T) (i j : ι) (n : ℤ) :
    (2:ℂ)^m * clockBinRight Q P m t i j n = (clockCopyInputNat (.ofGrid Q P) m t i j n : ℂ) := by
  rw [clockCopyInputNat_sum,clockBinRight,Finset.mul_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : clockBinInIndex Q P m i k = n ∧ (i=j ∧ P.inLoc i=t)
  · have h' : clockCopyInIndex (.ofGrid Q P) m i k = n ∧
        (i=j ∧ (ClockCopyGridData.ofGrid Q P).inLoc i=t) := h
    rw [if_pos h,if_pos h']
    simp [← mul_assoc,← mul_pow]
  · have h' : ¬(clockCopyInIndex (.ofGrid Q P) m i k = n ∧
        (i=j ∧ (ClockCopyGridData.ofGrid Q P).inLoc i=t)) := h
    rw [if_neg h,if_neg h',Nat.cast_zero,mul_zero]

def clockCopyIsometryExpr (G : ClockCopyGridData ι A T) (L : ClockCopyLists ι A T)
    (M m : ℕ) (b : Bool) (t : T) (i j : ι) (n : ℤ) :
    ClockRingExpr (ClockCopySyntaxVar ι A M m) :=
  .constant ((2 : ℤ)^m) * clockCopyLeftExpr G L M m b t i j n -
    (if b then 0 else .constant (clockCopyInputNat G m t i j n : ℤ))

theorem clockCopyIsometryExpr_eval (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (v : ClockCopySyntaxVar ι A M m → ℝ) (b : Bool) (t : T) (i j : ι) (n : ℤ) :
    (clockCopyIsometryExpr (.ofGrid Q P) L M m b t i j n).eval v =
      (2:ℝ)^m * clockRealPart b
        (clockBinLeft Q P m (clockCopyFactoredBins m (clockCopyFactorsOfVal m v)) t i j n
          - clockBinRight Q P m t i j n) := by
  have h := congrArg (clockRealPart b) (clockCopyInputNat_scale Q P m t i j n)
  have hcast : (2:ℂ)^m = Complex.ofReal ((2:ℝ)^m) := by simp
  rw [hcast] at h
  cases b <;>
    simp only [clockRealPart,Bool.false_eq_true,↓reduceIte,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,Complex.natCast_re,Complex.natCast_im] at h <;>
    simp [clockCopyIsometryExpr,clockCopyLeftExpr_eval Q P L hL,ClockRingExpr.eval,
      clockRealPart,mul_sub] <;> linarith

def clockCopyChannelExpr (L : ClockCopyLists ι A T) (m : ℕ) (b : Bool) (x y : ι × ι) :
    ClockRingExpr (ClockCopySyntaxVar ι A M m) :=
  ClockRingExpr.sum (L.boxes M m) (fun a =>
    clockCopyGramExpr m b a (row x.1 () () x.2) (row y.1 () () y.2)) -
    .variable (clockCopyJvar b x y)

theorem clockCopyChannelExpr_eval (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (v : ClockCopySyntaxVar ι A M m → ℝ) (b : Bool) (x y : ι × ι) :
    (clockCopyChannelExpr L m b x y).eval v =
      clockRealPart b
        (∑ a, clockCopyFactoredBins m (clockCopyFactorsOfVal m v) a (row x.1 () () x.2)
          (row y.1 () () y.2)) - v (clockCopyJvar b x y) := by
  rw [clockCopyChannelExpr,ClockRingExpr.eval_sub,ClockRingExpr.eval_variable,
    ClockRingExpr.eval_sum_complete _ _ _ (L.boxes_exact hL m).1 (L.boxes_exact hL m).2]
  simp only [clockCopyGramExpr_eval]
  cases b <;> simp [clockRealPart]

#print axioms clockCopyIsometryExpr_eval
#print axioms clockCopyChannelExpr_eval
end Vienna46
