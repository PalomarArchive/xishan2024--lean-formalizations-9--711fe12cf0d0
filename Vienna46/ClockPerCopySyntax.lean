module
public import Vienna46.ClockPerCopyFactors
public import Vienna46.ClockFirstOrderSyntax

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

/-- Exactly the discrete parts of the canonical total-energy grid. -/
structure ClockCopyGridData (ι A T : Type) where
  outLoc : A → ι → T
  outQuot : A → ι → ℤ
  inLoc : ι → T
  inQuot : ι → ℤ

def ClockCopyGridData.ofGrid (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) :
    ClockCopyGridData ι A T :=
  ⟨P.outLoc,P.outQuot,P.inLoc,P.inQuot⟩

structure ClockCopyLists (ι A T : Type) where
  sys : List ι
  env : List A
  total : List T

def ClockCopyLists.Exact (L : ClockCopyLists ι A T) : Prop :=
  ListExact L.sys ∧ ListExact L.env ∧ ListComplete L.total

abbrev ClockCopyOut (ι A : Type) (M m : ℕ) := ι × ClockCopyBox A M m

def ClockCopyLists.boxes (L : ClockCopyLists ι A T) (M m : ℕ) :
    List (ClockCopyBox A M m) :=
  L.env.product (List.finRange (m+2*M+1))

def ClockCopyLists.outs (L : ClockCopyLists ι A T) (M m : ℕ) :
    List (ClockCopyOut ι A M m) :=
  L.sys.product (L.boxes M m)

theorem ClockCopyLists.boxes_exact (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ) :
    ListExact (L.boxes M m) := by
  refine ⟨?_,?_⟩
  · exact List.Nodup.product hL.2.1.1 (List.nodup_finRange _)
  · rintro ⟨a,k⟩
    simp [boxes,hL.2.1.2 a]

theorem ClockCopyLists.outs_exact (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ) :
    ListExact (L.outs M m) := by
  refine ⟨List.Nodup.product hL.1.1 (L.boxes_exact hL m).1,?_⟩
  rintro ⟨i,a⟩
  simp [outs,hL.1.2 i,(L.boxes_exact hL m).2 a]

def clockCopyOutIndex (G : ClockCopyGridData ι A T) (M m : ℕ)
    (x : ClockCopyOut ι A M m) : ℤ :=
  G.outQuot x.2.1 x.1 + (x.2.2.val : ℤ) - M

def clockCopyInIndex (G : ClockCopyGridData ι A T) (m : ℕ)
    (i : ι) (k : Fin (m+1)) : ℤ :=
  G.inQuot i + (k.val : ℤ)

def clockCopyExponents (G : ClockCopyGridData ι A T) (L : ClockCopyLists ι A T)
    (M m : ℕ) : List ℤ :=
  (L.outs M m).map (clockCopyOutIndex G M m) ++
    (L.sys.product (List.finRange (m+1))).map (fun x => clockCopyInIndex G m x.1 x.2)

theorem clockCopyExponents_mem (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ) (n : ℤ) :
    n ∈ clockCopyExponents (.ofGrid Q P) L M m ↔ n ∈ clockBinExponentSupport Q P m := by
  simp only [clockCopyExponents, List.mem_append, List.mem_map, clockBinExponentSupport,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨x,_,hx⟩ | ⟨x,_,hx⟩)
    · exact Or.inl ⟨x,hx⟩
    · exact Or.inr ⟨x,hx⟩
  · rintro (⟨x,hx⟩ | ⟨⟨i,k⟩,hx⟩)
    · exact Or.inl ⟨x,(L.outs_exact hL m).2 x,hx⟩
    · exact Or.inr ⟨(i,k),by simp [hL.1.2 i],hx⟩

abbrev ClockCopySyntaxVar (ι A : Type) [Fintype ι] (M m : ℕ) :=
  (Bool × ClockCopyBox A M m × ClockRow ι × FactorColumn ι) ⊕
    (Bool × (ι × ι) × (ι × ι))

def clockCopyFvar (b : Bool) (a : ClockCopyBox A M m) (i : ClockRow ι) (k : FactorColumn ι) :
    ClockCopySyntaxVar ι A M m := .inl (b,a,i,k)

def clockCopyJvar (b : Bool) (i j : ι × ι) : ClockCopySyntaxVar ι A M m := .inr (b,i,j)

/-- Boolean true encodes the imaginary part. -/
def clockCopyGramExpr (m : ℕ) (b : Bool) (a : ClockCopyBox A M m) (i j : ClockRow ι) :
    ClockRingExpr (ClockCopySyntaxVar ι A M m) :=
  let f := fun c z k => ClockRingExpr.variable (clockCopyFvar c a z k)
  ClockRingExpr.sum (List.finRange (Fintype.card (ClockRow ι))) (fun k =>
    if b then f true i k * f false j k - f false i k * f true j k
    else f false i k * f false j k + f true i k * f true j k)

def clockCopyFactorsOfVal (m : ℕ) (v : ClockCopySyntaxVar ι A M m → ℝ) :
    ClockCopyFactorFamily ι A M m :=
  fun a i k => ⟨v (clockCopyFvar false a i k),v (clockCopyFvar true a i k)⟩

theorem clockCopyGramExpr_eval (m : ℕ) (v : ClockCopySyntaxVar ι A M m → ℝ)
    (b : Bool) (a : ClockCopyBox A M m) (i j : ClockRow ι) :
    (clockCopyGramExpr m b a i j).eval v =
      clockRealPart b (clockCopyFactoredBins m (clockCopyFactorsOfVal m v) a i j) := by
  rw [clockCopyGramExpr,ClockRingExpr.eval_sum_complete _ _ _ (List.nodup_finRange _)
    (fun k => List.mem_finRange k)]
  cases b <;> simp [clockCopyFactoredBins,clockCopyFactorsOfVal,clockRealPart,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.mul_re,Complex.mul_im,Complex.star_def,sub_eq_add_neg,add_comm]

def clockCopyPinTests (L : ClockCopyLists ι A T) (m : ℕ)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode) :
    List (ClockSign × ClockRingExpr (ClockCopySyntaxVar ι A M m)) :=
  [false,true].flatMap fun b =>
    (L.sys.product L.sys).flatMap fun x => (L.sys.product L.sys).flatMap fun y =>
      (dJ b x y).tests (clockCopyJvar b x y)

theorem clockCopyPinTests_iff (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y))
    (v : ClockCopySyntaxVar ι A M m → ℝ) :
    (∀ t ∈ clockCopyPinTests L m dJ, t.1.accepts (t.2.eval v)) ↔
      ∀ b x y, v (clockCopyJvar b x y) = clockRealPart b (J x y) := by
  have hp (x : ι × ι) : x ∈ L.sys.product L.sys := by
    rcases x with ⟨i,j⟩
    simp [hL.1.2 i,hL.1.2 j]
  have hb (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have he (b : Bool) (x y : ι × ι) :
      (∀ t ∈ (dJ b x y).tests (clockCopyJvar (A := A) (M := M) (m := m) b x y), t.1.accepts (t.2.eval v)) ↔
      v (clockCopyJvar b x y) = clockRealPart b (J x y) :=
    ((dJ b x y).tests_iff_integerRootTests _ v).trans
      (((dJ b x y).meaning.accepts_iff_integer_tests _).symm.trans (hJ b x y _))
  constructor
  · intro h b x y
    exact (he b x y).mp fun t ht => h t (List.mem_flatMap.mpr ⟨b,hb b,
      List.mem_flatMap.mpr ⟨x,hp x,List.mem_flatMap.mpr ⟨y,hp y,ht⟩⟩⟩)
  · intro h t ht
    obtain ⟨b,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨x,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,_,ht⟩ := List.mem_flatMap.mp ht
    exact (he b x y).mpr (h b x y) t ht

#print axioms clockCopyGramExpr_eval
#print axioms clockCopyPinTests_iff
end Vienna46
