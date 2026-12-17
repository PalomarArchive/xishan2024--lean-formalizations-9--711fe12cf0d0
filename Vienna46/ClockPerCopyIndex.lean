module
public import Vienna46.ClockPerCopySentence
public import Mathlib.Data.List.Nodup

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable [DecidableEq ι] [DecidableEq A] [DecidableEq T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

/-- The forward and inverse maps are executable from an ordered list.
The proof of exact enumeration is erased. -/
def clockExactListEquiv {X : Type} [DecidableEq X] (xs : List X) (h : ListExact xs) :
    X ≃ Fin xs.length where
  toFun x := ⟨xs.idxOf x, List.idxOf_lt_length_of_mem (h.2 x)⟩
  invFun k := xs.get k
  left_inv x := List.idxOf_get _
  right_inv k := Fin.ext (List.get_idxOf h.1 k)

def clockDecidableSumEq {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    DecidableEq (X ⊕ Y)
  | .inl a, .inl b => decidable_of_iff (a = b) (by simp)
  | .inr a, .inr b => decidable_of_iff (a = b) (by simp)
  | .inl _, .inr _ => .isFalse (by intro h; cases h)
  | .inr _, .inl _ => .isFalse (by intro h; cases h)

def clockCopyBoolList : List Bool := [false,true]

theorem clockCopyBoolList_exact : ListExact clockCopyBoolList := by
  refine ⟨by simp [clockCopyBoolList],?_⟩
  intro b
  cases b <;> simp [clockCopyBoolList]

theorem clockCopyExactProduct {X Y : Type} {xs : List X} {ys : List Y}
    (hx : ListExact xs) (hy : ListExact ys) : ListExact (xs.product ys) := by
  refine ⟨hx.1.product hy.1,?_⟩
  rintro ⟨x,y⟩
  simp [hx.2 x,hy.2 y]

def ClockCopyLists.rows (L : ClockCopyLists ι A T) : List (ClockRow ι) :=
  (L.sys.product (([()] : List Unit).product [()])).product L.sys

theorem clockCopyUnitList_exact : ListExact ([()] : List Unit) := by
  refine ⟨by simp,?_⟩
  rintro ⟨⟩
  simp

theorem ClockCopyLists.rows_exact (L : ClockCopyLists ι A T) (hL : L.Exact) :
    ListExact L.rows :=
  clockCopyExactProduct (clockCopyExactProduct hL.1
    (clockCopyExactProduct clockCopyUnitList_exact clockCopyUnitList_exact)) hL.1

def ClockCopyLists.factorVars (L : ClockCopyLists ι A T) (M m : ℕ) :
    List (Bool × ClockCopyBox A M m × ClockRow ι × FactorColumn ι) :=
  clockCopyBoolList.product ((L.boxes M m).product
    (L.rows.product (List.finRange (Fintype.card (ClockRow ι)))))

def ClockCopyLists.choiVars (L : ClockCopyLists ι A T) : List (Bool × (ι × ι) × (ι × ι)) :=
  clockCopyBoolList.product ((L.sys.product L.sys).product (L.sys.product L.sys))

def ClockCopyLists.symbols (L : ClockCopyLists ι A T) (M m : ℕ) :
    List (ClockCopySyntaxVar ι A M m) :=
  (L.factorVars M m).map Sum.inl ++ L.choiVars.map Sum.inr

theorem ClockCopyLists.symbols_exact (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ) :
    ListExact (L.symbols M m) := by
  have hF : ListExact (L.factorVars M m) :=
    clockCopyExactProduct clockCopyBoolList_exact
      (clockCopyExactProduct (L.boxes_exact hL m)
        (clockCopyExactProduct (L.rows_exact hL) ⟨List.nodup_finRange _,List.mem_finRange⟩))
  have hc := clockCopyExactProduct hL.1 hL.1
  have hJ : ListExact L.choiVars :=
    clockCopyExactProduct clockCopyBoolList_exact (clockCopyExactProduct hc hc)
  refine ⟨(hF.1.map Sum.inl_injective).append (hJ.1.map Sum.inr_injective) ?_,?_⟩
  · intro x hx hy
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,he⟩ := List.mem_map.mp hy
    cases he
  · rintro (x | x)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hF.2 x,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨x,hJ.2 x,rfl⟩)

/-- Closed integer-ring formula generated directly from exact quotient tables
and algebraic Choi root codes. The list proof contributes no runtime data. -/
def clockCopySentenceOfLists (G : ClockCopyGridData ι A T) (L : ClockCopyLists ι A T)
    (hL : L.Exact) (M m : ℕ) (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode) :
    ClockRingFormula 0 :=
  letI : DecidableEq (ClockCopyBox A M m × ClockRow ι × FactorColumn ι) := inferInstance
  letI : DecidableEq (Bool × ClockCopyBox A M m × ClockRow ι × FactorColumn ι) := inferInstance
  letI : DecidableEq (Bool × (ι × ι) × (ι × ι)) := inferInstance
  letI : DecidableEq (ClockCopySyntaxVar ι A M m) :=
    clockDecidableSumEq (X := Bool × ClockCopyBox A M m × ClockRow ι × FactorColumn ι)
      (Y := Bool × (ι × ι) × (ι × ι))
  clockCopySentence G L M m (clockExactListEquiv _ (L.symbols_exact hL m)) dJ

theorem clockCopySentenceOfLists_correct (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y)) :
    (clockCopySentenceOfLists (.ofGrid Q P) L hL M m dJ).Holds Fin.elim0 ↔
      ClockFiniteCopyRingTest Q P m J :=
  clockCopySentence_correct Q P L hL m _ dJ J hJ

#print axioms clockCopySentenceOfLists
#print axioms clockCopySentenceOfLists_correct
end Vienna46
