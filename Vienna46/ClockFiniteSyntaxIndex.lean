module
public import Vienna46.ClockExecutableExpressions

@[expose] public section
namespace Vienna46
variable {ι L : Type} [Fintype ι]

def clockWordList (gs : List (GapDifferenceLabel ι)) :
    (n : ℕ) → List (ClockWord ι n)
  | 0 => [()]
  | n+1 => .inl () :: gs.flatMap (fun g => (clockWordList gs n).map (fun w => .inr (g,w)))

omit [Fintype ι] in
theorem clockWordList_complete (gs : List (GapDifferenceLabel ι)) (hg : ∀ g, g ∈ gs) :
    ∀ n (w : ClockWord ι n), w ∈ clockWordList gs n := by
  intro n
  induction n with
  | zero =>
    intro w
    change w ∈ ([()] : List Unit)
    exact List.mem_singleton.mpr (Subsingleton.elim (α := Unit) w ())
  | succ n ih =>
    intro w
    change Unit ⊕ (GapDifferenceLabel ι × ClockWord ι n) at w
    rcases w with u | ⟨g,w⟩
    · have h : u = () := Subsingleton.elim _ _
      subst u
      exact List.mem_cons_self .. 
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨g,hg g,List.mem_map.mpr ⟨w,ih w,rfl⟩⟩)

def clockTupleList {A : Type} (xs : List A) : (m : ℕ) → List (Fin m → A)
  | 0 => [Fin.elim0]
  | m+1 => xs.flatMap (fun x => (clockTupleList xs m).map (Fin.cons x))

theorem clockTupleList_complete {A : Type} (xs : List A) (hx : ∀ a, a ∈ xs) :
    ∀ m (f : Fin m → A), f ∈ clockTupleList xs m := by
  intro m
  induction m with
  | zero =>
    intro f
    have hf : f = Fin.elim0 := funext fun i => i.elim0
    simp [clockTupleList,hf]
  | succ m ih =>
    intro f
    exact List.mem_flatMap.mpr
      ⟨f 0,hx (f 0),List.mem_map.mpr ⟨fun i => f i.succ,ih _,Fin.cons_self_tail f⟩⟩

def clockAtomList (ls : List L) (ps : List (PopComparison ι L))
    (gs : List (GramComparison ι L)) (es : List (ClockEnvLabel ι L))
    (rs : List (ClockRow ι)) (ts : List (ClockTimeLabel ι L))
    (bs : List (Branch ι Unit Unit)) (cs : List (ι × ι)) : List (ClockAtom ι L) :=
  [ClockAtom.normalization] ++ ls.map .nonnegativePopulation ++
  [false,true].flatMap (fun b =>
    ps.map (.popGuard b) ++ gs.map (.gramGuard b) ++
    es.flatMap (fun l => rs.flatMap (fun i => rs.map (.factorization b l i))) ++
    ts.flatMap (fun t => bs.flatMap (fun i => bs.map (.isometry b t i))) ++
    cs.flatMap (fun i => cs.map (.channel b i)))

omit [Fintype ι] in
theorem clockAtomList_complete (ls : List L) (ps : List (PopComparison ι L))
    (gs : List (GramComparison ι L)) (es : List (ClockEnvLabel ι L))
    (rs : List (ClockRow ι)) (ts : List (ClockTimeLabel ι L))
    (bs : List (Branch ι Unit Unit)) (cs : List (ι × ι))
    (hl : ∀ x, x ∈ ls) (hp : ∀ x, x ∈ ps) (hg : ∀ x, x ∈ gs)
    (he : ∀ x, x ∈ es) (hr : ∀ x, x ∈ rs) (ht : ∀ x, x ∈ ts)
    (hb : ∀ x, x ∈ bs) (hc : ∀ x, x ∈ cs) (z : ClockAtom ι L) :
    z ∈ clockAtomList ls ps gs es rs ts bs cs := by
  cases z with
  | normalization => simp [clockAtomList]
  | nonnegativePopulation l => simp [clockAtomList,hl]
  | popGuard b k => cases b <;> simp [clockAtomList,hp]
  | gramGuard b k => cases b <;> simp [clockAtomList,hg]
  | factorization b l i j => cases b <;> simp [clockAtomList,he,hr]
  | isometry b s i j => cases b <;> simp [clockAtomList,ht,hb]
  | channel b x y => cases b <;> simp [clockAtomList,hc]

#print axioms clockWordList_complete
#print axioms clockTupleList_complete
#print axioms clockAtomList_complete
end Vienna46
