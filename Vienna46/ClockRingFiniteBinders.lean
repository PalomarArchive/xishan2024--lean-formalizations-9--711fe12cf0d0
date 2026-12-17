module
public import Vienna46.ClockRCFAxiomSyntax

@[expose] public section
namespace Vienna46
namespace ClockRingFormula

def allList {n : ℕ} {I : Type} (l : List I) (f : I → ClockRingFormula n) :
    ClockRingFormula n :=
  l.foldr (fun i a => .conj (f i) a) .truth

def anyList {n : ℕ} {I : Type} (l : List I) (f : I → ClockRingFormula n) :
    ClockRingFormula n :=
  .neg (allList l (fun i => .neg (f i)))

theorem allList_holds {n : ℕ} {I : Type} (l : List I) (f : I → ClockRingFormula n)
    (v : Fin n → ℝ) : (allList l f).Holds v ↔ ∀ i ∈ l, (f i).Holds v := by
  induction l <;> simp_all [allList,Holds]

theorem anyList_holds {n : ℕ} {I : Type} (l : List I) (f : I → ClockRingFormula n)
    (v : Fin n → ℝ) : (anyList l f).Holds v ↔ ∃ i ∈ l, (f i).Holds v := by
  classical
  simp [anyList,Holds,allList_holds]

def extend {n : ℕ} (q : Bool) : (k : ℕ) → ClockRingFormula (n+k) → ClockRingFormula n
  | 0, a => a
  | k+1, a => extend q k (if q then .existsVar a else forallVar a)

def pack {R : Type} {n : ℕ} : (k : ℕ) → (Fin k → R) → (Fin n → R) → Fin (n+k) → R
  | 0, _, v => v
  | k+1, w, v => Fin.cons (w 0) (pack k (fun i => w i.succ) v)

def boundIdx {n : ℕ} : (k : ℕ) → Fin k → Fin (n+k)
  | 0, i => i.elim0
  | k+1, i => Fin.cases 0 (fun j => (boundIdx k j : Fin (n+k)).succ) i

def freeIdx {n : ℕ} : (k : ℕ) → Fin n → Fin (n+k)
  | 0, i => i
  | k+1, i => (freeIdx k i).succ

@[simp] theorem pack_boundIdx {R : Type} {n : ℕ} (k : ℕ)
    (w : Fin k → R) (v : Fin n → R) (i : Fin k) :
    pack k w v (boundIdx k i) = w i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih _ j

@[simp] theorem pack_freeIdx {R : Type} {n : ℕ} (k : ℕ)
    (w : Fin k → R) (v : Fin n → R) (i : Fin n) :
    pack k w v (freeIdx k i) = v i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

theorem exists_extend_holds {n : ℕ} : ∀ (k : ℕ) (a : ClockRingFormula (n+k)) (v : Fin n → ℝ),
    (extend true k a).Holds v ↔ ∃ w : Fin k → ℝ, a.Holds (pack k w v) := by
  intro k
  induction k with
  | zero => simp [extend,pack]
  | succ k ih =>
    intro a v
    simp only [extend,if_true,ih,Holds]
    constructor
    · rintro ⟨w,x,h⟩
      exact ⟨Fin.cons x w, h⟩
    · rintro ⟨w,h⟩
      exact ⟨fun j => w j.succ,w 0,h⟩

theorem forall_extend_holds {n : ℕ} : ∀ (k : ℕ) (a : ClockRingFormula (n+k)) (v : Fin n → ℝ),
    (extend false k a).Holds v ↔ ∀ w : Fin k → ℝ, a.Holds (pack k w v) := by
  intro k
  induction k with
  | zero =>
    intro a v
    exact ⟨fun h _ => h,fun h => h Fin.elim0⟩
  | succ k ih =>
    intro a v
    have huniv (u : Fin (n+k) → ℝ) : (forallVar a).Holds u ↔ ∀ x, a.Holds (Fin.cons x u) := by
      simp only [← holdsInReal_eq,forallVar_holdsIn]
    simp only [extend,Bool.false_eq_true,ite_false,ih,huniv]
    exact ⟨fun h w => h (fun j => w j.succ) (w 0),fun h w x => h (Fin.cons x w)⟩

end ClockRingFormula
end Vienna46
