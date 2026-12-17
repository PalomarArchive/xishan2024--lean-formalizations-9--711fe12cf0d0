module
public import Vienna46.ClockBoundedSyntaxSearch

@[expose] public section
namespace Vienna46

namespace ClockRingExpr
def rename {X Y : Type} (f : X → Y) : ClockRingExpr X → ClockRingExpr Y
  | .constant n => .constant n
  | .variable x => .variable (f x)
  | .plus a b => .plus (rename f a) (rename f b)
  | .minus a b => .minus (rename f a) (rename f b)
  | .times a b => .times (rename f a) (rename f b)

@[simp] theorem eval_rename {X Y R : Type} [Ring R] (f : X → Y)
    (v : Y → R) (e : ClockRingExpr X) :
    (e.rename f).eval v = e.eval (v ∘ f) := by
  induction e <;> simp_all [rename,eval,Function.comp_def]
end ClockRingExpr

/-- First-order ordered-ring syntax, with a statically checked number of
free real variables and no embedded real constants. -/
inductive ClockRingFormula : ℕ → Type
  | truth {n : ℕ} : ClockRingFormula n
  | sign {n : ℕ} (s : ClockSign) (p : ClockRingExpr (Fin n)) : ClockRingFormula n
  | conj {n : ℕ} : ClockRingFormula n → ClockRingFormula n → ClockRingFormula n
  | neg {n : ℕ} : ClockRingFormula n → ClockRingFormula n
  | existsVar {n : ℕ} : ClockRingFormula (n+1) → ClockRingFormula n

namespace ClockRingFormula

def Holds : {n : ℕ} → ClockRingFormula n → (Fin n → ℝ) → Prop
  | _, .truth, _ => True
  | _, .sign s p, v => s.accepts (p.eval v)
  | _, .conj f g, v => Holds f v ∧ Holds g v
  | _, .neg f, v => ¬ Holds f v
  | _, .existsVar f, v => ∃ x, Holds f (Fin.cons x v)

def conjunction {X : Type} {n : ℕ} (f : X → Fin n)
    (l : List (ClockSign × ClockRingExpr X)) : ClockRingFormula n :=
  l.foldr (fun (s,p) φ => .conj (.sign s (p.rename f)) φ) .truth

theorem conjunction_holds {X : Type} {n : ℕ} (f : X → Fin n)
    (l : List (ClockSign × ClockRingExpr X)) (v : Fin n → ℝ) :
    (conjunction f l).Holds v ↔ ∀ t ∈ l, t.1.accepts ((t.2).eval (v ∘ f)) := by
  induction l with
  | nil => simp [conjunction,Holds]
  | cons t l ih =>
    rcases t with ⟨s,p⟩
    simp only [conjunction,List.foldr_cons,Holds,ClockRingExpr.eval_rename,List.forall_mem_cons]
    exact and_congr_right fun _ => ih

def closeExistential : (n : ℕ) → ClockRingFormula n → ClockRingFormula 0
  | 0, φ => φ
  | n+1, φ => closeExistential n (.existsVar φ)

theorem closeExistential_holds :
    ∀ n (φ : ClockRingFormula n),
      (closeExistential n φ).Holds Fin.elim0 ↔ ∃ v, φ.Holds v := by
  intro n
  induction n with
  | zero =>
    intro φ
    constructor
    · exact fun h => ⟨Fin.elim0,h⟩
    · rintro ⟨v,h⟩
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      exact hv ▸ h
  | succ n ih =>
    intro φ
    rw [closeExistential,ih]
    constructor
    · rintro ⟨v,x,h⟩
      exact ⟨Fin.cons x v,h⟩
    · rintro ⟨v,h⟩
      exact ⟨fun i => v i.succ,v 0,Fin.cons_self_tail v ▸ h⟩

def compileExistential {X : Type} {n : ℕ} (e : X ≃ Fin n)
    (l : List (ClockSign × ClockRingExpr X)) : ClockRingFormula 0 :=
  closeExistential n (conjunction e l)

theorem compileExistential_holds {X : Type} {n : ℕ} (e : X ≃ Fin n)
    (l : List (ClockSign × ClockRingExpr X)) :
    (compileExistential e l).Holds Fin.elim0 ↔ ∃ v : X → ℝ, ∀ t ∈ l,
      t.1.accepts (t.2.eval v) := by
  rw [compileExistential,closeExistential_holds]
  simp_rw [conjunction_holds]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v ∘ e,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨v ∘ e.symm, by simpa [Function.comp_def] using hv⟩

end ClockRingFormula

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem boundedPhysicalClock_iff_firstOrderSyntax
    (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (gs : List (GapDifferenceLabel ι)) (hgs : ListComplete gs)
    (domains : (m : ℕ) → ClockSyntaxDomains ι (Fin m)) (hD : ∀ m, (domains m).Exact)
    (de : ι → ClockRootListCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (he : ∀ i x, (de i).meaning.Accepts x ↔ x = e i)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y))
    (n : ℕ → ℕ) (identify : ∀ m, ClockSymbol ι (Fin m) ≃ Fin (n m)) (r : ℕ) :
    BoundedPhysicalClock e J r ↔
      ∃ t ∈ boundedClockSystemList gs r domains de dJ,
        (ClockRingFormula.compileExistential (identify t.1) t.2).Holds Fin.elim0 := by
  rw [boundedPhysicalClock_iff_syntaxFamily e J gs hgs domains hD de dJ he hJ]
  simp only [ClockRingFormula.compileExistential_holds,clockSyntaxAccepts]

#print axioms ClockRingFormula.compileExistential_holds
#print axioms boundedPhysicalClock_iff_firstOrderSyntax
end Vienna46
