module
public import Vienna46.ClockFirstOrderSyntax

@[expose] public section
namespace Vienna46
namespace ClockRingExpr

theorem eval_cast_int {X : Type} (v : X → ℤ) (p : ClockRingExpr X) :
    p.eval (fun x => (v x : ℝ)) = ((p.eval v : ℤ) : ℝ) := by
  induction p <;> simp_all [eval,Int.cast_add,Int.cast_sub,Int.cast_mul]

end ClockRingExpr

namespace ClockSign

def testInt : ClockSign → ℤ → Bool
  | .zero, z => decide (z = 0)
  | .positive, z => decide (0 < z)
  | .nonnegative, z => decide (0 ≤ z)

theorem testInt_correct (s : ClockSign) (z : ℤ) : s.testInt z = true ↔ s.accepts (z : ℝ) := by
  cases s <;> simp [testInt, accepts]

end ClockSign

namespace ClockRingFormula

def IsQF : {n : ℕ} → ClockRingFormula n → Prop
  | _, .truth => True
  | _, .sign .. => True
  | _, .conj φ ψ => IsQF φ ∧ IsQF ψ
  | _, .neg φ => IsQF φ
  | _, .existsVar _ => False

def evalInt : {n : ℕ} → ClockRingFormula n → (Fin n → ℤ) → Bool
  | _, .truth, _ => true
  | _, .sign s p, v => s.testInt (p.eval v)
  | _, .conj φ ψ, v => evalInt φ v && evalInt ψ v
  | _, .neg φ, v => !(evalInt φ v)
  | _, .existsVar _, _ => false

theorem evalInt_correct :
    ∀ {n} (φ : ClockRingFormula n) (v : Fin n → ℤ), φ.IsQF →
      (φ.evalInt v = true ↔ φ.Holds (fun x => (v x : ℝ)))
  | _, .truth, _, _ => by simp [evalInt,Holds]
  | _, .sign s p, v, _ => by
    simp [evalInt,Holds,ClockRingExpr.eval_cast_int,ClockSign.testInt_correct]
  | _, .conj φ ψ, v, h => by
    simp [evalInt,Holds,evalInt_correct φ v h.1,evalInt_correct ψ v h.2]
  | _, .neg φ, v, h => by
    have e := evalInt_correct φ v h
    simp [evalInt,Holds,← e]
  | _, .existsVar _, _, h => False.elim h

/-- Execute an external or independently verified quantifier-elimination
function followed by ordinary integer evaluation. Nothing in this interface
asserts the existence of the eliminator. -/
def decideClosed (qe : ClockRingFormula 0 → ClockRingFormula 0) (φ : ClockRingFormula 0) : Bool :=
  (qe φ).evalInt Fin.elim0

theorem decideClosed_correct (qe : ClockRingFormula 0 → ClockRingFormula 0)
    (hq : ∀ φ, (qe φ).IsQF) (hs : ∀ φ, (qe φ).Holds Fin.elim0 ↔ φ.Holds Fin.elim0)
    (φ : ClockRingFormula 0) :
    decideClosed qe φ = true ↔ φ.Holds Fin.elim0 := by
  rw [decideClosed,evalInt_correct _ _ (hq φ)]
  have h : (fun x => ((Fin.elim0 x : ℤ) : ℝ)) = Fin.elim0 :=
    funext fun j => j.elim0
  rw [h,hs]

end ClockRingFormula

#print axioms ClockRingFormula.decideClosed_correct
end Vienna46
