module
public import Vienna46.ClockLKCertificate
public import Foundation.FirstOrder.LK.Completeness
public import Vienna46.ClockOrderedRingLanguage

@[expose] public section
namespace Vienna46
abbrev FFLFO := FFL.FirstOrder.Language

inductive ClockFFLRelation : ℕ → Type
  | eq : ClockFFLRelation 2
  | le : ClockFFLRelation 2
  deriving DecidableEq

def clockFFLLanguage : FFLFO := ⟨FirstOrder.ringFunc, ClockFFLRelation⟩

instance : FFL.FirstOrder.Language.Eq clockFFLLanguage := ⟨.eq⟩

instance (n : ℕ) : DecidableEq (clockFFLLanguage.Func n) :=
  inferInstanceAs (DecidableEq (FirstOrder.ringFunc n))

instance (n : ℕ) : DecidableEq (clockFFLLanguage.Rel n) :=
  inferInstanceAs (DecidableEq (ClockFFLRelation n))

def clockFFLFuncList : (n : ℕ) → List (clockFFLLanguage.Func n)
  | 0 => [.zero,.one]
  | 1 => [.neg]
  | 2 => [.add,.mul]
  | _+3 => []

def clockFFLRelList : (n : ℕ) → List (clockFFLLanguage.Rel n)
  | 2 => [.eq,.le]
  | _ => []

theorem clockFFLFuncList_complete {n : ℕ} (f : clockFFLLanguage.Func n) :
    f ∈ clockFFLFuncList n := by
  change FirstOrder.ringFunc n at f
  cases f <;> first | exact .head _ | exact .tail _ (.head _)

theorem clockFFLRelList_complete {n : ℕ} (r : clockFFLLanguage.Rel n) :
    r ∈ clockFFLRelList n := by
  change ClockFFLRelation n at r
  cases r <;> first | exact .head _ | exact .tail _ (.head _)

instance : FFL.FirstOrder.Language.Encodable clockFFLLanguage where
  func := fun n => Encodable.encodableOfList (clockFFLFuncList n) clockFFLFuncList_complete
  rel := fun n => Encodable.encodableOfList (clockFFLRelList n) clockFFLRelList_complete

@[instance_reducible]
def clockMathlibFromFFL (M : Type) [s : FFL.FirstOrder.Tarski.Structure clockFFLLanguage M] :
    ClockOrderedLanguage.Structure M where
  funMap
    | .inl f, v => s.func f v
    | .inr z, _ => nomatch z
  RelMap
    | .inl z, _ => nomatch z
    | .inr .le, v => s.rel .le v

@[instance_reducible]
def clockFFLFromMathlib (M : Type) [s : ClockOrderedLanguage.Structure M] :
    FFL.FirstOrder.Tarski.Structure clockFFLLanguage M where
  func := fun {_} f v => s.funMap (.inl f) v
  rel
    | _, .eq, v => v 0 = v 1
    | _, .le, v => s.RelMap (.inr .le) v

abbrev ClockFFLTerm (n : ℕ) := FFL.FirstOrder.Semiterm clockFFLLanguage Empty n
abbrev ClockFFLFormula (n : ℕ) := FFL.FirstOrder.Semisentence clockFFLLanguage n

def clockToFFLTerm {n m : ℕ} (j : Fin n → Fin m) : ClockOrderedTerm n → ClockFFLTerm m
  | .var (.inl h) => h.elim
  | .var (.inr i) => .bvar (j i)
  | .func (.inl f) terms => .func f (fun i => clockToFFLTerm j (terms i))
  | .func (.inr h) _ => nomatch h

def clockToFFLFormula : {n m : ℕ} → (Fin n → Fin m) → ClockOrderedFormula n → ClockFFLFormula m
  | _, _, _, .falsum => .falsum
  | _, _, j, .equal a b => .rel .eq ![clockToFFLTerm j a,clockToFFLTerm j b]
  | _, _, _, .rel (.inl r) _ => nomatch r
  | _, _, j, .rel (.inr .le) ts => .rel .le (fun i => clockToFFLTerm j (ts i))
  | _, _, j, .imp f g => .or (clockToFFLFormula j f).neg (clockToFFLFormula j g)
  | _, _, j, .all f => .all (clockToFFLFormula (Fin.snoc (fun i => (j i).succ) 0) f)

section
variable {M : Type} [s : FFL.FirstOrder.Tarski.Structure clockFFLLanguage M]
variable [FFL.FirstOrder.Tarski.Structure.Eq clockFFLLanguage M]

omit [FFL.FirstOrder.Tarski.Structure.Eq clockFFLLanguage M] in
theorem clockToFFLTerm_realize {n m : ℕ} (j : Fin n → Fin m)
    (t : ClockOrderedTerm n) (v : Fin m → M) :
    (clockToFFLTerm j t).val v Empty.elim =
      @FirstOrder.Language.Term.realize ClockOrderedLanguage M (clockMathlibFromFFL M) _ (Sum.elim Empty.elim (v ∘ j)) t := by
  induction t with
  | var t =>
    rcases t with e|i
    · exact e.elim
    · rfl
  | func f t ih =>
    rcases f with f|z
    · simp only [clockToFFLTerm,FirstOrder.Language.Term.realize]
      exact congrArg (s.func f) (funext ih)
    · cases z

theorem clockToFFLFormula_realize :
    ∀ {n m} (j : Fin n → Fin m) (a : ClockOrderedFormula n) (v : Fin m → M),
      (clockToFFLFormula j a).EvalAux s Empty.elim v ↔
      @FirstOrder.Language.BoundedFormula.Realize ClockOrderedLanguage M
        (clockMathlibFromFFL M) _ _ a Empty.elim (v ∘ j)
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, j, .equal a b, v => by
    simp only [clockToFFLFormula,FFL.FirstOrder.Semiformula.EvalAux,FirstOrder.Language.BoundedFormula.Realize]
    have h := FFL.FirstOrder.Tarski.Structure.Eq.eq (L:=clockFFLLanguage)
      ((clockToFFLTerm j a).val v Empty.elim) ((clockToFFLTerm j b).val v Empty.elim)
    change s.rel .eq _ ↔ _ at h
    have hvec : (fun i => (![clockToFFLTerm j a,clockToFFLTerm j b] i).val v Empty.elim) =
        ![(clockToFFLTerm j a).val v Empty.elim,(clockToFFLTerm j b).val v Empty.elim] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
    simpa [clockToFFLTerm_realize] using h
  | _, _, _, .rel (.inl r) _, _ => nomatch r
  | _, _, j, .rel (.inr .le) ts, v => by
    simp only [clockToFFLFormula,FFL.FirstOrder.Semiformula.EvalAux,
      FirstOrder.Language.BoundedFormula.Realize,clockToFFLTerm_realize]
    rfl
  | _, _, j, .imp a b, v => by
    classical
    simp [clockToFFLFormula,FirstOrder.Language.BoundedFormula.Realize,
      FFL.FirstOrder.Semiformula.EvalAux,← FFL.FirstOrder.Semiformula.neg_eq,
      clockToFFLFormula_realize,imp_iff_not_or]
  | _, _, j, .all a, v => by
    simp only [clockToFFLFormula,FirstOrder.Language.BoundedFormula.Realize,
      FFL.FirstOrder.Semiformula.EvalAux,clockToFFLFormula_realize]
    apply forall_congr'
    intro x
    have h : Fin.cons x v ∘ Fin.snoc (fun i => (j i).succ) (0 : Fin (_+1)) =
        Fin.snoc (v ∘ j) x := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_def]
    letI := clockMathlibFromFFL M
    change a.Realize Empty.elim (Fin.cons x v ∘ _) ↔ _
    rw [h]

end

end Vienna46
