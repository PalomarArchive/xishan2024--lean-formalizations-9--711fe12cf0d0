module
public import Vienna46.ClockRCFAxiomSyntax
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Algebra.Ring.Basic

@[expose] public section
namespace Vienna46
open FirstOrder FirstOrder.Language

abbrev ClockOrderedLanguage := Language.ring.sum Language.order
abbrev ClockOrderedTerm (n : ℕ) := ClockOrderedLanguage.Term (Empty ⊕ Fin n)
abbrev ClockOrderedFormula (n : ℕ) := ClockOrderedLanguage.BoundedFormula Empty n

def clockOrderedZero {n : ℕ} : ClockOrderedTerm n :=
  .func (.inl Ring.zeroFunc) Fin.elim0

def clockOrderedOne {n : ℕ} : ClockOrderedTerm n :=
  .func (.inl Ring.oneFunc) Fin.elim0

def clockOrderedAdd {n : ℕ} (a b : ClockOrderedTerm n) : ClockOrderedTerm n :=
  .func (.inl Ring.addFunc) ![a,b]

def clockOrderedMul {n : ℕ} (a b : ClockOrderedTerm n) : ClockOrderedTerm n :=
  .func (.inl Ring.mulFunc) ![a,b]

def clockOrderedNeg {n : ℕ} (a : ClockOrderedTerm n) : ClockOrderedTerm n :=
  .func (.inl Ring.negFunc) ![a]

def clockOrderedOfNat {n : ℕ} : ℕ → ClockOrderedTerm n
  | 0 => clockOrderedZero
  | q+1 => clockOrderedAdd (clockOrderedOfNat q) clockOrderedOne

def clockOrderedOfInt {n : ℕ} : ℤ → ClockOrderedTerm n
  | .ofNat q => clockOrderedOfNat q
  | .negSucc q => clockOrderedNeg (clockOrderedOfNat (q+1))

def clockOrderedTerm {n m : ℕ} (f : Fin n → Fin m) : ClockRingExpr (Fin n) → ClockOrderedTerm m
  | .constant q => clockOrderedOfInt q
  | .variable i => .var (.inr (f i))
  | .plus a b => clockOrderedAdd (clockOrderedTerm f a) (clockOrderedTerm f b)
  | .minus a b => clockOrderedAdd (clockOrderedTerm f a) (clockOrderedNeg (clockOrderedTerm f b))
  | .times a b => clockOrderedMul (clockOrderedTerm f a) (clockOrderedTerm f b)

def clockOrderedLe {n : ℕ} (a b : ClockOrderedTerm n) : ClockOrderedFormula n :=
  .rel (leSymb : ClockOrderedLanguage.Relations 2) ![a,b]

def clockOrderedFormula : {n m : ℕ} → (Fin n → Fin m) → ClockRingFormula n → ClockOrderedFormula m
  | _, _, _, .truth => (BoundedFormula.falsum : ClockOrderedFormula _).not
  | _, _, f, .sign .zero p => .equal (clockOrderedTerm f p) clockOrderedZero
  | _, _, f, .sign .positive p => (clockOrderedLe (clockOrderedTerm f p) clockOrderedZero).not
  | _, _, f, .sign .nonnegative p => clockOrderedLe clockOrderedZero (clockOrderedTerm f p)
  | _, _, f, .conj a b => clockOrderedFormula f a ⊓ clockOrderedFormula f b
  | _, _, f, .neg a => (clockOrderedFormula f a).not
  | _, m, f, .existsVar a =>
    (clockOrderedFormula (Fin.cons (Fin.last m) (fun i => (f i).castSucc)) a).ex

section Semantics

variable {R : Type} [Ring R] [LinearOrder R] [Ring.CompatibleRing R]
variable [Language.order.Structure R] [ClockOrderedLanguage.OrderedStructure R]

omit [LinearOrder R] [ClockOrderedLanguage.OrderedStructure R] in
theorem clockOrderedOfNat_realize (n : ℕ) (v : Empty ⊕ Fin n → R) (q : ℕ) :
    (clockOrderedOfNat q).realize v = (q : R) := by
  induction q with
  | zero =>
    simp [clockOrderedOfNat,clockOrderedZero,Term.realize]
  | succ q ih =>
    simp [clockOrderedOfNat,clockOrderedAdd,clockOrderedOne,Term.realize,ih,Nat.cast_succ]

omit [LinearOrder R] [ClockOrderedLanguage.OrderedStructure R] in
theorem clockOrderedOfInt_realize (n : ℕ) (v : Empty ⊕ Fin n → R) (q : ℤ) :
    (clockOrderedOfInt q).realize v = (q : R) := by
  cases q with
  | ofNat q => simp [clockOrderedOfInt,clockOrderedOfNat_realize]
  | negSucc q =>
    simp [clockOrderedOfInt,clockOrderedNeg,Term.realize,clockOrderedOfNat_realize,Int.cast_negSucc]

theorem clockOrderedTerm_realize {n m : ℕ} (f : Fin n → Fin m)
    (p : ClockRingExpr (Fin n)) (v : Fin m → R) :
    (clockOrderedTerm f p).realize (Sum.elim Empty.elim v) = p.eval (v ∘ f) := by
  induction p <;> simp_all only [clockOrderedTerm,clockOrderedOfInt_realize,
    clockOrderedAdd,clockOrderedNeg,clockOrderedMul,Term.realize,funMap_sumInl,
    Ring.CompatibleRing.funMap_add,Ring.CompatibleRing.funMap_neg,Ring.CompatibleRing.funMap_mul,
    Matrix.cons_val_zero,Matrix.cons_val_one,Sum.elim_inr,Function.comp_apply,
    ClockRingExpr.eval,sub_eq_add_neg]

theorem clockOrderedFormula_realize :
    ∀ {n m} (f : Fin n → Fin m) (a : ClockRingFormula n) (v : Fin m → R),
      (clockOrderedFormula f a).Realize Empty.elim v ↔ a.HoldsIn (v ∘ f)
  | _, _, _, .truth, _ => by simp [clockOrderedFormula,ClockRingFormula.HoldsIn,BoundedFormula.Realize]
  | _, _, f, .sign s p, v => by
    cases s <;>
      simp [clockOrderedFormula,clockOrderedLe,ClockRingFormula.HoldsIn,BoundedFormula.Realize,
        clockOrderedTerm_realize,clockOrderedZero,Term.realize]
  | _, _, f, .conj a b, v => by
    simp [clockOrderedFormula,ClockRingFormula.HoldsIn,
      clockOrderedFormula_realize f a v,clockOrderedFormula_realize f b v]
  | _, _, f, .neg a, v => by
    simp [clockOrderedFormula,ClockRingFormula.HoldsIn,clockOrderedFormula_realize f a v]
  | _, _, f, .existsVar a, v => by
    simp only [clockOrderedFormula,BoundedFormula.realize_ex,ClockRingFormula.HoldsIn,
      clockOrderedFormula_realize]
    apply exists_congr
    intro x
    have h : (Fin.snoc v x) ∘ Fin.cons (Fin.last _) (fun i => (f i).castSucc) =
        Fin.cons x (v ∘ f) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [Function.comp_def]
    rw [h]

theorem clockOrderedSentence_realize (a : ClockRingFormula 0) :
    R ⊨ clockOrderedFormula id a ↔ a.HoldsIn (Fin.elim0 : Fin 0 → R) := by
  rw [Sentence.Realize,Formula.Realize]
  have he : (default : Empty → R) = Empty.elim := funext fun x => x.elim
  rw [he,clockOrderedFormula_realize]
  rfl

end Semantics

#print axioms clockOrderedSentence_realize
end Vienna46
