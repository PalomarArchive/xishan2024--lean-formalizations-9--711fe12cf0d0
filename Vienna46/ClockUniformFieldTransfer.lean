module

public import POLY.Semialgebraic.Projection
public import Vienna46.ClockRCFAxiomSyntax
public import Mathlib.Basic.Sign.Basic

@[expose] public section
namespace Vienna46
open MvPolynomial POLY

namespace ClockRingExpr

noncomputable def intPoly {X : Type} : ClockRingExpr X → MvPolynomial X ℤ
  | .constant z => C z
  | .variable x => MvPolynomial.X x
  | .plus a b => intPoly a + intPoly b
  | .minus a b => intPoly a - intPoly b
  | .times a b => intPoly a * intPoly b

theorem aeval_intPoly {X R : Type} [CommRing R] (v : X → R) (p : ClockRingExpr X) :
    aeval v p.intPoly = p.eval v := by
  induction p <;> simp_all [intPoly, eval]

end ClockRingExpr
namespace ClockRingFormula

theorem uniformlySemialgebraic_holdsIn :
    ∀ {n} (φ : ClockRingFormula n),
      POLY.IsUniformlySemialgebraic.{0}
        (fun R _ _ _ _ (v : Fin n → R) => φ.HoldsIn v) := by
  intro n φ
  induction φ with
  | truth =>
    exact POLY.isUniformlySemialgebraic_const True
  | sign s p =>
    cases s with
    | zero =>
      apply (POLY.isUniformlySemialgebraic_sign_eq p.intPoly 0).congr
      intro R _ _ _ _ v
      simp [ClockRingFormula.HoldsIn, ClockRingExpr.aeval_intPoly, sign_eq_zero_iff]
    | positive =>
      apply (POLY.isUniformlySemialgebraic_sign_eq p.intPoly 1).congr
      intro R _ _ _ _ v
      simp [ClockRingFormula.HoldsIn, ClockRingExpr.aeval_intPoly, sign_eq_one_iff]
    | nonnegative =>
      apply (POLY.isUniformlySemialgebraic_sign (ι := Unit) (fun _ => p.intPoly)
        (fun s => 0 ≤ s ())).congr
      intro R _ _ _ _ v
      simp [ClockRingFormula.HoldsIn, ClockRingExpr.aeval_intPoly, sign_nonneg_iff]
  | conj f g hf hg => exact hf.and hg
  | neg f hf => exact hf.not
  | @existsVar n f hf =>
    apply ((hf.comp (Fin.cons none (some : Fin n → Option (Fin n)))).exists_optionElim).congr
    intro R _ _ _ _ v
    simp only [ClockRingFormula.HoldsIn]
    apply exists_congr
    intro t
    have h : (fun o : Option (Fin n) => o.elim t v) ∘
        Fin.cons none (some : Fin n → Option (Fin n)) = Fin.cons t v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [h]

theorem closed_holdsIn_field_independent
    (R S : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S]
      (φ : ClockRingFormula 0) :
    φ.HoldsIn (Fin.elim0 : Fin 0 → R) ↔ φ.HoldsIn (Fin.elim0 : Fin 0 → S) := by
  obtain ⟨m, p, Φ, hp⟩ := uniformlySemialgebraic_holdsIn φ
  have hR : (Fin.elim0 : Fin 0 → R) = (fun _ => 0) := funext fun j => j.elim0
  have hS : (Fin.elim0 : Fin 0 → S) = (fun _ => 0) := funext fun j => j.elim0
  rw [hR,hS]
  refine (hp R _).trans (Iff.trans ?_ (hp S _).symm)
  simp only [MvPolynomial.aeval_zero', algebraMap_int_eq, Int.coe_castRingHom, sign_intCast]

end ClockRingFormula
end Vienna46
