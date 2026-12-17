module
public import Vienna46.ClockFirstOrderSyntax

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

namespace ClockRingFormula

def HoldsIn {R : Type} [Ring R] [LT R] [LE R] :
    {n : ℕ} → ClockRingFormula n → (Fin n → R) → Prop
  | _, .truth, _ => True
  | _, .sign s p, v =>
    match s with
    | .zero => p.eval v = 0
    | .positive => 0 < p.eval v
    | .nonnegative => 0 ≤ p.eval v
  | _, .conj f g, v => HoldsIn f v ∧ HoldsIn g v
  | _, .neg f, v => ¬ HoldsIn f v
  | _, .existsVar f, v => ∃ x, HoldsIn f (Fin.cons x v)

theorem holdsInReal_eq {n : ℕ} (φ : ClockRingFormula n) (v : Fin n → ℝ) :
    φ.HoldsIn v ↔ φ.Holds v := by
  induction φ with
  | truth => rfl
  | sign s p => cases s <;> rfl
  | conj f g hf hg => simp [HoldsIn,Holds,hf,hg]
  | neg f hf => simp [HoldsIn,Holds,hf]
  | existsVar f hf => simp [HoldsIn,Holds,hf]

def forallVar {n : ℕ} (φ : ClockRingFormula (n+1)) : ClockRingFormula n :=
  .neg (.existsVar (.neg φ))

def implication {n : ℕ} (φ ψ : ClockRingFormula n) : ClockRingFormula n :=
  .neg (.conj φ (.neg ψ))

theorem forallVar_holdsIn {R : Type} [Ring R] [LT R] [LE R] {n : ℕ}
    (φ : ClockRingFormula (n+1)) (v : Fin n → R) :
    φ.forallVar.HoldsIn v ↔ ∀ x, φ.HoldsIn (Fin.cons x v) := by
  classical
  simp [forallVar,HoldsIn]

theorem implication_holdsIn {R : Type} [Ring R] [LT R] [LE R] {n : ℕ}
    (φ ψ : ClockRingFormula n) (v : Fin n → R) :
    (implication φ ψ).HoldsIn v ↔ (φ.HoldsIn v → ψ.HoldsIn v) := by
  classical
  simp [implication,HoldsIn]

def closeUniversal : (n : ℕ) → ClockRingFormula n → ClockRingFormula 0
  | 0, φ => φ
  | n+1, φ => closeUniversal n φ.forallVar

theorem closeUniversal_holdsIn {R : Type} [Ring R] [LT R] [LE R] :
    ∀ n (φ : ClockRingFormula n), (closeUniversal n φ).HoldsIn (Fin.elim0 : Fin 0 → R) ↔
      ∀ v : Fin n → R, φ.HoldsIn v := by
  intro n
  induction n with
  | zero =>
    intro φ
    constructor
    · intro h v
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      exact hv ▸ h
    · intro h
      exact h _
  | succ n ih =>
    intro φ
    rw [closeUniversal,ih]
    simp only [forallVar_holdsIn]
    constructor
    · intro h v
      have hv : Fin.cons (v 0) (fun i => v i.succ) = v := Fin.cons_self_tail v
      exact hv ▸ h (fun i => v i.succ) (v 0)
    · intro h v x
      exact h (Fin.cons x v)

end ClockRingFormula

namespace ClockRingExpr

def power {X : Type} (p : ClockRingExpr X) : ℕ → ClockRingExpr X
  | 0 => 1
  | n+1 => power p n * p

theorem eval_power {X R : Type} [Ring R] (v : X → R) (p : ClockRingExpr X) (n : ℕ) :
    (p.power n).eval v = (p.eval v)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power,ih,pow_succ]

end ClockRingExpr

/-- A universally quantified root axiom with nonzero leading coefficient.
The same effective schema is used for each odd degree. -/
def clockOddRootSentence (d : ℕ) : ClockRingFormula 0 :=
  ClockRingFormula.closeUniversal (d+1)
    (ClockRingFormula.implication (.neg (.sign .zero (.variable (Fin.last d))))
      (.existsVar (.sign .zero
        (ClockRingExpr.sum (List.finRange (d+1)) (fun j =>
          .variable j.succ * ((.variable 0 : ClockRingExpr (Fin (d+1+1))).power j.val))))))

theorem clockOddRootSentence_holdsIn {R : Type} [CommRing R] [LT R] [LE R] (d : ℕ) :
    (clockOddRootSentence d).HoldsIn (Fin.elim0 : Fin 0 → R) ↔
      ∀ c : Fin (d+1) → R, c (Fin.last d) ≠ 0 → ∃ x : R, (∑ j, c j * x^j.val)=0 := by
  rw [clockOddRootSentence,ClockRingFormula.closeUniversal_holdsIn]
  simp only [ClockRingFormula.implication_holdsIn,ClockRingFormula.HoldsIn,
    ClockRingExpr.eval_variable,ne_eq]
  have H (c : Fin (d+1) → R) (x : R) :
      ClockRingExpr.eval (Fin.cons x c)
        (ClockRingExpr.sum (List.finRange (d+1)) (fun j =>
          .variable j.succ * ((.variable 0 : ClockRingExpr (Fin (d+1+1))).power j.val))) =
          ∑ j, c j * x^j.val := by
    rw [ClockRingExpr.eval_sum_complete]
    · simp [ClockRingExpr.eval_power]
    · exact List.nodup_finRange _
    · intro j
      exact List.mem_finRange j
  simp_rw [H]

noncomputable def clockRcfPoly {R : Type} [Semiring R] (d : ℕ) (c : Fin (d+1) → R) : R[X] :=
  ∑ i, monomial i.val (c i)

theorem clockRcfPoly_degree {R : Type} [Semiring R] (d : ℕ) (c : Fin (d+1) → R)
    (h : c (Fin.last d) ≠ 0) : (clockRcfPoly d c).natDegree = d := by
  classical
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  · apply le_natDegree_of_ne_zero
    rw [clockRcfPoly,finsetSum_coeff,Finset.sum_eq_single (Fin.last d)]
    · simpa only [coeff_monomial,Fin.val_last,ite_true] using h
    · intro i _ hi
      rw [coeff_monomial,ite_eq_right]
      intro he
      exact hi (Fin.ext he)
    · simp

theorem clockOddRootAxioms_iff {R : Type} [CommRing R] [LT R] [LE R] :
    (∀ d, Odd d → (clockOddRootSentence d).HoldsIn (Fin.elim0 : Fin 0 → R)) ↔
      ∀ p : R[X], Odd p.natDegree → ∃ x : R, p.IsRoot x := by
  simp_rw [clockOddRootSentence_holdsIn]
  constructor
  · intro h p hp
    have hlead : p.coeff p.natDegree ≠ 0 := by
      rw [← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at hp)
    obtain ⟨x,hx⟩ := h p.natDegree hp (fun i => p.coeff i.val) hlead
    refine ⟨x,?_⟩
    have hP : p = clockRcfPoly p.natDegree (fun i => p.coeff i.val) := by
      unfold clockRcfPoly
      rw [← Finset.sum_range (fun i => monomial i (p.coeff i))]
      exact p.as_sum_range
    rw [Polynomial.IsRoot,hP,clockRcfPoly,eval_finsetSum]
    simpa only [eval_monomial] using hx
  · intro h d hd c hc
    let p := clockRcfPoly d c
    have hp : Odd p.natDegree := by simpa [p,clockRcfPoly_degree _ _ hc] using hd
    obtain ⟨x,hx⟩ := h p hp
    exact ⟨x,by simpa only [Polynomial.IsRoot,p,clockRcfPoly,eval_finsetSum,eval_monomial] using hx⟩

def clockNonnegativeSquareSentence : ClockRingFormula 0 :=
  ClockRingFormula.closeUniversal 1
    (ClockRingFormula.implication (.sign .nonnegative (.variable 0))
      (.existsVar (.sign .zero (.variable 0 * .variable 0 - .variable 1))))

theorem clockNonnegativeSquareSentence_holdsIn {R : Type} [Ring R] [LT R] [LE R] :
    clockNonnegativeSquareSentence.HoldsIn (Fin.elim0 : Fin 0 → R) ↔
      ∀ a : R, 0 ≤ a → ∃ x : R, x*x = a := by
  rw [clockNonnegativeSquareSentence,ClockRingFormula.closeUniversal_holdsIn]
  simp only [ClockRingFormula.implication_holdsIn,ClockRingFormula.HoldsIn,
    ClockRingExpr.eval_variable,ClockRingExpr.eval_sub,ClockRingExpr.eval_mul,
    Fin.cons_zero,sub_eq_zero,show (1 : Fin (1+1)) = (0 : Fin 1).succ from rfl,Fin.cons_succ]
  exact ⟨fun h a => h (fun _ => a),fun h v => h (v 0)⟩

/-- Computable positive-square and odd-root axiom family for an ambient
ordered ring. Ordered-field axioms, if working with arbitrary structures,
are separate. -/
def clockRealClosureScheme : ℕ → ClockRingFormula 0
  | 0 => clockNonnegativeSquareSentence
  | k+1 => clockOddRootSentence (2*k+1)

theorem clockRealClosureScheme_holdsIn {R : Type} [CommRing R] [LT R] [LE R] :
    (∀ n, (clockRealClosureScheme n).HoldsIn (Fin.elim0 : Fin 0 → R)) ↔
      (∀ a : R, 0 ≤ a → ∃ x : R, x*x = a) ∧
        ∀ p : R[X], Odd p.natDegree → ∃ x : R, p.IsRoot x := by
  rw [← clockNonnegativeSquareSentence_holdsIn,← clockOddRootAxioms_iff]
  constructor
  · intro h
    refine ⟨h 0,?_⟩
    rintro d ⟨k,rfl⟩
    exact h (k+1)
  · rintro ⟨h,h'⟩ (k|k)
    · exact h
    · exact h' _ ⟨k,rfl⟩

#print axioms clockOddRootAxioms_iff
#print axioms clockRealClosureScheme_holdsIn
end Vienna46
