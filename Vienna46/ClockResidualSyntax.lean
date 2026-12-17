module
public import Vienna46.ClockComplexPolyExpr

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
open Polynomial
open ClockComplexPolyExpr

structure ClockIndexList (I : Type) where
  items : List I
  nodup : items.Nodup
  complete : ListComplete items

def clockFinIndexList (k : ℕ) : ClockIndexList (Fin k) :=
  ⟨List.finRange k,List.nodup_finRange k,fun _ => List.mem_finRange _⟩

namespace ClockClockResidualSyntax

variable {Y ι A T : Type} {s : A → ℕ}

def iExpr : ClockComplexExpr Y := (0,1)

@[simp] theorem eval_iExpr (v : Y → ℝ) : (iExpr : ClockComplexExpr Y).eval v = Complex.I := by
  apply Complex.ext <;> simp [iExpr,ClockComplexExpr.eval]

def hermAlpha (h : ClockRingExpr Y) (b : Bool) : ClockComplexExpr Y :=
  if b then (0,h) else (h,0)

theorem hermAlpha_eval (v : Y → ℝ) (h : ClockRingExpr Y) (hh : h.eval v = 1/2) (b : Bool) :
    (hermAlpha h b).eval v = clockHermAlpha b := by
  cases b <;> apply Complex.ext <;>
    simp [hermAlpha,clockHermAlpha,ClockComplexExpr.eval,hh,Complex.normSq]

def hermBasis {I : Type} [DecidableEq I] (h : ClockRingExpr Y) (k : ClockHermCoord I)
    (i j : I) : ClockComplexExpr Y :=
  (if i=k.1 ∧ j=k.2.1 then hermAlpha h k.2.2 else .zero).add
    (if j=k.1 ∧ i=k.2.1 then (hermAlpha h k.2.2).star else .zero)

theorem hermBasis_eval {I : Type} [DecidableEq I] (v : Y → ℝ) (h : ClockRingExpr Y) (hh : h.eval v = 1/2)
    (k : ClockHermCoord I) (i j : I) : (hermBasis h k i j).eval v = clockHermBasis k i j := by
  classical
  simp only [hermBasis,clockHermBasis,Matrix.of_apply,ClockComplexExpr.eval_add]
  congr 1
  all_goals split_ifs <;> simp [hermAlpha_eval _ _ hh]

def supportedPoly (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (h : ClockRingExpr Y) (g : ClockPencilCoord ι A s → ClockComplexPolyExpr Y)
    (a : A) (i j : Fin (s a)) : ClockComplexPolyExpr Y :=
  sum (ks a).items fun k => mul (c (hermBasis h k i j)) (g (clockBlockCoord a k))

theorem supportedPoly_represents (v : Y → ℝ)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (h : ClockRingExpr Y) (hh : h.eval v = 1/2)
    (g : ClockPencilCoord ι A s → ClockComplexPolyExpr Y) (G : ClockPencilCoord ι A s → ℂ[X])
    (hg : ∀ k, Represents v (g k) (G k)) (a : A) (i j : Fin (s a)) :
    Represents v (supportedPoly ks h g a i j) (clockSupportedPoly G a i j) := by
  apply represents_sum _ (ks a).nodup (ks a).complete
  intro k
  have H := represents_c v (hermBasis h k i j)
  rw [hermBasis_eval _ _ hh] at H
  exact H.mul (hg _)

def lift (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (h : ClockRingExpr Y) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) (ClockComplexExpr Y))
    (g : ClockPencilCoord ι A s → ClockComplexPolyExpr Y)
    (a : A) (r r' : ClockRow ι) : ClockComplexPolyExpr Y :=
  let Is := List.finRange (s a)
  sum Is fun j => mul
    (sum Is fun i => mul (c (W a r i)) (supportedPoly ks h g a i j))
    (c (W a r' j).star)

theorem lift_represents (v : Y → ℝ)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (h : ClockRingExpr Y) (hh : h.eval v = 1/2)
    (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) (ClockComplexExpr Y))
    (g : ClockPencilCoord ι A s → ClockComplexPolyExpr Y) (G : ClockPencilCoord ι A s → ℂ[X])
    (hg : ∀ k, Represents v (g k) (G k)) (a : A) (r r' : ClockRow ι) :
    Represents v (lift ks h W g a r r')
      (clockPencilLift (fun a i j => (W a i j).eval v) G a r r') := by
  simp only [clockPencilLift,matrixPolyLift,Matrix.mul_apply,Matrix.map_apply]
  apply represents_sum _ (List.nodup_finRange _) (fun _ => List.mem_finRange _)
  intro j
  have hi := represents_c v (W a r' j).star
  rw [ClockComplexExpr.eval_star] at hi
  refine Represents.mul ?_ hi
  apply represents_sum _ (List.nodup_finRange _) (fun _ => List.mem_finRange _)
  intro i
  exact (represents_c v _).mul (supportedPoly_represents v ks h hh g G hg a i j)

def tail (g : ClockPencilCoord ι A s → ClockComplexPolyExpr Y) (x y : ι×ι) :
    ClockComplexPolyExpr Y :=
  add (g (clockTailIndex x y false)) (mul (c iExpr) (g (clockTailIndex x y true)))

theorem tail_represents (v : Y → ℝ)
    (g : ClockPencilCoord ι A s → ClockComplexPolyExpr Y) (G : ClockPencilCoord ι A s → ℂ[X])
    (hg : ∀ k, Represents v (g k) (G k)) (x y : ι×ι) :
    Represents v (tail g x y) (clockPencilTail G x y) := by
  have hi := represents_c v (iExpr : ClockComplexExpr Y)
  rw [eval_iExpr] at hi
  exact (hg _).add (hi.mul (hg _))

def clearingTerm (B : ℕ) (q : ℤ) : ClockComplexPolyExpr Y :=
  mul (pow x ((B:ℤ)+q).toNat) (pow (sub (c .one) x) ((B:ℤ)-q).toNat)

theorem clearingTerm_represents (v : Y → ℝ) (B : ℕ) (q : ℤ) :
    Represents v (clearingTerm B q) (clockClearingTerm B q) := by
  have H := represents_c v ClockComplexExpr.one
  rw [ClockComplexExpr.eval_one,map_one] at H
  exact ((represents_x v).pow _).mul ((H.sub (represents_x v)).pow _)

variable [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A] [DecidableEq T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

def residual (il : ClockIndexList ι) (al : ClockIndexList A)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (B : ℕ) (outLoc : A → ι → T) (inLoc : ι → T) (outQuot : A → ι → ℤ) (inQuot : ι → ℤ)
    (h t : ClockRingExpr Y) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) (ClockComplexExpr Y))
    (J : Matrix (ι×ι) (ι×ι) (ClockComplexExpr Y))
    (g : ClockPencilCoord ι A s → ClockComplexPolyExpr Y)
    (r : ClockEquation ι T) : ClockComplexPolyExpr Y :=
  match r with
  | .inl (τ,i,i') =>
    sub
      (sum il.items fun j => sum al.items fun a =>
        if outLoc a j=τ then
          mul (clearingTerm B (outQuot a j)) (lift ks h W g a (row i () () j) (row i' () () j))
        else c .zero)
      (mul (g clockScalarCoord)
        (if i=i' ∧ inLoc i=τ then
          mul (mul (clearingTerm B (inQuot i)) (pow x M)) (pow (sub (c .one) x) M)
        else c .zero))
  | .inr (i,j) =>
    sub
      (sub (sum al.items fun a => lift ks h W g a (row i.1 () () i.2) (row j.1 () () j.2))
        (mul (c ((ClockComplexExpr.real t).mul (J i j))) (g clockScalarCoord)))
      (mul (sub x (c (ClockComplexExpr.real h))) (tail g i j))

theorem represents_zero (v : Y → ℝ) : Represents v (c .zero) 0 := by
  simpa using represents_c v ClockComplexExpr.zero

theorem represents_one (v : Y → ℝ) : Represents v (c .one) 1 := by
  simpa using represents_c v ClockComplexExpr.one

theorem residual_represents (v : Y → ℝ) (il : ClockIndexList ι) (al : ClockIndexList A)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (h t : ClockRingExpr Y) (hh : h.eval v = 1/2) (ht : t.eval v = 1/(4^M))
    (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) (ClockComplexExpr Y))
    (J : Matrix (ι×ι) (ι×ι) (ClockComplexExpr Y))
    (g : ClockPencilCoord ι A s → ClockComplexPolyExpr Y) (G : ClockPencilCoord ι A s → ℂ[X])
    (hg : ∀ k, Represents v (g k) (G k)) (r : ClockEquation ι T) :
    Represents v (residual (M:=M) il al ks (clockClearingBound Q P) P.outLoc P.inLoc P.outQuot P.inQuot h t W J g r)
      (clockPencilResidual Q P (ClockComplexExpr.evalMat v J) (fun a i j => (W a i j).eval v) r G) := by
  cases r with
  | inl τ =>
    rcases τ with ⟨τ,i,i'⟩
    simp only [residual,clockPencilResidual,clockClearedLHS,clockClearedRHS]
    apply Represents.sub
    · apply represents_sum _ il.nodup il.complete
      intro j
      apply represents_sum _ al.nodup al.complete
      intro a
      split_ifs
      · exact (clearingTerm_represents v _ _).mul (lift_represents v ks h hh W g G hg _ _ _)
      · exact represents_zero v
    · apply (hg _).mul
      split_ifs
      · exact ((clearingTerm_represents v _ _).mul ((represents_x v).pow _)).mul
          (((represents_one v).sub (represents_x v)).pow _)
      · exact represents_zero v
  | inr ij =>
    rcases ij with ⟨i,j⟩
    simp only [residual,clockPencilResidual]
    apply Represents.sub
    · apply Represents.sub
      · exact represents_sum _ al.nodup al.complete (fun _ => lift_represents v ks h hh W g G hg _ _ _)
      · apply Represents.mul _ (hg _)
        simpa [ClockComplexExpr.evalMat,ht] using represents_c v ((ClockComplexExpr.real t).mul (J i j))
    · apply Represents.mul _ (tail_represents v g G hg i j)
      apply (represents_x v).sub
      have H := represents_c v (ClockComplexExpr.real h)
      simpa [hh,Complex.ofReal_div] using H

end ClockClockResidualSyntax
end Vienna46
