module
public import Vienna46.ClockComplexRingExpr
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
namespace Vienna46
open Polynomial
open scoped BigOperators

abbrev ClockComplexPolyExpr (Y : Type) := ℕ → ClockComplexExpr Y

namespace ClockComplexPolyExpr
variable {Y Z I : Type}

def Represents (v : Y → ℝ) (f : ClockComplexPolyExpr Y) (p : ℂ[X]) : Prop :=
  ∀ j, (f j).eval v = p.coeff j

def c (a : ClockComplexExpr Y) : ClockComplexPolyExpr Y :=
  fun j => if j = 0 then a else .zero

def x : ClockComplexPolyExpr Y := fun j => if j = 1 then .one else .zero

def add (a b : ClockComplexPolyExpr Y) : ClockComplexPolyExpr Y :=
  fun j => (a j).add (b j)

def sub (a b : ClockComplexPolyExpr Y) : ClockComplexPolyExpr Y :=
  fun j => (a j).sub (b j)

def sum (l : List I) (a : I → ClockComplexPolyExpr Y) : ClockComplexPolyExpr Y :=
  fun j => ClockComplexExpr.sum l (fun i => a i j)

def mul (a b : ClockComplexPolyExpr Y) : ClockComplexPolyExpr Y :=
  fun j => ClockComplexExpr.sum (List.finRange (j+1)) fun i => (a i.val).mul (b (j-i.val))

def pow (a : ClockComplexPolyExpr Y) : ℕ → ClockComplexPolyExpr Y
  | 0 => c .one
  | n+1 => mul (pow a n) a

def rename (f : Y → Z) (a : ClockComplexPolyExpr Y) : ClockComplexPolyExpr Z :=
  fun j => (a j).rename f

theorem represents_c (v : Y → ℝ) (a : ClockComplexExpr Y) :
    Represents v (c a) (C (a.eval v)) := by
  intro j
  by_cases hj : j = 0 <;> simp [c,coeff_C,hj]

theorem represents_x (v : Y → ℝ) : Represents v x X := by
  intro j
  by_cases hj : j = 1 <;> simp [x,coeff_X,hj,eq_comm]

variable {v : Y → ℝ} {a b : ClockComplexPolyExpr Y} {p q : ℂ[X]}

theorem Represents.add (ha : Represents v a p) (hb : Represents v b q) :
    Represents v (add a b) (p+q) := by
  intro j
  simp only [ClockComplexPolyExpr.add,ClockComplexExpr.eval_add,ha j,hb j,coeff_add]

theorem Represents.sub (ha : Represents v a p) (hb : Represents v b q) :
    Represents v (sub a b) (p-q) := by
  intro j
  simp only [ClockComplexPolyExpr.sub,ClockComplexExpr.eval_sub,ha j,hb j,coeff_sub]

theorem Represents.mul (ha : Represents v a p) (hb : Represents v b q) :
    Represents v (mul a b) (p*q) := by
  intro j
  rw [ClockComplexPolyExpr.mul,ClockComplexExpr.eval_sum_complete _ (List.nodup_finRange _) (fun _ => List.mem_finRange _),
    coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [ClockComplexExpr.eval_mul,ha,hb]

theorem Represents.pow (ha : Represents v a p) (n : ℕ) :
    Represents v (pow a n) (p^n) := by
  induction n with
  | zero => simpa [ClockComplexPolyExpr.pow] using represents_c v ClockComplexExpr.one
  | succ n ih => rw [ClockComplexPolyExpr.pow,pow_succ]; exact ih.mul ha

theorem Represents.rename {w : Z → ℝ} {f : Y → Z} (h : Represents (w ∘ f) a p) :
    Represents w (rename f a) p := by
  intro j
  rw [ClockComplexPolyExpr.rename,ClockComplexExpr.eval_rename,h]

theorem represents_sum [Fintype I] [DecidableEq I] (v : Y → ℝ) {l : List I}
    (hn : l.Nodup) (hc : ListComplete l) {f : I → ClockComplexPolyExpr Y} {P : I → ℂ[X]}
    (h : ∀ i, Represents v (f i) (P i)) : Represents v (sum l f) (∑ i, P i) := by
  intro j
  rw [sum,ClockComplexExpr.eval_sum_complete _ hn hc,finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _ => h i j

def ofRealArray (D : ℕ) (u : Fin (D+1) → ClockRingExpr Y) : ClockComplexPolyExpr Y :=
  sum (List.finRange (D+1)) fun i => mul (c (.real (u i))) (pow x i.val)

theorem represents_ofRealArray (v : Y → ℝ) (D : ℕ) (u : Fin (D+1) → ClockRingExpr Y) :
    Represents v (ofRealArray D u) ((clockPolyOf D (fun i => (u i).eval v)).map Complex.ofRealHom) := by
  rw [clockPolyOf,Polynomial.map_sum]
  apply represents_sum _ (List.nodup_finRange _) (fun _ => List.mem_finRange _)
  intro i
  rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X]
  simpa using (represents_c v (ClockComplexExpr.real (u i))).mul ((represents_x v).pow i.val)

def truncSubst (D : ℕ) (a b : ClockComplexPolyExpr Y) : ClockComplexPolyExpr Y :=
  sum (List.finRange (D+1)) fun i => mul (c (a i.val)) (pow b i.val)

theorem represents_truncSubst (D : ℕ) (ha : Represents v a p) (hb : Represents v b q)
    (hp : p.natDegree ≤ D) : Represents v (truncSubst D a b) (p.comp q) := by
  conv_rhs => lhs; rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [sum_comp,Finset.sum_range]
  apply represents_sum _ (List.nodup_finRange _) (fun _ => List.mem_finRange _)
  intro i
  rw [mul_comp,C_comp,pow_comp,X_comp]
  have hi := represents_c v (a i.val)
  rw [ha] at hi
  exact hi.mul (hb.pow _)

def evalAt (D : ℕ) (a : ClockComplexPolyExpr Y) (z : ClockComplexExpr Y) : ClockComplexExpr Y :=
  truncSubst D a (c z) 0

theorem represents_evalAt (D : ℕ) (ha : Represents v a p) (hp : p.natDegree ≤ D)
    (z : ClockComplexExpr Y) : (evalAt D a z).eval v = p.eval (z.eval v) := by
  simpa [evalAt,comp_C] using represents_truncSubst D ha (represents_c v z) hp 0

end ClockComplexPolyExpr
end Vienna46
