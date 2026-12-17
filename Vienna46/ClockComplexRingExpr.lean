module
public import Vienna46.ClockRingFiniteBinders
public import Vienna46.ClockFixedGapRingTest

@[expose] public section
namespace Vienna46
open scoped Matrix BigOperators
open ClockRingFormula

abbrev ClockComplexExpr (X : Type) := ClockRingExpr X × ClockRingExpr X

namespace ClockComplexExpr
variable {X : Type}

def eval (v : X → ℝ) (a : ClockComplexExpr X) : ℂ :=
  ⟨a.1.eval v,a.2.eval v⟩

def zero : ClockComplexExpr X := (0,0)
def one : ClockComplexExpr X := (1,0)
def real (a : ClockRingExpr X) : ClockComplexExpr X := (a,0)
def add (a b : ClockComplexExpr X) : ClockComplexExpr X := (a.1+b.1,a.2+b.2)
def sub (a b : ClockComplexExpr X) : ClockComplexExpr X := (a.1-b.1,a.2-b.2)
def mul (a b : ClockComplexExpr X) : ClockComplexExpr X :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def star (a : ClockComplexExpr X) : ClockComplexExpr X := (a.1,0-a.2)
def rename {Y : Type} (f : X → Y) (a : ClockComplexExpr X) : ClockComplexExpr Y :=
  (a.1.rename f,a.2.rename f)
def sum {I : Type} (l : List I) (a : I → ClockComplexExpr X) : ClockComplexExpr X :=
  (ClockRingExpr.sum l (fun i => (a i).1),ClockRingExpr.sum l (fun i => (a i).2))

@[simp] theorem eval_zero (v : X → ℝ) : eval v zero = 0 := by
  apply Complex.ext <;> simp [eval,zero,ClockRingExpr.eval]
@[simp] theorem eval_one (v : X → ℝ) : eval v one = 1 := by
  apply Complex.ext <;> simp [eval,one,ClockRingExpr.eval]
@[simp] theorem eval_real (v : X → ℝ) (a : ClockRingExpr X) : eval v (real a) = a.eval v := by
  apply Complex.ext <;> simp [eval,real,ClockRingExpr.eval]
@[simp] theorem eval_add (v : X → ℝ) (a b : ClockComplexExpr X) :
    eval v (add a b) = eval v a + eval v b := by
  apply Complex.ext <;> simp [eval,add]
@[simp] theorem eval_sub (v : X → ℝ) (a b : ClockComplexExpr X) :
    eval v (sub a b) = eval v a - eval v b := by
  apply Complex.ext <;> simp [eval,sub]
@[simp] theorem eval_mul (v : X → ℝ) (a b : ClockComplexExpr X) :
    eval v (mul a b) = eval v a * eval v b := by
  apply Complex.ext <;> simp [eval,mul,Complex.mul_re,Complex.mul_im]
@[simp] theorem eval_star (v : X → ℝ) (a : ClockComplexExpr X) :
    eval v (star a) = Star.star (eval v a) := by
  apply Complex.ext <;> simp [eval,star,Complex.star_def]
@[simp] theorem eval_rename {Y : Type} (f : X → Y) (v : Y → ℝ) (a : ClockComplexExpr X) :
    eval v (rename f a) = eval (v ∘ f) a := by
  apply Complex.ext <;> simp [eval,rename,ClockRingExpr.eval_rename]

theorem eval_sum_complete {I : Type} [Fintype I] [DecidableEq I] (l : List I)
    (hn : l.Nodup) (h : ListComplete l) (v : X → ℝ) (a : I → ClockComplexExpr X) :
    eval v (sum l a) = ∑ i, eval v (a i) := by
  apply Complex.ext
  · simp only [eval,sum,Complex.re_sum]
    exact ClockRingExpr.eval_sum_complete v _ l hn h
  · simp only [eval,sum,Complex.im_sum]
    exact ClockRingExpr.eval_sum_complete v _ l hn h

def eq {n : ℕ} (a b : ClockComplexExpr (Fin n)) : ClockRingFormula n :=
  .conj (.sign .zero (a.1-b.1)) (.sign .zero (a.2-b.2))

@[simp] theorem eq_holds {n : ℕ} (v : Fin n → ℝ) (a b : ClockComplexExpr (Fin n)) :
    (eq a b).Holds v ↔ eval v a = eval v b := by
  simp [eq,Holds,ClockSign.accepts,sub_eq_zero,Complex.ext_iff,eval]

section Matrices
variable {J : Type}

def matReName {X Y : Type} (f : X → Y) (H : Matrix J J (ClockComplexExpr X)) :
    Matrix J J (ClockComplexExpr Y) := fun i j => rename f (H i j)

def mulMat {X : Type} (js : List J) (H K : Matrix J J (ClockComplexExpr X)) :
    Matrix J J (ClockComplexExpr X) := fun i j => sum js fun k => mul (H i k) (K k j)

def starMat {X : Type} (H : Matrix J J (ClockComplexExpr X)) :
    Matrix J J (ClockComplexExpr X) := fun i j => star (H j i)

def evalMat {X : Type} (v : X → ℝ) (H : Matrix J J (ClockComplexExpr X)) :
    Matrix J J ℂ := fun i j => eval v (H i j)

theorem eval_mulMat [Fintype J] [DecidableEq J] {X : Type} (v : X → ℝ) (js : List J)
    (hn : js.Nodup) (hc : ListComplete js) (H K : Matrix J J (ClockComplexExpr X)) :
    evalMat v (mulMat js H K) = evalMat v H * evalMat v K := by
  ext i j
  simp [evalMat,mulMat,Matrix.mul_apply,eval_sum_complete js hn hc]

@[simp] theorem eval_starMat {X : Type} (v : X → ℝ) (H : Matrix J J (ClockComplexExpr X)) :
    evalMat v (starMat H) = (evalMat v H)ᴴ := by
  ext i j
  simp [evalMat,starMat,Matrix.conjTranspose_apply]

def allPairs {n : ℕ} (js : List J) (P : J → J → ClockRingFormula n) : ClockRingFormula n :=
  allList js fun i => allList js (P i)

theorem allPairs_holds {n : ℕ} (js : List J) (hc : ListComplete js)
    (P : J → J → ClockRingFormula n) (v : Fin n → ℝ) :
    (allPairs js P).Holds v ↔ ∀ i j, (P i j).Holds v := by
  simp only [allPairs,allList_holds]
  exact ⟨fun h i j => h i (hc i) j (hc j),fun h i _ j _ => h i j⟩

def matrixPositive {n k : ℕ} (js : List J) (coords : J × Bool ≃ Fin k)
    (H : Matrix J J (ClockComplexExpr (Fin n))) : ClockRingFormula n :=
  .conj
    (allPairs js fun i j => eq (H i j) (star (H j i)))
    (extend false k
      (let x : J → ClockComplexExpr (Fin (n+k)) := fun i =>
        (.variable (boundIdx k (coords (i,false))),.variable (boundIdx k (coords (i,true))))
       let H' := matReName (freeIdx k) H
       let z := sum js fun i => mul (star (x i)) (sum js fun j => mul (H' i j) (x j))
       implication (anyList js fun i => .neg (eq (x i) zero))
         (.conj (.sign .positive z.1) (.sign .zero z.2))))

theorem matrixPositive_holds [Fintype J] [DecidableEq J] {n k : ℕ}
    (js : List J) (hn : js.Nodup) (hc : ListComplete js) (coords : J × Bool ≃ Fin k)
    (H : Matrix J J (ClockComplexExpr (Fin n))) (v : Fin n → ℝ) :
    (matrixPositive js coords H).Holds v ↔ ClockMatrixRealPositive (evalMat v H) := by
  have hForall (P : (J × Bool → ℝ) → Prop) :
      (∀ w : Fin k → ℝ, P (w ∘ coords)) ↔ ∀ u z : J → ℝ, P (fun i => if i.2 then z i.1 else u i.1) := by
    constructor
    · intro h u z
      simpa [Function.comp_def] using h ((fun i : J × Bool => if i.2 then z i.1 else u i.1) ∘ coords.symm)
    · intro h w
      have he : (fun i : J × Bool => if i.2 then w (coords (i.1,true)) else w (coords (i.1,false))) = w ∘ coords := by
        funext p
        rcases p with ⟨i,b⟩
        cases b <;> rfl
      rw [← he]
      exact h (fun i => w (coords (i,false))) (fun i => w (coords (i,true)))
  unfold matrixPositive ClockMatrixRealPositive
  rw [Holds,allPairs_holds js hc,forall_extend_holds]
  apply and_congr
  · simp only [eq_holds,eval_star,evalMat,Complex.star_def,Complex.ext_iff,Complex.conj_re,Complex.conj_im]
  · have himp (a b : ClockRingFormula (n+k)) (w : Fin (n+k) → ℝ) :
        (implication a b).Holds w ↔ (a.Holds w → b.Holds w) := by
      simp only [← holdsInReal_eq,implication_holdsIn]
    let x : J → ClockComplexExpr (Fin (n+k)) := fun i =>
      (.variable (boundIdx k (coords (i,false))),.variable (boundIdx k (coords (i,true))))
    let H' := matReName (freeIdx k) H
    let z := sum js fun i => mul (star (x i)) (sum js fun j => mul (H' i j) (x j))
    let P (w : J × Bool → ℝ) : Prop :=
      (∃ i, w (i,false) ≠ 0 ∨ w (i,true) ≠ 0) →
      let y : J → ℂ := fun i => ⟨w (i,false),w (i,true)⟩
      let q := Star.star y ⬝ᵥ (evalMat v H).mulVec y
      0 < q.re ∧ q.im = 0
    have hx (w : Fin k → ℝ) (i : J) :
        eval (pack k w v) (x i) = ⟨w (coords (i,false)),w (coords (i,true))⟩ := by
      apply Complex.ext <;> simp [x,eval]
    have hH (w : Fin k → ℝ) (i j : J) :
        eval (pack k w v) (H' i j) = evalMat v H i j := by
      simp [H',matReName,evalMat,Function.comp_def]
    have hz (w : Fin k → ℝ) :
        eval (pack k w v) z =
        Star.star (fun i : J => (⟨w (coords (i,false)),w (coords (i,true))⟩ : ℂ)) ⬝ᵥ
          (evalMat v H).mulVec (fun i => ⟨w (coords (i,false)),w (coords (i,true))⟩) := by
      simp [z,eval_sum_complete js hn hc,hx,hH,dotProduct,Matrix.mulVec]
    change (∀ w, (implication (anyList js fun i => .neg (eq (x i) zero))
      (.conj (.sign .positive z.1) (.sign .zero z.2))).Holds (pack k w v)) ↔ _
    simp only [himp,anyList_holds,Holds,eq_holds,eval_zero,hx,Complex.ext_iff,Complex.zero_re,Complex.zero_im,not_and_or]
    have hm : ∀ i, i ∈ js := hc
    simp only [hm,true_and,ClockSign.accepts]
    change (∀ w, (∃ i, _ ∨ _) → 0 < (eval (pack k w v) z).re ∧
      (eval (pack k w v) z).im = 0) ↔ _
    simp_rw [hz]
    exact (hForall P).trans (by simp only [P, Bool.false_eq_true, if_false, if_true, eq_comm (a := (_ : ℝ)) (b := 0)])

end Matrices
end ClockComplexExpr
end Vienna46
