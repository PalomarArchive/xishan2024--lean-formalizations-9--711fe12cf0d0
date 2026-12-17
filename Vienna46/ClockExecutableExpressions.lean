module
public import Vienna46.ClockAlgebraicWordAtoms

@[expose] public section
namespace Vienna46
open scoped BigOperators

inductive ClockRingExpr (X : Type)
  | constant (n : ℤ)
  | variable (x : X)
  | plus (l r : ClockRingExpr X)
  | minus (l r : ClockRingExpr X)
  | times (l r : ClockRingExpr X)

namespace ClockRingExpr
variable {X R : Type} [Ring R]

instance : Zero (ClockRingExpr X) := ⟨.constant 0⟩
instance : OfNat (ClockRingExpr X) 1 := ⟨.constant 1⟩
instance : Add (ClockRingExpr X) := ⟨.plus⟩
instance : Sub (ClockRingExpr X) := ⟨.minus⟩
instance : Mul (ClockRingExpr X) := ⟨.times⟩

def eval (v : X → R) : ClockRingExpr X → R
  | .constant c => c
  | .variable x => v x
  | .plus l r => eval v l + eval v r
  | .minus l r => eval v l - eval v r
  | .times l r => eval v l * eval v r

@[simp] theorem eval_zero (v : X → R) : eval v 0 = 0 := Int.cast_zero
@[simp] theorem eval_one (v : X → R) : eval v 1 = 1 := Int.cast_one
@[simp] theorem eval_add (v : X → R) (a b : ClockRingExpr X) :
    eval v (a+b) = eval v a + eval v b := rfl
@[simp] theorem eval_sub (v : X → R) (a b : ClockRingExpr X) :
    eval v (a-b) = eval v a - eval v b := rfl
@[simp] theorem eval_mul (v : X → R) (a b : ClockRingExpr X) :
    eval v (a*b) = eval v a * eval v b := rfl
@[simp] theorem eval_variable (v : X → R) (x : X) : eval v (.variable x) = v x := rfl

variable {A : Type}

def sum (l : List A) (e : A → ClockRingExpr X) : ClockRingExpr X :=
  l.foldr (fun a s => e a + s) 0

theorem eval_list_sum (v : X → R) (e : A → ClockRingExpr X) (l : List A) :
    eval v (sum l e) = (l.map fun a => eval v (e a)).sum := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simpa [sum] using congrArg ((eval v (e a)) + ·) ih

@[simp] theorem eval_sum [Fintype A] (v : X → R) (e : A → ClockRingExpr X)
    (s : Finset A) : eval v (sum s.toList e) = ∑ a ∈ s, eval v (e a) := by
  rw [eval_list_sum]
  simp [← Multiset.sum_coe, ← Multiset.map_coe]

theorem eval_sum_complete [Fintype A] (v : X → R) (e : A → ClockRingExpr X)
    (xs : List A) (hn : xs.Nodup) (hc : ∀ a, a ∈ xs) :
    eval v (sum xs e) = ∑ a, eval v (e a) := by
  classical
  rw [eval_list_sum, ← List.sum_toFinset _ hn]
  congr 1
  exact Finset.eq_univ_of_forall fun a => List.mem_toFinset.mpr (hc a)

end ClockRingExpr

variable {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq ι]

/-- A directly generated syntax tree, with a deterministic traversal given
explicit ordered enumerations of the three finite sum domains. -/
def clockAtomSyntax (ls : List L) (es : List (ClockEnvLabel ι L)) (is : List ι) (ks : List (FactorColumn ι)) :
    ClockAtom ι L → ClockRingExpr (ClockSymbol ι L) :=
  let v := ClockRingExpr.variable
  fun
  | .nonnegativePopulation l => v (.population l)
  | .normalization => ClockRingExpr.sum ls (fun l => v (.population l)) - 1
  | .popGuard b k =>
    let d := clockTimeExpr (fun i => v (.energy i)) (fun l => v (.level l)) k.1 -
      v (.energy k.2.1) - v (.level k.2.2)
    if b then d * v (.popInv k) - (1-v (.popTag k)) else d * v (.popTag k)
  | .gramGuard b k =>
    let e := fun i => v (.energy i)
    let a := fun l => v (.level l)
    let d := clockTimeExpr e a k.1 - e k.2.1 - clockEnvExpr e a k.2.2
    if b then d * v (.gramInv k) - (1-v (.gramTag k)) else d * v (.gramTag k)
  | .factorization im l i j =>
    let f := fun b r k => v (.factor b l r k)
    ClockRingExpr.sum ks (fun k => if im then f true i k * f false j k - f false i k * f true j k
      else f false i k * f false j k + f true i k * f true j k) - v (.gram im l i j)
  | .isometry im s b b' =>
    ClockRingExpr.sum is (fun j => ClockRingExpr.sum es (fun l => v (.gramTag (s,j,l)) *
      v (.gram im l (b,j) (b',j)))) -
      (if im then 0 else if b.1 = b'.1 then
        ClockRingExpr.sum ls (fun l => v (.popTag (s,b.1,l)) * v (.population l)) else 0)
  | .channel im x y =>
    ClockRingExpr.sum es (fun l => v (.gram im l (row x.1 () () x.2) (row y.1 () () y.2))) -
      v (.choi im x y)

theorem clockAtomSyntax_eval_complete {R : Type} [CommRing R] (v : ClockSymbol ι L → R)
    (ls : List L) (es : List (ClockEnvLabel ι L)) (is : List ι) (ks : List (FactorColumn ι))
    (hln : ls.Nodup) (hl : ∀ a, a ∈ ls) (hen : es.Nodup) (he' : ∀ a, a ∈ es)
    (hin : is.Nodup) (hi : ∀ a, a ∈ is) (hkn : ks.Nodup) (hk : ∀ a, a ∈ ks)
    (z : ClockAtom ι L) :
    ClockRingExpr.eval v (clockAtomSyntax ls es is ks z) = clockAtomExpr v z := by
  have hls (f : L → ClockRingExpr (ClockSymbol ι L)) :=
    ClockRingExpr.eval_sum_complete v f ls hln hl
  have hes (f : ClockEnvLabel ι L → ClockRingExpr (ClockSymbol ι L)) :=
    ClockRingExpr.eval_sum_complete v f es hen he'
  have his (f : ι → ClockRingExpr (ClockSymbol ι L)) :=
    ClockRingExpr.eval_sum_complete v f is hin hi
  have hks (f : FactorColumn ι → ClockRingExpr (ClockSymbol ι L)) :=
    ClockRingExpr.eval_sum_complete v f ks hkn hk
  have ht (s : ClockTimeLabel ι L) :
      ClockRingExpr.eval v (clockTimeExpr (fun i => .variable (.energy i))
        (fun l => .variable (.level l)) s) =
      clockTimeExpr (fun i => v (.energy i)) (fun l => v (.level l)) s := by
    rcases s with ⟨l,i⟩ | ⟨l,i⟩ <;> simp [clockTimeExpr,clockEnvExpr]
  have he (s : ClockEnvLabel ι L) :
      ClockRingExpr.eval v (clockEnvExpr (fun i => .variable (.energy i))
        (fun l => .variable (.level l)) s) =
      clockEnvExpr (fun i => v (.energy i)) (fun l => v (.level l)) s := by
    simp [clockEnvExpr]
  cases z with
  | popGuard b k => cases b <;> simp [clockAtomSyntax,clockAtomExpr,ht]
  | gramGuard b k => cases b <;> simp [clockAtomSyntax,clockAtomExpr,ht,he]
  | factorization b l i j => cases b <;> simp [clockAtomSyntax,clockAtomExpr,hks]
  | isometry b s u w => cases b <;> by_cases h : u.1 = w.1 <;> simp [clockAtomSyntax,clockAtomExpr,h,hls,hes,his]
  | normalization => simp [clockAtomSyntax,clockAtomExpr,hls]
  | channel => simp [clockAtomSyntax,clockAtomExpr,hes]
  | nonnegativePopulation => rfl

theorem clockAtomSyntax_eval {R : Type} [CommRing R] (v : ClockSymbol ι L → R)
    (z : ClockAtom ι L) :
    ClockRingExpr.eval v (clockAtomSyntax Finset.univ.toList Finset.univ.toList Finset.univ.toList
      Finset.univ.toList z) = clockAtomExpr v z := by
  apply clockAtomSyntax_eval_complete
  all_goals first | exact Finset.nodup_toList _ | simp

#print axioms clockAtomSyntax_eval_complete
#print axioms clockAtomSyntax_eval
end Vienna46
