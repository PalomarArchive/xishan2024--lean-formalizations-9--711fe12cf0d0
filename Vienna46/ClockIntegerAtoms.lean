module
public import Vienna46.ClockSelectorFactors
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix

variable {ι L : Type} [Fintype ι] [Fintype L]

abbrev FactorColumn (ι : Type) [Fintype ι] := Fin (Fintype.card (ClockRow ι))

inductive ClockSymbol (ι L : Type) [Fintype ι]
  | energy (i : ι)
  | level (l : L)
  | population (l : L)
  | popTag (k : PopComparison ι L)
  | popInv (k : PopComparison ι L)
  | gramTag (k : GramComparison ι L)
  | gramInv (k : GramComparison ι L)
  | gram (imaginary : Bool) (l : ClockEnvLabel ι L) (i j : ClockRow ι)
  | factor (imaginary : Bool) (l : ClockEnvLabel ι L) (i : ClockRow ι) (k : FactorColumn ι)
  | choi (imaginary : Bool) (x y : ι × ι)

inductive ClockAtom (ι L : Type)
  | nonnegativePopulation (l : L)
  | normalization
  | popGuard (inverse : Bool) (k : PopComparison ι L)
  | gramGuard (inverse : Bool) (k : GramComparison ι L)
  | factorization (imaginary : Bool) (l : ClockEnvLabel ι L) (i j : ClockRow ι)
  | isometry (imaginary : Bool) (s : ClockTimeLabel ι L) (b b' : Branch ι Unit Unit)
  | channel (imaginary : Bool) (x y : ι × ι)

def clockEnvExpr {R : Type} [Add R] [Sub R] (e : ι → R) (a : L → R)
    (l : ClockEnvLabel ι L) : R :=
  a l.1 + (e l.2.1 - e l.2.2)

def clockTimeExpr {R : Type} [Add R] [Sub R] (e : ι → R) (a : L → R)
    (s : ClockTimeLabel ι L) : R :=
  match s with
  | .inl (l,i) => a l + e i
  | .inr (l,i) => clockEnvExpr e a l + e i

def clockAtomExpr {R : Type} [CommRing R] [DecidableEq ι]
    (v : ClockSymbol ι L → R) : ClockAtom ι L → R
  | .nonnegativePopulation l => v (.population l)
  | .normalization => (∑ l, v (.population l)) - 1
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
    (∑ k, if im then f true i k * f false j k - f false i k * f true j k
      else f false i k * f false j k + f true i k * f true j k) - v (.gram im l i j)
  | .isometry im s b b' =>
    (∑ j, ∑ l, v (.gramTag (s,j,l)) * v (.gram im l (b,j) (b',j))) -
      (if im then 0 else if b.1 = b'.1 then ∑ l, v (.popTag (s,b.1,l)) * v (.population l) else 0)
  | .channel im x y =>
    (∑ l, v (.gram im l (row x.1 () () x.2) (row y.1 () () y.2))) - v (.choi im x y)

noncomputable def clockAtomPolynomial [DecidableEq ι] (z : ClockAtom ι L) :
    MvPolynomial (ClockSymbol ι L) ℤ :=
  clockAtomExpr MvPolynomial.X z

omit [Fintype ι] [Fintype L] in
theorem clockEnvExpr_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (e : ι → R) (a : L → R) (l : ClockEnvLabel ι L) :
    f (clockEnvExpr e a l) = clockEnvExpr (f ∘ e) (f ∘ a) l := by
  simp [clockEnvExpr,Function.comp_def]

omit [Fintype ι] [Fintype L] in
theorem clockTimeExpr_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (e : ι → R) (a : L → R) (s : ClockTimeLabel ι L) :
    f (clockTimeExpr e a s) = clockTimeExpr (f ∘ e) (f ∘ a) s := by
  rcases s with ⟨l,i⟩ | ⟨l,i⟩ <;> simp [clockTimeExpr,clockEnvExpr,Function.comp_def]

theorem clockAtomExpr_map {R S : Type} [CommRing R] [CommRing S] [DecidableEq ι]
    (f : R →+* S) (v : ClockSymbol ι L → R) (z : ClockAtom ι L) :
    f (clockAtomExpr v z) = clockAtomExpr (f ∘ v) z := by
  cases z with
  | popGuard b k => cases b <;> simp [clockAtomExpr, clockTimeExpr_map, Function.comp_def]
  | gramGuard b k => cases b <;> simp [clockAtomExpr, clockTimeExpr_map, clockEnvExpr_map, Function.comp_def]
  | factorization b l i j => cases b <;> simp [clockAtomExpr, Function.comp_def]
  | isometry b s u v => cases b <;> simp [clockAtomExpr, Function.comp_def, apply_ite f]
  | _ => simp [clockAtomExpr,Function.comp_def]

theorem clockAtomPolynomial_eval {R : Type} [CommRing R] [DecidableEq ι]
    (v : ClockSymbol ι L → R) (z : ClockAtom ι L) :
    MvPolynomial.eval₂ (Int.castRingHom R) v (clockAtomPolynomial z) = clockAtomExpr v z := by
  rw [clockAtomPolynomial, ← MvPolynomial.coe_eval₂Hom, clockAtomExpr_map]
  congr 1
  funext x
  simp [Function.comp_def]

#print axioms Vienna46.clockAtomPolynomial_eval
end Vienna46
