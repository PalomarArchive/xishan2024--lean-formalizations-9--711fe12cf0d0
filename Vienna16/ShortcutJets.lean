module
public import Vienna16.PauliMatrix
@[expose] public section
namespace Vienna16
open scoped BigOperators

structure QuadCoeff where
  rational : ℚ
  radical : ℚ
  deriving DecidableEq

def QuadCoeff.add (x y : QuadCoeff) : QuadCoeff :=
  ⟨x.rational+y.rational,x.radical+y.radical⟩
def QuadCoeff.neg (x : QuadCoeff) : QuadCoeff :=
  ⟨-x.rational,-x.radical⟩
def QuadCoeff.mul (x y : QuadCoeff) : QuadCoeff :=
  ⟨x.rational*y.rational+2*x.radical*y.radical,x.rational*y.radical+x.radical*y.rational⟩
noncomputable def QuadCoeff.eval (x : QuadCoeff) : ℝ :=
  x.rational+x.radical*Real.sqrt 2

theorem QuadCoeff.eval_add (x y : QuadCoeff) : (x.add y).eval = x.eval+y.eval := by
  simp only [eval,add,Rat.cast_add]
  ring

theorem QuadCoeff.eval_neg (x : QuadCoeff) : x.neg.eval = -x.eval := by
  simp only [eval,neg,Rat.cast_neg]
  ring

theorem QuadCoeff.eval_mul (x y : QuadCoeff) : (x.mul y).eval = x.eval*y.eval := by
  simp only [eval,mul,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  linear_combination -(x.radical:ℝ)*(y.radical:ℝ)*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

structure QComplex where
  re : QuadCoeff
  im : QuadCoeff
  deriving DecidableEq

def QComplex.ofRat (a : ℚ) : QComplex := ⟨⟨a,0⟩,⟨0,0⟩⟩
def QComplex.rad (a : ℚ) : QComplex := ⟨⟨0,a⟩,⟨0,0⟩⟩
def QComplex.imag (x : QComplex) : QComplex := ⟨x.im.neg,x.re⟩
def QComplex.add (x y : QComplex) : QComplex :=
  if x=QComplex.ofRat 0 then y else if y=QComplex.ofRat 0 then x else ⟨x.re.add y.re, x.im.add y.im⟩
def QComplex.neg (x : QComplex) : QComplex := ⟨x.re.neg,x.im.neg⟩
def QComplex.mul (x y : QComplex) : QComplex :=
  if x=QComplex.ofRat 0 ∨ y=QComplex.ofRat 0 then QComplex.ofRat 0 else
    ⟨(x.re.mul y.re).add (x.im.mul y.im).neg,(x.re.mul y.im).add (x.im.mul y.re)⟩

noncomputable def QComplex.eval (x : QComplex) : ℂ :=
  (x.re.eval : ℂ)+Complex.I*(x.im.eval : ℂ)

theorem QComplex.eval_ofRat (a : ℚ) : (ofRat a).eval = (a:ℂ) := by
  simp [eval,ofRat,QuadCoeff.eval]
theorem QComplex.eval_rad (a : ℚ) : (rad a).eval = (a:ℂ)*(Real.sqrt 2:ℝ) := by
  simp [eval,rad,QuadCoeff.eval]
theorem QComplex.eval_add (a b : QComplex) : (a.add b).eval = a.eval+b.eval := by
  unfold add
  split
  · rename_i H; rw [H,eval_ofRat]; norm_num
  · split
    · rename_i H; rw [H,eval_ofRat]; norm_num
    · simp only [eval,QuadCoeff.eval_add,Complex.ofReal_add]; ring
theorem QComplex.eval_neg (a : QComplex) : a.neg.eval = -a.eval := by
  simp only [eval,neg,QuadCoeff.eval_neg,Complex.ofReal_neg]
  ring
theorem QComplex.eval_mul (a b : QComplex) : (a.mul b).eval = a.eval*b.eval := by
  unfold mul
  split
  · rename_i H; rcases H with H|H <;> rw [H,eval_ofRat] <;> norm_num
  · simp only [eval,QuadCoeff.eval_add,QuadCoeff.eval_mul,QuadCoeff.eval_neg,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
    linear_combination -((a.im.eval:ℝ):ℂ)*((b.im.eval:ℝ):ℂ)*Complex.I_mul_I

theorem QComplex.eval_imag (a : QComplex) : a.imag.eval = Complex.I*a.eval := by
  simp only [eval,imag,QuadCoeff.eval_neg,Complex.ofReal_neg]
  linear_combination -((a.im.eval:ℝ):ℂ)*Complex.I_mul_I

abbrev ShortcutJet := List QComplex

def jetCoeff (p : ShortcutJet) (n : ℕ) : QComplex := p[n]?.getD (QComplex.ofRat 0)

def jetOf (f : ℕ → QComplex) : ShortcutJet := List.ofFn (fun n : Fin 10 => f n)
def jetScalar (c : QComplex) : ShortcutJet := [c]
def jetAdd (p q : ShortcutJet) : ShortcutJet := jetOf (fun i => (jetCoeff p i).add (jetCoeff q i))
def jetNeg (p : ShortcutJet) : ShortcutJet := p.map QComplex.neg
def jetMul (p q : ShortcutJet) : ShortcutJet :=
  jetOf (fun i => (List.range (i+1)).foldl (fun acc j =>
    acc.add ((jetCoeff p j).mul (jetCoeff q (i-j)))) (QComplex.ofRat 0))
def jetScale (p : ShortcutJet) (c : QComplex) : ShortcutJet := p.map (fun x => c.mul x)

def jetZero : ShortcutJet := jetOf (fun _ => QComplex.ofRat 0)

theorem jetAdd_length (p q : ShortcutJet) : (jetAdd p q).length = 10 := List.length_ofFn
theorem jetMul_length (p q : ShortcutJet) : (jetMul p q).length = 10 := List.length_ofFn
theorem jetScale_length (p : ShortcutJet) (c : QComplex) : (jetScale p c).length = p.length := List.length_map _

end Vienna16


