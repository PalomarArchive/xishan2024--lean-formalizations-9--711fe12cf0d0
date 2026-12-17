module
public import Vienna46.ClockFiniteSyntaxIndex

@[expose] public section
namespace Vienna46
variable {X : Type}

/-- Horner coefficients from low to high degree. -/
structure ClockRootListCode where
  coeffs : List ℤ
  lo : ℚ
  hi : ℚ

noncomputable def ClockRootListCode.polynomialOf : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polynomialOf cs

noncomputable def ClockRootListCode.meaning (d : ClockRootListCode) : AlgebraicRootCode :=
  ⟨polynomialOf d.coeffs,d.lo,d.hi⟩

def clockHornerExpr (x : X) : List ℤ → ClockRingExpr X
  | [] => 0
  | c :: cs => .constant c + .variable x * clockHornerExpr x cs

theorem clockHornerExpr_eval (v : X → ℝ) (x : X) (cs : List ℤ) :
    ClockRingExpr.eval v (clockHornerExpr x cs) =
      Polynomial.eval₂ (Int.castRingHom ℝ) (v x) (ClockRootListCode.polynomialOf cs) := by
  induction cs with
  | nil => simp [clockHornerExpr,ClockRootListCode.polynomialOf]
  | cons c cs ih =>
    simp only [clockHornerExpr,ClockRootListCode.polynomialOf,ClockRingExpr.eval_add,
      ClockRingExpr.eval_mul,ClockRingExpr.eval_variable,ih,ClockRingExpr.eval,
      Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,
      Int.coe_castRingHom]
    
inductive ClockSign
  | zero | positive | nonnegative

def ClockSign.accepts : ClockSign → ℝ → Prop
  | .zero, z => z = 0
  | .positive, z => 0 < z
  | .nonnegative, z => 0 ≤ z

def ClockRootListCode.tests (x : X) (d : ClockRootListCode) :
    List (ClockSign × ClockRingExpr X) :=
  [(.positive, .constant d.lo.den * .variable x - .constant d.lo.num),
   (.positive, .constant d.hi.num - .constant d.hi.den * .variable x),
   (.zero,clockHornerExpr x d.coeffs)]

theorem ClockRootListCode.tests_iff_integerRootTests (x : X) (d : ClockRootListCode)
    (v : X → ℝ) :
    (∀ t ∈ d.tests x, t.1.accepts (t.2.eval v)) ↔ integerRootTests d.meaning (v x) := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  simp only [meaning,integerRootTests,ClockSign.accepts,clockHornerExpr_eval,
    AlgebraicRootCode.lowerTest,AlgebraicRootCode.upperTest,ClockRingExpr.eval_add,
    ClockRingExpr.eval_sub,ClockRingExpr.eval_mul,ClockRingExpr.eval_variable,ClockRingExpr.eval,
    Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,
    Int.coe_castRingHom]

variable {ι L : Type} [Fintype ι]

def wordLevelSyntax (n : ℕ) (w : L → ClockWord ι n) (l : L) :
    ClockRingExpr (ClockSymbol ι L) :=
  .variable (.level l) - clockWordRing (fun i => .variable (.energy i)) n (w l)

theorem clockWordRing_syntax_eval (v : ClockSymbol ι L → ℝ) :
    ∀ n w, ClockRingExpr.eval v (clockWordRing (fun i => .variable (.energy i)) n w) =
      evalClockWord (fun i => v (.energy i)) n w
  | 0, _ => Int.cast_zero
  | n+1, .inl _ => Int.cast_zero
  | n+1, .inr (x,w) => by
    simp [clockWordRing,evalClockWord,bohrGap,clockWordRing_syntax_eval v n w]

theorem wordLevelSyntax_eval [DecidableEq ι] (v : ClockSymbol ι L → ℝ) (n : ℕ)
    (w : L → ClockWord ι n) (l : L) :
    ClockRingExpr.eval v (wordLevelSyntax n w l) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) v (wordLevelPolynomial n w l) := by
  simp [wordLevelSyntax,clockWordRing_syntax_eval,wordLevelPolynomial_eval]

#print axioms ClockRootListCode.tests_iff_integerRootTests
#print axioms wordLevelSyntax_eval
end Vienna46
