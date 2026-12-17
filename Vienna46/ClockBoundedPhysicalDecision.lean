module
public import Vienna46.ClockFoundationRCFDecision
public import Vienna46.ClockClosedRingEvaluation

@[expose] public section
namespace Vienna46
namespace ClockRingFormula

def isQFBool : {n : ℕ} → ClockRingFormula n → Bool
  | _, .truth | _, .sign .. => true
  | _, .conj a b => isQFBool a && isQFBool b
  | _, .neg a => isQFBool a
  | _, .existsVar _ => false

theorem isQFBool_iff {n : ℕ} (a : ClockRingFormula n) :
    a.isQFBool = true ↔ a.IsQF := by
  induction a <;> simp_all [isQFBool,IsQF]

end ClockRingFormula

def clockDecideClosedRealFast (a : ClockRingFormula 0) : Bool :=
  if a.isQFBool then a.evalInt Fin.elim0 else clockDecideClosedReal a

theorem clockDecideClosedRealFast_correct (a : ClockRingFormula 0) :
    clockDecideClosedRealFast a = true ↔ a.Holds Fin.elim0 := by
  unfold clockDecideClosedRealFast
  split
  · rename_i h
    simpa only [show (fun x => ((Fin.elim0 x : ℤ) : ℝ)) = Fin.elim0 from funext fun x => x.elim0]
      using a.evalInt_correct Fin.elim0 ((a.isQFBool_iff).mp h)
  · exact (clockDecideClosedReal_correct a).trans (a.holdsInReal_eq _)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def clockDecideBoundedPhysical (gs : List (GapDifferenceLabel ι))
    (domains : (m : ℕ) → ClockSyntaxDomains ι (Fin m))
    (de : ι → ClockRootListCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (n : ℕ → ℕ) (identify : ∀ m, ClockSymbol ι (Fin m) ≃ Fin (n m)) (r : ℕ) : Bool :=
  (boundedClockSystemList gs r domains de dJ).any fun t =>
    clockDecideClosedRealFast (ClockRingFormula.compileExistential (identify t.1) t.2)

theorem clockDecideBoundedPhysical_correct
    (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (gs : List (GapDifferenceLabel ι)) (hgs : ListComplete gs)
    (domains : (m : ℕ) → ClockSyntaxDomains ι (Fin m)) (hD : ∀ m, (domains m).Exact)
    (de : ι → ClockRootListCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (he : ∀ i x, (de i).meaning.Accepts x ↔ x = e i)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y))
    (n : ℕ → ℕ) (identify : ∀ m, ClockSymbol ι (Fin m) ≃ Fin (n m)) (r : ℕ) :
    clockDecideBoundedPhysical gs domains de dJ n identify r = true ↔ BoundedPhysicalClock e J r := by
  rw [clockDecideBoundedPhysical,List.any_eq_true,
    boundedPhysicalClock_iff_firstOrderSyntax e J gs hgs domains hD de dJ he hJ n identify r]
  simp only [clockDecideClosedRealFast_correct]

end Vienna46
