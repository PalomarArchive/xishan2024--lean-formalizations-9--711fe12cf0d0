module
public import Vienna46.ClockTableInvariance
public import Vienna46.ClockGapClassification
public import Vienna46.ClockRootSyntax

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial

def ClockRootListCode.testZero (d : ClockRootListCode) : Bool :=
  decide (d.lo < 0) && decide (0 < d.hi) && decide (d.coeffs.headD 0 = 0)

theorem ClockRootListCode.testZero_correct (d : ClockRootListCode) (x : ℝ)
    (hx : ∀ y, d.meaning.Accepts y ↔ y = x) : d.testZero = true ↔ x = 0 := by
  have hp : Polynomial.eval₂ (Int.castRingHom ℝ) 0 (d.meaning.polynomial) =
      (d.coeffs.headD 0 : ℤ) := by
    cases hc : d.coeffs <;> simp only [ClockRootListCode.meaning,hc,
      ClockRootListCode.polynomialOf,Polynomial.eval₂_zero,List.headD_nil,List.headD_cons,
      Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,
      Polynomial.eval₂_C, Int.coe_castRingHom,zero_mul,add_zero,Int.cast_zero]
  rw [show x = 0 ↔ 0 = x from eq_comm,← hx 0]
  simp only [testZero,Bool.and_eq_true,decide_eq_true_eq,AlgebraicRootCode.Accepts,hp]
  have hlo : d.lo < 0 ↔ (d.lo:ℝ) < 0 := by
    exact_mod_cast (Iff.rfl : d.lo < 0 ↔ d.lo < 0)
  have hhi : 0 < d.hi ↔ (0:ℝ) < (d.hi:ℝ) := by
    exact_mod_cast (Iff.rfl : 0 < d.hi ↔ 0 < d.hi)
  have hc : d.coeffs.headD 0 = 0 ↔ (d.coeffs.headD 0 : ℝ) = 0 := by
    exact_mod_cast (Iff.rfl : d.coeffs.headD 0 = 0 ↔ d.coeffs.headD 0 = 0)
  rw [show d.meaning.lo=d.lo from rfl,show d.meaning.hi=d.hi from rfl]
  tauto

variable {ι : Type} [Fintype ι] {e : ι → ℝ} {Δ : ℝ}

def testZeroClock (D : ExactClockQuotients (concreteClockGapValue e) Δ)
    (pairs : List (ι×ι)) (dJ : Bool → (ι×ι) → (ι×ι) → ClockRootListCode) : Bool :=
  pairs.all fun x => pairs.all fun y =>
    (D.lookup x y == some 0) || ((dJ false x y).testZero && (dJ true x y).testZero)

theorem testZeroClock_correct (D : ExactClockQuotients (concreteClockGapValue e) Δ)
    (pairs : List (ι×ι)) (hp : ∀ x, x ∈ pairs)
    (J : Matrix (ι×ι) (ι×ι) ℂ)
    (dJ : Bool → (ι×ι) → (ι×ι) → ClockRootListCode)
    (hd : ∀ b x y z, (dJ b x y).meaning.Accepts z ↔ z = clockRealPart b (J x y))
    (hJ : J.PosSemidef)
    (htr : by classical exact ∀ i i', (∑ j, J (i,j) (i',j)) = (if i=i' then 1 else 0))
    (hΔ : 0<Δ) :
    testZeroClock D pairs dJ = true ↔ PlusClockFeasible e J 0 Δ := by
  classical
  rw [plusClock_zero_iff_gapGroup_bot e J hJ htr Δ hΔ,requiredGapGroup_bot_iff_bohr_covariance]
  simp only [testZeroClock,List.all_eq_true,hp,true_implies,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    D.some_iff,Int.cast_zero,zero_mul,sub_eq_zero,ClockRootListCode.testZero_correct _ _ (hd _ _ _)]
  constructor
  · intro h x y hn
    rcases h x y with hl | ⟨hr,hi⟩
    · exact (hn hl).elim
    · exact Complex.ext hr hi
  · intro h x y
    by_cases hl : concreteClockGapValue e x = concreteClockGapValue e y
    · exact Or.inl hl
    · have hz := h x y hl
      exact Or.inr ⟨by rw [hz]; rfl,by rw [hz]; rfl⟩

#print axioms testZeroClock_correct
end Vienna46
