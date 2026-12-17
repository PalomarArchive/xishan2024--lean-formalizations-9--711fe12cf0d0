module
public import Vienna46.ClockSupportSentence
public import Vienna46.ClockRootListEncoding

@[expose] public section
namespace Vienna46
open ClockRingFormula
open scoped Matrix

abbrev ClockChoiCode (ι : Type) := Bool → (ι × ι) → (ι × ι) → ClockRootListCode

def ClockChoiCode.Represents {ι : Type} (dJ : ClockChoiCode ι) (J : Matrix (ι×ι) (ι×ι) ℂ) : Prop :=
  ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y)

theorem clockChoiCode_exists {ι : Type} (J : Matrix (ι×ι) (ι×ι) ℂ)
    (h : ∀ b x y, IsAlgebraic ℚ (clockRealPart b (J x y))) :
    ∃ dJ : ClockChoiCode ι, dJ.Represents J := by
  choose d hd using fun b x y => clockRootListCode_exists (h b x y)
  exact ⟨d,hd⟩

namespace ClockFinitePencilSyntax

variable {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T]
variable {e : ι → ℝ} {Δ : ℝ} {M n : ℕ}

def pin (x : Fin n) (d : ClockRootListCode) : ClockRingFormula n :=
  conjunction id (d.tests x)

theorem pin_iff (x : Fin n) (d : ClockRootListCode) (v : Fin n → ℝ) :
    (pin x d).Holds v ↔ d.meaning.Accepts (v x) :=
  (conjunction_holds id _ v).trans ((d.tests_iff_integerRootTests x v).trans
    (d.meaning.accepts_iff_integer_tests _).symm)

def inverse (x : Fin n) (k : ℕ) : ClockRingFormula n :=
  .sign .zero (.variable x * .constant (k : ℤ) - 1)

theorem inverse_iff (x : Fin n) (k : ℕ) (hk : k ≠ 0) (v : Fin n → ℝ) :
    (inverse x k).Holds v ↔ v x = 1 / (k : ℝ) := by
  rw [eq_div_iff (by exact_mod_cast hk : (k : ℝ) ≠ 0)]
  simp [inverse,Holds,ClockSign.accepts,ClockRingExpr.eval,sub_eq_zero]

abbrev Input (ι : Type) := Bool ⊕ (Bool × (ι×ι) × (ι×ι))

def channel (addr : Input ι ≃ Fin n) : Choi ι n :=
  fun i j => (.variable (addr (.inr (false,i,j))),.variable (addr (.inr (true,i,j))))

def pins (addr : Input ι ≃ Fin n) (dJ : ClockChoiCode ι) : ClockRingFormula n :=
  every fun b => every fun i => every fun j => pin (addr (.inr (b,i,j))) (dJ b i j)

theorem pins_iff (addr : Input ι ≃ Fin n) (dJ : ClockChoiCode ι) (J : Matrix (ι×ι) (ι×ι) ℂ)
    (hJ : dJ.Represents J) (v : Fin n → ℝ) :
    (pins addr dJ).Holds v ↔ ClockComplexExpr.evalMat v (channel addr) = J := by
  unfold ClockChoiCode.Represents at hJ
  simp only [pins,every_iff,pin_iff,hJ]
  constructor
  · intro H
    apply Matrix.ext; intro i j
    exact Complex.ext (H false i j) (H true i j)
  · intro H b i j
    rw [← H]
    cases b <;> rfl

def closed (addr : Input ι ≃ Fin n) (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι) : ClockRingFormula 0 :=
  let a := addr (.inl false)
  let b := addr (.inl true)
  closeExistential n
    (.conj (inverse a 2) (.conj (inverse b (4^M)) (.conj (pins addr dJ)
      (allSupports G M (.variable a) (.variable b) (channel addr)))))

theorem closed_iff (addr : Input ι ≃ Fin n) (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (dJ : ClockChoiCode ι) (J : Matrix (ι×ι) (ι×ι) ℂ) (hJ : dJ.Represents J) :
    (closed addr (.ofGrid Q P) M dJ).Holds Fin.elim0 ↔ ClockFixedGapRingTest Q P J := by
  let a := addr (.inl false)
  let b := addr (.inl true)
  unfold closed
  rw [closeExistential_holds]
  have step (v : Fin n → ℝ) (ha : v a = 1/2) (hb : v b = 1/4^M)
      (hc : ClockComplexExpr.evalMat v (channel addr) = J) :
      (allSupports (.ofGrid Q P) M (.variable a) (.variable b) (channel addr)).Holds v ↔
        ClockFixedGapRingTest Q P J := by
    rw [allSupports_iff Q P (.variable a) (.variable b) (channel addr) v ha hb,hc]
  simp only [Holds,inverse_iff _ 2 (by decide),inverse_iff _ (4^M) (by positivity),
    Nat.cast_ofNat,Nat.cast_pow,pins_iff _ dJ J hJ]
  constructor
  · rintro ⟨v,ha,hb,hc,hs⟩
    exact (step v ha hb hc).mp hs
  · intro ht
    let u : Input ι → ℝ
      | .inl false => 1/2
      | .inl true => 1/4^M
      | .inr (c,i,j) => clockRealPart c (J i j)
    let v := u ∘ addr.symm
    have hv (z) : v (addr z) = u z := by simp [v]
    have hc : ClockComplexExpr.evalMat v (channel addr) = J := by
      apply Matrix.ext; intro i j
      apply Complex.ext
      · exact hv (.inr (false,i,j))
      · exact hv (.inr (true,i,j))
    exact ⟨v,hv (.inl false),hv (.inl true),hc,
      (step v (hv (.inl false)) (hv (.inl true)) hc).mpr ht⟩

def sentence (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι) : ClockRingFormula 0 :=
  closed FinEnum.equiv G M dJ

theorem sentence_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (dJ : ClockChoiCode ι) (J : Matrix (ι×ι) (ι×ι) ℂ) (hJ : dJ.Represents J) :
    (sentence (.ofGrid Q P) M dJ).Holds Fin.elim0 ↔ ClockFixedGapRingTest Q P J :=
  closed_iff FinEnum.equiv Q P dJ J hJ

end ClockFinitePencilSyntax
end Vienna46
