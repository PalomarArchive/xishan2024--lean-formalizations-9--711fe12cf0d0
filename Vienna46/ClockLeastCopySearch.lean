module
public import Vienna46.ClockCanonicalFiniteTest

@[expose] public section
namespace Vienna46

/-- Runtime uses only the Boolean test and natural indices; the existence
proof is erased and serves only to prove well-foundedness. -/
def firstClockCopyFrom (test : ℕ → Bool) (hex : ∃ n, test n = true)
    (n : ℕ) (hn : n ≤ Nat.find hex) : ℕ :=
  if h : test n = true then n else
    firstClockCopyFrom test hex (n+1) (by
      apply Nat.succ_le_of_lt
      refine lt_of_le_of_ne hn ?_
      intro hEq
      exact h (hEq ▸ (show test (Nat.find hex) = true from Nat.find_spec hex)))
termination_by Nat.find hex - n
decreasing_by
  have H : n < Nat.find hex := by
    refine lt_of_le_of_ne hn ?_
    intro hx
    apply h
    rw [hx]
    exact Nat.find_spec hex
  omega

theorem firstClockCopyFrom_eq_first (test : ℕ → Bool) (hex : ∃ n, test n = true)
    (n : ℕ) (hn : n ≤ Nat.find hex) :
    firstClockCopyFrom test hex n hn = Nat.find hex := by
  fun_induction firstClockCopyFrom with
  | case1 n hn h => exact le_antisymm hn (Nat.find_min' hex h)
  | case2 n hn h ih => exact ih

/-- The outside yes/no answer decides whether the least copy count is finite.
Only after a positive answer do we run per-copy tests. -/
def leastPlusClockCopy (any : Bool) (test : ℕ → Bool)
    (h : any = true → ∃ n, test n = true) : Option ℕ :=
  if p : any = true then some (firstClockCopyFrom test (h p) 0 (Nat.zero_le _)) else none

theorem leastPlusClockCopy_correct (P : ℕ → Prop) (any : Bool) (test : ℕ → Bool)
    (hAny : any = true ↔ ∃ n, P n) (hEach : ∀ n, test n = true ↔ P n) :
    let ans := leastPlusClockCopy any test fun h =>
      (hAny.mp h).imp (fun n => (hEach n).mpr)
    (ans = none ↔ ∀ n, ¬ P n) ∧
      ∀ n, ans = some n ↔ P n ∧ ∀ m<n, ¬ P m := by
  dsimp only
  by_cases h : any = true
  · let hex : ∃ n, test n = true := (hAny.mp h).imp (fun n => (hEach n).mpr)
    have hF : P (Nat.find hex) := (hEach _).mp (Nat.find_spec hex)
    have hmin (m : ℕ) (hm : m < Nat.find hex) : ¬P m :=
      fun hp => (Nat.find_min hex hm) ((hEach m).mpr hp)
    rw [leastPlusClockCopy,dif_pos h,firstClockCopyFrom_eq_first]
    constructor
    · simp only [reduceCtorEq,false_iff]
      exact fun hcontra => hcontra _ hF
    · intro n
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hF,hmin⟩
      · rintro ⟨hn,hm⟩
        exact le_antisymm (Nat.find_min' hex ((hEach n).mpr hn))
          (not_lt.mp fun hlt => hm _ hlt hF)
  · have hp (n : ℕ) : ¬ P n := fun hn => h (hAny.mpr ⟨n,hn⟩)
    simp [leastPlusClockCopy,h,hp]

/-- End-to-end minimum search using the positive-gap finite test and the
ordinary single-count Gram tests as Boolean inputs with their specifications. -/
theorem fixedGapClockCopySearch_correct {ι : Type} [Fintype ι]
    (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) (Δ : ℝ) (hΔ : 0 < Δ)
    (testAll : Bool) (testCopy : ℕ → Bool)
    (hall : testAll = true ↔ CanonicalClockFiniteCoefficientTest e J Δ)
    (hcopy : ∀ n, testCopy n = true ↔ PlusClockFeasible e J n Δ) :
    let ans := leastPlusClockCopy testAll testCopy fun h =>
      ((plusClock_iff_canonicalFiniteCoefficientTest e J Δ hΔ).2 (hall.mp h)).imp
        (fun n => (hcopy n).mpr)
    (ans = none ↔ ∀ n, ¬ PlusClockFeasible e J n Δ) ∧
      ∀ n, ans = some n ↔ PlusClockFeasible e J n Δ ∧
        ∀ m < n, ¬ PlusClockFeasible e J m Δ :=
  leastPlusClockCopy_correct (fun n => PlusClockFeasible e J n Δ) testAll testCopy
    (hall.trans (plusClock_iff_canonicalFiniteCoefficientTest e J Δ hΔ).symm) hcopy

#print axioms firstClockCopyFrom_eq_first
#print axioms fixedGapClockCopySearch_correct
end Vienna46
