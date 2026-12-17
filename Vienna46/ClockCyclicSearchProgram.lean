module
public import Vienna46.ClockLeastCopySearch
public import Vienna46.ClockFiniteSearch

@[expose] public section
namespace Vienna46

def anyClockSubgap (test : ℕ → ℕ → Bool) (m : ℕ) : Bool :=
  (List.range m).any (test m)

theorem anyClockSubgap_correct (test : ℕ → ℕ → Bool) (m : ℕ) :
    anyClockSubgap test m = true ↔ ∃ k < m, test m k = true := by
  simp only [anyClockSubgap,List.any_eq_true,List.mem_range]

/-- Use the all-count test for the generator first. On success, visit each
copy count and its finite list of admissible denominators in order. -/
def optimizeClockSubgap (any : Bool) (test : ℕ → ℕ → Bool)
    (h : any = true → ∃ m, anyClockSubgap test m = true) : Option (ℕ × ℕ) :=
  (leastPlusClockCopy any (anyClockSubgap test) h).bind fun m =>
    ((List.range m).find? (test m)).map fun k => (m,k)

theorem optimizeClockSubgap_none (any : Bool) (P : ℕ → Prop) (test : ℕ → ℕ → Bool)
    (hAny : any = true ↔ ∃ n, P n) (hEach : ∀ n, anyClockSubgap test n = true ↔ P n) :
    let ans := optimizeClockSubgap any test fun h => (hAny.mp h).imp (fun n => (hEach n).mpr)
    ans = none ↔ ∀ m, ¬ P m := by
  dsimp only
  obtain ⟨hNone,hSome⟩ := leastPlusClockCopy_correct P any (anyClockSubgap test) hAny hEach
  unfold optimizeClockSubgap
  generalize hh : leastPlusClockCopy any (anyClockSubgap test)
    (fun h => (hAny.mp h).imp fun n => (hEach n).mpr) = v at hNone hSome ⊢
  cases v with
  | none => simpa only [Option.bind_none] using hNone
  | some m =>
    have hm := ((hSome m).mp rfl).1
    have hh : ((List.range m).find? (test m)).isSome = true :=
      List.find?_isSome.mpr (List.any_eq_true.mp ((hEach m).mpr hm))
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp hh
    simp only [Option.bind_some,hk,Option.map_some]
    exact ⟨fun h => by contradiction,fun h => (h m hm).elim⟩

theorem optimizeClockSubgap_some (any : Bool) (P : ℕ → Prop) (test : ℕ → ℕ → Bool)
    (hAny : any = true ↔ ∃ n, P n) (hEach : ∀ n, anyClockSubgap test n = true ↔ P n)
    {m k : ℕ}
    (hOut : optimizeClockSubgap any test (fun h => (hAny.mp h).imp (fun n => (hEach n).mpr)) = some (m,k)) :
    P m ∧ (∀ j < m, ¬ P j) ∧ k < m ∧ test m k = true := by
  obtain ⟨_,hSome⟩ := leastPlusClockCopy_correct P any (anyClockSubgap test) hAny hEach
  unfold optimizeClockSubgap at hOut
  generalize hh : leastPlusClockCopy any (anyClockSubgap test)
    (fun h => (hAny.mp h).imp fun n => (hEach n).mpr) = v at hSome hOut
  cases v with
  | none => simp at hOut
  | some n =>
    simp only [Option.bind_some] at hOut
    cases hk : (List.range n).find? (test n) with
    | none => simp [hk] at hOut
    | some j =>
      simp only [hk,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hOut
      obtain ⟨rfl,rfl⟩ := hOut
      obtain ⟨hm,hmin⟩ := (hSome n).mp rfl
      have hj := List.find?_some hk
      have hmem : j ∈ List.range n := List.mem_of_find?_eq_some hk
      exact ⟨hm,hmin,List.mem_range.mp hmem,hj⟩

variable {ι : Type} [Fintype ι]

theorem optimizePhysicalClockSubgap (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (b : ℝ) (hb : 0 < b) (hgen : requiredGapGroup e J = energyLattice b)
    (any : Bool) (test : ℕ → ℕ → Bool)
    (hAny : any = true ↔ CanonicalClockFiniteCoefficientTest e J b)
    (hEach : ∀ m k, k<m → (test m k = true ↔ PlusClockFeasible e J m (b/(k+1:ℕ)))) :
    let hExists : any = true ↔ ∃ n Δ, 0<Δ ∧ PlusClockFeasible e J n Δ :=
      hAny.trans (plusClock_cyclic_iff_canonicalFiniteCoefficientTest e J b hb hgen).symm
    let hSub : ∀ n, anyClockSubgap test n = true ↔ ∃ Δ, 0<Δ ∧ PlusClockFeasible e J n Δ := by
      intro n
      rw [anyClockSubgap_correct,plusClock_cyclic_candidates_iff e J b hb hgen]
      exact ⟨fun ⟨k,hk,h⟩ => ⟨⟨k,hk⟩,(hEach n k hk).mp h⟩,fun ⟨k,h⟩ =>
        ⟨k.val,k.isLt,(hEach n k.val k.isLt).mpr h⟩⟩
    let ans := optimizeClockSubgap any test fun h => (hExists.mp h).imp (fun n => (hSub n).mpr)
    (ans = none ↔ ∀ m Δ, 0<Δ → ¬ PlusClockFeasible e J m Δ) ∧
      ∀ m k, ans = some (m,k) →
        k < m ∧ PlusClockFeasible e J m (b/(k+1:ℕ)) ∧
          (∀ j < m, ∀ Δ, 0<Δ → ¬ PlusClockFeasible e J j Δ) := by
  dsimp only
  let P (m : ℕ) := ∃ Δ, 0<Δ ∧ PlusClockFeasible e J m Δ
  have hE : any = true ↔ ∃ n, P n :=
    hAny.trans (plusClock_cyclic_iff_canonicalFiniteCoefficientTest e J b hb hgen).symm
  have hS (n : ℕ) : anyClockSubgap test n = true ↔ P n := by
    rw [anyClockSubgap_correct,show P n ↔ _ from plusClock_cyclic_candidates_iff e J b hb hgen _]
    exact ⟨fun ⟨k,hk,h⟩ => ⟨⟨k,hk⟩,(hEach n k hk).mp h⟩,fun ⟨k,h⟩ =>
      ⟨k.val,k.isLt,(hEach n k.val k.isLt).mpr h⟩⟩
  constructor
  · have H := optimizeClockSubgap_none any P test hE hS
    dsimp only at H
    simpa [P] using H
  · intro m k h
    obtain ⟨_,hmin,hk,ht⟩ := optimizeClockSubgap_some any P test hE hS h
    exact ⟨hk,(hEach m k hk).mp ht,fun j hj d hd hp => hmin j hj ⟨d,hd,hp⟩⟩

#print axioms optimizePhysicalClockSubgap
end Vienna46
