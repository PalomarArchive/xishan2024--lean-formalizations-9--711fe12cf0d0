module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Basic

@[expose] public section
namespace Vienna46

/-- Enumerate all finite assignments using supplied lists only. In particular
this does not obtain a list from classical choice of a Fintype instance. -/
def clockFinAssignments {U : Type*} (xs : List U) : (n : ℕ) → List (Fin n → U)
  | 0 => [Fin.elim0]
  | n+1 => xs.flatMap fun x => (clockFinAssignments xs n).map (Fin.cons x)

theorem mem_clockFinAssignments {U : Type*} (xs : List U) {n : ℕ} (f : Fin n → U) :
    f ∈ clockFinAssignments xs n ↔ ∀ i, f i ∈ xs := by
  induction n with
  | zero =>
    have h : f = Fin.elim0 := funext fun i => i.elim0
    subst f
    exact ⟨fun _ i => i.elim0, fun _ => List.mem_singleton.mpr rfl⟩
  | succ n ih =>
    constructor
    · intro h i
      obtain ⟨x, hx, hw⟩ := List.mem_flatMap.mp h
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      exact Fin.cases (by simpa) (fun j => by simpa using (ih g).mp hg j) i
    · intro h
      exact List.mem_flatMap.mpr ⟨f 0, h 0, List.mem_map.mpr
        ⟨Fin.tail f, (ih _).mpr fun i => h i.succ, Fin.cons_self_tail f⟩⟩

/-- Exact enumeration of the support ranks used by the fixed-gap clock test. -/
def clockSupportRankList (a bound : ℕ) : List (Fin a → Fin (bound+1)) :=
  clockFinAssignments (List.finRange (bound+1)) a

@[simp] theorem mem_clockSupportRankList (a bound : ℕ) (f : Fin a → Fin (bound+1)) :
    f ∈ clockSupportRankList a bound :=
  (mem_clockFinAssignments _ _).mpr (fun _ => by simp)

theorem any_clockSupportRankList_true {a bound : ℕ} (test : (Fin a → Fin (bound+1)) → Bool) :
    (clockSupportRankList a bound).any test = true ↔ ∃ f, test f = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨f,_,h⟩ => ⟨f,h⟩, fun ⟨f,h⟩ => ⟨f,mem_clockSupportRankList _ _ _,h⟩⟩

#print axioms Vienna46.mem_clockFinAssignments
#print axioms Vienna46.any_clockSupportRankList_true

end Vienna46
