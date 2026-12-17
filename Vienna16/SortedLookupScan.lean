module
public import Vienna16.Model
@[expose] public section
namespace Vienna16

/-- A sorted lookup group consists of its unique constant record followed by
all queries with that address. The flags below distinguish whether a slot is
a constant or a query. -/
inductive LookupRecord (ι q : Type*) where
  | constant (address : ι) (value : Bool)
  | query (address : ι) (tag : q)

def scanLookup {ι q : Type*} (previous : Bool) : List (LookupRecord ι q) → List (q × Bool)
  | [] => []
  | .constant _ value :: rs => scanLookup value rs
  | .query _ tag :: rs => (tag, previous) :: scanLookup previous rs

def lookupGroup {ι q : Type*} (address : ι) (value : Bool) (qs : List q) :
    List (LookupRecord ι q) :=
  .constant address value :: qs.map (LookupRecord.query address)

theorem scan_queries_then {ι q : Type*} (address : ι) (value : Bool) (qs : List q)
    (tail : List (LookupRecord ι q)) :
    scanLookup value (qs.map (LookupRecord.query address) ++ tail) =
      qs.map (fun q => (q,value)) ++ scanLookup value tail := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [scanLookup,ih]

theorem scan_group_then {ι q : Type*} (previous : Bool)
    (address : ι) (value : Bool) (qs : List q) (tail : List (LookupRecord ι q)) :
    scanLookup previous (lookupGroup address value qs ++ tail) =
      qs.map (fun q => (q,value)) ++ scanLookup value tail :=
  scan_queries_then address value qs tail

def groupedLookup {ι q : Type*} (table : ι → Bool) (groups : List (ι × List q)) :
    List (LookupRecord ι q) :=
  groups.flatMap (fun g => lookupGroup g.1 (table g.1) g.2)

theorem scan_grouped_lookup {ι q : Type*} (table : ι → Bool) (groups : List (ι × List q))
    (previous : Bool) :
    scanLookup previous (groupedLookup table groups) =
      groups.flatMap (fun g => g.2.map (fun tag => (tag,table g.1))) := by
  induction groups generalizing previous with
  | nil => rfl
  | cons g gs ih =>
    simp only [groupedLookup,List.flatMap_cons]
    rw [scan_group_then]
    exact congrArg ((g.2.map (fun tag => (tag,table g.1))) ++ ·) (ih (table g.1))

def phaseCount {q : Type*} (out : List (q × Bool)) : ℕ :=
  (out.map (fun g => if g.2 then 1 else 0)).sum

theorem phaseCount_grouped_lookup {ι q : Type*} (table : ι → Bool)
    (groups : List (ι × List q)) (previous : Bool) :
    phaseCount (scanLookup previous (groupedLookup table groups)) =
      (groups.map (fun g => if table g.1 then g.2.length else 0)).sum := by
  rw [scan_grouped_lookup]
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons,phaseCount,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
    rw [ih]
    congr 1
    rw [List.map_map]
    cases h : table g.1
    · simp [Function.comp_def]
    · simp [Function.comp_def]

/-- Sorting does not change the total number of table-one queries. -/
theorem phaseCount_independent_of_query_order {ι q : Type*} (addr : q → ι) (table : ι → Bool)
    (groups : List (ι × List q)) (queries : List q)
    (hg : ∀ g ∈ groups, ∀ t ∈ g.2, addr t = g.1)
    (hperm : (groups.flatMap Prod.snd).Perm queries) :
    phaseCount (scanLookup false (groupedLookup table groups)) =
      (queries.map (fun t => if table (addr t) then 1 else 0)).sum := by
  rw [← (hperm.map _).sum_eq, phaseCount_grouped_lookup]
  clear hperm
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    rw [← ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
    congr 1
    have hm : g.2.map (fun t => if table (addr t) then (1:ℕ) else 0) =
        g.2.map (fun _ => if table g.1 then (1:ℕ) else 0) := by
      apply List.map_congr_left
      intro t ht
      rw [hg g (by simp) t ht]
    rw [hm]
    cases h : table g.1 <;> simp

end Vienna16


