module
public import Vienna16.SortedLookupScan
@[expose] public section
namespace Vienna16

def LookupRecord.address {ι q : Type*} : LookupRecord ι q → ι
  | .constant a _ => a
  | .query a _ => a

def LookupRecord.isQueryNat {ι q : Type*} : LookupRecord ι q → ℕ
  | .constant .. => 0
  | .query .. => 1

def lookupOrder {ι q : Type*} [LinearOrder ι] (x y : LookupRecord ι q) : Prop :=
  x.address < y.address ∨ (x.address = y.address ∧ x.isQueryNat ≤ y.isQueryNat)

theorem lookupOrder_address_le {ι q : Type*} [LinearOrder ι] {x y : LookupRecord ι q}
    (h : lookupOrder x y) : x.address ≤ y.address :=
  h.elim le_of_lt (fun h => h.1.le)

def idealLookup {ι q : Type*} (table : ι → Bool) : List (LookupRecord ι q) → List (q × Bool)
  | [] => []
  | .constant _ _ :: rs => idealLookup table rs
  | .query a tag :: rs => (tag,table a) :: idealLookup table rs

def activeLookupInvariant {ι q : Type*} (table : ι → Bool) (active : Option ι)
    (previous : Bool) (rs : List (LookupRecord ι q)) : Prop :=
  (∀ a, active = some a → previous = table a) ∧
  (∀ a tag, .query a tag ∈ rs → .constant a (table a) ∈ rs ∨ active = some a) ∧
  ∀ a value, .constant a value ∈ rs → value = table a

theorem scanLookup_eq_ideal_of_ordered {ι q : Type*} [LinearOrder ι] (table : ι → Bool)
    (rs : List (LookupRecord ι q)) (hs : List.Pairwise lookupOrder rs)
    (active : Option ι) (previous : Bool)
    (hr : activeLookupInvariant table active previous rs)
    (ha : ∀ a, active = some a → ∀ r ∈ rs, a ≤ r.address) :
    scanLookup previous rs = idealLookup table rs := by
  induction rs generalizing active previous with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hs1,hs2⟩ := List.pairwise_cons.mp hs
    unfold activeLookupInvariant at hr
    obtain ⟨hr1,hr2,hr3⟩ := hr
    have hg (a : ι) (value : Bool) (hh : .constant a value ∈ rs) := hr3 a value (List.mem_cons_of_mem _ hh)
    rcases r with ⟨a,b⟩ | ⟨a,t⟩
    · have hb := hr3 a b List.mem_cons_self
      change scanLookup b rs = idealLookup table rs
      apply ih hs2 (some a) b
      · refine ⟨fun x hx => by cases hx; exact hb, ?_, hg⟩
        intro x tag hq
        rcases hr2 x tag (List.mem_cons_of_mem _ hq) with hc | hc
        · simp only [List.mem_cons] at hc
          rcases hc with he | hc
          · exact Or.inr (congrArg (fun p : LookupRecord ι q => some p.address) he.symm)
          · exact Or.inl hc
        · have hax : a ≤ x := lookupOrder_address_le (hs1 _ hq)
          have hxa : x ≤ a := ha x hc _ List.mem_cons_self
          exact Or.inr (congrArg some (le_antisymm hax hxa))
      · intro x hx r hr
        cases hx
        exact lookupOrder_address_le (hs1 r hr)
    · have hAct : active = some a := by
        rcases hr2 a t List.mem_cons_self with hc|hc
        · simp only [List.mem_cons] at hc
          rcases hc with he | hc
          · cases he
          · have hh := hs1 _ hc
            change (a < a) ∨ (a=a ∧ 1 ≤ 0) at hh
            exact hh.elim (fun h => (lt_irrefl a h).elim) (fun h => by omega)
        · exact hc
      have hh : previous = table a := hr1 a hAct
      simp only [scanLookup,idealLookup,hh]
      congr 1
      apply ih hs2 active (table a)
      · refine ⟨fun x hx => by rw [hAct] at hx; cases hx; rfl, ?_, hg⟩
        intro x tag hq
        rcases hr2 x tag (List.mem_cons_of_mem _ hq) with hw | hw
        · rcases List.mem_cons.mp hw with he | hw
          · cases he
          · exact Or.inl hw
        · exact Or.inr hw
      · exact fun a h r hr => ha a h r (List.mem_cons_of_mem _ hr)

theorem sorted_scan_from_full_table {ι q : Type*} [LinearOrder ι] (table : ι → Bool)
    (rs : List (LookupRecord ι q)) (hSorted : rs.Pairwise lookupOrder)
    (hComplete : ∀ a, LookupRecord.constant (q := q) a (table a) ∈ rs)
    (hTable : ∀ a value, LookupRecord.constant (q := q) a value ∈ rs → value = table a) :
    scanLookup false rs = idealLookup table rs := by
  apply scanLookup_eq_ideal_of_ordered table rs hSorted none false
  · unfold activeLookupInvariant
    refine ⟨?_,?_,hTable⟩
    · intro a h; cases h
    · intro a i hi; exact Or.inl (hComplete a)
  · intro a h; cases h

end Vienna16


