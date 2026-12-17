module
public import Vienna16.WiredSortingContract
@[expose] public section
namespace Vienna16

def orderedComparator {N : ℕ} {α : Type*} [LinearOrder α] (ab : Fin N × Fin N) (v : Fin N → α) :
    Fin N → α := fun j =>
  if j=ab.1 then min (v ab.1) (v ab.2) else if j=ab.2 then max (v ab.1) (v ab.2) else v j

def evalComparatorList {N : ℕ} {α : Type*} [LinearOrder α]
    (net : List (Fin N × Fin N)) (v : Fin N → α) : Fin N → α :=
  net.foldl (fun data ab => orderedComparator ab data) v

theorem orderedComparator_monotone_map {N : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : Monotone f) (ab : Fin N × Fin N) (v : Fin N → α) :
    orderedComparator ab (f ∘ v) = f ∘ orderedComparator ab v := by
  funext j
  simp only [orderedComparator,Function.comp_apply]
  split
  · exact hf.map_min.symm
  · split
    · exact hf.map_max.symm
    · rfl

theorem evalComparatorList_monotone_map {N : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : Monotone f) (net : List (Fin N × Fin N)) (v : Fin N → α) :
    evalComparatorList net (f ∘ v) = f ∘ evalComparatorList net v := by
  induction net generalizing v with
  | nil => rfl
  | cons ab net ih =>
    simp only [evalComparatorList,List.foldl_cons,orderedComparator_monotone_map _ hf]
    exact ih _

def BooleanSortingCertificate {N L : ℕ} (net : Fin L → Fin N × Fin N) : Prop :=
  ∀ v : Fin N → Bool, Monotone (evalComparatorList (List.ofFn net) v)

theorem zero_one_principle {N L : ℕ} {net : Fin L → Fin N × Fin N}
    (h : BooleanSortingCertificate net) {α : Type*} [LinearOrder α] (v : Fin N → α) :
    Monotone (evalComparatorList (List.ofFn net) v) := by
  classical
  intro i j hij
  by_contra! hbad
  let z := evalComparatorList (List.ofFn net) v j
  let cut (x : α) := decide (z < x)
  have hc : Monotone cut := by
    intro a b hab
    change decide (z<a) ≤ decide (z<b)
    by_cases H : z<a
    · simp [H,H.trans_le hab]
    · simp [H]
  have hh := h (cut ∘ v) hij
  rw [evalComparatorList_monotone_map _ hc] at hh
  change decide (z < evalComparatorList (List.ofFn net) v i) ≤ decide (z < z) at hh
  have he : z < evalComparatorList (List.ofFn net) v i := hbad
  simp [he] at hh
  exact (by decide : ¬(true:Bool) ≤ false) hh

theorem NetworkStep.orderedStep_toLex {N w m : ℕ} (s : NetworkStep N w m)
    (v : Fin N → Bits w) :
    toLex ∘ s.orderedStep v = orderedComparator (s.left,s.right) (toLex ∘ v) := by
  funext j
  rw [Function.comp_apply]
  unfold NetworkStep.orderedStep orderedComparator
  simp only [Function.comp_apply]
  have h := lexGreater_ofFn_iff (v s.left) (v s.right)
  by_cases H : toLex (v s.right) < toLex (v s.left)
  · have H' := h.2 H
    simp only [H',ite_true,min_eq_right H.le,max_eq_left H.le]
    split <;> try rfl
    split <;> rfl
  · have H' : ¬ lexGreater (List.ofFn (fun i => (v s.left i,v s.right i))) = true := fun e => H (h.1 e)
    simp only [H',Bool.false_eq_true,ite_false,min_eq_left (not_lt.mp H),max_eq_right (not_lt.mp H)]
    by_cases ha : j = s.left
    · simp [ha]
    · rw [ite_eq_right ha]
      by_cases hb : j = s.right
      · rw [ite_eq_left hb,hb]
      · rw [ite_eq_right hb]

theorem evalNetwork_toLex {N w m : ℕ} (net : List (NetworkStep N w m))
    (v : Fin N → Bits w) :
    toLex ∘ evalNetwork net v =
      evalComparatorList (net.map (fun s => (s.left,s.right))) (toLex ∘ v) := by
  induction net generalizing v with
  | nil => rfl
  | cons s net ih =>
    simp only [evalNetwork,evalComparatorList,List.foldl_cons,List.map_cons]
    change (toLex ∘ evalNetwork net (s.orderedStep v)) = _
    rw [ih,NetworkStep.orderedStep_toLex]
    rfl

theorem lexSortingCertificate_of_boolean {N w L : ℕ} {net : Fin L → Fin N × Fin N}
    (h : BooleanSortingCertificate net) : LexSortingCertificate (w := w) net := by
  intro v
  rw [List.pairwise_ofFn]
  have hh := zero_one_principle h (toLex ∘ v)
  have he : (allocatedNetwork (w := w) net).map (fun s => (s.left,s.right)) = List.ofFn net := by
    rw [allocatedNetwork,List.map_ofFn]
    rfl
  intro a b hab
  exact (show Monotone (toLex ∘ evalNetwork (allocatedNetwork net) v) from
    by simpa only [evalNetwork_toLex,he] using hh) hab.le

end Vienna16


