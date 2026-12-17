module

public import Vienna16.FixedRegisterSeparation
public import AKS.Seiferas

public section
namespace Vienna16

private def aksWires {N : ℕ} (c : Comparator N) : Fin N × Fin N := (c.i,c.j)

private theorem aksComparator_apply {N : ℕ} {α : Type*} [LinearOrder α]
    (c : Comparator N) (v : Fin N → α) :
    orderedComparator (aksWires c) v = c.apply v := by
  rfl

private theorem aksList_exec {N : ℕ} {α : Type*} [LinearOrder α]
    (net : ComparatorNetwork N) (v : Fin N → α) :
    evalComparatorList (net.comparators.map aksWires) v = net.exec v := by
  simp only [evalComparatorList, ComparatorNetwork.exec, List.foldl_map, aksComparator_apply]

private theorem aksWires_list {N : ℕ} (cs : List (Comparator N)) :
    List.ofFn (fun i : Fin cs.length => aksWires (cs.get i)) = cs.map aksWires := by
  change List.ofFn (aksWires ∘ cs.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- The explicit comparator-size constant proved by the pinned AKS project. -/
def aksComparatorConstant : ℕ := 705 * 10 ^ 61

theorem efficientPowerOfTwoSorting_aks :
    EfficientPowerOfTwoSorting (aksComparatorConstant : ℝ) := by
  intro h
  let n := LookupSize h + LookupSize h
  let c := _root_.network n
  let cs := c.comparators
  let f (i : Fin cs.length) := aksWires (cs.get i)
  refine ⟨cs.length,f,?_,?_,?_⟩
  · intro i
    exact (cs.get i).h.ne
  · intro v
    have hl : List.ofFn f = cs.map aksWires := aksWires_list cs
    rw [hl,show cs = c.comparators from rfl,aksList_exec]
    exact _root_.network_sorts n Bool v
  · have hn : n = 2^(h+1) := by
      rw [show n = LookupSize h + LookupSize h from rfl,lookupSize_eq,pow_succ,Nat.mul_two]
    have hlog : Nat.clog 2 n = h+1 := by
      rw [hn,Nat.clog_pow _ _ (by decide)]
    have hs : cs.length ≤ aksComparatorConstant*n*(h+1) := by
      have hh := _root_.network_size_le n
      change cs.length ≤ aksComparatorConstant*n*Nat.clog 2 n at hh
      rwa [hlog] at hh
    have hsc : (cs.length:ℝ) ≤ (aksComparatorConstant:ℝ)*(n:ℝ)*((h:ℝ)+1) := by
      exact_mod_cast hs
    exact hsc.trans_eq (by rw [show n = LookupSize h + LookupSize h from rfl,Nat.cast_add]; ring)

/-- Unconditional fixed-register separation obtained by the verified AKS
sorting-network size theorem and the formalized quantum reduction. -/
theorem fixed_register_separation :
    ∀ c ≥ (20000:ℝ),
      (∃ φ ψ : State (Nat.ceil (c^2)), energy φ = 1 ∧ energy ψ = 1 ∧
        prepCost φ = c ∧ prepCost ψ = c ∧ c-1 ≤ stateCopyRate φ ∧
        stateCopyRate ψ ≤ separationRateCoefficient (aksComparatorConstant:ℝ)*(Real.log c)^2) ∧
      ∀ x, separationRateCoefficient (aksComparatorConstant:ℝ)*(Real.log c)^2 < x → x < c-2 →
        ∃ v : State (Nat.ceil (c^2)), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x :=
  fixed_register_separation_of_efficient_sort (Nat.cast_nonneg _) efficientPowerOfTwoSorting_aks

#print axioms efficientPowerOfTwoSorting_aks
#print axioms fixed_register_separation
end Vienna16
