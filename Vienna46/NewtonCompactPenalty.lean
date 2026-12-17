module
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section
namespace Vienna46
open scoped BigOperators
/-- A continuous functional positive on the common zero set in a compact
domain becomes strictly positive everywhere after adding a finite quadratic
penalty. No finiteness assumption on the original index type is needed. -/
theorem endpoint_compact_square_penalty {X I : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ) (hf : Continuous f)
    (q : I → X → ℝ) (hq : ∀ i, Continuous (q i))
    (hpos : ∀ x ∈ K, (∀ i, q i x = 0) → 0 < f x) :
    ∃ S : Finset I, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ K, 0 < f x + M * ∑ i ∈ S, (q i x)^2 := by
  classical
  let B := K ∩ {x | f x ≤ 0}
  have hB : IsCompact B := hK.inter_right (isClosed_le hf continuous_const)
  let U (i : I) : Set X := {x | q i x ≠ 0}
  have hU (i : I) : IsOpen (U i) := (isClosed_eq (hq i) continuous_const).isOpen_compl
  have hBU : B ⊆ ⋃ i, U i := by
    intro x hx
    by_contra h
    have he (i : I) : q i x = 0 := by
      by_contra hn
      exact h (Set.mem_iUnion.mpr ⟨i,hn⟩)
    exact (not_lt_of_ge hx.2) (hpos x hx.1 he)
  obtain ⟨S,hS⟩ := hB.elim_finite_subcover U hU hBU
  by_cases hBN : B.Nonempty
  · let g (x : X) := ∑ i ∈ S, (q i x)^2
    have hg : Continuous g := continuous_finsetSum _ (fun i _ => (hq i).pow 2)
    have gpos (x : X) (hx : x ∈ B) : 0 < g x := by
      have hx' := hS hx
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨i,hi,hn⟩ := hx'
      exact Finset.sum_pos' (fun j hj => sq_nonneg _) ⟨i, hi, sq_pos_of_ne_zero hn⟩
    obtain ⟨x₀,hx₀,hMin⟩ := hB.exists_isMinOn hBN hg.continuousOn
    obtain ⟨y₀,hy₀,hfMin⟩ := hB.exists_isMinOn hBN hf.continuousOn
    let δ := g x₀
    have hδ : 0 < δ := gpos x₀ hx₀
    let M := (1-f y₀)/δ
    have hM : 0 ≤ M := div_nonneg (by have H : f y₀ ≤ 0 := hy₀.2; linarith) hδ.le
    have hprod : M*δ = 1-f y₀ := div_mul_cancel₀ _ hδ.ne'
    refine ⟨S,M,hM,?_⟩
    intro x hx
    change 0 < f x + M * g x
    by_cases hb : x ∈ B
    · have H₁ : f y₀ ≤ f x := hfMin hb
      have H₂ : δ ≤ g x := hMin hb
      have H₃ := mul_le_mul_of_nonneg_left H₂ hM
      linarith
    · have H : 0 < f x := lt_of_not_ge (fun h => hb ⟨hx,h⟩)
      exact add_pos_of_pos_of_nonneg H (mul_nonneg hM (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  · refine ⟨∅,0,le_rfl,?_⟩
    intro x hx
    simp only [zero_mul, add_zero]
    exact lt_of_not_ge (fun h => hBN ⟨x,hx,h⟩)
#print axioms endpoint_compact_square_penalty
end Vienna46