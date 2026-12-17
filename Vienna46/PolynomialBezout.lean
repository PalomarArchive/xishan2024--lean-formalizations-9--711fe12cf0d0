module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

/-- Real polynomial data with no simultaneous complex root admit a real
polynomial Bézout vector. -/
theorem real_polynomial_bezout_of_no_complex_root {I : Type} [Fintype I]
    (p : I → ℝ[X]) (h : ∀ z : ℂ, ∃ i, ((p i).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ v : I → ℝ[X], (∑ i, v i * p i) = 1 := by
  classical
  let P := Ideal.span (Set.range p)
  let g := Submodule.IsPrincipal.generator P
  have hg : Ideal.span {g} = P := Ideal.span_singleton_generator P
  have hd (i : I) : g ∣ p i := by
    apply Ideal.mem_span_singleton.mp
    rw [hg]
    exact Ideal.mem_span_range_self
  have hnr (z : ℂ) : ((g.map Complex.ofRealHom).eval z) ≠ 0 := by
    intro hz
    obtain ⟨i,hi⟩ := h z
    obtain ⟨v,hv⟩ := hd i
    exact hi (by rw [hv, Polynomial.map_mul, eval_mul, hz, zero_mul])
  have hdg : g.degree = 0 := by
    by_contra hh
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (g.map Complex.ofRealHom)
      (by rwa [degree_map_eq_of_injective Complex.ofReal_injective])
    exact hnr z hz
  have hc : g = C (g.coeff 0) := eq_C_of_degree_le_zero (le_of_eq hdg)
  have hn : g.coeff 0 ≠ 0 := by
    intro hz
    exact hnr 0 (by rw [hc,hz]; simp)
  have hm : (1 : ℝ[X]) ∈ P := by
    rw [← hg, Ideal.mem_span_singleton, hc]
    exact ⟨C (g.coeff 0)⁻¹,by rw [← C_mul, mul_inv_cancel₀ hn, C_1]⟩
  exact Ideal.mem_span_range_iff_exists_fun.mp hm

#print axioms Vienna46.real_polynomial_bezout_of_no_complex_root
end Vienna46

