module
public import Vienna46.FinitePolynomialKernelGenerators

@[expose] public section
namespace Vienna46
open scoped Matrix BigOperators
open Polynomial
variable {K I J : Type} [Field K] [Fintype I]

/-- Truncating the combination coefficients preserves the resulting jets. -/
theorem polynomialKernel_generator_jets (g : I → J → K[X]) (v : J → K[X]) (n : ℕ)
    (hv : v∈Submodule.span K[X] (Set.range g)) :
    ∃ c : I → K[X], (∀ i, (c i).natDegree≤n) ∧
      ∀ x j, j≤n → (∑ i, c i*g i x).coeff j=(v x).coeff j := by
  classical
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 hv
  let q : K[X] := X^(n+1)
  let c : I → K[X] := fun i=> a i %ₘ q
  have hq : q≠1 := by
    intro H
    have H' := congrArg natDegree H
    simp [q] at H'
  refine ⟨c,?_,?_⟩
  · intro i
    have H := natDegree_modByMonic_lt (a i) (monic_X_pow (n+1)) hq
    simpa [c,Nat.lt_succ_iff,natDegree_X_pow] using H
  intro x j hj
  have HX : (∑ i, a i*g i x)=v x := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun ha x
  rw [← HX,finsetSum_coeff,finsetSum_coeff]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  have HT : (c i*g i x)+q*((a i /ₘ q)*g i x)=a i*g i x := by
    rw [← mul_assoc q,← add_mul,modByMonic_add_div]
  have HH := congrArg (fun p : K[X] => p.coeff j) HT
  simp only [coeff_add,q,coeff_X_pow_mul'] at HH
  rw [ite_eq_right (show ¬n+1≤j by omega),add_zero] at HH
  exact HH

theorem polynomialKernel_generator_values (g : I → J → K[X]) (v : J → K[X]) (t : K)
    (hv : v∈Submodule.span K[X] (Set.range g)) :
    ∃ c : I → K, ∀ x, ∑ i, c i*(g i x).eval t=(v x).eval t := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 hv
  refine ⟨fun i=>(a i).eval t,fun x=>?_⟩
  have H := congrArg (fun p : K[X] => p.eval t) (congrFun ha x)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval_finsetSum,eval_mul] using H

#print axioms Vienna46.polynomialKernel_generator_jets
#print axioms Vienna46.polynomialKernel_generator_values
end Vienna46

