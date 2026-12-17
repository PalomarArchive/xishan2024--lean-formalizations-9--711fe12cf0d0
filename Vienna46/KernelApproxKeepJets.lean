module
public import Vienna46.EndpointJetApproximation
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial Filter Topology
variable {I A : Type} [Fintype I] [Fintype A]

noncomputable def smoothKernelCombination (v₀ : I → ℝ[X]) (v : A → I → ℝ[X])
    (f : A → ℝ → ℝ) (t : ℝ) : I → ℝ :=
  fun i => (v₀ i).eval t + ∑ a, f a t * (v a i).eval t

omit [Fintype I] in
/-- Approximate scalar weights while remaining in the polynomial kernel
module, keeping the normalized scalar polynomial and both endpoint jets. -/
theorem polynomial_kernel_approx_keep_jets
    (K : Submodule ℝ[X] (I → ℝ[X])) (i₀ : I) (v₀ : I → ℝ[X]) (v : A → I → ℝ[X])
    (hv₀ : v₀∈K) (hNorm : v₀ i₀=1)
    (hv : ∀ a, v a∈K) (hZero : ∀ a, v a i₀=0)
    (f : A → ℝ → ℝ) (a₀ b₀ a₁ b₁ : A → ℝ[X])
    (hf : ∀ a, ContinuousOn (f a) (Set.Icc 0 1))
    (hb₀ : ∀ a, (b₀ a).eval 0≠0) (hb₁ : ∀ a, (b₁ a).eval 1≠0)
    (hf₀ : ∀ a, f a =ᶠ[𝓝 0] fun t => (a₀ a).eval t/(b₀ a).eval t)
    (hf₁ : ∀ a, f a =ᶠ[𝓝 1] fun t => (a₁ a).eval t/(b₁ a).eval t)
    (n : ℕ) (hn : 0<n) (ε : ℝ) (hε : 0<ε) :
    ∃ w : I → ℝ[X], ∃ p : A → ℝ[X],
      w = v₀ + ∑ a, p a • v a ∧ w∈K ∧ w i₀=1 ∧
      (∀ a, endpointJetModulus 0 n ∣ a₀ a-b₀ a*p a) ∧
      (∀ a, endpointJetModulus 1 n ∣ a₁ a-b₁ a*p a) ∧
      ∀ i t, t∈Set.Icc (0:ℝ) 1 →
        |(w i).eval t-smoothKernelCombination v₀ v f t i| ≤
          ε*(t*(1-t))^n * (∑ a, |(v a i).eval t|) := by
  classical
  choose p r₀ r₁ hp₀ hp₁ hp using fun a =>
    polynomial_approx_rational_endpoint_jets (f a) (a₀ a) (b₀ a) (a₁ a) (b₁ a)
      n hn ε hε (hf a) (hb₀ a) (hb₁ a) (hf₀ a) (hf₁ a)
  let w := v₀ + ∑ a, p a • v a
  refine ⟨w,p,rfl,K.add_mem hv₀ (K.sum_mem (fun a _ => K.smul_mem _ (hv a))),?_,
    fun a => ⟨r₀ a,hp₀ a⟩,fun a => ⟨r₁ a,hp₁ a⟩,?_⟩
  · simp [w,hNorm,hZero]
  · intro i t ht
    simp only [w,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eval_add,eval_finsetSum,eval_mul,
      smoothKernelCombination,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,← sub_mul,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro a _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp a t ht) (abs_nonneg _)

#print axioms Vienna46.polynomial_kernel_approx_keep_jets
end Vienna46

