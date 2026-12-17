module
public import Vienna46.GeneralPolynomialKernelGeneration
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
namespace Vienna46
open scoped Matrix
open Polynomial
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

noncomputable def kernelDegreeSlice (T : Matrix I J K[X]) (L : ℕ) : Submodule K (J → K[X]) :=
  (polynomialMatrixKernel T).restrictScalars K ⊓
    { carrier := {v | ∀ x n, L<n → (v x).coeff n=0}
      zero_mem' := by simp
      add_mem' := by intro a b ha hb x n hn; simp [ha x n hn,hb x n hn]
      smul_mem' := by intro c a ha x n hn; simp [ha x n hn] }

omit [Fintype I] in
theorem kernelDegreeSlice_mem (T : Matrix I J K[X]) (L : ℕ) (v : J → K[X]) :
    v∈kernelDegreeSlice T L ↔ v∈polynomialMatrixKernel T ∧ ∀ j, (v j).natDegree≤L := by
  change (_ ∧ ∀ x n, L<n → (v x).coeff n=0) ↔ _
  simp [natDegree_le_iff_coeff_eq_zero]

def kernelDegreeSlice_coeff (T : Matrix I J K[X]) (L : ℕ) :
    kernelDegreeSlice T L →ₗ[K] (J × Fin (L+1) → K) where
  toFun v z := (v.val z.1).coeff z.2
  map_add' a b := by funext z; exact coeff_add _ _ _
  map_smul' c a := by funext z; exact coeff_smul _ _ _

omit [Fintype I] in
theorem kernelDegreeSlice_coeff_injective (T : Matrix I J K[X]) (L : ℕ) :
    Function.Injective (kernelDegreeSlice_coeff T L) := by
  intro a b h
  apply Subtype.ext
  funext x
  ext n
  by_cases H : n<L+1
  · exact congrFun h (x,⟨n,H⟩)
  · have H' : L<n := by omega
    have aa := (kernelDegreeSlice_mem T L a.val).mp a.property |>.2 x
    have bb := (kernelDegreeSlice_mem T L b.val).mp b.property |>.2 x
    rw [coeff_eq_zero_of_natDegree_lt (aa.trans_lt H'),coeff_eq_zero_of_natDegree_lt (bb.trans_lt H')]

/-- A finite basis over the scalar field of bounded polynomial solutions
generates the full kernel over the polynomial ring. -/
theorem polynomialMatrixKernel_finite_generators (T : Matrix I J K[X]) (d : ℕ)
    (hD : ∀ i j, (T i j).natDegree≤d) :
    let L := Fintype.card J*d
    ∃ (k : ℕ), k≤Fintype.card J*(L+1) ∧ ∃ g : Fin k → J → K[X],
      (∀ q x, (g q x).natDegree≤L) ∧
      polynomialMatrixKernel T = Submodule.span K[X] (Set.range g) := by
  classical
  dsimp only
  let L := Fintype.card J*d
  let S := kernelDegreeSlice T L
  have hi := kernelDegreeSlice_coeff_injective T L
  let : Module.Finite K S := Module.Finite.of_injective (kernelDegreeSlice_coeff T L) hi
  let k := Module.finrank K S
  have hk : k≤Fintype.card J*(L+1) := by
    have H := LinearMap.finrank_le_finrank_of_injective hi
    simpa [k,Module.finrank_pi,L] using H
  let b := Module.finBasis K S
  let g : Fin k → J → K[X] := fun q=>(b q).val
  refine ⟨k,hk,g,fun q=>((kernelDegreeSlice_mem T L (g q)).1 (b q).property).2,?_⟩
  apply le_antisymm _ (Submodule.span_le.2 ?_)
  · rw [polynomialMatrixKernel_degree_span T d hD]
    apply Submodule.span_le.2
    intro u hu
    let U : S := ⟨u,(kernelDegreeSlice_mem T L u).2 hu⟩
    have HE : (∑ q, (C (b.repr U q)) • g q) = u := by
      have H := congrArg Subtype.val (b.sum_repr U)
      change (∑ q, (b.repr U q) • b q).val = u at H
      funext x
      simpa only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Algebra.smul_def (R:=K) (A:=K[X]),Polynomial.algebraMap_eq,g] using congrFun H x
    rw [← HE]
    exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q,rfl⟩))
  · rintro _ ⟨q,rfl⟩
    exact ((kernelDegreeSlice_mem T L (g q)).1 (b q).property).1

#print axioms Vienna46.polynomialMatrixKernel_finite_generators
end Vienna46

