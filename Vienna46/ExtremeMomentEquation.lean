module
public import Vienna46.ExtremeSupport

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix

variable {ι q : Type} [Fintype ι] [Fintype q]

/-- Matrix of K_b† exp(t H_S) K_a, with its entry and Kraus-pair
indices both flattened. The orientation follows the row Gram convention. -/
noncomputable def krausMomentMatrix (e : ι → ℝ) (K : q → Matrix ι ι ℂ) (t : ℝ) :
    Matrix (ι × ι) (q × q) ℂ :=
  fun i p => ∑ j, (Real.exp (t * e j) : ℂ) * K p.1 j i.1 * star (K p.2 j i.2)

omit [Fintype q] in
theorem continuous_krausMomentMatrix (e : ι → ℝ) (K : q → Matrix ι ι ℂ) :
    Continuous (krausMomentMatrix e K) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro p
  unfold krausMomentMatrix
  exact continuous_finsetSum _ fun _ _ => by fun_prop

/-- Multiply each homogeneous isometry equation by exp(tg) and sum over
total energies. A shared output energy appears only once for each output
label, regardless of collisions with other output labels. -/
theorem homogeneous_kraus_moment (e : ι → ℝ) (K : q → Matrix ι ι ℂ)
    (S : Finset ℝ) (T : ℝ → q × q → ℂ)
    (hT : ∀ z ∉ S, T z = 0)
    (hiso : ∀ g (i i' : ι), (∑ j : ι, ∑ p : q × q,
      K p.1 j i * T (g-e j) p * star (K p.2 j i')) = 0)
    (t : ℝ) :
    (krausMomentMatrix e K t).mulVec
      (fun p => ∑ z ∈ S, T z p * (Real.exp (t*z) : ℂ)) = 0 := by
  classical
  let W := (Finset.univ : Finset ι).biUnion (fun j => S.image (fun z => z + e j))
  have hSmap (j : ι) : S.image (fun z => z + e j) ⊆ W := fun z hz =>
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩
  have htemp (j : ι) (p : q × q) :
      (∑ z ∈ S, T z p * (Real.exp (t*z) : ℂ)) * (Real.exp (t*e j) : ℂ) =
      ∑ g ∈ W, (Real.exp (t*g) : ℂ) * T (g-e j) p := by
    rw [Finset.sum_mul, ← Finset.sum_subset (hSmap j)]
    · rw [Finset.sum_image (fun x _ y _ he => by linarith)]
      apply Finset.sum_congr rfl
      intro z _
      rw [add_sub_cancel_right,mul_add,Real.exp_add,Complex.ofReal_mul]
      ring
    · intro g _ hg
      rw [hT (g-e j) (fun hz => hg
        (Finset.mem_image.mpr ⟨_,hz,sub_add_cancel _ _⟩))]
      simp
  funext i
  change (∑ p : q × q, (∑ j : ι, (Real.exp (t*e j) : ℂ) *
    K p.1 j i.1 * star (K p.2 j i.2)) *
      ∑ z ∈ S, T z p * (Real.exp (t*z) : ℂ)) = 0
  simp_rw [Finset.sum_mul]
  have hh (p : q × q) (j : ι) :
      (Real.exp (t*e j) : ℂ) * K p.1 j i.1 * star (K p.2 j i.2) *
          (∑ z ∈ S, T z p * (Real.exp (t*z) : ℂ)) =
        ∑ g ∈ W, (Real.exp (t*g) : ℂ) *
          (K p.1 j i.1 * T (g-e j) p * star (K p.2 j i.2)) := by
    calc
      _ = (K p.1 j i.1 * star (K p.2 j i.2)) *
          ((∑ z ∈ S, T z p * (Real.exp (t*z) : ℂ)) * (Real.exp (t*e j) : ℂ)) := by ring
      _ = _ := by
        rw [htemp,Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (q × q))) (t := W)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hiso, mul_zero, Finset.sum_const_zero]

#print axioms Vienna46.homogeneous_kraus_moment

/-- On the Choi support, the isometry equations admit at most one
energy family whenever the Kraus products are linearly independent. -/
theorem supported_energy_family_unique
    (e : ι → ℝ) (K : q → Matrix ι ι ℂ)
    [DecidableEq q] (hK : Function.Injective (krausMomentMatrix e K 0).mulVec)
    (S : Finset ℝ) (T T' : ℝ → q × q → ℂ)
    (hT : ∀ z ∉ S, T z = 0) (hT' : ∀ z ∉ S, T' z = 0)
    (rhs : ℝ → ι → ι → ℂ)
    (hiso : ∀ g i i', (∑ j : ι, ∑ p : q × q,
      K p.1 j i * T (g-e j) p * star (K p.2 j i')) = rhs g i i')
    (hiso' : ∀ g i i', (∑ j : ι, ∑ p : q × q,
      K p.1 j i * T' (g-e j) p * star (K p.2 j i')) = rhs g i i') :
    T = T' := by
  classical
  let U (z : ℝ) := T z - T' z
  have hU : ∀ z ∉ S, U z = 0 := fun z hz => by simp [U,hT z hz,hT' z hz]
  have hUi g i i' : (∑ j : ι, ∑ p : q × q,
      K p.1 j i * U (g-e j) p * star (K p.2 j i')) = 0 := by
    simp only [U, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, hiso, hiso', sub_self]
  have hh (t : ℝ) : (krausMomentMatrix e K t).mulVec
      (fun p => ∑ z ∈ S, U z p * (Real.exp (t*z) : ℂ)) =
      (krausMomentMatrix e K t).mulVec (fun p => ∑ z ∈ S, (0 : ℂ) * (Real.exp (t*z) : ℂ)) := by
    rw [homogeneous_kraus_moment e K S U hU hUi]
    simp only [zero_mul, Finset.sum_const_zero]
    exact (Matrix.mulVec_zero _).symm
  have hz := energy_coeff_unique_of_transform _ (continuous_krausMomentMatrix e K) hK S U
    (fun _ => 0) hh
  funext z
  by_cases H : z ∈ S
  · exact sub_eq_zero.mp (hz z H)
  · rw [hT z H,hT' z H]

#print axioms Vienna46.supported_energy_family_unique
end Vienna46
