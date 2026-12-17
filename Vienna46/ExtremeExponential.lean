module
public import Vienna46.ExponentialIndependence
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-- The weighted Kraus-product coefficient map stays injective on an
open neighborhood whenever its zero-parameter matrix has full column rank. -/
theorem mulVec_injective_on_open {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix m n ℂ) (hA : Continuous A) (t₀ : ℝ)
    (h₀ : Function.Injective (A t₀).mulVec) :
    ∃ W : Set ℝ, IsOpen W ∧ t₀ ∈ W ∧ ∀ t ∈ W, Function.Injective (A t).mulVec := by
  let M (t : ℝ) := (A t)ᴴ * A t
  have hM : Continuous M := hA.matrix_conjTranspose.matrix_mul hA
  have hn : Function.Injective (M t₀).mulVec := by
    intro x y h
    have hz : (M t₀).mulVec (x-y) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have h0 : (A t₀).mulVec (x-y) = 0 :=
      (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp hz
    have hx := h₀ (h0.trans (Matrix.mulVec_zero _).symm)
    exact sub_eq_zero.mp hx
  have hd : (M t₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M t₀)).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hn))
  refine ⟨{t | (M t).det ≠ 0}, isOpen_ne_fun hM.matrix_det continuous_const, hd, ?_⟩
  intro t ht x y he
  apply Matrix.mulVec_injective_of_det_ne_zero (show (M t).det ≠ 0 from ht)
  simp only [M, ← Matrix.mulVec_mulVec, he]

/-- Equality of transformed energy equations implies equality of every
individual coefficient when the Kraus-product matrix is injective at zero. -/
theorem energy_coeff_unique_of_transform
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix m n ℂ) (hA : Continuous A)
    (h₀ : Function.Injective (A 0).mulVec)
    (S : Finset ℝ) (T T' : ℝ → n → ℂ)
    (he : ∀ t, (A t).mulVec (fun j => ∑ z ∈ S, T z j * (Real.exp (t*z) : ℂ)) =
      (A t).mulVec (fun j => ∑ z ∈ S, T' z j * (Real.exp (t*z) : ℂ))) :
    ∀ z ∈ S, T z = T' z := by
  obtain ⟨W,hW,hW0,hWinj⟩ := mulVec_injective_on_open A hA 0 h₀
  intro z hz
  funext j
  have hdiff (t : ℝ) (ht : t ∈ W) :
      ∑ w ∈ S, (T w j-T' w j) * (Real.exp (t*w) : ℂ) = 0 := by
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    rw [congrFun (hWinj t ht (he t)) j,sub_self]
  exact sub_eq_zero.mp (complex_exponential_coeff_eq_zero S W hW ⟨0,hW0⟩ _ hdiff z hz)

#print axioms Vienna46.energy_coeff_unique_of_transform
end Vienna46
