module
public import Vienna46.ThermalPadding
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section
namespace Vienna46
open scoped BigOperators Pointwise

/-- Every energy in an N-fold convolution is a sum indexed by
multiplicities bounded by N, one per distinct energy in the table. -/
theorem power_support_multiplicities (L : EnergyTable) (N : ℕ) {z : ℝ}
    (hz : z ∈ (L ^ N).coeff.support) :
    ∃ f : (↥L.coeff.support) → Fin (N+1),
      z = ∑ a : (L.coeff.support : Set ℝ), (f a : ℕ) * a.val := by
  classical
  induction N generalizing z with
  | zero =>
      have hz0 : z = 0 := by
        rw [pow_zero] at hz
        change z ∈ (Finsupp.single (0 : ℝ) (1 : ℝ)).support at hz
        simpa using hz
      exact ⟨fun _ => 0, by simp [hz0]⟩
  | succ N ih =>
      rw [pow_succ] at hz
      have hh := AddMonoidAlgebra.support_coeff_mul_subset (L^N) L hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hh
      obtain ⟨f,hf⟩ := ih hx
      let v : (L.coeff.support : Set ℝ) := ⟨y,hy⟩
      let d (a : (L.coeff.support : Set ℝ)) : ℕ := if a = v then 1 else 0
      let F (a : (L.coeff.support : Set ℝ)) : Fin (N+1+1) :=
        ⟨(f a : ℕ) + d a, by have := (f a).isLt; dsimp [d]; split <;> omega⟩
      refine ⟨F,?_⟩
      calc
        x + y = (∑ a : (L.coeff.support : Set ℝ), (f a : ℕ) * a.val) +
            ∑ a : (L.coeff.support : Set ℝ), (d a : ℝ) * a.val := by
          rw [← hf]
          simp [d, v, apply_ite]
        _ = _ := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          simp [F, add_mul]

theorem card_power_support (L : EnergyTable) (N : ℕ) :
    (L ^ N).coeff.support.card ≤ (N+1) ^ L.coeff.support.card := by
  classical
  let enc (f : (↥L.coeff.support) → Fin (N+1)) : ℝ :=
    ∑ a : (L.coeff.support : Set ℝ), (f a : ℕ) * a.val
  calc
    (L ^ N).coeff.support.card ≤ (Finset.univ.image enc).card :=
      Finset.card_le_card fun z hz => by
        obtain ⟨f,hf⟩ := power_support_multiplicities L N hz
        exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,hf.symm⟩
    _ ≤ (N+1) ^ L.coeff.support.card :=
      Finset.card_image_le.trans (by simp)

#print axioms Vienna46.card_power_support
end Vienna46
