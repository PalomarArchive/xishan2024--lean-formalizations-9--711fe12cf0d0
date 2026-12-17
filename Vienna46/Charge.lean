module

public import Vienna46.EnergyTables

@[expose] public section

namespace Vienna46

open scoped BigOperators

variable {η : Type} [Fintype η]

/-- If \(\theta\) bounds all \(p_h\exp(\beta \xi_h)\), then
\(\theta\) times the occupied Gibbs partition sum is at least one.
No thermal-weight assumption is made. -/
theorem occupied_partition_charge_ge_one (β θ : ℝ) (ξ p : η → ℝ)
    (hprob : (∑ h, p h) = 1) (hθ : ∀ h, p h * Real.exp (β * ξ h) ≤ θ) :
    1 ≤ θ * ∑ h, Real.exp (-β * ξ h) := by
  have hb (h : η) : p h ≤ θ * Real.exp (-β * ξ h) := by
    have h' := mul_le_mul_of_nonneg_right (hθ h) (Real.exp_nonneg (-β * ξ h))
    convert h' using 1
    rw [mul_assoc, ← Real.exp_add]
    
    simp
  rw [← hprob, Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => hb h

/-- Adding unoccupied auxiliary levels cannot remove this unit lower bound. -/
theorem work_charge_ge_one (β θ Z : ℝ) (ξ p : η → ℝ)
    (h0 : 0 ≤ θ) (hprob : (∑ h, p h) = 1)
    (hθ : ∀ h, p h * Real.exp (β * ξ h) ≤ θ)
    (hZ : (∑ h, Real.exp (-β * ξ h)) ≤ Z) : 1 ≤ θ * Z :=
  (occupied_partition_charge_ge_one β θ ξ p hprob hθ).trans
    (mul_le_mul_of_nonneg_left hZ h0)

/-- At zero work the normalized distribution equals its Gibbs comparison
distribution whenever the coordinatewise stationary charge inequality holds. -/
theorem probability_eq_of_le (p q : η → ℝ)
    (hp : (∑ h, p h) = 1) (hq : (∑ h, q h) = 1)
    (h : ∀ j, p j ≤ q j) : p = q := by
  classical
  funext i
  apply le_antisymm (h i)
  have hs : (∑ j, (q j - p j)) = 0 := by
    rw [Finset.sum_sub_distrib, hq, hp, sub_self]
  have hi := Finset.single_le_sum (s := (Finset.univ : Finset η))
    (f := fun j => q j - p j) (fun j _ => sub_nonneg.mpr (h j))
    (Finset.mem_univ i)
  rw [hs] at hi
  exact sub_nonpos.mp hi

end Vienna46

#print axioms Vienna46.work_charge_ge_one
#print axioms Vienna46.probability_eq_of_le

