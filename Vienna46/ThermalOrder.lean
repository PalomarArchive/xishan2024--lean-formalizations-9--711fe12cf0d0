module
public import Vienna46.EnergyTables

@[expose] public section
namespace Vienna46
open scoped BigOperators

theorem partition_eq_sum (β : ℝ) (D : EnergyTable) :
    partition β D = ∑ a ∈ D.coeff.support, D.coeff a * Real.exp (-β * a) := by
  classical
  calc
    partition β D = partition β (∑ a ∈ D.coeff.support, AddMonoidAlgebra.single a (D.coeff a)) :=
      congrArg (partition β) (AddMonoidAlgebra.sum_coeff_single D).symm
    _ = _ := by simp only [map_sum, partition_single]

/-- If every energy multiplicity is nonnegative, a zero partition sum
forces the whole table to vanish, because each Boltzmann factor is positive. -/
theorem partition_eq_zero_iff_of_nonneg (β : ℝ) (D : EnergyTable)
    (hD : ∀ a, 0 ≤ D.coeff a) : partition β D = 0 ↔ D = 0 := by
  classical
  constructor
  · intro hz
    rw [partition_eq_sum] at hz
    ext a
    by_cases ha : a ∈ D.coeff.support
    · have hm := (Finset.sum_eq_zero_iff_of_nonneg
          (fun x _ => mul_nonneg (hD x) (Real.exp_pos _).le)).mp hz a ha
      simpa using (mul_eq_zero.mp hm).resolve_right (Real.exp_ne_zero _)
    · simpa using Finsupp.notMem_support_iff.mp ha
  · rintro rfl
    exact map_zero _

theorem partition_nonneg (β : ℝ) (D : EnergyTable)
    (hD : ∀ a, 0 ≤ D.coeff a) : 0 ≤ partition β D := by
  rw [partition_eq_sum]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hD a) (Real.exp_pos _).le

theorem partition_mono_coeff (β : ℝ) (H D : EnergyTable)
    (h : ∀ a, H.coeff a ≤ D.coeff a) : partition β H ≤ partition β D := by
  apply sub_nonneg.mp
  rw [← map_sub]
  exact partition_nonneg β _ fun a => by simpa using sub_nonneg.mpr (h a)

/-- Saturation of the energy-rank partition bound is coefficientwise exact. -/
theorem partition_saturation (β : ℝ) (H D R : EnergyTable)
    (h : ∀ a, H.coeff a ≤ (R * D).coeff a) :
    partition β H = partition β R * partition β D ↔ H = R * D := by
  rw [← map_mul]
  constructor
  · intro he
    have hz : partition β (R * D - H) = 0 := by rw [map_sub, he, sub_self]
    have h0 := (partition_eq_zero_iff_of_nonneg β _ (fun a => by
      simpa using sub_nonneg.mpr (h a))).mp hz
    exact (sub_eq_zero.mp h0).symm
  · rintro rfl
    rfl

#print axioms Vienna46.partition_saturation
end Vienna46
