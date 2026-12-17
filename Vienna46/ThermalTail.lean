module
public import Vienna46.ThermalOrder
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Filter Topology

/-- A finite thermal table has a level carrying at least the mean
Boltzmann-weighted multiplicity. -/
theorem exists_level_partition_bound (β : ℝ) (D : EnergyTable)
    (hD : ∀ a, 0 ≤ D.coeff a) (h0 : D ≠ 0) {k : ℕ}
    (hk : D.coeff.support.card ≤ k) :
    ∃ E ∈ D.coeff.support, 0 < D.coeff E ∧
      partition β D ≤ (k : ℝ) * (D.coeff E * Real.exp (-β * E)) := by
  classical
  have hn : D.coeff.support.Nonempty := by
    by_contra h
    apply h0
    ext a
    exact Finsupp.notMem_support_iff.mp (fun ha => h ⟨a,ha⟩)
  obtain ⟨E,hE,hmax⟩ := Finset.exists_max_image D.coeff.support
      (fun a => D.coeff a * Real.exp (-β * a)) hn
  have hpos : 0 < D.coeff E :=
    lt_of_le_of_ne (hD E) (Ne.symm (Finsupp.mem_support_iff.mp hE))
  refine ⟨E,hE,hpos,?_⟩
  rw [partition_eq_sum]
  calc
    _ ≤ ∑ _ ∈ D.coeff.support, D.coeff E * Real.exp (-β * E) :=
      Finset.sum_le_sum hmax
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
        (mul_nonneg hpos.le (Real.exp_pos _).le)

/-- Polynomially many energy levels do not obstruct the exponentially
vanishing additional partition cost. -/
theorem tendsto_polynomial_thermal_tail (a q : ℝ) (s : ℕ) (hq : |q| < 1) :
    Tendsto (fun N : ℕ => a * ((N : ℝ) + 1)^s * q^N) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one s hq
  have hs := (tendsto_add_atTop_nat 1).comp tendsto_id
  have h' : Tendsto (fun N : ℕ => ((N : ℝ) + 1)^s * q^(N+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h.comp hs
  by_cases hz : q = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : n ≠ 0 := by omega
    simp [hz, zero_pow hn']
  · have hh : Tendsto (fun N : ℕ => (a/q) * (((N : ℝ) + 1)^s * q^(N+1))) atTop (𝓝 0) := by
      simpa using h'.const_mul (a/q)
    convert hh using 1
    funext N
    rw [pow_succ]
    field_simp

#print axioms Vienna46.exists_level_partition_bound
#print axioms Vienna46.tendsto_polynomial_thermal_tail
end Vienna46
