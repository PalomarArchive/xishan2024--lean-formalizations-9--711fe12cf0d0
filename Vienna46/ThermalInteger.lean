module
public import Vienna46.ThermalBudget
public import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section
namespace Vienna46
open scoped BigOperators

abbrev RationalEnergyTable := AddMonoidAlgebra ℚ ℝ

/-- Simultaneously clear the multiplicity denominators of any finite family
of finite rational energy tables, with one strictly positive natural scale. -/
theorem clear_table_denominators {ι : Type} [Fintype ι]
    (A : ι → RationalEnergyTable) :
    ∃ K : ℕ, 0 < K ∧ ∀ i z, ∃ u : ℤ, (K : ℚ) * (A i).coeff z = u := by
  classical
  let w (i : ι) : ℕ := ∏ z ∈ (A i).coeff.support, ((A i).coeff z).den
  let K : ℕ := ∏ i, w i
  have hw i : 0 < w i := Finset.prod_pos (fun z _ => ((A i).coeff z).den_pos)
  have hK : 0 < K := Finset.prod_pos (fun i _ => hw i)
  refine ⟨K,hK,?_⟩
  intro i z
  by_cases hz : z ∈ (A i).coeff.support
  · have hi : ((A i).coeff z).den ∣ w i := Finset.dvd_prod_of_mem _ hz
    have hiK : w i ∣ K := Finset.dvd_prod_of_mem w (Finset.mem_univ i)
    obtain ⟨t,ht⟩ := hi.trans hiK
    refine ⟨(t : ℤ)*((A i).coeff z).num,?_⟩
    have hden : (((A i).coeff z).den : ℚ) ≠ 0 := by exact_mod_cast ((A i).coeff z).den_ne_zero
    rw [ht, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    let q := (A i).coeff z
    have heval : (q.den : ℚ) * q = (q.num : ℚ) := by
      calc
        (q.den : ℚ) * q = (q.den : ℚ) * (q.num / (q.den : ℚ)) :=
          congrArg (fun u : ℚ => (q.den : ℚ)*u) (Rat.num_div_den q).symm
        _ = _ := by field_simp [hden]
    change (q.den : ℚ) * (t : ℚ) * q = (t : ℚ) * q.num
    rw [mul_comm (q.den : ℚ), mul_assoc, heval]
  · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hz]⟩

/-- For a nonnegative rational table, clearing denominators produces
nonnegative integral multiplicities. -/
theorem clear_nonnegative_table_denominators {ι : Type} [Fintype ι]
    (A : ι → RationalEnergyTable) (hA : ∀ i z, 0 ≤ (A i).coeff z) :
    ∃ K : ℕ, 0 < K ∧ ∀ i z, ∃ u : ℕ, (K : ℚ) * (A i).coeff z = u := by
  obtain ⟨K,hK,h⟩ := clear_table_denominators A
  refine ⟨K,hK,?_⟩
  intro i z
  obtain ⟨u,hu⟩ := h i z
  have hnu : 0 ≤ (u : ℚ) := hu ▸ mul_nonneg (by positivity) (hA i z)
  have hu0 : 0 ≤ u := by exact_mod_cast hnu
  refine ⟨u.toNat,?_⟩
  exact hu.trans (by exact_mod_cast (Int.toNat_of_nonneg hu0).symm)

#print axioms Vienna46.clear_nonnegative_table_denominators
end Vienna46
