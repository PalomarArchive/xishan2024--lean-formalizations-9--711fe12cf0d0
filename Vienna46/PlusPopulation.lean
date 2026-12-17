module
public import Vienna46.ClockSupport
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace Vienna46
open scoped BigOperators

/-- Computational basis of m qubits, represented by locations of the ones. -/
abbrev PlusBasis (m : ℕ) := Finset (Fin m)

noncomputable def plusEnergy {m : ℕ} (Δ : ℝ) (x : PlusBasis m) : ℝ :=
  (x.card : ℝ) * Δ

/-- Every computational-basis amplitude of the product of m plus states. -/
noncomputable def plusState (m : ℕ) : Unit → PlusBasis m → ℂ :=
  fun _ _ => ((1 / Real.sqrt (2^m) : ℝ) : ℂ)

theorem plusEnergy_count (m k : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    (by classical exact Fintype.card {x : PlusBasis m // plusEnergy Δ x = (k : ℝ) * Δ}) =
      m.choose k := by
  classical
  let S : Finset (PlusBasis m) := (Finset.univ : Finset (Fin m)).powersetCard k
  have h (x : PlusBasis m) : x ∈ S ↔ plusEnergy Δ x = (k : ℝ)*Δ := by
    simp only [S, Finset.mem_powersetCard, Finset.subset_univ, true_and, plusEnergy]
    rw [mul_left_inj' hΔ.ne']
    exact Nat.cast_inj.symm
  have he : {x : PlusBasis m // plusEnergy Δ x = (k : ℝ)*Δ} ≃ S :=
    Equiv.subtypeEquivRight fun x => (h x).symm
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem plusState_product (m : ℕ) (x : PlusBasis m) :
    plusState m () x * star (plusState m () x) = ((1 / 2^m : ℝ) : ℂ) := by
  rw [plusState, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]

theorem plusClock_population (m k : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    spectralOverlap (plusEnergy (m := m) Δ) (plusState m) ((k : ℝ) * Δ) () () =
      ((2⁻¹ ^ m * (m.choose k : ℝ) : ℝ) : ℂ) := by
  classical
  unfold spectralOverlap
  simp only [plusState_product]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun x : PlusBasis m => plusEnergy Δ x = (k : ℝ)*Δ)
    (F := inferInstance) _ (by simp)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, plusEnergy_count m k Δ hΔ,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
  push_cast
  rw [mul_comm, inv_pow, one_div]

theorem plusClock_population_zero (m : ℕ) (Δ a : ℝ)
    (ha : ¬∃ k : Fin (m+1), a = (k.val : ℝ) * Δ) :
    spectralOverlap (plusEnergy (m := m) Δ) (plusState m) a () () = 0 := by
  classical
  unfold spectralOverlap
  apply Finset.sum_eq_zero
  intro x _
  have hx : plusEnergy Δ x ≠ a := by
    intro h
    apply ha
    have hcard : x.card ≤ m := by simpa using Finset.card_le_univ x
    exact ⟨⟨x.card, Nat.lt_succ_of_le hcard⟩, h.symm⟩
  simp [hx]


/-- Generating function of the physical m-copy clock populations. -/
theorem plusClock_population_generating (m : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) (z : ℂ) :
    (∑ k : Fin (m+1),
      z ^ k.val * spectralOverlap (plusEnergy (m := m) Δ) (plusState m)
        ((k.val : ℝ)*Δ) () ()) = (1+z)^m / 2^m := by
  simp only [plusClock_population m _ Δ hΔ, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_natCast, inv_pow]
  rw [div_eq_mul_inv, mul_comm, add_comm (1 : ℂ), add_pow, Finset.sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, mul_one]
  ring

#print axioms Vienna46.plusClock_population_generating
#print axioms Vienna46.plusClock_population
#print axioms Vienna46.plusClock_population_zero
end Vienna46

