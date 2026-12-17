module
public import Vienna16.Ray
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
namespace Vienna16
open scoped BigOperators

theorem hasDerivAt_pulse_coordinate {m : ℕ} (P : PauliWord m) (v : State m)
    (b : Bits m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pulse P s v b)
      (Complex.I * pauli P (pulse P t v) b) t := by
  have Hc := (Real.hasDerivAt_cos t).ofReal_comp.mul_const (v b)
  have Hs := ((Real.hasDerivAt_sin t).ofReal_comp.const_mul Complex.I).mul_const (pauli P v b)
  convert Hc.add Hs using 1
  · rfl
  unfold pulse pauli
  push_cast
  rw [flipWord_twice]
  have hp := wordPhase_pair P b
  calc
    _ = (Complex.I * (Real.cos t : ℂ)) *
          (wordPhase P (flipWord P b) * v (flipWord P b)) +
        Complex.I * Complex.I * (Real.sin t : ℂ) *
          (wordPhase P (flipWord P b) * wordPhase P b) * v b := by simp only [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    _ = _ := by rw [hp, Complex.I_mul_I]; simp only [Complex.ofReal_cos, Complex.ofReal_sin]; ring

noncomputable def coordinateEnergy {m : ℕ} (A : Finset (Bits m)) (v : State m) : ℝ :=
  ∑ b ∈ A, Complex.normSq (v b)

theorem coordinateEnergy_pauli_flip {m : ℕ} (A : Finset (Bits m)) (P : PauliWord m)
    (v : State m) :
    coordinateEnergy A (pauli P v) =
      coordinateEnergy (A.map (flipWord P).toEmbedding) v := by
  simp [coordinateEnergy, pauli, normSq_wordPhase]

/-- For a leaking gate, the squared speed of the unnormalized projection is
bounded by the norm squared already outside the retained coordinates. -/
theorem projected_pulse_speed_sq_le {m : ℕ} (A : Finset (Bits m))
    (P : PauliWord m) (v : State m) (t : ℝ)
    (hdis : Disjoint A (A.map (flipWord P).toEmbedding)) :
    (∑ b ∈ A, Complex.normSq (Complex.I * pauli P (pulse P t v) b)) ≤
      energy v - coordinateEnergy A (pulse P t v) := by
  classical
  have hI : Complex.normSq Complex.I = 1 := by simp
  simp only [map_mul, hI, one_mul]
  change coordinateEnergy A (pauli P (pulse P t v)) ≤ _
  rw [coordinateEnergy_pauli_flip, ← energy_pulse P t v]
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  unfold energy coordinateEnergy
  rw [← Finset.sum_union hdis]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => Complex.normSq_nonneg _)

end Vienna16
