module
public import Vienna46.ClockBinsEquivalence
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

noncomputable def clockEval (z : ℝ) (hz : 0 < z) : ClockSeries →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (z : ℂ) (by exact_mod_cast hz.ne'))

theorem clockEval_single (z : ℝ) (hz : 0 < z) (n : ℤ) (c : ℂ) :
    clockEval z hz (AddMonoidAlgebra.single n c) = c * (z : ℂ)^n := by
  rw [clockEval, LaurentPolynomial.single_eq_C_mul_T, map_mul,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
  rfl

theorem clockSeries_eq_of_positive_eval (P Q : ClockSeries)
    (h : ∀ z (hz : 0 < z), clockEval z hz P = clockEval z hz Q) : P = Q := by
  obtain ⟨n,f,hf⟩ := LaurentPolynomial.exists_T_pow (P-Q)
  have hh (z : ℝ) (hz : 0 < z) : f.IsRoot (z : ℂ) := by
    have H := congrArg (clockEval z hz) hf
    rw [map_mul, map_sub, h z hz, sub_self, zero_mul] at H
    rw [clockEval, LaurentPolynomial.eval₂_toLaurent] at H
    change Polynomial.eval₂ (RingHom.id ℂ) (z : ℂ) f = 0 at H
    simpa [Polynomial.IsRoot] using H
  let b (k : ℕ) : ℂ := ((k+1 : ℝ) : ℂ)
  have hb : Function.Injective b := by
    intro k l he
    have h0 := Complex.ofReal_injective he
    change (k : ℝ) + 1 = (l : ℝ) + 1 at h0
    exact Nat.cast_injective (add_right_cancel h0)
  have hroots : Set.range b ⊆ {z | f.IsRoot z} := by
    rintro _ ⟨k,rfl⟩
    exact hh _ (by positivity)
  have hf0 := Polynomial.eq_zero_of_infinite_isRoot f ((Set.infinite_range_of_injective hb).mono hroots)
  rw [hf0, map_zero] at hf
  have H := congrArg (fun F : ClockSeries => F * LaurentPolynomial.T (-(n:ℤ))) hf
  rw [zero_mul, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one] at H
  exact sub_eq_zero.mp H.symm

variable {ι A T : Type} [Fintype ι] [Fintype A]
variable {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}

omit [Fintype ι] [Fintype A] in
theorem clockGridRHS_eval (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (hΔ : 0 < Δ) (t : T) (i i' : ι) (z : ℝ) (hz : 0 < z) :
    clockEval z hz (clockGridRHS Q P m t i i') =
      (by classical exact if i=i' ∧ P.inLoc i=t then
        (z : ℂ)^(P.inQuot i) * (1 + (z : ℂ))^m / 2^m else 0) := by
  classical
  rw [clockGridRHS, map_sum]
  simp_rw [clockEval_single, zpow_add₀ (show (z : ℂ) ≠ 0 by exact_mod_cast hz.ne'), zpow_natCast]
  by_cases hi : i=i' ∧ P.inLoc i=t
  · simp only [ite_eq_left hi]
    have H := plusClock_population_generating m Δ hΔ (z : ℂ)
    simp only [plusClock_population m _ Δ hΔ, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_natCast] at H
    have Heq (k : Fin (m+1)) : (2⁻¹ ^ m * (m.choose k.val : ℂ)) *
        ((z : ℂ)^P.inQuot i * (z : ℂ)^k.val) =
        (z : ℂ)^P.inQuot i * ((z : ℂ)^k.val * (2⁻¹ ^ m * (m.choose k.val : ℂ))) := by ring
    simp_rw [Heq]
    rw [← Finset.mul_sum, H]
    ring
  · simp only [ite_eq_right hi, zero_mul, Finset.sum_const_zero]

theorem clockGridLHS_eval (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (G : GramFamily ι Unit Unit) (t : T) (i i' : ι) (z : ℝ) (hz : 0 < z) :
    clockEval z hz (clockGridLHS Q P m G t i i') =
      (by
        classical
        exact ∑ j, ∑ a, if P.outLoc a j = t then
          (z : ℂ)^(P.outQuot a j) *
            clockLaurent m M (fun k => G (gridEnergy Q a k)) z (row i () () j) (row i' () () j)
          else 0) := by
  classical
  rw [clockGridLHS, map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : P.outLoc a j = t
  · simp only [ha, ite_true, clockEval_single, clockLaurent, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_zpow]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show P.outQuot a j+(k.val : ℤ)-M = P.outQuot a j+((k.val : ℤ)-M) by ring,
      zpow_add₀ (show (z : ℂ) ≠ 0 by exact_mod_cast hz.ne')]
    ring
  · simp [ha]


#print axioms Vienna46.clockSeries_eq_of_positive_eval
#print axioms Vienna46.clockGridLHS_eval
#print axioms Vienna46.clockGridRHS_eval
end Vienna46

