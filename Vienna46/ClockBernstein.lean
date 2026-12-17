module
public import Vienna46.Gram

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

noncomputable def bernsteinMonomial (N k : ℕ) (t : ℝ) : ℝ :=
  t ^ k * (1 - t) ^ (N-k)

noncomputable def clockBernstein
    {r : Type*} (m M : ℕ) (G : Fin (m+2*M+1) → Matrix r r ℂ) (t : ℝ) :
    Matrix r r ℂ :=
  ∑ k, ((2^m * bernsteinMonomial (m+2*M) k.val t : ℝ) : ℂ) • G k

noncomputable def clockLaurent
    {r : Type*} (m M : ℕ) (G : Fin (m+2*M+1) → Matrix r r ℂ) (z : ℝ) :
    Matrix r r ℂ :=
  ∑ k, ((z ^ ((k.val : ℤ) - M) : ℝ) : ℂ) • G k

theorem bernsteinMonomial_odds (N k : ℕ) (z : ℝ) (hz : 0 < z) (hk : k ≤ N) :
    bernsteinMonomial N k (z / (1+z)) = z^k / (1+z)^N := by
  have h : 1+z ≠ 0 := by linarith
  have ht : 1 - z / (1+z) = 1 / (1+z) := by field_simp; ring
  rw [bernsteinMonomial, ht, div_pow, div_pow, one_pow, div_mul_div_comm, mul_one,
    ← pow_add, Nat.add_sub_of_le hk]

theorem clockBernstein_scalar (m M k : ℕ) (z : ℝ) (hz : 0 < z)
    (hk : k ≤ m+2*M) :
    2^m * bernsteinMonomial (m+2*M) k (z / (1+z)) =
      (2^m * (z/(1+z))^M * (1-z/(1+z))^M / (1+z)^m) *
        z ^ ((k : ℤ) - M) := by
  have h : 1+z ≠ 0 := by linarith
  have ht : 1 - z / (1+z) = 1 / (1+z) := by field_simp; ring
  rw [bernsteinMonomial_odds _ _ z hz hk, ht, div_pow, div_pow, one_pow,
    zpow_sub₀ (ne_of_gt hz), zpow_natCast, zpow_natCast,
    pow_add, two_mul, pow_add]
  field_simp

/-- Odds-coordinate change for the exact manuscript Laurent/clock polynomial. -/
theorem clockBernstein_odds {r : Type*} (m M : ℕ)
    (G : Fin (m+2*M+1) → Matrix r r ℂ) (z : ℝ) (hz : 0 < z) :
    clockBernstein m M G (z / (1+z)) =
      ((2^m * (z/(1+z))^M * (1-z/(1+z))^M / (1+z)^m : ℝ) : ℂ) •
        clockLaurent m M G z := by
  unfold clockBernstein clockLaurent
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [clockBernstein_scalar m M k.val z hz (Nat.le_of_lt_succ k.isLt),
    Complex.ofReal_mul, mul_smul]

theorem clockBernstein_half {r : Type*} (m M : ℕ)
    (G : Fin (m+2*M+1) → Matrix r r ℂ) :
    clockBernstein m M G (1/2) =
      ((1 / (4^M) : ℝ) : ℂ) • ∑ k, G k := by
  have h : (1 / 2 : ℝ) = 1/(1+1) := by norm_num
  rw [h, clockBernstein_odds m M G 1 zero_lt_one]
  simp only [clockLaurent, one_zpow, Complex.ofReal_one, one_smul]
  congr 1
  norm_num
  change (2:ℂ)^m * (1/2)^M * (1/2)^M / 2^m = _
  rw [mul_assoc, mul_comm ((2:ℂ)^m), mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num)),
    ← mul_pow, ← inv_pow]
  norm_num


noncomputable def gramToBernsteinCoeff {r : Type*} (m M : ℕ)
    (G : Fin (m+2*M+1) → Matrix r r ℂ) (k : Fin (m+2*M+1)) : Matrix r r ℂ :=
  (2^m / ((m+2*M).choose k.val : ℝ)) • G k

noncomputable def bernsteinCoeffToGram {r : Type*} (m M : ℕ)
    (P : Fin (m+2*M+1) → Matrix r r ℂ) (k : Fin (m+2*M+1)) : Matrix r r ℂ :=
  (((m+2*M).choose k.val : ℝ) / 2^m) • P k

theorem gramToBernsteinCoeff_posSemidef_iff {r : Type*} [Fintype r]
    (m M : ℕ) (G : Fin (m+2*M+1) → Matrix r r ℂ) (k : Fin (m+2*M+1)) :
    (gramToBernsteinCoeff m M G k).PosSemidef ↔ (G k).PosSemidef := by
  have hc : (0 : ℝ) < ((m+2*M).choose k.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have hs : (0 : ℝ) < 2^m / ((m+2*M).choose k.val : ℝ) := by positivity
  unfold gramToBernsteinCoeff
  constructor
  · intro h
    have H := h.smul (inv_nonneg.mpr hs.le)
    rwa [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at H
  · intro h
    exact h.smul hs.le

theorem bernsteinCoeffToGram_roundtrip {r : Type*} (m M : ℕ)
    (G : Fin (m+2*M+1) → Matrix r r ℂ) :
    bernsteinCoeffToGram m M (gramToBernsteinCoeff m M G) = G := by
  funext k
  have hc : ((m+2*M).choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
  have h2 : (2^m : ℝ) ≠ 0 := by positivity
  unfold bernsteinCoeffToGram gramToBernsteinCoeff
  rw [smul_smul, show (((m+2*M).choose k.val : ℝ) / 2^m) *
      (2^m / ((m+2*M).choose k.val : ℝ)) = 1 by field_simp, one_smul]

theorem gramToBernsteinCoeff_roundtrip {r : Type*} (m M : ℕ)
    (P : Fin (m+2*M+1) → Matrix r r ℂ) :
    gramToBernsteinCoeff m M (bernsteinCoeffToGram m M P) = P := by
  funext k
  have hc : ((m+2*M).choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
  have h2 : (2^m : ℝ) ≠ 0 := by positivity
  unfold bernsteinCoeffToGram gramToBernsteinCoeff
  rw [smul_smul, show (2^m / ((m+2*M).choose k.val : ℝ)) *
      (((m+2*M).choose k.val : ℝ) / 2^m) = 1 by field_simp, one_smul]

/-- Identification with the standard degree-N Bernstein expansion. -/
theorem clockBernstein_eq_normalized {r : Type*} (m M : ℕ)
    (G : Fin (m+2*M+1) → Matrix r r ℂ) (t : ℝ) :
    clockBernstein m M G t =
      ∑ k : Fin (m+2*M+1),
        (((m+2*M).choose k.val : ℝ) * bernsteinMonomial (m+2*M) k.val t) •
          gramToBernsteinCoeff m M G k := by
  unfold clockBernstein gramToBernsteinCoeff
  apply Finset.sum_congr rfl
  intro k _
  have hc : ((m+2*M).choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
  rw [smul_smul]
  change (2^m * bernsteinMonomial (m+2*M) k.val t) • G k = _
  congr 1
  field_simp


theorem clockBernstein_isometry_odds {r : Type*} (m M : ℕ)
    (G : Fin (m+2*M+1) → Matrix r r ℂ) (z : ℝ) (hz : 0 < z)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L : Matrix r r ℂ →ₗ[ℂ] E) (B : E) :
    L (clockLaurent m M G z) = ((((1+z)^m / 2^m : ℝ)) : ℂ) • B ↔
      L (clockBernstein m M G (z/(1+z))) =
      (((z/(1+z))^M * (1-z/(1+z))^M : ℝ) : ℂ) • B := by
  have hp : 0 < 1 + z := by linarith
  have ht : 0 < z/(1+z) := div_pos hz hp
  have ht' : 0 < 1-z/(1+z) := by
    rw [sub_pos]
    exact (div_lt_iff₀ hp).2 (by linarith)
  let c : ℝ := 2^m * (z/(1+z))^M * (1-z/(1+z))^M / (1+z)^m
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have he : (c : ℂ) * ((((1+z)^m / 2^m : ℝ)) : ℂ) =
      (((z/(1+z))^M * (1-z/(1+z))^M : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp [c]
    field_simp
  rw [clockBernstein_odds m M G z hz, L.map_smul, ← he, mul_smul]
  exact (smul_right_injective E hcC).eq_iff.symm

#print axioms Vienna46.clockBernstein_isometry_odds
#print axioms Vienna46.gramToBernsteinCoeff_posSemidef_iff
#print axioms Vienna46.clockBernstein_eq_normalized
#print axioms Vienna46.clockBernstein_odds
#print axioms Vienna46.clockBernstein_half
end Vienna46

