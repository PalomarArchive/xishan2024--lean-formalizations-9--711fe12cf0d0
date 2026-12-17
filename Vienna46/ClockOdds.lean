module
public import Vienna46.ClockEvaluation
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι A T : Type} [Fintype ι] [Fintype A]
variable {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}
/-- The copy-count-free constraint on the Bernstein polynomial functions.
Here t is the probability coordinate and z=t/(1-t) the input odds. -/
noncomputable def clockOddsEquation (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (G : GramFamily ι Unit Unit) (τ : T) (i i' : ι) (t : ℝ) : Prop := by
  classical
  exact (∑ j, ∑ a, if P.outLoc a j = τ then
      ((t/(1-t) : ℝ) : ℂ)^(P.outQuot a j) *
        clockBernstein m M (fun k => G (gridEnergy Q a k)) t (row i () () j) (row i' () () j)
      else 0) =
    if i=i' ∧ P.inLoc i=τ then
      ((t/(1-t) : ℝ) : ℂ)^(P.inQuot i) * ((t^M * (1-t)^M : ℝ) : ℂ)
    else 0

theorem bernsteinOdds_iff_eval (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (G : GramFamily ι Unit Unit) (hΔ : 0 < Δ)
    (τ : T) (i i' : ι) (z : ℝ) (hz : 0 < z) :
    clockOddsEquation Q P m G τ i i' (z/(1+z)) ↔
      clockEval z hz (clockGridLHS Q P m G τ i i') =
        clockEval z hz (clockGridRHS Q P m τ i i') := by
  classical
  let t : ℝ := z/(1+z)
  have hz₁ : 0 < 1+z := by linarith
  have ht : 0 < t := div_pos hz hz₁
  have ht₁ : 0 < 1-t := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hz₁).2 (by linarith)
  have hrecover : t/(1-t) = z := by
    have h : 1-t = 1/(1+z) := by dsimp [t]; field_simp; ring
    rw [h]
    dsimp [t]
    field_simp
  let c : ℝ := 2^m * t^M * (1-t)^M / (1+z)^m
  have hc : (c : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    dsimp [c]
    positivity
  unfold clockOddsEquation
  change ((∑ j, ∑ a, if P.outLoc a j = τ then ((t/(1-t) : ℝ) : ℂ)^(P.outQuot a j) *
      clockBernstein m M (fun k => G (gridEnergy Q a k)) t (row i () () j) (row i' () () j) else 0) =
    if i=i' ∧ P.inLoc i=τ then
      ((t/(1-t) : ℝ) : ℂ)^(P.inQuot i) * ((t^M * (1-t)^M : ℝ) : ℂ) else 0) ↔ _
  rw [hrecover, clockGridLHS_eval, clockGridRHS_eval Q P hΔ]
  have HL (j : ι) (a : A) :
      (if P.outLoc a j = τ then (z : ℂ)^(P.outQuot a j) *
        clockBernstein m M (fun k => G (gridEnergy Q a k)) t (row i () () j) (row i' () () j)
        else 0) = (c : ℂ) *
      (if P.outLoc a j = τ then (z : ℂ)^(P.outQuot a j) *
        clockLaurent m M (fun k => G (gridEnergy Q a k)) z (row i () () j) (row i' () () j)
        else 0) := by
    by_cases h : P.outLoc a j = τ
    · simp only [ite_eq_left h]
      dsimp only [t]
      rw [clockBernstein_odds m M _ z hz, Matrix.smul_apply, smul_eq_mul]
      change (z : ℂ)^P.outQuot a j * ((c : ℂ) * _) = _
      ring
    · simp [h]
  simp_rw [HL, ← Finset.mul_sum]
  have HR :
      (if i=i' ∧ P.inLoc i=τ then
        (z : ℂ)^(P.inQuot i) * ((t^M * (1-t)^M : ℝ) : ℂ) else 0) =
      (c : ℂ) * (if i=i' ∧ P.inLoc i=τ then
        (z : ℂ)^(P.inQuot i) * (1 + (z : ℂ))^m / 2^m else 0) := by
    by_cases h : i=i' ∧ P.inLoc i=τ
    · simp only [ite_eq_left h]
      dsimp only [c]
      push_cast
      field_simp [show (1+(z : ℂ))^m ≠ 0 by
        apply pow_ne_zero
        exact_mod_cast hz₁.ne']
    · simp [h]
  rw [HR]
  exact (mul_right_injective₀ hc).eq_iff


theorem clockOdds_iff_series (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (m : ℕ) (G : GramFamily ι Unit Unit) (hΔ : 0 < Δ)
    (τ : T) (i i' : ι) :
    (∀ t, 0 < t → t < 1 → clockOddsEquation Q P m G τ i i' t) ↔
    clockGridLHS Q P m G τ i i' = clockGridRHS Q P m τ i i' := by
  constructor
  · intro H
    apply clockSeries_eq_of_positive_eval
    intro z hz
    apply (bernsteinOdds_iff_eval Q P m G hΔ τ i i' z hz).mp
    apply H
    · positivity
    · apply (div_lt_iff₀ (by linarith : 0 < 1+z)).2
      linarith
  · intro H t ht ht₁
    let z := t/(1-t)
    have hz : 0 < z := div_pos ht (sub_pos.mpr ht₁)
    have h : z/(1+z) = t := by
      have h0 : 1-t ≠ 0 := (sub_pos.mpr ht₁).ne'
      have h₁ : 1 + z = 1/(1-t) := by dsimp [z]; field_simp; ring
      rw [h₁]
      dsimp [z]
      field_simp
    rw [← h]
    exact (bernsteinOdds_iff_eval Q P m G hΔ τ i i' z hz).mpr (congrArg _ H)

#print axioms Vienna46.clockOdds_iff_series
#print axioms Vienna46.bernsteinOdds_iff_eval
#print axioms Vienna46.clockSeries_eq_of_positive_eval
#print axioms Vienna46.clockGridLHS_eval
#print axioms Vienna46.clockGridRHS_eval
end Vienna46

