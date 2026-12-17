module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.RingTheory.Polynomial.Bernstein

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

noncomputable def bernRatioStep (N k j : ℕ) : ℝ := ((k-j : ℕ):ℝ)/((N-j:ℕ):ℝ)

noncomputable def bernRatio (N k j : ℕ) : ℝ :=
  ∏ t ∈ Finset.range j, bernRatioStep N k t

theorem bernRatioStep_nonneg (N k j : ℕ) : 0 ≤ bernRatioStep N k j := by
  unfold bernRatioStep; positivity

theorem bernRatioStep_le_one {N k j : ℕ} (hk : k ≤ N) (hj : j < N) :
    bernRatioStep N k j ≤ 1 := by
  unfold bernRatioStep
  rw [div_le_one (by exact_mod_cast Nat.sub_pos_of_lt hj)]
  exact_mod_cast Nat.sub_le_sub_right hk j

theorem bernRatioStep_error {N k j : ℕ} (hk : k ≤ N) (hj : j < N) :
    |bernRatioStep N k j - (k:ℝ)/N| ≤ (j:ℝ)/(N-j:ℝ) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hj' : (j:ℝ) < N := by exact_mod_cast hj
  have hjN : (0:ℝ)< (N:ℝ)-j := sub_pos.mpr hj'
  have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
  unfold bernRatioStep
  rw [Nat.cast_sub hj.le]
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hj0 : (0:ℝ) ≤ j := by positivity
  by_cases h : j ≤ k
  · rw [Nat.cast_sub h, abs_le]
    constructor
    · have he : (k-j:ℝ)/(N-j:ℝ)-(k:ℝ)/N = (j:ℝ)*(k-N)/(N*(N-j)) := by
        field_simp; ring
      rw [he,← neg_div,div_le_div_iff₀ hjN (mul_pos hN hjN)]
      nlinarith [mul_nonneg (mul_nonneg hj0 hk0) hjN.le]
    · apply le_trans _ (by positivity : (0:ℝ) ≤ (j:ℝ)/(N-j:ℝ))
      rw [sub_nonpos,div_le_div_iff₀ hjN hN]
      nlinarith [mul_nonneg hj0 (sub_nonneg.mpr hk')]
  · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ j),Nat.cast_zero,zero_div,zero_sub,abs_neg,
      abs_of_nonneg (div_nonneg hk0 hN.le),div_le_div_iff₀ hN hjN]
    have HH : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
    nlinarith [mul_nonneg hk0 hj0,mul_nonneg (sub_nonneg.mpr HH) hN.le]

theorem bernRatio_error {N k D : ℕ} (hk : k ≤ N) (hD : D<N) {j : ℕ} (hj : j≤D) :
    |bernRatio N k j - ((k:ℝ)/N)^j| ≤ (j:ℝ)*((D:ℝ)/(N-D:ℝ)) := by
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
  have hD0 : (0:ℝ) < (N:ℝ)-D := sub_pos.mpr (by exact_mod_cast hD)
  induction j with
  | zero => simp [bernRatio]
  | succ j ih =>
    have hlt : j<N := by omega
    have hjD : (j:ℝ) ≤ D := by exact_mod_cast (show j≤D by omega)
    have hj0 : (0:ℝ) ≤ j := by positivity
    have hD' : (0:ℝ) ≤ D := by positivity
    have hB (t : ℕ) : 0 ≤ bernRatioStep N k t := bernRatioStep_nonneg N k t
    have hB1 : bernRatioStep N k j ≤ 1 := bernRatioStep_le_one hk hlt
    have hT : 0 ≤ (k:ℝ)/N := by positivity
    have hT1 : (k:ℝ)/N ≤ 1 := (div_le_one hN).2 hk'
    have HE := bernRatioStep_error hk hlt
    have HB : (j:ℝ)/(N-j:ℝ) ≤ (D:ℝ)/(N-D:ℝ) :=
      div_le_div₀ hD' hjD hD0 (by linarith)
    rw [show bernRatio N k (j+1) = bernRatio N k j * bernRatioStep N k j by
      simp [bernRatio,Finset.prod_range_succ], pow_succ,
      show bernRatio N k j * bernRatioStep N k j - ((k:ℝ)/N)^j*((k:ℝ)/N) =
        (bernRatio N k j - ((k:ℝ)/N)^j)*bernRatioStep N k j +
          ((k:ℝ)/N)^j*(bernRatioStep N k j-((k:ℝ)/N)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hB _),abs_of_nonneg (pow_nonneg hT _),Nat.cast_succ,add_mul,one_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) hB1).trans (ih (by omega))
    · exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hT hT1)).trans (HE.trans HB)

#print axioms Vienna46.bernRatio_error
end Vienna46

