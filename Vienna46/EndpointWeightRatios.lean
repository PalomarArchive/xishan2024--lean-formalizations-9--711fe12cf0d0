module
public import Vienna46.BernsteinRatio

@[expose] public section
namespace Vienna46
open scoped BigOperators

theorem bernRatio_nonneg (N k j : ℕ) : 0 ≤ bernRatio N k j := by
  exact Finset.prod_nonneg fun t _ => bernRatioStep_nonneg N k t

theorem bernRatio_pos {N k j : ℕ} (hk : k≤N) (hj : j≤k) : 0 < bernRatio N k j := by
  apply Finset.prod_pos
  intro t ht
  have h := Finset.mem_range.mp ht
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt (h.trans_le hj))
    (by exact_mod_cast Nat.sub_pos_of_lt ((h.trans_le hj).trans_le hk))

theorem bernRatio_eq_zero_of_gt {N k j : ℕ} (hj : k<j) : bernRatio N k j=0 := by
  unfold bernRatio
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
  simp [bernRatioStep]

theorem bernRatioStep_le_grid {N k t : ℕ} (hk : k≤N) (hN : 0<N) :
    bernRatioStep N k t ≤ (k:ℝ)/N := by
  by_cases h : t<k
  · unfold bernRatioStep
    have htN := h.trans_le hk
    rw [Nat.cast_sub h.le,Nat.cast_sub htN.le]
    have h1 : (0:ℝ)<(N:ℝ)-t := sub_pos.mpr (by exact_mod_cast htN)
    have h2 : (0:ℝ)<N := by exact_mod_cast hN
    rw [div_le_div_iff₀ h1 h2]
    have hk' : (k:ℝ)≤N := by exact_mod_cast hk
    nlinarith [mul_nonneg (by positivity : (0:ℝ)≤t) (sub_nonneg.mpr hk')]
  · simp [bernRatioStep,Nat.sub_eq_zero_of_le (le_of_not_gt h)]
    positivity

theorem bernRatio_le_base_mul_grid_pow {N k : ℕ} (hk : k≤N) (hN : 0<N) (l s : ℕ) :
    bernRatio N k (l+s) ≤ bernRatio N k l * ((k:ℝ)/N)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show l+(s+1)=l+s+1 by omega, show bernRatio N k (l+s+1) =
      bernRatio N k (l+s)*bernRatioStep N k (l+s) by simp [bernRatio,Finset.prod_range_succ],
      pow_succ,← mul_assoc]
    exact mul_le_mul ih (bernRatioStep_le_grid hk hN) (bernRatioStep_nonneg _ _ _)
      (mul_nonneg (bernRatio_nonneg _ _ _) (by positivity))

theorem bernRatio_mono_le {N k l j : ℕ} (hk : k≤N) (hN : 0<N) (hlj : l≤j) :
    bernRatio N k j ≤ bernRatio N k l * ((k:ℝ)/N)^(j-l) := by
  simpa only [Nat.add_sub_of_le hlj] using bernRatio_le_base_mul_grid_pow hk hN l (j-l)

theorem bernRatio_normalized_diag_le {N k l j : ℕ} (hk : k≤N) (hN : 0<N) (hl : l≤k) (hlj : l≤j) :
    bernRatio N k j /(Real.sqrt (bernRatio N k l) * Real.sqrt (bernRatio N k l)) ≤
      ((k:ℝ)/N)^(j-l) := by
  rw [Real.mul_self_sqrt (bernRatio_nonneg _ _ _),div_le_iff₀ (bernRatio_pos hk hl),mul_comm]
  exact bernRatio_mono_le hk hN hlj

theorem bernRatio_normalized_cross_sq_le {N k l r j : ℕ}
    (hk : k≤N) (hN : 0<N) (hl : l≤k) (hr : r≤k) (hlj : l≤j) (hrj : r≤j) :
    (bernRatio N k j /(Real.sqrt (bernRatio N k l) * Real.sqrt (bernRatio N k r)))^2 ≤
      ((k:ℝ)/N)^((j-l)+(j-r)) := by
  rw [div_pow,mul_pow,Real.sq_sqrt (bernRatio_nonneg _ _ _),Real.sq_sqrt (bernRatio_nonneg _ _ _),
    div_le_iff₀ (mul_pos (bernRatio_pos hk hl) (bernRatio_pos hk hr)),pow_add,sq]
  calc
    _ ≤ (bernRatio N k l * ((k:ℝ)/N)^(j-l)) *
          (bernRatio N k r * ((k:ℝ)/N)^(j-r)) :=
      mul_le_mul (bernRatio_mono_le hk hN hlj) (bernRatio_mono_le hk hN hrj)
        (bernRatio_nonneg _ _ _) (mul_nonneg (bernRatio_nonneg _ _ _) (by positivity))
    _ = _ := by ring

theorem bernRatio_normalized_cross_le_sqrt_grid {N k l r j : ℕ}
    (hk : k≤N) (hN : 0<N) (hl : l≤k) (hr : r≤k) (hlj : l≤j) (hrj : r≤j)
    (h : l≠r ∨ l<j) :
    bernRatio N k j /(Real.sqrt (bernRatio N k l) * Real.sqrt (bernRatio N k r)) ≤
      Real.sqrt ((k:ℝ)/N) := by
  have H0 : 0 ≤ (k:ℝ)/N := by positivity
  have H1 : (k:ℝ)/N ≤ 1 := (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hk)
  have Hex : 1≤(j-l)+(j-r) := by omega
  apply (sq_le_sq₀ (by positivity [bernRatio_nonneg N k j]) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt H0]
  exact (bernRatio_normalized_cross_sq_le hk hN hl hr hlj hrj).trans
    (by simpa using pow_le_pow_of_le_one H0 H1 Hex)

#print axioms Vienna46.bernRatio_normalized_cross_le_sqrt_grid
end Vienna46

