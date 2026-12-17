module
public import Vienna16.HardSignFamily
@[expose] public section
namespace Vienna16

noncomputable def hardHeadSize (c : ℝ) : ℕ := Nat.ceil (5*Real.log c/Real.log 2)
noncomputable def hardRegisterSize (c : ℝ) : ℕ := Nat.ceil (c^2)
noncomputable def hardTailSize (c : ℝ) : ℕ := hardRegisterSize c - hardHeadSize c

theorem hardHeadSize_le_quadratic_register {c : ℝ} (hc : 20000 ≤ c) :
    hardHeadSize c < hardRegisterSize c := by
  have hcp : 0 < c := by linarith
  have hl0 : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hl : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hr : 5*Real.log c/Real.log 2 ≤ 10*c := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [Real.log_le_sub_one_of_pos hcp, mul_nonneg hcp.le (sub_nonneg.mpr hl.le)]
  have hs : (hardHeadSize c : ℝ) < 5*Real.log c/Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hq : c^2 ≤ (hardRegisterSize c : ℝ) := Nat.le_ceil _
  have ht : 10*c+1 < c^2 := by nlinarith [mul_nonneg hcp.le (sub_nonneg.mpr hc)]
  have hh : (hardHeadSize c : ℝ) < (hardRegisterSize c : ℝ) := by linarith
  exact_mod_cast hh

theorem hard_union_bound_asymptotic {c : ℝ} (hc : 20000 ≤ c) :
    4*((1+2*4^(hardRegisterSize c))^Nat.ceil (32*(c+1)^2):ℝ) *
      (Nat.ceil (16*c)+1) * Real.exp (-(2^(hardHeadSize c))/16) < 1 := by
  let m := hardRegisterSize c
  let h := hardHeadSize c
  let K := Nat.ceil (32*(c+1)^2)
  let N := (Nat.ceil (16*c) : ℝ)+1
  let Q := (1+2*4^m : ℝ)
  have hp : 0 < c := by linarith
  have hm : (m:ℝ) ≤ c^2+1 := (Nat.ceil_lt_add_one (sq_nonneg c)).le
  have hK : (K:ℝ) ≤ 129*c^2 := by
    have hh : (K:ℝ) < 32*(c+1)^2+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (show 1 ≤ c by linarith))]
  have hN : N ≤ 18*c := by
    have hh : (Nat.ceil (16*c) : ℝ) < 16*c+1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [N]; linarith
  have hQ0 : 0 < Q := by dsimp [Q]; positivity
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlogQ : Real.log Q ≤ 2*((m:ℝ)+1) := by
    have hb : Q ≤ (4:ℝ)^(m+1) := by
      dsimp [Q]; rw [pow_succ]; linarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := m)]
    have hh := Real.log_le_log hQ0 hb
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hh
    have hd := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (sub_nonneg.mpr h4)
    nlinarith
  have hlogQ' : Real.log Q ≤ 6*c^2 := by
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr (show 1 ≤ c by linarith))]
  have hmul : (K:ℝ)*Real.log Q ≤ 774*c^4 := by
    calc
      _ ≤ 129*c^2*(6*c^2) := mul_le_mul hK hlogQ'
        (Real.log_nonneg (by dsimp [Q]; linarith [show 0 ≤ (2:ℝ)*4^m by positivity])) (by positivity)
      _ = _ := by ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : c^5 ≤ (2:ℝ)^h := by
    have hh : 5*Real.log c/Real.log 2 ≤ (h:ℝ) := Nat.le_ceil _
    have hh' := (div_le_iff₀ hlog2).1 hh
    have hab : Real.log (c^5) ≤ Real.log ((2:ℝ)^h) := by
      rw [Real.log_pow, Real.log_pow]; norm_num; exact hh'
    by_contra! hlt
    exact (not_lt_of_ge hab) (Real.log_lt_log (by positivity) hlt)
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hlogN := Real.log_le_sub_one_of_pos hNpos
  have hbudget : Real.log 4 + (K:ℝ)*Real.log Q + Real.log N - 2^h/16 < 0 := by
    nlinarith [mul_nonneg (show 0 ≤ c^4 by positivity) (sub_nonneg.mpr hc),
      mul_nonneg (show 0 ≤ c^3 by positivity) (sub_nonneg.mpr (show 1 ≤ c by linarith)),
      mul_nonneg (show 0 ≤ c^2 by positivity) (sub_nonneg.mpr (show 1 ≤ c by linarith)),
      mul_nonneg hp.le (sub_nonneg.mpr (show 1 ≤ c by linarith))]
  have hw : 4*Q^K*N*Real.exp (-(2^h)/16) = Real.exp (Real.log 4 + (K:ℝ)*Real.log Q +
      Real.log N - 2^h/16) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
      Real.exp_log (by norm_num : 0<(4:ℝ)), Real.exp_log hQ0, Real.exp_log hNpos]
    ring_nf
  change 4*Q^K*N*Real.exp (-(2^h)/16) < 1
  rw [hw]
  exact Real.exp_lt_one_iff.2 hbudget

theorem exists_hard_sign_family_manuscript_sizes {c : ℝ} (hc : 20000 ≤ c) :
    hardHeadSize c + hardTailSize c = hardRegisterSize c ∧
    ∃ b : Bits (hardHeadSize c) → Bool, ∀ u ∈ Set.Icc 0 (2*c),
      c+1 ≤ prepCost (tensor (signNormalized b)
        (angleProduct (fun _ : Fin (hardTailSize c) => u/(hardTailSize c:ℝ)))) := by
  have hh := hardHeadSize_le_quadratic_register hc
  have hs : hardHeadSize c + hardTailSize c = hardRegisterSize c := by
    unfold hardTailSize
    omega
  refine ⟨hs,exists_hard_sign_family (by linarith) ?_ ?_⟩
  · exact_mod_cast (show 0 < hardTailSize c by unfold hardTailSize; omega)
  · rw [hs]; exact hard_union_bound_asymptotic hc

end Vienna16


