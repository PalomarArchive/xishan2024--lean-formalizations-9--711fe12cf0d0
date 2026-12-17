module
public import Vienna16.ProductFamily
public import Vienna16.CopyRate
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace Vienna16

noncomputable def familyCost (m : ℕ) (t : ℝ) : ℝ :=
  prepCost (angleProduct (fun _ : Fin m => t))

noncomputable def familyLog (t : ℝ) : ℝ := Real.log (Real.cos t + Real.sin t)

theorem familyCost_continuous (m : ℕ) : Continuous (familyCost m) := by
  let K : NNReal := ⟨m, Nat.cast_nonneg _⟩
  have h : LipschitzWith K (familyCost m) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro s t
    change dist (familyCost m s) (familyCost m t) ≤ (m : ℝ) * dist s t
    simpa [Real.dist_eq, familyCost] using prepCost_productFamily_lipschitz m t s
  exact h.continuous

theorem familyLog_mono : MonotoneOn familyLog (Set.Icc 0 (Real.pi / 4)) := by
  intro s hs t ht hst
  have hx : Real.sin (s + Real.pi / 4) ≤ Real.sin (t + Real.pi / 4) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hs.1], by linarith [hs.2]⟩
      ⟨by linarith [Real.pi_pos, ht.1], by linarith [ht.2]⟩
      (by linarith only [hst])
  simp only [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at hx
  have hp : 0 < Real.sqrt (2 : ℝ) / 2 := by positivity
  have hle : Real.cos s + Real.sin s ≤ Real.cos t + Real.sin t := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hx]
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
  have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
    (by linarith [hs.2, Real.pi_pos])
  exact Real.log_le_log (by linarith) hle

theorem familyLog_pi_tenth_pos : 0 < familyLog (Real.pi / 10) := by
  apply Real.log_pos
  have h : Real.sin (Real.pi / 4) < Real.sin (Real.pi / 10 + Real.pi / 4) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos])
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four] at h
  have hp : 0 < Real.sqrt (2 : ℝ) / 2 := by positivity
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [h]

theorem familyCost_five_endpoint : Real.pi / 2 < familyCost 5 (Real.pi / 4) := by
  have hb := (prepCost_productFamily_bounds 5 (t := Real.pi / 4)
    (by positivity) le_rfl).1
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four, add_halves,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hb
  have h : Real.pi / 2 < (5 : ℝ) * (Real.log 2 / 2) := by
    linarith [Real.pi_lt_d2, Real.log_two_gt_d9]
  exact h.trans_le (by simpa [familyCost] using hb)

theorem exists_familyCost_five_eq :
    ∃ t ∈ Set.Icc (Real.pi / 10) (Real.pi / 4), familyCost 5 t = Real.pi / 2 := by
  have hzero : familyCost 5 0 = 0 := by
    rw [familyCost, angleProduct_zero, zeroKet_prepCost]
  have hmem : Real.pi / 2 ∈ Set.Icc (familyCost 5 0) (familyCost 5 (Real.pi / 4)) :=
    ⟨by rw [hzero]; positivity, familyCost_five_endpoint.le⟩
  obtain ⟨t, ht, hcost⟩ := intermediate_value_Icc
    (show 0 ≤ Real.pi / 4 by positivity) (familyCost_continuous 5).continuousOn hmem
  have hb := (prepCost_productFamily_bounds 5 ht.1 ht.2).2
  change familyCost 5 t ≤ (↑(5 : ℕ) : ℝ) * t at hb
  rw [hcost] at hb
  norm_num at hb
  exact ⟨t, ⟨by linarith, ht.2⟩, hcost⟩

/-- The exact five-site pair in the manuscript, with its copy-cost separation. -/
theorem same_cost_different_growth :
    ∃ t ∈ Set.Icc (Real.pi / 10) (Real.pi / 4),
      let a : Bits 5 := fun i => i == 0
      let v : State 5 := angleProduct (fun _ => t)
      energy v = 1 ∧ energy (basis a) = 1 ∧
      prepCost v = Real.pi / 2 ∧ prepCost (basis a) = Real.pi / 2 ∧
      0 < familyLog (Real.pi / 10) ∧
      ∀ n : ℕ, 0 < n →
        prepCost (copies (basis a) n) = Real.pi / 2 ∧
        (5 : ℝ) * n * familyLog (Real.pi / 10) ≤ prepCost (copies v n) := by
  obtain ⟨t, ht, hc⟩ := exists_familyCost_five_eq
  let a : Bits 5 := fun i => i == 0
  have ha : a ≠ fun _ => false := by
    intro he
    have h := congrFun he 0
    simp [a] at h
  have h₀ : 0 ≤ t := le_trans (by positivity) ht.1
  refine ⟨t, ht, energy_productFamily _ _, energy_basis _, hc,
    nonzero_basis_prepCost _ ha, familyLog_pi_tenth_pos, ?_⟩
  intro n hn
  refine ⟨nonzero_basis_copies_prepCost _ ha hn, ?_⟩
  have hcopy := (copyCost_bounds _ (energy_productFamily 5 t) n).1
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h₀
    (by linarith [ht.2, Real.pi_pos])
  rw [amplitudeOne_productFamily, abs_of_pos hcos, abs_of_nonneg hsin,
    Real.log_pow] at hcopy
  have hlog := familyLog_mono
    (show Real.pi / 10 ∈ Set.Icc 0 (Real.pi / 4) from
      ⟨by positivity, by linarith [Real.pi_pos]⟩) ⟨h₀, ht.2⟩ ht.1
  refine le_trans ?_ hcopy
  change (5 : ℝ) * n * familyLog (Real.pi / 10) ≤ (n : ℝ) * (5 * familyLog t)
  have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) * 5 by positivity)
  convert h using 1 <;> ring

#print axioms Vienna16.same_cost_different_growth
end Vienna16
