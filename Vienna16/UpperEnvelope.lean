module
public import Vienna16.SameCost
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
namespace Vienna16

open Filter
open scoped Topology

theorem familyLog_derivative_zero : HasDerivAt familyLog 1 0 := by
  have h := (Real.hasDerivAt_cos 0).add (Real.hasDerivAt_sin 0)
  have hz : Real.cos 0 + Real.sin 0 ≠ 0 := by simp
  unfold familyLog
  simpa [Function.comp_def, Pi.add_apply] using (Real.hasDerivAt_log hz).comp 0 h

/-- The small-angle lower estimate from the derivative, for any slope below 1. -/
theorem familyLog_small {k : ℝ} (hk : k < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, k * t < familyLog t := by
  have h : Tendsto (slope familyLog 0) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    familyLog_derivative_zero.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have he : {t : ℝ | k < slope familyLog 0 t} ∈ 𝓝[>] (0 : ℝ) :=
    h (Ioi_mem_nhds hk)
  obtain ⟨δ, hδ, hf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hp : k < slope familyLog 0 t := hf ht
  rw [slope_fun_def_field] at hp
  simp [familyLog] at hp
  exact (lt_div_iff₀ ht.1).mp hp

/-- For fixed positive cost, a single family approaches the sharp rate;
the witness does not depend on the number of subsequent copies. -/
theorem exists_product_at_cost_near_rate {c k : ℝ} (hc : 0 < c)
    (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ (m : ℕ) (v : State m), 0 < m ∧ energy v = 1 ∧ prepCost v = c ∧
      k * c < Real.log (amplitudeOne v) := by
  obtain ⟨δ, hδ, hsmall⟩ := familyLog_small hk₁
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * c / δ) (8 * c / Real.pi))
  have hmδ := lt_of_le_of_lt (le_max_left (2 * c / δ) (8 * c / Real.pi)) hm
  have hmπ := lt_of_le_of_lt (le_max_right (2 * c / δ) (8 * c / Real.pi)) hm
  have hmpos : 0 < (m : ℝ) := lt_trans (by positivity : 0 < 2 * c / δ) hmδ
  let u : ℝ := 2 * c / m
  have hu : 0 < u := by dsimp [u]; positivity
  have huδ : u < δ := (div_lt_iff₀ hmpos).mpr (by
    have h := (div_lt_iff₀ hδ).mp hmδ
    simpa [mul_comm] using h)
  have huπ : u ≤ Real.pi / 4 := le_of_lt ((div_lt_iff₀ hmpos).mpr (by
    have h := (div_lt_iff₀ Real.pi_pos).mp hmπ
    linarith only [h]))
  have hut : (m : ℝ) * u = 2 * c := by dsimp [u]; field_simp
  have hlow : c < familyCost m u := by
    have h := mul_lt_mul_of_pos_left (hsmall u ⟨hu, huδ⟩) hmpos
    have he : (m : ℝ) * (k * u) = k * (2 * c) := by
      rw [mul_left_comm, hut]
    rw [he] at h
    have hb := (prepCost_productFamily_bounds m hu.le huπ).1
    have hc' : c < k * (2 * c) := by nlinarith [mul_pos (sub_pos.mpr hk₀) hc]
    exact hc'.trans (h.trans_le hb)
  have hzero : familyCost m 0 = 0 := by
    rw [familyCost, angleProduct_zero, zeroKet_prepCost]
  have hmem : c ∈ Set.Icc (familyCost m 0) (familyCost m u) :=
    ⟨hzero.symm ▸ hc.le, hlow.le⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hu.le
    (familyCost_continuous m).continuousOn hmem
  have htπ := ht.2.trans huπ
  have htcost := (prepCost_productFamily_bounds m ht.1 htπ).2
  change familyCost m t ≤ (m : ℝ) * t at htcost
  rw [htc] at htcost
  let l : ℝ := c / m
  have hl : 0 < l := by dsimp [l]; positivity
  have hlt : l ≤ t := (div_le_iff₀ hmpos).mpr (by simpa [mul_comm] using htcost)
  have hlδ : l < δ := hlt.trans_lt (ht.2.trans_lt huδ)
  have hml : (m : ℝ) * l = c := by dsimp [l]; field_simp
  have hf := mul_lt_mul_of_pos_left (hsmall l ⟨hl, hlδ⟩) hmpos
  rw [mul_left_comm, hml] at hf
  have hmono := familyLog_mono ⟨hl.le, hlt.trans htπ⟩ ⟨ht.1, htπ⟩ hlt
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [htπ, Real.pi_pos]⟩
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
    (by linarith [htπ, Real.pi_pos])
  refine ⟨m, angleProduct (fun _ => t), by exact_mod_cast hmpos,
    energy_productFamily _ _, htc, ?_⟩
  rw [amplitudeOne_productFamily, abs_of_pos hcos, abs_of_nonneg hsin, Real.log_pow]
  exact hf.trans_le (mul_le_mul_of_nonneg_left hmono hmpos.le)

def costsAt (n : ℕ) (c : ℝ) : Set ℝ :=
  {r | ∃ (m : ℕ) (v : State m), 0 < m ∧ energy v = 1 ∧ prepCost v = c ∧
    r = prepCost (copies v n)}

theorem copyCost_upper_envelope {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    sSup (costsAt n c) = (n : ℝ) * c := by
  have hub (r : ℝ) (hr : r ∈ costsAt n c) : r ≤ (n : ℝ) * c := by
    obtain ⟨m, v, _, hv, hc', rfl⟩ := hr
    exact (copyCost_bounds v hv n).2.trans_eq (congrArg ((n : ℝ) * ·) hc')
  rcases eq_or_lt_of_le hc with rfl | hc
  · have hmem : (0 : ℝ) ∈ costsAt n 0 :=
      ⟨1, zeroKet 1, by decide, energy_basis _, zeroKet_prepCost _, (zero_copies_cost n).symm⟩
    have hb : BddAbove (costsAt n 0) := ⟨0, fun r hr => by simpa using hub r hr⟩
    simp only [mul_zero]
    exact le_antisymm (csSup_le ⟨0, hmem⟩ (fun r hr => by simpa using hub r hr))
      (le_csSup hb hmem)
  · obtain ⟨m, v, hm, hv, hvc, _⟩ := exists_product_at_cost_near_rate hc
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num)
    have hne : (costsAt n c).Nonempty := ⟨_, m, v, hm, hv, hvc, rfl⟩
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hne hub ?_
    intro r hr
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hnc : 0 < (n : ℝ) * c := mul_pos hn' hc
    let L := max (1 / 2 : ℝ) (r / ((n : ℝ) * c))
    have hL : L < 1 := max_lt (by norm_num) ((div_lt_iff₀ hnc).mpr (by simpa using hr))
    let k := (1 + L) / 2
    have hkL : L < k := by dsimp [k]; linarith
    have hk₀ : 1 / 2 < k := (le_max_left _ _).trans_lt hkL
    have hk₁ : k < 1 := by dsimp [k]; linarith
    obtain ⟨m, v, hm, hv, hvc, hnear⟩ := exists_product_at_cost_near_rate hc hk₀ hk₁
    refine ⟨_, ⟨m, v, hm, hv, hvc, rfl⟩, ?_⟩
    have ha : r < k * ((n : ℝ) * c) :=
      (div_lt_iff₀ hnc).mp ((le_max_right _ _).trans_lt hkL)
    have hb := mul_lt_mul_of_pos_left hnear hn'
    rw [mul_left_comm (n : ℝ)] at hb
    exact ha.trans (hb.trans_le (copyCost_bounds v hv n).1)

#print axioms Vienna16.copyCost_upper_envelope
end Vienna16
