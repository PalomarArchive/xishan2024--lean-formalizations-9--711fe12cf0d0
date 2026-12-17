module

public import Vienna16.ExactCubicCost
public import Vienna16.LowerEnvelopeExact

@[expose] public section
namespace Vienna16
open scoped BigOperators

noncomputable def refinedCorrection (t : ℝ) : ℝ :=
  Real.exp t - Real.cos t - Real.sin t

noncomputable def refinedPotential {m : ℕ} (b : Bits m) (v : State m) : ℝ :=
  amplitudeOne v + refinedCorrection (angleFromBasis b v)

theorem refinedCorrection_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ refinedCorrection t := by
  unfold refinedCorrection
  linarith [Real.add_one_le_exp t, Real.cos_le_one t, Real.sin_le ht]

noncomputable def shiftedPotentialPart (t : ℝ) : ℝ :=
  Real.exp t + Real.cos t - Real.sin t

theorem shiftedPotentialPart_hasDerivAt (t : ℝ) :
    HasDerivAt shiftedPotentialPart (refinedCorrection t) t := by
  have hh := ((Real.hasDerivAt_exp t).add (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)
  change HasDerivAt (Real.exp + Real.cos - Real.sin) (refinedCorrection t) t
  convert hh using 1
  unfold refinedCorrection
  ring

theorem shiftedPotentialPart_monotone : MonotoneOn shiftedPotentialPart (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact (continuous_iff_continuousAt.mpr fun t => (shiftedPotentialPart_hasDerivAt t).continuousAt).continuousOn
  · intro t _
    exact (shiftedPotentialPart_hasDerivAt t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(shiftedPotentialPart_hasDerivAt t).deriv]
    exact refinedCorrection_nonneg (interior_subset ht)

theorem amplitudeOne_ge_cos_add_sin {m : ℕ} (b : Bits m) (v : State m) (hv : energy v = 1) :
    Real.cos (angleFromBasis b v) + Real.sin (angleFromBasis b v) ≤ amplitudeOne v := by
  classical
  let s := (Finset.univ : Finset (Bits m)).erase b
  have he := Finset.sum_erase_add Finset.univ (fun x => ‖v x‖^2) (Finset.mem_univ b)
  have he' : ∑ x, ‖v x‖^2 = 1 := by simp only [Complex.sq_norm]; exact hv
  have hsq : ∑ x ∈ s, ‖v x‖^2 = 1 - ‖v b‖^2 := by
    change (∑ x ∈ s, ‖v x‖^2) + _ = _ at he
    linarith
  have hineq := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun x => ‖v x‖)
    (fun x _ => norm_nonneg (v x))
  rw [hsq] at hineq
  have hh := Real.sqrt_le_sqrt hineq
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hh
  have hsum : (∑ x ∈ s, ‖v x‖) + ‖v b‖ = amplitudeOne v :=
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ b)
  rw [angleFromBasis, Real.sin_arccos,
    Real.cos_arccos (by have := norm_nonneg (v b); linarith) (state_max_le_one v hv b)]
  linarith

theorem refined_moduli_pulse_bound {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m)
    (b : Bits m) :
    amplitudeOne (pulse P θ v) - 2 * ‖pulse P θ v b‖ ≤
      (|Real.cos θ| + |Real.sin θ|) * amplitudeOne v - 2 * |Real.cos θ| * ‖v b‖ := by
  classical
  let K (x : Bits m) := |Real.cos θ| * ‖v x‖ + |Real.sin θ| * ‖pauli P v x‖
  have hK (x : Bits m) : ‖pulse P θ v x‖ ≤ K x := by
    unfold pulse
    exact (norm_add_le _ _).trans_eq (by
      simp only [K, Complex.norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul])
  have hKl : |Real.cos θ| * ‖v b‖ ≤ ‖pulse P θ v b‖ + |Real.sin θ| * ‖pauli P v b‖ := by
    let x := (Real.cos θ : ℂ) * v b
    let y := Complex.I * (Real.sin θ : ℂ) * pauli P v b
    have hh : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by simpa using norm_add_le (x + y) (-y)
    simpa only [x, y, pulse, Complex.norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      one_mul] using hh
  have hsum : (∑ x, K x) = (|Real.cos θ| + |Real.sin θ|) * amplitudeOne v := by
    simp only [K, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change |Real.cos θ| * amplitudeOne v + |Real.sin θ| * amplitudeOne (pauli P v) = _
    rw [amplitudeOne_pauli, add_mul]
  have herase := Finset.sum_le_sum (s := Finset.univ.erase b) (fun x _ => hK x)
  have h1 := Finset.sum_erase_add Finset.univ (fun x => ‖pulse P θ v x‖) (Finset.mem_univ b)
  have h2 := Finset.sum_erase_add Finset.univ K (Finset.mem_univ b)
  change _ = amplitudeOne (pulse P θ v) at h1
  rw [hsum] at h2
  dsimp only [K] at h2
  linarith

theorem refined_pulse_small {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m)
    (hv : energy v = 1) (b : Bits m) (hθ : |θ| ≤ Real.pi / 2) :
    refinedPotential b (pulse P θ v) ≤ Real.exp |θ| * refinedPotential b v := by
  let t := angleFromBasis b v
  let t' := angleFromBasis b (pulse P θ v)
  have ht0 : 0 ≤ t := Real.arccos_nonneg _
  have ht'0 : 0 ≤ t' := Real.arccos_nonneg _
  have hc : Real.cos t = ‖v b‖ := Real.cos_arccos (by have := norm_nonneg (v b); linarith)
    (state_max_le_one v hv b)
  have hw : energy (pulse P θ v) = 1 := (energy_pulse P θ v).trans hv
  have hc' : Real.cos t' = ‖pulse P θ v b‖ := Real.cos_arccos (by have := norm_nonneg (pulse P θ v b); linarith)
    (state_max_le_one _ hw b)
  have hca : |Real.cos θ| = Real.cos |θ| := by
    rw [← Real.cos_abs θ, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ, Real.pi_pos], hθ⟩)]
  have hsa : |Real.sin θ| = Real.sin |θ| := by
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
    rcases le_total 0 θ with hp | hp
    · rw [abs_of_nonneg hp]
      rw [abs_of_nonneg hp] at hs
      exact abs_of_nonneg hs
    · rw [abs_of_nonpos hp, Real.sin_neg]
      rw [abs_of_nonpos hp, Real.sin_neg] at hs
      exact abs_of_nonpos (by linarith)
  have hpart : shiftedPotentialPart t' ≤ shiftedPotentialPart (t + |θ|) :=
    shiftedPotentialPart_monotone ht'0 (add_nonneg ht0 (abs_nonneg _))
      (angleFromBasis_pulse_le P θ v hv b)
  have hmod := refined_moduli_pulse_bound P θ v b
  rw [← hc, ← hc', hca, hsa] at hmod
  have htrig : Real.cos |θ| + Real.sin |θ| ≤ Real.exp |θ| := by
    linarith [Real.cos_le_one |θ|, Real.sin_le (abs_nonneg θ), Real.add_one_le_exp |θ|]
  have hnonneg : 0 ≤ amplitudeOne v - Real.cos t - Real.sin t := by
    linarith [amplitudeOne_ge_cos_add_sin b v hv]
  change amplitudeOne (pulse P θ v) + refinedCorrection t' ≤
    Real.exp |θ| * (amplitudeOne v + refinedCorrection t)
  calc
    _ = (amplitudeOne (pulse P θ v) - 2 * Real.cos t') + shiftedPotentialPart t' := by
      unfold shiftedPotentialPart refinedCorrection; ring
    _ ≤ ((Real.cos |θ| + Real.sin |θ|) * amplitudeOne v - 2 * Real.cos |θ| * Real.cos t)
        + shiftedPotentialPart (t + |θ|) := add_le_add hmod hpart
    _ = (Real.cos |θ| + Real.sin |θ|) * (amplitudeOne v - Real.cos t - Real.sin t)
        + Real.exp |θ| * Real.exp t := by
      simp only [shiftedPotentialPart, Real.exp_add, Real.cos_add, Real.sin_add]
      ring
    _ ≤ Real.exp |θ| * (amplitudeOne v - Real.cos t - Real.sin t) +
        Real.exp |θ| * Real.exp t :=
      add_le_add (mul_le_mul_of_nonneg_right htrig hnonneg) le_rfl
    _ = _ := by unfold refinedCorrection; ring

theorem run_replicate_same_pulse {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m)
    (n : ℕ) :
    run (List.replicate n (P, θ)) v = pulse P ((n : ℝ) * θ) v := by
  induction n generalizing v with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ, run, ih, pulse_add_angles, Nat.cast_succ, add_mul, one_mul]

theorem refined_replicate_small {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m)
    (hv : energy v = 1) (b : Bits m) (hθ : |θ| ≤ Real.pi / 2) (n : ℕ) :
    refinedPotential b (run (List.replicate n (P, θ)) v) ≤
      Real.exp ((n : ℝ) * |θ|) * refinedPotential b v := by
  induction n generalizing v with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ, run, Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_assoc]
    apply (ih _ ((energy_pulse P θ v).trans hv)).trans
    exact mul_le_mul_of_nonneg_left (refined_pulse_small P θ v hv b hθ) (Real.exp_nonneg _)

theorem refined_pulse {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) (hv : energy v = 1)
    (b : Bits m) :
    refinedPotential b (pulse P θ v) ≤ Real.exp |θ| * refinedPotential b v := by
  obtain ⟨k, hk⟩ := exists_nat_ge (|θ| / (Real.pi / 2))
  let n : ℕ := k + 1
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_succ k
  have hπ : 0 < Real.pi / 2 := by positivity
  have hn' : |θ| ≤ (Real.pi / 2) * (n : ℝ) := by
    have h := (div_le_iff₀ hπ).mp hk
    have hnle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_succ k
    have hh := mul_le_mul_of_nonneg_right hnle hπ.le
    rw [mul_comm (Real.pi / 2) (n : ℝ)]
    exact h.trans hh
  have hsmall : |θ / (n : ℝ)| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos hn]
    exact (div_le_iff₀ hn).mpr hn'
  have hh := refined_replicate_small P (θ / (n : ℝ)) v hv b hsmall n
  rw [run_replicate_same_pulse, mul_div_cancel₀ _ hn.ne', abs_div, abs_of_pos hn,
    mul_div_cancel₀ _ hn.ne'] at hh
  exact hh

theorem refined_run {m : ℕ} (c : Circuit m) (v : State m) (hv : energy v = 1) (b : Bits m) :
    refinedPotential b (run c v) ≤ Real.exp (circuitCost c) * refinedPotential b v := by
  induction c generalizing v with
  | nil => simp [run, circuitCost]
  | cons g l ih =>
    change refinedPotential b (run l (pulse g.1 g.2 v)) ≤
      Real.exp (|g.2| + circuitCost l) * refinedPotential b v
    rw [add_comm |g.2|, Real.exp_add, mul_assoc]
    apply (ih _ ((energy_pulse g.1 g.2 v).trans hv)).trans
    exact mul_le_mul_of_nonneg_left (refined_pulse g.1 g.2 v hv b) (Real.exp_nonneg _)

theorem refinedPotential_sameRay {m : ℕ} (b : Bits m) {u v : State m} (hr : sameRay u v) :
    refinedPotential b u = refinedPotential b v := by
  unfold refinedPotential angleFromBasis
  rw [amplitudeOne_sameRay hr]
  obtain ⟨z, hz, hh⟩ := hr
  rw [hh b, norm_mul, hz, one_mul]

/-- The manuscript's strengthened one-copy cost bound, with the same
correction and no assumptions about the minimizing circuit. -/
theorem refined_potential_le_exp_prepCost {m : ℕ} (v : State m) (hv : energy v = 1) :
    refinedPotential (fun _ => false) v ≤ Real.exp (prepCost v) := by
  let b : Bits m := fun _ => false
  have hp : 0 < refinedPotential b v :=
    (by
      unfold refinedPotential
      have hh : 0 ≤ refinedCorrection (angleFromBasis b v) :=
        refinedCorrection_nonneg (Real.arccos_nonneg ‖v b‖)
      linarith [amplitudeOne_ge_one v hv])
  have hlim : Real.log (refinedPotential b v) ≤ prepCost v := by
    apply le_csInf (reachable_cost_nonempty v hv)
    rintro a ⟨c, hc, rfl⟩
    apply (Real.log_le_iff_le_exp hp).mpr
    have hh := refined_run c (zeroKet m) (energy_basis _) b
    rw [refinedPotential_sameRay b hc] at hh
    have hb : refinedPotential b (zeroKet m) = 1 := by
      dsimp [refinedPotential, refinedCorrection, angleFromBasis, zeroKet, b]
      simp [amplitudeOne_basis, basis, Real.arccos_one]
    simpa only [hb, mul_one] using hh
  exact (Real.log_le_iff_le_exp hp).mp hlim

theorem amplitudeOne_le_exp_cost_of_zero_overlap {m : ℕ} (v : State m) (hv : energy v = 1)
    (h : v (fun _ => false) = 0) :
    amplitudeOne v ≤ 1 + Real.exp (prepCost v) - Real.exp (Real.pi / 2) := by
  have hh := refined_potential_le_exp_prepCost v hv
  simp only [refinedPotential, refinedCorrection, angleFromBasis, h, norm_zero, Real.arccos_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two, sub_zero] at hh
  linarith

theorem angleFromZero_le_prepCost {m : ℕ} (v : State m) (hv : energy v = 1) :
    angleFromBasis (fun _ => false) v ≤ prepCost v := by
  apply le_csInf (reachable_cost_nonempty v hv)
  rintro a ⟨c, hc, rfl⟩
  let b : Bits m := fun _ => false
  have h := angleFromBasis_run_le c (zeroKet m) (energy_basis b) b
  have hb : angleFromBasis b (zeroKet m) = 0 := by
    simp [angleFromBasis, zeroKet, basis, b, Real.arccos_one]
  rw [hb, zero_add] at h
  obtain ⟨z, hz, he⟩ := hc
  unfold angleFromBasis at h ⊢
  rw [he b, norm_mul, hz, one_mul] at h
  exact h

end Vienna16

#print axioms Vienna16.refined_pulse_small

#print axioms Vienna16.refined_potential_le_exp_prepCost

#print axioms Vienna16.amplitudeOne_le_exp_cost_of_zero_overlap
#print axioms Vienna16.angleFromZero_le_prepCost

