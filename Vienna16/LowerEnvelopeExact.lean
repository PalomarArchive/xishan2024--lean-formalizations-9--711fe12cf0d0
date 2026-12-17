module

public import Vienna16.WedgeL1
public import Vienna16.ExactCubicCost
public import Vienna16.LowerEnvelope
public import Vienna16.CostTransport

@[expose] public section
namespace Vienna16

open scoped BigOperators Matrix Matrix.Norms.L2Operator

theorem prepCost_multiply_phase {m : ℕ} (v : State m) (z : ℂ) (hz : ‖z‖ = 1) :
    prepCost (fun b => z * v b) = prepCost v := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have he : attainableCosts (fun b => z * v b) = attainableCosts v := by
    ext a
    constructor
    · rintro ⟨c, ⟨w, hw, ha⟩, hc⟩
      refine ⟨c, ⟨w * z, by simp [hw, hz], ?_⟩, hc⟩
      intro b
      rw [ha b, mul_assoc]
    · rintro ⟨c, ⟨w, hw, ha⟩, hc⟩
      refine ⟨c, ⟨w / z, by simp [hw, hz], ?_⟩, hc⟩
      intro b
      rw [ha b]
      field_simp
  exact congrArg sInf he

theorem energy_multiply_phase {m : ℕ} (v : State m) (z : ℂ) (hz : ‖z‖ = 1) :
    energy (fun b => z * v b) = energy v := by
  simp [energy, ← Complex.sq_norm, hz]

theorem state_max_le_one {m : ℕ} (v : State m) (hv : energy v = 1) (j : Bits m) :
    ‖v j‖ ≤ 1 := by
  have h : Complex.normSq (v j) ≤ 1 := by
    rw [← hv]
    exact Finset.single_le_sum (f := fun b => Complex.normSq (v b))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (v j)]

theorem state_normSq_dot {m : ℕ} (v : State m) :
    star v ⬝ᵥ v = (energy v : ℂ) := by
  classical
  rw [energy, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.normSq_eq_conj_mul_self.symm

theorem star_basis_dot {m : ℕ} (j : Bits m) (v : State m) :
    star (basis j) ⬝ᵥ v = v j := by
  have hj : basis j = singleAmp j 1 := by simp [singleAmp]
  rw [hj, star_singleAmp, singleAmp_dot_left, star_one, one_mul]

theorem star_dot_basis {m : ℕ} (j : Bits m) (v : State m) :
    star v ⬝ᵥ basis j = star (v j) := by
  have hj : basis j = singleAmp j 1 := by simp [singleAmp]
  rw [hj, singleAmp_dot_right, one_mul]
  rfl

/-- Cost of the exact two-plane rotation from a basis state to a normalized
combination with vanishing transverse amplitude on that basis label. -/
theorem prepCost_wedge_difference {m : ℕ} (j : Bits m) (v : State m)
    (hv : energy v = 1) (hj : v j = 0) (θ : ℝ) :
    |prepCost (fun b => (Real.cos θ : ℂ) * basis j b + (Real.sin θ : ℂ) * v b) -
      prepCost (basis j)| ≤ |θ| * (Real.sqrt 2 * amplitudeOne v) := by
  let A := wedgeGenerator (basis j) v
  let h := pauliDecode m A
  have hs : star A = -A := wedgeGenerator_star _ _
  have hjj : star (basis j) ⬝ᵥ basis j = 1 := by simp [star_basis_dot, basis]
  have hvv : star v ⬝ᵥ v = 1 := by simp [state_normSq_dot, hv]
  have hjv : star (basis j) ⬝ᵥ v = 0 := by simp [star_basis_dot, hj]
  have hvj : star v ⬝ᵥ basis j = 0 := by simp [star_dot_basis, hj]
  have hA := wedgeGenerator_cube (basis j) v hjj hvv hjv hvj
  have hrot := wedgeRotation_mulVec (basis j) v hjj hvv hjv hvj θ
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c, hc, hrun⟩ := exists_exact_cubicRotation_circuit h A (pauliDecode_expands_skew A hs)
    hA hs θ ε hε
  have he : run c (basis j) =
      (fun b => (Real.cos θ : ℂ) * basis j b + (Real.sin θ : ℂ) * v b) :=
    (hrun (basis j)).trans hrot
  rw [← he]
  have hcost := prepCost_run_abs_diff c (basis j) (energy_basis j)
  have hbound := mul_le_mul_of_nonneg_left (decode_wedge_l1 j v hj) (abs_nonneg θ)
  linarith

/-- Single-copy inequality with the exact constant in the manuscript. -/
theorem prepCost_near_basis_bound {m : ℕ} (y : State m) (hy : energy y = 1)
    (j : Bits m) (p : ℝ) (hp0 : 0 ≤ p) (hp : y j = (p : ℂ)) :
    |prepCost y - prepCost (basis j)| ≤ Real.pi / Real.sqrt 2 * (amplitudeOne y - p) := by
  classical
  have hp' : ‖y j‖ = p := by rw [hp, Complex.norm_of_nonneg hp0]
  have hp1 : p ≤ 1 := hp' ▸ state_max_le_one y hy j
  let J := (Finset.univ : Finset (Bits m)).erase j
  have hjs : j ∈ (Finset.univ : Finset (Bits m)) := Finset.mem_univ _
  have hyE : (∑ x ∈ J, Complex.normSq (y x)) + p^2 = 1 := by
    have hh := Finset.sum_erase_add _ (fun x => Complex.normSq (y x)) hjs
    rw [hp, Complex.normSq_ofReal, ← pow_two] at hh
    exact hh.trans hy
  by_cases hpEq : p = 1
  · rw [hpEq, one_pow, add_eq_right] at hyE
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := J)
      (fun x _ => Complex.normSq_nonneg (y x))).1 hyE
    have he : y = basis j := by
      ext b
      by_cases hb : b = j
      · subst b; simp [basis, hp, hpEq]
      · have hu : y b = 0 := Complex.normSq_eq_zero.1 (hz b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩))
        simp [basis, hu, Ne.symm hb]
    simp [he, hpEq, amplitudeOne_basis]
  have hpLt : p < 1 := lt_of_le_of_ne hp1 hpEq
  let θ := Real.arccos p
  let q := Real.sin θ
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ1 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 hp0
  have hcos : Real.cos θ = p := Real.cos_arccos (by linarith) hp1
  have hsqpos : 0 < 1 - p^2 := by nlinarith
  have hq0 : 0 < q := by change 0 < Real.sin (Real.arccos p); rw [Real.sin_arccos]; positivity
  have hq2 : q^2 = 1 - p^2 := by change Real.sin (Real.arccos p)^2 = _; rw [Real.sin_arccos, Real.sq_sqrt hsqpos.le]
  have hqnz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0.ne'
  let v : State m := fun x => if x = j then 0 else y x / (q : ℂ)
  have hvj : v j = 0 := by simp [v]
  have hvE : energy v = 1 := by
    change (∑ x, Complex.normSq (v x)) = _
    rw [← Finset.sum_erase_add _ _ hjs, hvj, map_zero, add_zero]
    change (∑ x ∈ J, Complex.normSq (v x)) = _
    have hE (x : Bits m) (hx : x ∈ J) : Complex.normSq (v x) = Complex.normSq (y x) / q^2 := by
      change Complex.normSq (if x = j then 0 else y x / (q : ℂ)) = _
      rw [ite_eq_right (Finset.mem_erase.1 hx).1, Complex.normSq_div, Complex.normSq_ofReal, ← pow_two]
    have hz : ∑ x ∈ J, Complex.normSq (y x) = 1 - p^2 := by linarith only [hyE]
    rw [Finset.sum_congr rfl hE, ← Finset.sum_div, hq2, hz]
    exact div_self hsqpos.ne'
  have hdec : y = (fun b => (Real.cos θ : ℂ) * basis j b + (Real.sin θ : ℂ) * v b) := by
    ext x
    change y x = (Real.cos θ : ℂ) * basis j x + (q : ℂ) * v x
    rw [hcos]
    by_cases hx : x = j
    · subst x
      simp [basis, hp, hvj]
    · simp [basis, v, hx, Ne.symm hx]
      field_simp
  have hl : q * amplitudeOne v = amplitudeOne y - p := by
    have hsum := Finset.sum_erase_add (Finset.univ : Finset (Bits m)) (fun x => ‖y x‖) hjs
    rw [hp'] at hsum
    unfold amplitudeOne
    rw [← Finset.sum_erase_add _ (fun x => ‖v x‖) hjs, hvj, norm_zero, add_zero, Finset.mul_sum]
    apply eq_sub_iff_add_eq.2
    rw [← hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hxj : x ≠ j := (Finset.mem_erase.1 hx).1
    simp [v, hxj, abs_of_pos hq0, mul_div_cancel₀ _ hq0.ne']
  have hθq : θ ≤ (Real.pi / 2) * q := by
    have hh := Real.mul_le_sin hθ0 hθ1
    have hpos := show 0 < Real.pi / 2 by positivity
    have hmul := mul_le_mul_of_nonneg_left hh hpos.le
    have ht : Real.pi / 2 * (2 / Real.pi * θ) = θ := by field_simp
    rw [ht] at hmul
    exact hmul
  have hb := prepCost_wedge_difference j v hvE hvj θ
  rw [← hdec, abs_of_nonneg hθ0] at hb
  refine hb.trans ?_
  calc
    θ * (Real.sqrt 2 * amplitudeOne v) ≤
        (Real.pi / 2 * q) * (Real.sqrt 2 * amplitudeOne v) :=
      mul_le_mul_of_nonneg_right hθq
        (mul_nonneg (Real.sqrt_nonneg 2) (amplitudeOne_nonneg _))
    _ = Real.pi / Real.sqrt 2 * (q * amplitudeOne v) := by
      have hsq : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hroot : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
      have hs : Real.pi / 2 * Real.sqrt 2 = Real.pi / Real.sqrt 2 := by
        apply (eq_div_iff hroot).2
        rw [mul_assoc, hsq]
        ring
      calc
        _ = (Real.pi / 2 * Real.sqrt 2) * (q * amplitudeOne v) := by ring
        _ = _ := by rw [hs]
    _ = _ := by rw [hl]

/-- The paper's unconditional finite-copy lower envelope. -/
theorem copy_lower_envelope {m : ℕ} (v : State m) (hv : energy v = 1) (n : ℕ) :
    (n : ℝ) * Real.arsinh
      (min (prepCost v) |prepCost v - Real.pi / 2| / (Real.sqrt 2 * Real.pi))
      ≤ prepCost (copies v n) := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Bits m))
    (fun x => ‖v x‖) Finset.univ_nonempty
  let p := ‖v j‖
  let z := Complex.exp (((-Complex.arg (v j) : ℝ) : ℂ) * Complex.I)
  let y : State m := fun b => z * v b
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hy : energy y = 1 := by rw [show energy y = energy v from energy_multiply_phase v z hz, hv]
  have hp : y j = (p : ℂ) := phase_correct_scalar (v j)
  have hcost : prepCost y = prepCost v := prepCost_multiply_phase v z hz
  have hamp : amplitudeOne y = amplitudeOne v := amplitudeOne_sameRay ⟨z, hz, fun _ => rfl⟩
  have hd := prepCost_near_basis_bound y hy j p (norm_nonneg _) hp
  rw [hcost, hamp] at hd
  apply copy_lower_envelope_of_cost_estimate v hv p
    (fun x => hj x (Finset.mem_univ x)) _ n
  by_cases h : j = (fun _ => false)
  · have hzero : prepCost (basis j) = 0 := by
      rw [h]
      exact zeroKet_prepCost m
    rw [hzero, sub_zero] at hd
    exact (min_le_left _ _).trans ((le_abs_self _).trans hd)
  · rw [nonzero_basis_prepCost j h] at hd
    exact (min_le_right _ _).trans hd

end Vienna16

#print axioms Vienna16.prepCost_wedge_difference

#print axioms Vienna16.prepCost_near_basis_bound

#print axioms Vienna16.copy_lower_envelope

