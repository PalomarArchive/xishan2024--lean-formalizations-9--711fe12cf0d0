module

public import Vienna16.UpperEnvelope
public import Vienna16.LowerEnvelopeExact
public import Vienna16.RateIntervalUnconditional
public import Vienna16.AKSSortingAdapter

@[expose] public section

open Filter Topology
open scoped Asymptotics

namespace Vienna16.Manuscript

/-- A normalized state outside the computational basis rays has at least two
nonzero coordinates. -/
theorem support_of_nonbasis {m : ℕ} (v : State m) (hv : energy v = 1)
    (h : ¬ ∃ (a : Bits m) (z : ℂ), ‖z‖ = 1 ∧ v = fun b => z * basis a b) :
    ∃ p q : Bits m, p ≠ q ∧ v p ≠ 0 ∧ v q ≠ 0 := by
  classical
  by_contra hh
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
    by_contra! hall
    simp [energy, hall] at hv
  have hz (b : Bits m) (hab : a ≠ b) : v b = 0 := by
    by_contra hne
    exact hh ⟨a, b, hab, ha, hne⟩
  have hr : v = fun b => v a * basis a b := by
    funext b
    by_cases hab : a = b
    · subst b
      simp [basis]
    · simp [basis, hab, hz b hab]
  have hsum : energy v = Complex.normSq (v a) := by
    unfold energy
    rw [Finset.sum_eq_single a]
    · intro b _ hba
      simp [hz b hba.symm]
    · simp
  have hs : ‖v a‖ ^ 2 = 1 := by rw [Complex.sq_norm, ← hsum, hv]
  have hn : ‖v a‖ = 1 := by nlinarith [norm_nonneg (v a)]
  exact h ⟨a, v a, hn, hr⟩

/-- The manuscript's rate is the infimum over positive copy counts. -/
theorem rate_eq_infimum {m : ℕ} (v : State m) :
    stateCopyRate v =
      sInf ((fun n : ℕ => prepCost (copies v n) / (n : ℝ)) '' Set.Ici 1) := rfl

/-- Tensor copies multiply a common state-vector phase by its n-th power. -/
theorem copies_multiply_scalar {m : ℕ} (v : State m) (z : ℂ) (n : ℕ) :
    copies (fun b => z * v b) n = fun b => z^n * copies v n b := by
  have hc {d e : ℕ} (hd : d = e) (u : State d) (w : ℂ) :
      castState hd (fun b => w * u b) = fun b => w * castState hd u b := by
    cases hd
    rfl
  induction n with
  | zero =>
    simp [copies]
  | succ n ih =>
    rw [copies, copies, ih, ← hc]
    congr 1
    funext b
    simp only [tensor, pow_succ]
    ring

/-- Computational basis rays have the same copy cost regardless of phase. -/
theorem basis_ray_copy_cost (m n : ℕ) (a : Bits m) (z : ℂ)
    (hz : ‖z‖ = 1) (hn : 0 < n) :
    prepCost (copies (fun b => z * basis a b) n) =
      if a = (fun _ => false) then 0 else Real.pi / 2 := by
  rw [copies_multiply_scalar, prepCost_multiply_phase]
  · split
    next h => subst a; exact zero_copies_cost n
    next h => exact nonzero_basis_copies_prepCost a h hn
  · rw [norm_pow, hz, one_pow]

/-- Theorem 1: the two copy bounds, basis cases, and the asymptotic rate. -/
theorem growth :
    (∀ (m n : ℕ) (v : State m), energy v = 1 → 0 < n →
      (n : ℝ) * Real.log (amplitudeOne v) ≤ prepCost (copies v n) ∧
        prepCost (copies v n) ≤ (n : ℝ) * prepCost v) ∧
    (∀ (m n : ℕ), prepCost (copies (zeroKet m) n) = 0) ∧
    (∀ (m n : ℕ) (a : Bits m), (a ≠ fun _ => false) → 0 < n →
      prepCost (copies (basis a) n) = Real.pi / 2) ∧
    (∀ (m : ℕ) (v : State m), energy v = 1 →
      (∃ p q : Bits m, p ≠ q ∧ v p ≠ 0 ∧ v q ≠ 0) →
      0 < Real.log (amplitudeOne v) ∧
      Real.log (amplitudeOne v) ≤ stateCopyRate v ∧ stateCopyRate v ≤ prepCost v ∧
      (fun n : ℕ => prepCost (copies v n) - (n : ℝ) * stateCopyRate v)
        =o[atTop] (fun n : ℕ => (n : ℝ))) := by
  refine ⟨fun _ n v hv _ => copyCost_bounds v hv n, fun _ n => zero_copies_cost n,
    fun _ _ a ha hn => nonzero_basis_copies_prepCost a ha hn, ?_⟩
  rintro m v hv ⟨p, q, hpq, hp, hq⟩
  exact ⟨Real.log_pos (amplitudeOne_gt_one_of_two v hv hpq hp hq),
    (state_copy_rate_limit v hv).2.1, (state_copy_rate_limit v hv).2.2,
    copy_cost_linear_remainder v hv⟩

/-- The general growth conclusion for every state outside the computational basis rays. -/
theorem nonbasis_growth {m : ℕ} (v : State m) (hv : energy v = 1)
    (h : ¬ ∃ (a : Bits m) (z : ℂ), ‖z‖ = 1 ∧ v = fun b => z * basis a b) :
      0 < Real.log (amplitudeOne v) ∧
      Real.log (amplitudeOne v) ≤ stateCopyRate v ∧ stateCopyRate v ≤ prepCost v ∧
      (fun n : ℕ => prepCost (copies v n) - (n : ℝ) * stateCopyRate v)
        =o[atTop] (fun n : ℕ => (n : ℝ)) :=
  growth.2.2.2 m v hv (support_of_nonbasis v hv h)

/-- Even allowing state-dependent constants and starting indices, n, m and
single-copy cost cannot specify a common two-sided growth order. -/
theorem no_common_growth_profile (f : ℕ → ℕ → ℝ → ℝ) :
    ¬ ∀ (m : ℕ) (v : State m), energy v = 1 →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ N : ℕ, ∀ n ≥ N,
        A * f n m (prepCost v) ≤ prepCost (copies v n) ∧
        prepCost (copies v n) ≤ B * f n m (prepCost v) := by
  intro H
  obtain ⟨t, _, ht⟩ := same_cost_different_growth
  let a : Bits 5 := fun i => i == 0
  let v : State 5 := angleProduct (fun _ => t)
  change energy v = 1 ∧ energy (basis a) = 1 ∧
    prepCost v = Real.pi / 2 ∧ prepCost (basis a) = Real.pi / 2 ∧
    0 < familyLog (Real.pi / 10) ∧ (∀ n : ℕ, 0 < n →
      prepCost (copies (basis a) n) = Real.pi / 2 ∧
      (5 : ℝ) * n * familyLog (Real.pi / 10) ≤ prepCost (copies v n)) at ht
  obtain ⟨hv, ha, hvc, hac, hf, hcost⟩ := ht
  obtain ⟨A, _, hA, _, Na, hNa⟩ := H 5 (basis a) ha
  obtain ⟨_, B, _, hB, Nv, hNv⟩ := H 5 v hv
  let K := B * ((Real.pi / 2) / A)
  let d := 5 * familyLog (Real.pi / 10)
  have hd : 0 < d := mul_pos (by norm_num) hf
  obtain ⟨N, hN⟩ := exists_nat_gt (K / d)
  let n := max (max Na Nv) (max 1 N)
  have hna : Na ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnv : Nv ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hnN : (N : ℝ) ≤ n :=
    Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hwa, hwv⟩ := hcost n hn
  have hl := (hNa n hna).1
  rw [hac, hwa] at hl
  have hu := (hNv n hnv).2
  rw [hvc] at hu
  have hfA : f n 5 (Real.pi / 2) ≤ (Real.pi / 2) / A :=
    (le_div_iff₀ hA).2 (by simpa [mul_comm] using hl)
  have hbound : (n : ℝ) * d ≤ K := calc
    (n : ℝ) * d = (5 : ℝ) * n * familyLog (Real.pi / 10) := by dsimp [d]; ring
    _ ≤ prepCost (copies v n) := hwv
    _ ≤ B * f n 5 (Real.pi / 2) := hu
    _ ≤ K := mul_le_mul_of_nonneg_left hfA hB.le
  exact (not_lt_of_ge hbound) ((div_lt_iff₀ hd).1 (hN.trans_le hnN))

/-- Theorem 2: the exact upper envelope at fixed single-copy cost. -/
theorem upper (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 0 < n) :
    sSup (costsAt n c) = (n : ℝ) * c :=
  copyCost_upper_envelope hc hn

/-- Theorem 3: the uniform lower envelope with the stated arsinh constant. -/
theorem lower (m n : ℕ) (v : State m) (hv : energy v = 1) :
    (n : ℝ) * Real.arsinh
      (min (prepCost v) |prepCost v - Real.pi / 2| / (Real.sqrt 2 * Real.pi))
      ≤ prepCost (copies v n) :=
  copy_lower_envelope v hv n

/-- Theorem 4: fixed cost rate interval, its high-cost floor, and the pi/2 endpoints. -/
theorem interval :
    (∀ c : ℝ, 0 < c → ∃ a : ℝ, a < c ∧
      (Real.pi/2 ≤ c → a = Real.log (1 + Real.exp c - Real.exp (Real.pi/2))) ∧
      ∀ x ∈ Set.Ioo a c, RatesOnLargeRegisters c x) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) (Real.pi/2), RatesOnLargeRegisters (Real.pi/2) x) ∧
    closure (ratesAtCost (Real.pi/2)) = Set.Icc 0 (Real.pi/2) :=
  rate_interval_manuscript

/-- Theorem 5: fixed-register separation and interval with positive universal constants. -/
theorem separation :
    ∃ A B c₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < c₀ ∧ ∀ c ≥ c₀,
      (∃ φ ψ : State (Nat.ceil (c^2)), energy φ = 1 ∧ energy ψ = 1 ∧
        prepCost φ = c ∧ prepCost ψ = c ∧ c - 1 ≤ stateCopyRate φ ∧
        stateCopyRate ψ ≤ A * (Real.log c)^2) ∧
      ∀ x ∈ Set.Ioo (A * (Real.log c)^2) (c - B),
        ∃ v : State (Nat.ceil (c^2)), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x := by
  let A₀ := separationRateCoefficient (aksComparatorConstant : ℝ)
  refine ⟨max 1 A₀, 2, 20000, by positivity, by norm_num, by norm_num, ?_⟩
  intro c hc
  have hA : A₀ * (Real.log c)^2 ≤ max 1 A₀ * (Real.log c)^2 :=
    mul_le_mul_of_nonneg_right (le_max_right 1 A₀) (sq_nonneg _)
  obtain ⟨⟨φ, ψ, hφ, hψ, hcφ, hcψ, hi, hlo⟩, hr⟩ := fixed_register_separation c hc
  exact ⟨⟨φ, ψ, hφ, hψ, hcφ, hcψ, hi, hlo.trans hA⟩,
    fun x hx => hr x (hA.trans_lt hx.1) hx.2⟩

end Vienna16.Manuscript

#print axioms Vienna16.Manuscript.growth
#print axioms Vienna16.Manuscript.upper
#print axioms Vienna16.Manuscript.lower
#print axioms Vienna16.Manuscript.interval
#print axioms Vienna16.Manuscript.separation
#print axioms Vienna16.same_cost_different_growth
#print axioms Vienna16.Manuscript.nonbasis_growth
#print axioms Vienna16.Manuscript.basis_ray_copy_cost
#print axioms Vienna16.Manuscript.no_common_growth_profile
