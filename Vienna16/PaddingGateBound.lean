module
public import Vienna16.PaddingMajorant
public import Vienna16.PaddingHeadAngle
public import Vienna16.PaddingRayCost
public import Vienna16.PaddingArcLength
public import Vienna16.PaddingLeakageEnvelope

@[expose] public section
namespace Vienna16
open Set Filter
open scoped Topology

theorem leakingGateCost_eq_abs {m : ℕ} (aux : Finset (Fin m)) (P : PauliWord m)
    (t : ℝ) {j : Fin m} (hj : j ∈ aux) (h : (P j).flip false = true) :
    leakingGateCost aux (P,t) = |t| := by
  unfold leakingGateCost
  split
  · rename_i H
    have E := H j hj
    change (P j).flip false = false at E
    rw [h] at E
    cases E
  · rfl

theorem leakingCircuitCost_nonneg {m : ℕ} (aux : Finset (Fin m)) (c : Circuit m) :
    0 ≤ leakingCircuitCost aux c := by
  induction c with
  | nil => simp [leakingCircuitCost]
  | cons g gs ih =>
    change 0 ≤ leakingGateCost aux g + leakingCircuitCost aux gs
    exact add_nonneg (by unfold leakingGateCost; split <;> positivity) ih

theorem leaking_head_gate_cost {h : ℕ} (c d : Circuit (1+h)) (P : PauliWord (1+h))
    (θ : ℝ) (v : State (1+h)) (hv : energy v = 1)
    (ha : leakageAngle (zeroAuxCoordinates (auxiliarySuffix h)) v = 0)
    (hb : leakageAngle (zeroAuxCoordinates (auxiliarySuffix h)) (run (c ++ (P,θ)::d) v) = 0)
    {j : Fin (1+h)} (hj : j ∈ auxiliarySuffix h) (hflip : (P j).flip false = true)
    (hU : leakingCircuitCost (auxiliarySuffix h) c + |θ| +
      leakingCircuitCost (auxiliarySuffix h) d < Real.pi/2) :
    prepCost (normalizedPaddingHead (pulse P θ (run c v))) -
      prepCost (normalizedPaddingHead (run c v)) ≤
      2 * (paddingPotential (leakingCircuitCost (auxiliarySuffix h) c + |θ| +
           leakingCircuitCost (auxiliarySuffix h) d) (leakingCircuitCost (auxiliarySuffix h) c + |θ|) -
           paddingPotential (leakingCircuitCost (auxiliarySuffix h) c + |θ| +
           leakingCircuitCost (auxiliarySuffix h) d) (leakingCircuitCost (auxiliarySuffix h) c)) := by
  let aux := auxiliarySuffix h
  let A := zeroAuxCoordinates aux
  let p := leakingCircuitCost aux c
  let q := leakingCircuitCost aux d
  let U := p + |θ| + q
  let ε : ℝ := if 0 ≤ θ then 1 else -1
  let v₀ := run c v
  let state := fun t : ℝ => pulse P (ε*t) v₀
  let F := fun t : ℝ => normalizedSuffixCoordinates (state t)
  have hp : 0 ≤ p := leakingCircuitCost_nonneg aux c
  have hq : 0 ≤ q := leakingCircuitCost_nonneg aux d
  have hv₀ : energy v₀ = 1 := (energy_run c v).trans hv
  have hε : |ε| = 1 := by dsimp [ε]; split <;> norm_num
  have hεθ : ε * |θ| = θ := by
    dsimp [ε]; split <;> rename_i H
    · simp [abs_of_nonneg H]
    · simp [abs_of_neg (lt_of_not_ge H)]
  have henv (t : ℝ) (ht : t ∈ Icc 0 |θ|) :
      leakageAngle A (state t) ≤ min (p+t) (U-(p+t)) := by
    have H := leakageAngle_split_envelope aux c d P (ε*t) θ v hv ha hb
    have H1 : |ε*t| = t := by rw [abs_mul,hε,one_mul,abs_of_nonneg ht.1]
    have H2 : |θ-ε*t| = |θ|-t := by
      calc
        _ = |ε * (|θ|-t)| := by rw [mul_sub,hεθ]
        _ = _ := by rw [abs_mul,hε,one_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [leakingGateCost_eq_abs aux P _ hj hflip, leakingGateCost_eq_abs aux P _ hj hflip,H1,H2] at H
    rw [show U-(p+t)=|θ|-t+q by dsimp [U]; ring]
    exact H
  have hr (t : ℝ) (ht : t ∈ Icc 0 |θ|) : p+t ∈ Icc 0 U :=
    ⟨add_nonneg hp ht.1,by dsimp [U]; linarith [ht.2]⟩
  have hangle (t : ℝ) (ht : t ∈ Icc 0 |θ|) : leakageAngle A (state t) < Real.pi/2 :=
    (henv t ht).trans_lt ((min_le_left _ _).trans_lt ((hr t ht).2.trans_lt hU))
  have Hder (t : ℝ) (ht : t ∈ Icc 0 |θ|) :
      ∃ D, HasDerivAt F D t ∧ ‖D‖ ≤ paddingSpeed U (p+t) := by
    obtain ⟨D,hd,hs⟩ := normalized_leaking_speed_tan aux P v₀ (ε*t) hv₀ hj hflip (hangle t ht)
    have hlin : HasDerivAt (fun s : ℝ => ε*s) ε t := by simpa using (hasDerivAt_id t).const_mul ε
    refine ⟨ε • D, hd.scomp t hlin, ?_⟩
    rw [norm_smul, Real.norm_eq_abs,hε,one_mul]
    apply hs.trans
    apply Real.strictMonoOn_tan.monotoneOn
    · exact ⟨by linarith [leakageAngle_nonneg A (state t),Real.pi_pos],hangle t ht⟩
    · have H := hr t ht
      exact ⟨by linarith [le_min H.1 (sub_nonneg.mpr H.2),Real.pi_pos],
        (min_le_left _ _).trans_lt (H.2.trans_lt hU)⟩
    · exact henv t ht
  have Hnorm (t : ℝ) (ht : t ∈ Icc 0 |θ|) : ‖F t‖ = 1 :=
    normalizedSuffixCoordinates_norm _ (projected_ne_zero_of_leakage_lt_halfPi A _
      ((energy_pulse _ _ _).trans hv₀) (hangle t ht))
  have Hamp : ∀ t ∈ interior (Icc (0:ℝ) |θ|), ∃ D,
      HasDerivAt F D t ∧ ‖D‖ ≤ paddingSpeed U (p+t) ∧ (∀ᶠ z in nhds t, ‖F z‖ = 1) := by
    intro t ht
    obtain ⟨D, hd, hs⟩ := Hder t (interior_subset ht)
    have Hmem : ∀ᶠ z in nhds t, z ∈ Icc 0 |θ| := mem_interior_iff_mem_nhds.mp ht
    exact ⟨D, hd, hs, Hmem.mono (fun z hz => Hnorm z hz)⟩
  let L := fun t : ℝ => paddingPotential U (p+t)
  have HL (t : ℝ) (ht : t ∈ Icc (0:ℝ) |θ|) :
      HasDerivAt L (paddingSpeed U (p+t)) t := by
    simpa [L,Function.comp_def] using (paddingPotential_deriv hU (hr t ht)).comp t
      ((hasDerivAt_id t).const_add p)
  have HAng := endpoint_angle_le_antiderivative (L := L) (f := F) (abs_nonneg θ)
    (fun t ht => ((Hder t ht).choose_spec.1).continuousAt.continuousWithinAt)
    (fun t ht => (HL t ht).continuousAt.continuousWithinAt)
    (Hnorm 0 ⟨le_rfl,abs_nonneg θ⟩) Hamp (fun t ht => HL t (interior_subset ht))
  have hvStart : state 0 = v₀ := by simp [state]
  have hvEnd : state |θ| = pulse P θ v₀ := by simp [state,hεθ]
  change Real.arccos (inner ℝ (normalizedSuffixCoordinates (state 0))
    (normalizedSuffixCoordinates (state |θ|))) ≤ _ at HAng
  rw [hvStart,hvEnd] at HAng
  have Hproj := (normalizedPaddingHead_ray_le_realAngle v₀ (pulse P θ v₀)).trans HAng
  have hleft : energy (normalizedPaddingHead v₀) = 1 := by
    apply normalizedPaddingHead_energy
    rw [← hvStart]
    exact projected_ne_zero_of_leakage_lt_halfPi A _ ((energy_pulse _ _ _).trans hv₀)
      (hangle 0 ⟨le_rfl,abs_nonneg θ⟩)
  have hright : energy (normalizedPaddingHead (pulse P θ v₀)) = 1 := by
    apply normalizedPaddingHead_energy
    rw [← hvEnd]
    exact projected_ne_zero_of_leakage_lt_halfPi A _ ((energy_pulse _ _ _).trans hv₀)
      (hangle |θ| ⟨abs_nonneg θ,le_rfl⟩)
  have HH := (oneQubit_prepCost_sub_le_twice_rayAngle _ _ hleft hright).trans
    (mul_le_mul_of_nonneg_left Hproj (by norm_num))
  simpa [L,U,p,q,v₀,aux] using HH

end Vienna16
