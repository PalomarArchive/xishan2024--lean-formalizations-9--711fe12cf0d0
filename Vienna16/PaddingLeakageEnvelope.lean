module
public import Vienna16.PaddingConcreteSpeed

@[expose] public section
namespace Vienna16
open scoped BigOperators

theorem coordinateEnergy_pulse_preserving {m : ℕ} (A : Finset (Bits m)) (P : PauliWord m)
    (t : ℝ) (v : State m) (h : A.map (flipWord P).toEmbedding = A) :
    coordinateEnergy A (pulse P t v) = coordinateEnergy A v := by
  have H := Finset.sum_congr (rfl : A = A) (fun b _ => pulse_energy_pair P t v b)
  simp only [Finset.sum_add_distrib] at H
  have Hsum (w : State m) :
      (∑ b ∈ A, Complex.normSq (w (flipWord P b))) = ∑ b ∈ A, Complex.normSq (w b) := by
    calc
      _ = ∑ b ∈ A.map (flipWord P).toEmbedding, Complex.normSq (w b) := by simp
      _ = _ := by rw [h]
  rw [Hsum, Hsum] at H
  unfold coordinateEnergy
  linarith

noncomputable def leakageAngle {m : ℕ} (A : Finset (Bits m)) (v : State m) : ℝ :=
  Real.arccos ‖projectedCoordinates A v‖

theorem leakageAngle_nonneg {m : ℕ} (A : Finset (Bits m)) (v : State m) :
    0 ≤ leakageAngle A v := Real.arccos_nonneg _

theorem leakageAngle_pulse_preserving {m : ℕ} (A : Finset (Bits m)) (P : PauliWord m)
    (t : ℝ) (v : State m) (h : A.map (flipWord P).toEmbedding = A) :
    leakageAngle A (pulse P t v) = leakageAngle A v := by
  unfold leakageAngle
  congr 1
  have H := coordinateEnergy_pulse_preserving A P t v h
  rw [← projectedCoordinates_norm_sq, ← projectedCoordinates_norm_sq] at H
  nlinarith [norm_nonneg (projectedCoordinates A (pulse P t v)), norm_nonneg (projectedCoordinates A v)]


theorem projected_norm_le_one {m : ℕ} (A : Finset (Bits m)) (v : State m) (hv : energy v = 1) :
    ‖projectedCoordinates A v‖ ≤ 1 := by
  have H : coordinateEnergy A v ≤ energy v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => Complex.normSq_nonneg _)
  rw [← projectedCoordinates_norm_sq, hv] at H
  nlinarith [norm_nonneg (projectedCoordinates A v)]

theorem eventual_projection_bound {m : ℕ} (A : Finset (Bits m)) (P : PauliWord m)
    (v : State m) (hv : energy v = 1) (hdis : Disjoint A (A.map (flipWord P).toEmbedding)) :
    ‖projectedCoordinates A (pauli P v)‖ ≤ Real.sqrt (1 - ‖projectedCoordinates A v‖ ^ 2) := by
  have H := projected_pulse_speed_sq_le A P v 0 hdis
  simp only [pulse_zero, map_mul, show Complex.normSq Complex.I = 1 by simp, one_mul, hv] at H
  change coordinateEnergy A (pauli P v) ≤ 1 - coordinateEnergy A v at H
  rw [← projectedCoordinates_norm_sq, ← projectedCoordinates_norm_sq] at H
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans H)).mpr H

theorem leakageAngle_pulse_leaking_le {m : ℕ} (A : Finset (Bits m)) (P : PauliWord m)
    (θ : ℝ) (v : State m) (hv : energy v = 1)
    (hdis : Disjoint A (A.map (flipWord P).toEmbedding)) :
    leakageAngle A (pulse P θ v) ≤ leakageAngle A v + |θ| := by
  let t := leakageAngle A v
  have ht0 : 0 ≤ t := leakageAngle_nonneg _ _
  by_cases hlarge : Real.pi/2 ≤ t + |θ|
  · exact (Real.arccos_le_pi_div_two.mpr (norm_nonneg _)).trans hlarge
  have ht : |θ| ≤ Real.pi / 2 := by linarith
  have hc : Real.cos t = ‖projectedCoordinates A v‖ :=
    Real.cos_arccos (by linarith [norm_nonneg (projectedCoordinates A v)])
      (projected_norm_le_one A v hv)
  have hs : Real.sin t = Real.sqrt (1 - ‖projectedCoordinates A v‖ ^ 2) := Real.sin_arccos _
  have hcos : 0 ≤ Real.cos |θ| := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg θ,Real.pi_pos],ht⟩
  have hsin : 0 ≤ Real.sin |θ| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  have hca : |Real.cos θ| = Real.cos |θ| := by
    rw [Real.cos_abs, abs_of_nonneg (by simpa [Real.cos_abs] using hcos)]
  have hsa : |Real.sin θ| = Real.sin |θ| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by simpa [abs_of_nonneg h] using hsin)]
    · rw [abs_of_nonpos h, Real.sin_neg,
        abs_of_nonpos (by simpa [abs_of_nonpos h, Real.sin_neg] using hsin)]
  have hp : ‖projectedCoordinates A (pauli P v)‖ ≤ Real.sin t := by
    rw [hs]
    exact eventual_projection_bound A P v hv hdis
  have hb : Real.cos (t + |θ|) ≤ ‖projectedCoordinates A (pulse P θ v)‖ := by
    let u := (Real.cos θ : ℂ) • projectedCoordinates A v
    let w := (Complex.I * (Real.sin θ : ℂ)) • projectedCoordinates A (pauli P v)
    have htri : ‖u‖ ≤ ‖u+w‖ + ‖w‖ := by simpa using norm_add_le (u+w) (-w)
    have hu : ‖u‖ = Real.cos |θ| * ‖projectedCoordinates A v‖ := by
      simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs, hca]
    have hw : ‖w‖ = Real.sin |θ| * ‖projectedCoordinates A (pauli P v)‖ := by
      simp only [w, norm_smul, Complex.norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, hsa, one_mul]
    have hsum : u+w = projectedCoordinates A (pulse P θ v) := rfl
    rw [hu, hw, hsum] at htri
    rw [Real.cos_add, hc]
    linarith [mul_le_mul_of_nonneg_left hp hsin]
  have H := Real.antitone_arccos hb
  rw [Real.arccos_cos (add_nonneg ht0 (abs_nonneg _)) (by linarith [Real.pi_pos])] at H
  exact H


noncomputable def leakingGateCost {m : ℕ} (aux : Finset (Fin m)) (g : Gate m) : ℝ := by
  classical
  exact if ∀ j ∈ aux, (g.1 j).flip false = false then 0 else |g.2|

noncomputable def leakingCircuitCost {m : ℕ} (aux : Finset (Fin m)) (c : Circuit m) : ℝ :=
  (c.map (leakingGateCost aux)).sum

theorem leakingCircuitCost_le {m : ℕ} (aux : Finset (Fin m)) (c : Circuit m) :
    leakingCircuitCost aux c ≤ circuitCost c := by
  classical
  induction c with
  | nil => simp [leakingCircuitCost,circuitCost]
  | cons g gs ih =>
    change leakingGateCost aux g + leakingCircuitCost aux gs ≤ |g.2| + circuitCost gs
    apply add_le_add _ ih
    unfold leakingGateCost
    split
    · exact abs_nonneg _
    · exact le_rfl

theorem leakageAngle_gate_cost {m : ℕ} (aux : Finset (Fin m)) (g : Gate m) (v : State m)
    (hv : energy v = 1) :
    leakageAngle (zeroAuxCoordinates aux) (pulse g.1 g.2 v) ≤
      leakageAngle (zeroAuxCoordinates aux) v + leakingGateCost aux g := by
  classical
  unfold leakingGateCost
  split
  · rename_i h
    rw [leakageAngle_pulse_preserving _ _ _ _ (zeroAuxCoordinates_map_eq aux g.1 h),add_zero]
  · rename_i h
    push Not at h
    obtain ⟨j,hj,hf⟩ := h
    exact leakageAngle_pulse_leaking_le _ _ _ _ hv
      (zeroAuxCoordinates_disjoint aux g.1 hj (Bool.eq_true_of_ne_false hf))

theorem leakingGateCost_neg {m : ℕ} (aux : Finset (Fin m)) (g : Gate m) :
    leakingGateCost aux (g.1,-g.2) = leakingGateCost aux g := by
  simp [leakingGateCost]

theorem leakageAngle_gate_cost_back {m : ℕ} (aux : Finset (Fin m)) (g : Gate m) (v : State m)
    (hv : energy v = 1) :
      leakageAngle (zeroAuxCoordinates aux) v ≤
      leakageAngle (zeroAuxCoordinates aux) (pulse g.1 g.2 v) + leakingGateCost aux g := by
  have H := leakageAngle_gate_cost aux (g.1,-g.2) (pulse g.1 g.2 v)
    (by rw [energy_pulse,hv])
  simpa [pulse_inv, leakingGateCost_neg] using H

theorem leakageAngle_run_cost {m : ℕ} (aux : Finset (Fin m)) (c : Circuit m) (v : State m)
    (hv : energy v = 1) :
      (leakageAngle (zeroAuxCoordinates aux) (run c v) ≤
        leakageAngle (zeroAuxCoordinates aux) v + leakingCircuitCost aux c) ∧
      (leakageAngle (zeroAuxCoordinates aux) v ≤
        leakageAngle (zeroAuxCoordinates aux) (run c v) + leakingCircuitCost aux c) := by
  induction c generalizing v with
  | nil => simp [run,leakingCircuitCost]
  | cons g gs ih =>
    have H := ih (pulse g.1 g.2 v) (by rw [energy_pulse,hv])
    have HF := leakageAngle_gate_cost aux g v hv
    have HB := leakageAngle_gate_cost_back aux g v hv
    change (_ ≤ _ + (leakingGateCost aux g + leakingCircuitCost aux gs)) ∧
      (_ ≤ _ + (leakingGateCost aux g + leakingCircuitCost aux gs))
    constructor
    · change leakageAngle _ (run gs (pulse g.1 g.2 v)) ≤ _
      linarith [H.1]
    · change leakageAngle _ v ≤ leakageAngle _ (run gs (pulse g.1 g.2 v)) + _
      linarith [H.2]

theorem leakageAngle_join_envelope {m : ℕ} (aux : Finset (Fin m)) (c d : Circuit m) (v : State m)
    (hv : energy v = 1) (ha : leakageAngle (zeroAuxCoordinates aux) v = 0)
    (hb : leakageAngle (zeroAuxCoordinates aux) (run (c ++ d) v) = 0) :
    leakageAngle (zeroAuxCoordinates aux) (run c v) ≤
      min (leakingCircuitCost aux c) (leakingCircuitCost aux d) := by
  rw [run_append] at hb
  have H := (leakageAngle_run_cost aux c v hv).1
  have H' := (leakageAngle_run_cost aux d (run c v) (by rw [energy_run,hv])).2
  rw [ha, zero_add] at H
  rw [hb, zero_add] at H'
  exact le_min H H'


theorem leakingCircuitCost_append {m : ℕ} (aux : Finset (Fin m)) (c d : Circuit m) :
    leakingCircuitCost aux (c ++ d) = leakingCircuitCost aux c + leakingCircuitCost aux d := by
  simp [leakingCircuitCost, List.sum_append]

/-- Split a gate at an arbitrary point; concatenating prefix and remainder
recovers the original state exactly, not just its ray. -/
theorem leakageAngle_split_envelope {m : ℕ} (aux : Finset (Fin m)) (c d : Circuit m)
    (P : PauliWord m) (s t : ℝ) (v : State m) (hv : energy v = 1)
    (ha : leakageAngle (zeroAuxCoordinates aux) v = 0)
    (hb : leakageAngle (zeroAuxCoordinates aux) (run (c ++ (P,t)::d) v) = 0) :
    leakageAngle (zeroAuxCoordinates aux) (pulse P s (run c v)) ≤
      min (leakingCircuitCost aux c + leakingGateCost aux (P,s))
        (leakingGateCost aux (P,t-s) + leakingCircuitCost aux d) := by
  have Hrun : run ((c ++ [(P,s)]) ++ (P,t-s)::d) v = run (c ++ (P,t)::d) v := by
    rw [run_append, run_append c, run_append c]
    simp only [run]
    rw [pulse_add_angles, sub_add_cancel]
  have H := leakageAngle_join_envelope aux (c ++ [(P,s)]) ((P,t-s)::d) v hv ha (Hrun ▸ hb)
  rw [leakingCircuitCost_append] at H
  simpa only [run_append c, run, leakingCircuitCost_append, leakingCircuitCost, List.map_cons,
    List.map_nil, List.sum_cons,List.sum_nil,add_zero] using H

theorem leakageAngle_cos {m : ℕ} (A : Finset (Bits m)) (v : State m) (hv : energy v = 1) :
    Real.cos (leakageAngle A v) = ‖projectedCoordinates A v‖ :=
  Real.cos_arccos (by linarith [norm_nonneg (projectedCoordinates A v)]) (projected_norm_le_one A v hv)

theorem projected_ne_zero_of_leakage_lt_halfPi {m : ℕ} (A : Finset (Bits m)) (v : State m)
    (hv : energy v = 1) (h : leakageAngle A v < Real.pi/2) : projectedCoordinates A v ≠ 0 := by
  have H := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [leakageAngle_nonneg A v, Real.pi_pos], h⟩
  rw [leakageAngle_cos A v hv] at H
  exact norm_pos_iff.mp H

theorem normalized_leaking_speed_tan {m : ℕ} (aux : Finset (Fin m))
    (P : PauliWord m) (v : State m) (t : ℝ) (hv : energy v = 1)
    {j : Fin m} (hj : j ∈ aux) (h : (P j).flip false = true)
    (ha : leakageAngle (zeroAuxCoordinates aux) (pulse P t v) < Real.pi/2) :
    ∃ d : EuclideanSpace ℂ {b // b ∈ zeroAuxCoordinates aux},
      HasDerivAt (fun s =>
        ‖projectedCoordinates (zeroAuxCoordinates aux) (pulse P s v)‖⁻¹ •
          projectedCoordinates (zeroAuxCoordinates aux) (pulse P s v)) d t ∧
      ‖d‖ ≤ Real.tan (leakageAngle (zeroAuxCoordinates aux) (pulse P t v)) := by
  let A := zeroAuxCoordinates aux
  have hv' : energy (pulse P t v) = 1 := (energy_pulse P t v).trans hv
  obtain ⟨d,hd,hb⟩ := concrete_normalized_leaking_speed aux P v t hv hj h
    (projected_ne_zero_of_leakage_lt_halfPi A _ hv' ha)
  refine ⟨d,hd,?_⟩
  rw [Real.tan_eq_sin_div_cos, leakageAngle_cos _ _ hv', leakageAngle, Real.sin_arccos,
    projectedCoordinates_norm_sq]
  exact hb

end Vienna16
