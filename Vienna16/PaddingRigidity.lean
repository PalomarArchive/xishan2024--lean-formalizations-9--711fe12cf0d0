module
public import Vienna16.PaddingGateBound

@[expose] public section
namespace Vienna16

theorem normalizedPaddingHead_preserving_cost {h : ℕ} (P : PauliWord (1+h))
    (hP : ∀ j ∈ auxiliarySuffix h, (P j).flip false = false) (v : State (1+h)) (θ : ℝ)
    (hv : projectedCoordinates (zeroAuxCoordinates (auxiliarySuffix h)) v ≠ 0) :
    prepCost (normalizedPaddingHead (pulse P θ v)) - prepCost (normalizedPaddingHead v) ≤ |θ| := by
  let A := zeroAuxCoordinates (auxiliarySuffix h)
  have he := coordinateEnergy_pulse_preserving A P θ v (zeroAuxCoordinates_map_eq _ P hP)
  rw [← projectedCoordinates_norm_sq, ← projectedCoordinates_norm_sq] at he
  have hn : ‖projectedCoordinates A (pulse P θ v)‖ = ‖projectedCoordinates A v‖ := by
    nlinarith [norm_nonneg (projectedCoordinates A (pulse P θ v)),norm_nonneg (projectedCoordinates A v)]
  have H : normalizedPaddingHead (pulse P θ v) =
      pulse (headWord P) θ (normalizedPaddingHead v) := by
    unfold normalizedPaddingHead
    change (fun b => ((‖projectedCoordinates A (pulse P θ v)‖⁻¹ : ℝ) : ℂ) *
      restrictPaddingHead (pulse P θ v) b) = _
    rw [hn, restrictPaddingHead_pulse P hP, pulse_scale]
  rw [H]
  have HH := (abs_le.mp (prepCost_run_abs_diff [(headWord P,θ)] (normalizedPaddingHead v)
    (normalizedPaddingHead_energy v hv))).2
  simpa [run,circuitCost] using HH

theorem padded_head_cost_telescope {h : ℕ} (c d : Circuit (1+h)) (v : State (1+h))
    (hv : energy v = 1)
    (ha : leakageAngle (zeroAuxCoordinates (auxiliarySuffix h)) v = 0)
    (hb : leakageAngle (zeroAuxCoordinates (auxiliarySuffix h)) (run (c ++ d) v) = 0)
    (hU : leakingCircuitCost (auxiliarySuffix h) (c ++ d) < Real.pi/2) :
    prepCost (normalizedPaddingHead (run (c ++ d) v)) -
      prepCost (normalizedPaddingHead (run c v)) ≤
      circuitCost d - leakingCircuitCost (auxiliarySuffix h) d +
      2 * (paddingPotential (leakingCircuitCost (auxiliarySuffix h) (c ++ d))
             (leakingCircuitCost (auxiliarySuffix h) (c ++ d)) -
           paddingPotential (leakingCircuitCost (auxiliarySuffix h) (c ++ d))
             (leakingCircuitCost (auxiliarySuffix h) c)) := by
  classical
  let aux := auxiliarySuffix h
  induction d generalizing c with
  | nil => simp [circuitCost,leakingCircuitCost]
  | cons g d ih =>
    let c' := c ++ [g]
    have Happ : c' ++ d = c ++ g :: d := by simp [c',List.append_assoc]
    have Hrun : run c' v = pulse g.1 g.2 (run c v) := by rw [run_append]; rfl
    have Hafter := ih c' (Happ ▸ hb) (Happ ▸ hU)
    rw [Happ] at Hafter
    have Hc' : leakingCircuitCost aux c' = leakingCircuitCost aux c + leakingGateCost aux g := by
      rw [leakingCircuitCost_append]
      simp [leakingCircuitCost]
    have Hd : leakingCircuitCost aux (g::d) = leakingGateCost aux g + leakingCircuitCost aux d := rfl
    have Hcost : circuitCost (g::d) = |g.2| + circuitCost d := rfl
    let U := leakingCircuitCost aux (c ++ g::d)
    have hstep : prepCost (normalizedPaddingHead (run c' v)) -
        prepCost (normalizedPaddingHead (run c v)) ≤
        |g.2| - leakingGateCost aux g +
          2*(paddingPotential U (leakingCircuitCost aux c') -
            paddingPotential U (leakingCircuitCost aux c)) := by
      by_cases hpres : ∀ j ∈ aux, (g.1 j).flip false = false
      · have H0 : leakingGateCost aux g = 0 := by unfold leakingGateCost; rw [ite_eq_left hpres]
        have Hn : projectedCoordinates (zeroAuxCoordinates aux) (run c v) ≠ 0 := by
          apply projected_ne_zero_of_leakage_lt_halfPi _ _ ((energy_run c v).trans hv)
          have Hen := leakageAngle_join_envelope aux c (g::d) v hv ha hb
          have Hle : leakingCircuitCost aux c ≤ U := by
            dsimp [U]
            rw [leakingCircuitCost_append]
            exact le_add_of_nonneg_right (leakingCircuitCost_nonneg _ _)
          exact Hen.trans_lt ((min_le_left _ _).trans_lt (Hle.trans_lt hU))
        rw [Hrun,Hc',H0,add_zero,sub_self,mul_zero,sub_zero,add_zero]
        exact normalizedPaddingHead_preserving_cost _ hpres _ _ Hn
      · push Not at hpres
        obtain ⟨j,hj,hj'⟩ := hpres
        have hf : (g.1 j).flip false = true := Bool.eq_true_of_ne_false hj'
        have Hθ := leakingGateCost_eq_abs aux g.1 g.2 hj hf
        have HU : U = leakingCircuitCost aux c + |g.2| + leakingCircuitCost aux d := by
          dsimp [U]
          rw [leakingCircuitCost_append,Hd]
          change leakingCircuitCost aux c + (leakingGateCost aux (g.1,g.2) + leakingCircuitCost aux d) = _
          rw [Hθ]
          ring
        have H := leaking_head_gate_cost c d g.1 g.2 v hv ha hb hj hf (HU ▸ hU)
        rw [Hrun,Hc',show leakingGateCost aux g = |g.2| from Hθ,sub_self,zero_add,HU]
        exact H
    change _ ≤ circuitCost d - leakingCircuitCost aux d +
      2*(paddingPotential U U - paddingPotential U (leakingCircuitCost aux c')) at Hafter
    change _ ≤ circuitCost (g::d) - leakingCircuitCost aux (g::d) +
      2*(paddingPotential U U - paddingPotential U (leakingCircuitCost aux c))
    rw [Hd,Hcost]
    linarith


theorem zeroSuffix_projection_energy {h : ℕ} (v : State (1+h)) :
    ‖projectedCoordinates (zeroAuxCoordinates (auxiliarySuffix h)) v‖ ^ 2 =
      energy (restrictPaddingHead v) := by
  classical
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  unfold energy
  symm
  apply Fintype.sum_equiv (paddingHeadIndex h)
  intro b
  rw [Complex.normSq_eq_norm_sq]
  rfl

theorem normalizedPaddingHead_of_padded_ray {h : ℕ} {v : State (1+h)} {w : State 1}
    (hw : energy w = 1) (hv : sameRay v (tensor w (zeroKet h))) :
    leakageAngle (zeroAuxCoordinates (auxiliarySuffix h)) v = 0 ∧
      sameRay (normalizedPaddingHead v) w := by
  obtain ⟨z,hz,hv⟩ := hv
  have H : restrictPaddingHead v = fun b => z*w b := by
    funext b
    change v (attachZeroSuffix h b) = _
    rw [hv]
    change z * restrictPaddingHead (tensor w (zeroKet h)) b = _
    rw [restrictPaddingHead_tensor_zero]
  have Hener : energy (restrictPaddingHead v) = 1 := by
    rw [H,energy_multiply_phase w z hz,hw]
  have Hr : ‖projectedCoordinates (zeroAuxCoordinates (auxiliarySuffix h)) v‖ = 1 := by
    have Hsq := (zeroSuffix_projection_energy v).trans Hener
    nlinarith [norm_nonneg (projectedCoordinates (zeroAuxCoordinates (auxiliarySuffix h)) v)]
  constructor
  · simp [leakageAngle,Hr]
  · refine ⟨z,hz,?_⟩
    intro b
    simp [normalizedPaddingHead,Hr,H]

theorem prepCost_head_le_short_padded_circuit {h : ℕ} {w : State 1} (hw : energy w = 1)
    (c : Circuit (1+h)) (hc : sameRay (run c (zeroKet (1+h))) (tensor w (zeroKet h)))
    (hshort : circuitCost c < Real.pi/2) :
    prepCost w ≤ circuitCost c := by
  let aux := auxiliarySuffix h
  let U := leakingCircuitCost aux c
  have hU0 : 0 ≤ U := leakingCircuitCost_nonneg _ _
  have hU : U < Real.pi/2 := (leakingCircuitCost_le aux c).trans_lt hshort
  have hs : sameRay (zeroKet (1+h)) (tensor (zeroKet 1) (zeroKet h)) := by
    rw [tensor_zeroKet]
    exact ⟨1,complex_norm_one,by simp⟩
  have hs' := normalizedPaddingHead_of_padded_ray (w := zeroKet 1) (energy_basis _) hs
  have he' := normalizedPaddingHead_of_padded_ray hw hc
  have H := padded_head_cost_telescope [] c (zeroKet (1+h)) (energy_basis _) hs'.1 he'.1 hU
  change prepCost (normalizedPaddingHead (run c (zeroKet (1+h)))) -
    prepCost (normalizedPaddingHead (zeroKet (1+h))) ≤
    circuitCost c - U + 2 * (paddingPotential U U - paddingPotential U 0) at H
  rw [prepCost_sameRay hs'.2, prepCost_sameRay he'.2, zeroKet_prepCost,
    paddingPotential_zero, paddingPotential_bound hU hU0] at H
  have HH := projected_padding_cost_two_le (show U ∈ Set.Icc 0 (Real.pi/2) from ⟨hU0,hU.le⟩)
  linarith

/-- If the exact preparation cost of a normalized one-qubit state padded with qubits
in the |0⟩ state is below π/2, it equals the cost of preparing the unpadded state. -/
theorem exact_oneQubit_padded_rigidity {h : ℕ} (w : State 1) (hw : energy w = 1)
    (hshort : prepCost (tensor w (zeroKet h)) < Real.pi/2) :
    prepCost (tensor w (zeroKet h)) = prepCost w := by
  have hreach := reachable_cost_nonempty (tensor w (zeroKet h))
    (by rw [energy_tensor,hw,show energy (zeroKet h) = 1 from energy_basis _,one_mul])
  have Hup := prepCost_tensor_le (reachable_cost_nonempty w hw)
    (reachable_cost_nonempty (zeroKet h) (energy_basis _))
  rw [zeroKet_prepCost,add_zero] at Hup
  refine le_antisymm Hup (le_csInf hreach ?_)
  have hsmall : prepCost w < Real.pi/2 := by
    obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt hreach hshort
    obtain ⟨c,hc,rfl⟩ := ha
    exact (prepCost_head_le_short_padded_circuit hw c hc ha').trans_lt ha'
  intro a ha
  obtain ⟨c,hc,rfl⟩ := ha
  by_cases H : circuitCost c < Real.pi/2
  · exact prepCost_head_le_short_padded_circuit hw c hc H
  · exact hsmall.le.trans (le_of_not_gt H)

end Vienna16
