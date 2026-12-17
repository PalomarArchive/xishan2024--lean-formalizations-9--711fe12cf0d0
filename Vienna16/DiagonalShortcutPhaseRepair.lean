module
public import Vienna16.DiagonalShortcutRepair
@[expose] public section
namespace Vienna16

theorem diagonal_seed_of_phase_polynomial_approximation {a B δ : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) (hd : 0 < δ) (phase : ℝ → ℂ) (phaseUnit : ∀ l, ‖phase l‖=1)
    (H : ∀ l : ℝ, 0 < l → l < δ → ∃ c : Circuit 2,
      circuitCost c ≤ 2*Real.sqrt 2*l^2-a*l^9 ∧
      ‖stateAsL2 (run c (zeroKet 2))-stateAsL2 (fun b => phase l *
        tensor (diagonalHead (l^2)) (diagonalHead (l^2)) b)‖ ≤ B*l^10) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ l : ℝ, 0 < l → l < δ' →
      prepCost (copies (diagonalHead (l^2)) 2) < 2*Real.sqrt 2*l^2 := by
  let K := Real.pi/2*Real.sqrt (2*(2:ℝ)^2)
  have hK : 0 < K := by dsimp [K]; positivity
  let δ' := min δ (a/(B*K+1))
  have hδ' : 0 < δ' := lt_min hd (div_pos ha (by positivity))
  refine ⟨δ',hδ',fun l hl hl' => ?_⟩
  obtain ⟨c,hc,he⟩ := H l hl (hl'.trans_le (min_le_left _ _))
  rw [prepCost_copies_two_eq]
  let v := tensor (diagonalHead (l^2)) (diagonalHead (l^2))
  let w : State 2 := fun b => phase l*v b
  have hRay : sameRay w v := ⟨phase l,phaseUnit l,fun _=>rfl⟩
  have henergy : energy w = 1 := by
    rw [show energy w = energy v from energy_multiply_phase v (phase l) (phaseUnit l),
      show energy v = 1 by simp [v,energy_tensor,norm_diagonalHead]]
  have hh := prepCost_le_approximate_pulse_length c henergy
  rw [prepCost_sameRay hRay] at hh
  have hsmall : l*(B*K+1) < a := (lt_div_iff₀ (show 0 < B*K+1 by positivity)).mp
    (hl'.trans_le (min_le_right _ _))
  have hdef : B*l^10*K < a*l^9 := by
    have hh' : l*(B*K) < a := by linarith
    have hprod := mul_lt_mul_of_pos_right hh' (show 0 < l^9 by positivity)
    nlinarith
  apply hh.trans_lt
  change circuitCost c + ‖_‖*K < _
  exact (add_le_add hc (mul_le_mul_of_nonneg_right he hK.le)).trans_lt (by linarith)

end Vienna16

