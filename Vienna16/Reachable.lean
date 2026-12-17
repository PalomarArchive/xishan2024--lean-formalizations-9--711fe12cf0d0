module

public import Vienna16.Drain
public import Vienna16.Ray

@[expose] public section

open scoped BigOperators
namespace Vienna16

/-- Every normalized pure state is exactly reachable with the allowed Pauli pulses. -/
theorem exact_reachability {m : ℕ} (v : State m) (hv : energy v = 1) :
    ∃ c : Circuit m, run c (zeroKet m) = v := by
  classical
  let a : Bits m := fun _ => false
  obtain ⟨p, hp⟩ := exists_phase_correcting_circuit v
  have hreal : RealCoordinates (run p v) := fun b => by
    rw [hp b, Complex.ofReal_im]
  obtain ⟨d, hd⟩ := exists_drain_real (run p v) hreal
  let w := run d (run p v)
  have hw : energy w = 1 := by simp only [w, energy_run, hv]
  have hn : ‖w a‖ = 1 := by
    have hs : energy w = Complex.normSq (w a) := by
      unfold energy
      apply Finset.sum_eq_single a
      · intro b _ hb
        change Complex.normSq (run d (run p v) b) = 0
        rw [hd b hb, map_zero]
      · simp
    rw [hs, Complex.normSq_eq_norm_sq] at hw
    nlinarith [norm_nonneg (w a)]
  obtain ⟨q, hq⟩ := exists_phase_correcting_circuit w
  let c := p ++ d ++ q
  have hc : run c v = zeroKet m := by
    dsimp only [c]
    rw [run_append, run_append]
    change run q w = zeroKet m
    funext b
    rw [hq b]
    by_cases h : a = b
    · subst b
      simpa [zeroKet, basis, a] using (congrArg (fun x : ℝ => (x : ℂ)) hn)
    · have hb : w b = 0 := hd b (Ne.symm h)
      rw [hb, norm_zero, Complex.ofReal_zero]
      exact (ite_eq_right h).symm
  exact ⟨inverseCircuit c, by rw [← hc, inverseCircuit_run]⟩

theorem reachable_cost_nonempty {m : ℕ} (v : State m) (hv : energy v = 1) :
    (attainableCosts v).Nonempty := by
  obtain ⟨c, hc⟩ := exact_reachability v hv
  exact ⟨circuitCost c, c, ⟨1, norm_one, fun b => by simp [hc]⟩, rfl⟩

end Vienna16

#print axioms Vienna16.exact_reachability
#print axioms Vienna16.reachable_cost_nonempty
