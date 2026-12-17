module
public import Vienna16.Reachable

@[expose] public section
namespace Vienna16

theorem sameRay_run {m : ℕ} (c : Circuit m) {v w : State m}
    (h : sameRay v w) : sameRay (run c v) (run c w) := by
  obtain ⟨z, hz, hzw⟩ := h
  rw [show v = (fun b => z * w b) from funext hzw, run_scale]
  exact ⟨z, hz, fun _ => rfl⟩

/-- Appending a fixed circuit increases the infimal preparation cost
by at most the circuit cost, even when no optimal circuit exists. -/
theorem prepCost_run_le {m : ℕ} (c : Circuit m) (v : State m)
    (hv : (attainableCosts v).Nonempty) :
    prepCost (run c v) ≤ prepCost v + circuitCost c := by
  rw [← sub_le_iff_le_add]
  apply le_csInf hv
  intro x hx
  obtain ⟨d, hd, rfl⟩ := hx
  rw [sub_le_iff_le_add, ← circuitCost_append]
  apply prepCost_le
  rw [run_append]
  exact sameRay_run c hd

theorem prepCost_run_abs_diff {m : ℕ} (c : Circuit m) (v : State m)
    (hv : energy v = 1) :
    |prepCost (run c v) - prepCost v| ≤ circuitCost c := by
  rw [abs_le]
  have h₁ := prepCost_run_le c v (reachable_cost_nonempty v hv)
  have h₂ := prepCost_run_le (inverseCircuit c) (run c v)
    (reachable_cost_nonempty _ (by rw [energy_run, hv]))
  rw [inverseCircuit_run, inverseCircuit_cost] at h₂
  constructor <;> linarith

#print axioms Vienna16.prepCost_run_abs_diff
end Vienna16
