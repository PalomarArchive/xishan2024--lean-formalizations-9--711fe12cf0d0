module

public import Vienna16.CopyRate
public import Vienna16.CostTransport

@[expose] public section
namespace Vienna16
open Filter Topology

/-- Apply the same circuit to each copy. The sum of angles scales exactly
with the number of copies, without any ancillas. -/
theorem exists_circuit_on_each_copy {m : ℕ} (c : Circuit m) (v : State m) (n : ℕ) :
    ∃ d : Circuit (n*m), run d (copies v n) = copies (run c v) n ∧
      circuitCost d = (n : ℝ)*circuitCost c := by
  induction n with
  | zero => exact ⟨[], by simp [run, copies], by simp [circuitCost]⟩
  | succ n ih =>
    obtain ⟨d, hd, hcost⟩ := ih
    let e : Circuit (n*m + m) := leftCircuit d ++ rightCircuit c
    have he : run e (tensor (copies v n) v) = tensor (copies (run c v) n) (run c v) := by
      dsimp only [e]
      rw [run_append, run_left_tensor, hd, run_right_tensor]
    have hc : circuitCost e = ((n + 1 : ℕ) : ℝ)*circuitCost c := by
      dsimp only [e]
      rw [circuitCost_append, circuitCost_left, circuitCost_right, hcost, Nat.cast_succ,
        add_mul, one_mul]
    have lift {a b : ℕ} (h : a = b) (e : Circuit a) (u : State a) (w : State a)
        (he : run e u = w) :
        ∃ f : Circuit b, run f (castState h u) = castState h w ∧ circuitCost f = circuitCost e := by
      subst b
      exact ⟨e, he, rfl⟩
    obtain ⟨f, hf, hfc⟩ := lift (Nat.succ_mul n m).symm e _ _ he
    exact ⟨f, hf, hfc.trans hc⟩

theorem abs_copyCost_run_sub_le {m : ℕ} (v : State m) (hv : energy v = 1)
    (c : Circuit m) (n : ℕ) :
      |prepCost (copies (run c v) n) - prepCost (copies v n)| ≤
        (n : ℝ) * circuitCost c := by
  obtain ⟨d, hd, hcost⟩ := exists_circuit_on_each_copy c v n
  have hn : energy (copies v n) = 1 := by rw [energy_copies, hv, one_pow]
  simpa only [hd, hcost] using prepCost_run_abs_diff d (copies v n) hn

theorem abs_stateCopyRate_run_sub_le {m : ℕ} (v : State m) (hv : energy v = 1)
    (c : Circuit m) :
    |stateCopyRate (run c v) - stateCopyRate v| ≤ circuitCost c := by
  have hw : energy (run c v) = 1 := by rw [energy_run, hv]
  have ht := ((state_copy_rate_limit (run c v) hw).1.sub (state_copy_rate_limit v hv).1).abs
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change |prepCost (copies (run c v) n) / (n : ℝ) - prepCost (copies v n) / (n : ℝ)| ≤ _
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← sub_div, abs_div, abs_of_pos hnr]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
  rw [mul_comm (circuitCost c) (n : ℝ)]
  exact abs_copyCost_run_sub_le v hv c n

end Vienna16

#print axioms Vienna16.exists_circuit_on_each_copy
#print axioms Vienna16.abs_stateCopyRate_run_sub_le

