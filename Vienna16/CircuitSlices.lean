module
public import Vienna16.Pulse
@[expose] public section
namespace Vienna16

theorem run_zero_cost {m : ℕ} (c : Circuit m) (hc : circuitCost c = 0) :
    ∀ v, run c v = v := by
  induction c with
  | nil => simp [run]
  | cons g gs ih =>
    change |g.2| + circuitCost gs = 0 at hc
    have hg : |g.2| = 0 := by linarith [abs_nonneg g.2, circuitCost_nonneg gs]
    have hs : circuitCost gs = 0 := by linarith
    intro v
    simp [run, abs_eq_zero.mp hg, ih hs]

theorem exists_split_circuit_at_cost {m : ℕ} (c : Circuit m) (t : ℝ)
    (ht : 0 ≤ t) (hc : t ≤ circuitCost c) :
    ∃ a b : Circuit m, circuitCost a = t ∧ circuitCost b = circuitCost c - t ∧
      ∀ v, run (a ++ b) v = run c v := by
  induction c generalizing t with
  | nil =>
      have hz : t = 0 := le_antisymm (by simpa [circuitCost] using hc) ht
      subst t
      exact ⟨[], [], by simp [circuitCost], by simp [circuitCost], by simp⟩
  | cons g gs ih =>
      by_cases h : t ≤ |g.2|
      · rcases g with ⟨P, θ⟩
        change t ≤ |θ| at h
        let a : ℝ := if 0 ≤ θ then t else -t
        let b : ℝ := θ - a
        have ha : |a| = t := by
          dsimp [a]
          split <;> simp [abs_of_nonneg ht]
        have hb : |b| = |θ|-t := by
          by_cases hθ : 0 ≤ θ
          · simp only [b,a,ite_eq_left hθ,abs_of_nonneg hθ] at *
            exact abs_of_nonneg (sub_nonneg.mpr h)
          · simp only [b,a,ite_eq_right hθ,abs_of_nonpos (not_le.mp hθ).le] at *
            rw [abs_of_nonpos (by linarith)]
            ring
        refine ⟨[(P,a)], (P,b)::gs, ?_, ?_, ?_⟩
        · simp [circuitCost,ha]
        · change |b|+circuitCost gs = (|θ|+circuitCost gs)-t
          linarith
        · intro v
          change run gs (pulse P b (pulse P a v)) = run gs (pulse P θ v)
          rw [pulse_add_angles, show b+a = θ by dsimp [b]; ring]
      · have hle : |g.2| ≤ t := (not_le.mp h).le
        change t ≤ |g.2|+circuitCost gs at hc
        obtain ⟨a,b,ha,hb,hrun⟩ := ih (t-|g.2|) (by linarith) (by linarith)
        refine ⟨g::a,b,?_ ,?_, ?_⟩
        · change |g.2|+circuitCost a = t
          linarith
        · change circuitCost b = (|g.2|+circuitCost gs)-t
          linarith
        · intro v
          exact hrun (pulse g.1 g.2 v)

/-- Any circuit of cost at most Kδ can be split into K chunks of cost ≤δ;
the concatenation acts exactly like the given circuit. -/
theorem exists_equal_budget_slices {m : ℕ} (c : Circuit m) (K : ℕ) (δ : ℝ)
    (hd : 0 ≤ δ) (hc : circuitCost c ≤ K*δ) :
    ∃ chunks : List (Circuit m), chunks.length = K ∧
      (∀ a ∈ chunks, circuitCost a ≤ δ) ∧ ∀ v, run chunks.flatten v = run c v := by
  induction K generalizing c with
  | zero =>
      have hz : circuitCost c = 0 := le_antisymm (by simpa using hc) (circuitCost_nonneg c)
      exact ⟨[], rfl, by simp, fun v => (run_zero_cost c hz v).symm⟩
  | succ K ih =>
      by_cases hs : circuitCost c ≤ δ
      · refine ⟨c :: List.replicate K [], by simp, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hs
          · obtain rfl := List.eq_of_mem_replicate ha
            simpa [circuitCost] using hd
        · intro v
          simp
      · obtain ⟨a,b,ha,hb,hrun⟩ := exists_split_circuit_at_cost c δ hd (not_le.mp hs).le
        obtain ⟨chunks,hK,hbd,hR⟩ := ih b (by rw [hb]; push_cast at hc; linarith)
        refine ⟨a::chunks,by simp [hK], ?_, ?_⟩
        · intro d hb
          rcases List.mem_cons.mp hb with rfl | h
          · exact ha.le
          · exact hbd d h
        · intro v
          rw [List.flatten_cons, run_append, hR, ← run_append, hrun]

end Vienna16
#print axioms Vienna16.exists_equal_budget_slices

