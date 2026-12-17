module

public import Vienna16.PauliDecoder
public import Vienna16.PulseLimit

@[expose] public section
namespace Vienna16

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Filter Topology

theorem norm_of_unitary_matrix {m : ℕ} (U : MatrixState m) (h : star U * U = 1) :
    ‖U‖ = 1 := by
  have hh := CStarRing.norm_star_mul_self (x := U)
  rw [h, norm_one] at hh
  nlinarith [norm_nonneg U]

theorem algebraic_unitary_pow {R : Type*} [Ring R] [StarRing R] (U : R)
    (h : star U * U = 1 ∧ U * star U = 1) (n : ℕ) :
    star (U ^ n) * U ^ n = 1 ∧ U ^ n * star (U ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, star_mul]
    constructor
    · rw [mul_assoc, ← mul_assoc (star (U ^ n)), ih.1, one_mul, h.1]
    · rw [mul_assoc, ← mul_assoc U, h.2, one_mul, ih.2]

noncomputable def scaledPauliBlock {m : ℕ} (h : PauliCoords m) (t : ℝ) : MatrixState m :=
  orderedPulseChart pauliGenerator (ContinuousLinearMap.proj (R := ℝ)) (pauliWords m)
    (fun i => h i * t)

theorem scaledPauliBlock_unitary {m : ℕ} (h : PauliCoords m) (t : ℝ) :
    star (scaledPauliBlock h t) * scaledPauliBlock h t = 1 ∧
      scaledPauliBlock h t * star (scaledPauliBlock h t) = 1 :=
  orderedPulseChart_unitary _ _ _ pauliGenerator_cube pauliGenerator_star _

theorem scaledPauliBlock_hasDerivAt {m : ℕ} (h : PauliCoords m) :
    HasDerivAt (scaledPauliBlock h) (∑ i, h i • pauliGenerator i) 0 := by
  rw [← Finset.toList_toFinset (s := (Finset.univ : Finset (PauliWord m)))]
  rw [List.sum_toFinset _ (Finset.nodup_toList _)]
  apply product_tangent_at_zero
  · simp
  · intro i
    have ht := (cubicRotation_hasDerivAt_zero (pauliGenerator i)).scomp_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).const_mul (h i)) (by simp)
    simpa [Function.comp_def] using ht

def repeatCircuit {m : ℕ} (n : ℕ) (c : Circuit m) : Circuit m :=
  (List.replicate n c).flatten

theorem run_repeatCircuit {m : ℕ} {c : Circuit m} {U : MatrixState m}
    (h : ∀ v, run c v = U *ᵥ v) (n : ℕ) (v : State m) :
    run (repeatCircuit n c) v = (U ^ n) *ᵥ v := by
  induction n generalizing v with
  | zero => simp [repeatCircuit, run]
  | succ n ih =>
    change run (c ++ repeatCircuit n c) v = _
    rw [run_append, ih, h, Matrix.mulVec_mulVec, pow_succ]

theorem circuitCost_repeatCircuit {m : ℕ} (c : Circuit m) (n : ℕ) :
    circuitCost (repeatCircuit n c) = (n : ℝ) * circuitCost c := by
  induction n with
  | zero => simp [repeatCircuit, circuitCost]
  | succ n ih =>
    change circuitCost (c ++ repeatCircuit n c) = _
    rw [circuitCost_append, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

noncomputable def scaledPauliCircuit {m : ℕ} (h : PauliCoords m) (t : ℝ) : Circuit m :=
  (pauliWords m).reverse.map (fun i => (i, h i * t))

theorem scaledPauliCircuit_run {m : ℕ} (h : PauliCoords m) (t : ℝ) (v : State m) :
    run (scaledPauliCircuit h t) v = scaledPauliBlock h t *ᵥ v :=
  (orderedPauliChart_mulVec _ _ _).symm

theorem scaledPauliCircuit_cost {m : ℕ} (h : PauliCoords m) (t : ℝ) :
    circuitCost (scaledPauliCircuit h t) = |t| * ∑ i, |h i| := by
  classical
  change (((pauliWords m).reverse.map (fun i => (i, h i * t))).map
      (fun g : Gate m => |g.2|)).sum = _
  simp only [List.map_map, Function.comp_def, abs_mul]
  rw [List.map_reverse, List.sum_reverse]
  have hn : (pauliWords m).Nodup := Finset.nodup_toList _
  rw [← List.sum_toFinset _ hn, show (pauliWords m).toFinset = Finset.univ from Finset.toList_toFinset _,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The paper's Pauli angle cost bound for cubic skew generators, including its
rank-two wedge. The repeated block is followed by an actual finite exact correction.
The arbitrary positive ε expresses the infimal cost without assuming attainment. -/
theorem exists_exact_cubicRotation_circuit {m : ℕ} (h : PauliCoords m)
    (A : MatrixState m) (hrep : ∑ i, h i • pauliGenerator i = A)
    (hA : A * A * A = -A) (hs : star A = -A) (θ ε : ℝ) (hε : 0 < ε) :
    ∃ c : Circuit m, circuitCost c < |θ| * (∑ i, |h i|) + ε ∧
      ∀ v, run c v = cubicRotation A θ *ᵥ v := by
  let target := cubicRotation A θ
  let approx (n : ℕ) := (scaledPauliBlock h (θ / n)) ^ n
  have htarget : star target * target = 1 ∧ target * star target = 1 :=
    cubicRotation_unitary A hA hs θ
  have hunit (n : ℕ) : star (approx n) * approx n = 1 ∧ approx n * star (approx n) = 1 :=
    algebraic_unitary_pow _ (scaledPauliBlock_unitary h _) n
  have ht : Tendsto approx atTop (𝓝 target) := by
    apply repeated_block_tendsto_cubicRotation _ _ _ hA
    · unfold scaledPauliBlock
      rw [show (fun i => h i * (0 : ℝ)) = 0 by funext i; simp, orderedPulseChart_zero]
    · simpa only [← hrep] using scaledPauliBlock_hasDerivAt h
    · intro t
      rw [norm_of_unitary_matrix _ (scaledPauliBlock_unitary h t).1]
    · intro t
      rw [norm_of_unitary_matrix _ (cubicRotation_unitary A hA hs t).1]
  let correction (n : ℕ) := target * star (approx n)
  have hc : Tendsto correction atTop (𝓝 1) := by
    have hmul := (tendsto_const_nhds : Tendsto (fun _ : ℕ => target) atTop (𝓝 target)).mul ht.star
    simpa only [htarget.2] using hmul
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (eventually_exists_small_exact_pauliCircuit m ε hε))
  let n := max N 1
  have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  have hnz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hl : star (correction n) * correction n = 1 := by
    dsimp [correction]
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (star target), htarget.1, one_mul, (hunit n).2]
  have hr : correction n * star (correction n) = 1 := by
    dsimp [correction]
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (approx n)), (hunit n).1, one_mul, htarget.2]
  obtain ⟨d, hd, hrun⟩ := hN n (le_max_left N 1) hl hr
  let c := repeatCircuit n (scaledPauliCircuit h (θ / n))
  have hcost : circuitCost c = |θ| * ∑ i, |h i| := by
    dsimp [c]
    rw [circuitCost_repeatCircuit, scaledPauliCircuit_cost, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
      ← mul_assoc, mul_div_cancel₀ _ hnz]
  refine ⟨c ++ d, ?_, fun v => ?_⟩
  · rw [circuitCost_append, hcost]
    linarith
  · rw [run_append, run_repeatCircuit (scaledPauliCircuit_run h _), hrun, Matrix.mulVec_mulVec]
    change (target * star (approx n) * approx n) *ᵥ v = target *ᵥ v
    rw [mul_assoc, (hunit n).1, mul_one]

end Vienna16

#print axioms Vienna16.exists_exact_cubicRotation_circuit

