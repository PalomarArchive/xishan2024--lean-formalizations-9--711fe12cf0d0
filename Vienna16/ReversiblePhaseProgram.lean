module
public import Vienna16.Control
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
@[expose] public section
namespace Vienna16

def controlledFlip {m : ℕ} (l : Controls m) (i : Fin m) (b : Bits m) : Bits m :=
  if controlsMatch l b then Function.update b i (!b i) else b

noncomputable def conditionalPhase {m : ℕ} (l : Controls m) (t : ℝ) : Circuit m :=
  controlledCircuit l (identityWord m) t

theorem conditionalPhase_apply {m : ℕ} (l : Controls m) (hn : (l.map Prod.fst).Nodup)
    (t : ℝ) (v : State m) (b : Bits m) :
    run (conditionalPhase l t) v b =
      if controlsMatch l b then Complex.exp ((t:ℂ)*Complex.I)*v b else v b := by
  unfold conditionalPhase
  rw [controlledCircuit_apply _ hn _ (fun _ _ => rfl)]
  split
  · simp only [pulse,pauli_identityWord,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  · rfl

theorem conditionalPhase_cost {m : ℕ} (l : Controls m) (t : ℝ) :
    circuitCost (conditionalPhase l t) = |t| :=
  controlledCircuit_cost _ _ _

noncomputable def controlledFlipCircuit {m : ℕ} (l : Controls m) (i : Fin m) : Circuit m :=
  controlledCircuit l (singleSite i Axis.x) (Real.pi/2) ++ conditionalPhase l (-(Real.pi/2))

theorem pauli_singleSite_x_apply {m : ℕ} (i : Fin m) (v : State m) (b : Bits m) :
    pauli (singleSite i Axis.x) v b = v (Function.update b i (!b i)) := by
  have hf : flipWord (singleSite i Axis.x) b = Function.update b i (!b i) := by
    funext j
    by_cases h : j = i
    · subst j; simp [flipWord,singleSite,Axis.flip]
    · simp [flipWord,singleSite,Axis.flip,Function.update_of_ne h]
  have hh (q : Bits m) : wordPhase (singleSite i Axis.x) q = 1 := by
    unfold wordPhase
    apply Finset.prod_eq_one
    intro j _
    by_cases h : j = i
    · subst j; simp [singleSite,Axis.phase]
    · simp [singleSite,Function.update_of_ne h,Axis.phase]
  rw [pauli,hf,hh,one_mul]

theorem controlledFlipCircuit_apply {m : ℕ} (l : Controls m) (hn : (l.map Prod.fst).Nodup)
    (i : Fin m) (hi : i ∉ l.map Prod.fst) (v : State m) (b : Bits m) :
    run (controlledFlipCircuit l i) v b = v (controlledFlip l i b) := by
  unfold controlledFlipCircuit controlledFlip
  rw [run_append,conditionalPhase_apply _ hn,controlledCircuit_apply _ hn]
  · split
    · simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,Real.cos_pi_div_two,Complex.ofReal_zero,
        Real.sin_neg, Real.sin_pi_div_two,Complex.ofReal_one,zero_add, mul_one,pulse,
        zero_mul,pauli_singleSite_x_apply]
      rw [Complex.ofReal_neg, Complex.ofReal_one]
      linear_combination -(v (Function.update b i (!b i))) * (Complex.I_mul_I)
    · rfl
  · intro p hp
    have hh : p.1 ≠ i := by intro he; exact hi (List.mem_map.mpr ⟨p,hp,he⟩)
    simp [singleSite,Function.update_of_ne hh]

theorem controlledFlipCircuit_cost {m : ℕ} (l : Controls m) (i : Fin m) :
    circuitCost (controlledFlipCircuit l i) = Real.pi := by
  rw [controlledFlipCircuit,circuitCost_append,controlledCircuit_cost,conditionalPhase_cost,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
  ring

theorem controlledFlip_does_not_change_controls {m : ℕ} (l : Controls m) (i : Fin m)
    (hi : i ∉ l.map Prod.fst) (b : Bits m) :
    controlsMatch l (controlledFlip l i b) = controlsMatch l b := by
  apply controlsMatch_congr
  intro p hp
  have hne : p.1 ≠ i := by intro h; exact hi (List.mem_map.mpr ⟨p,hp,h⟩)
  unfold controlledFlip
  split
  · rw [Function.update_of_ne hne]
  · rfl

theorem controlledFlip_involutive {m : ℕ} (l : Controls m) (i : Fin m)
    (hi : i ∉ l.map Prod.fst) : Function.Involutive (controlledFlip l i) := by
  intro b
  have hm := controlledFlip_does_not_change_controls l i hi b
  unfold controlledFlip at hm ⊢
  rw [hm]
  cases h : controlsMatch l b <;> simp

abbrev FlipInstr (m : ℕ) := Controls m × Fin m

noncomputable def flipProgramCircuit {m : ℕ} : List (FlipInstr m) → Circuit m
  | [] => []
  | i::is => controlledFlipCircuit i.1 i.2 ++ flipProgramCircuit is

def evalFlipProgram {m : ℕ} : List (FlipInstr m) → Bits m → Bits m
  | [], b => b
  | i::is, b => controlledFlip i.1 i.2 (evalFlipProgram is b)

theorem flipProgramCircuit_apply {m : ℕ} (l : List (FlipInstr m))
    (h : ∀ p ∈ l, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst)
    (v : State m) (b : Bits m) :
    run (flipProgramCircuit l) v b = v (evalFlipProgram l b) := by
  induction l generalizing v b with
  | nil => rfl
  | cons i is ih =>
    have hh := h i (by simp)
    rw [flipProgramCircuit,run_append,ih (fun p hp => h p (by simp [hp])),
      controlledFlipCircuit_apply _ hh.1 _ hh.2,evalFlipProgram]

theorem flipProgramCircuit_cost {m : ℕ} (l : List (FlipInstr m)) :
    circuitCost (flipProgramCircuit l) = l.length*Real.pi := by
  induction l with
  | nil => simp [flipProgramCircuit,circuitCost]
  | cons g gs ih =>
    rw [flipProgramCircuit,circuitCost_append,controlledFlipCircuit_cost,ih,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    ring

theorem evalFlipProgram_append {m : ℕ} (p q : List (FlipInstr m)) (b : Bits m) :
    evalFlipProgram (p++q) b = evalFlipProgram p (evalFlipProgram q b) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [evalFlipProgram,ih]

theorem evalFlipProgram_reverse_cancel {m : ℕ} (p : List (FlipInstr m))
    (h : ∀ i ∈ p, i.2 ∉ i.1.map Prod.fst) (b : Bits m) :
    evalFlipProgram p (evalFlipProgram p.reverse b) = b := by
  induction p generalizing b with
  | nil => rfl
  | cons i p ih =>
    simp only [List.reverse_cons,evalFlipProgram_append,evalFlipProgram]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), controlledFlip_involutive _ _ (h i (by simp))]

noncomputable def runConditionalPhases {m : ℕ} : List (Controls m × ℝ) → Circuit m
  | [] => []
  | (l,t)::ls => conditionalPhase l t ++ runConditionalPhases ls

noncomputable def accumulateConditionalPhases {m : ℕ} (l : List (Controls m × ℝ))
    (b : Bits m) : ℝ :=
  (l.map (fun p => if controlsMatch p.1 b then p.2 else 0)).sum

theorem runConditionalPhases_apply {m : ℕ} (l : List (Controls m × ℝ))
    (h : ∀ p ∈ l, (p.1.map Prod.fst).Nodup) (v : State m) (b : Bits m) :
    run (runConditionalPhases l) v b =
      Complex.exp (((accumulateConditionalPhases l b : ℝ):ℂ)*Complex.I)*v b := by
  induction l generalizing v with
  | nil => simp [runConditionalPhases,accumulateConditionalPhases,run]
  | cons i is ih =>
    rcases i with ⟨p,t⟩
    rw [runConditionalPhases,run_append,ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),
      conditionalPhase_apply _ (h (p,t) (by simp))]
    unfold accumulateConditionalPhases
    by_cases hh : controlsMatch p b = true
    · simp only [List.map_cons,List.sum_cons,hh,ite_true,Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    · simp only [List.map_cons,List.sum_cons,hh,Bool.false_eq_true,ite_false,zero_add]

theorem runConditionalPhases_cost {m : ℕ} (l : List (Controls m × ℝ)) :
    circuitCost (runConditionalPhases l) = (l.map (fun p => |p.2|)).sum := by
  induction l with
  | nil => simp [runConditionalPhases,circuitCost]
  | cons p ps ih =>
    rcases p with ⟨l,t⟩
    rw [runConditionalPhases,circuitCost_append,conditionalPhase_cost,ih]
    rfl

/-- Compute Boolean records, apply phases to selected records, then reverse the
record computation. The resulting diagonal phase is evaluated on the original
input after the forward record computation; every scratch bit is unchanged. -/
theorem compute_phase_uncompute {m : ℕ} (p : List (FlipInstr m)) (l : List (Controls m × ℝ))
    (hp : ∀ i ∈ p, (i.1.map Prod.fst).Nodup ∧ i.2 ∉ i.1.map Prod.fst)
    (hl : ∀ i ∈ l, (i.1.map Prod.fst).Nodup) (v : State m) (b : Bits m) :
    run (flipProgramCircuit p ++ runConditionalPhases l ++ flipProgramCircuit p.reverse) v b =
      Complex.exp (((accumulateConditionalPhases l (evalFlipProgram p.reverse b) : ℝ):ℂ)*Complex.I)*v b := by
  rw [run_append,flipProgramCircuit_apply _
    (fun i hi => hp i (List.mem_reverse.mp hi)), run_append,runConditionalPhases_apply _ hl,
    flipProgramCircuit_apply _ hp, evalFlipProgram_reverse_cancel _ (fun i hi => (hp i hi).2)]

theorem compute_phase_uncompute_cost {m : ℕ} (p : List (FlipInstr m)) (l : List (Controls m × ℝ)) :
    circuitCost (flipProgramCircuit p ++ runConditionalPhases l ++ flipProgramCircuit p.reverse) =
      2*p.length*Real.pi+(l.map (fun i => |i.2|)).sum := by
  rw [circuitCost_append,circuitCost_append,flipProgramCircuit_cost,flipProgramCircuit_cost,runConditionalPhases_cost,List.length_reverse]
  ring

end Vienna16


