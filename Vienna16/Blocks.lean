module

public import Vienna16.Tensor
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Vienna16

def leftWord {m n : ℕ} (P : PauliWord m) : PauliWord (m + n) :=
  Fin.addCases P (fun _ => Axis.id)

def rightWord {m n : ℕ} (P : PauliWord n) : PauliWord (m + n) :=
  Fin.addCases (fun _ => Axis.id) P

theorem pauli_left_tensor {m n : ℕ} (P : PauliWord m) (v : State m) (w : State n) :
    pauli (leftWord P) (tensor v w) = tensor (pauli P v) w := by
  funext b
  simp [pauli, tensor, wordPhase, splitBits, flipWord, leftWord, Axis.phase, Axis.flip,
    Fin.prod_univ_add, mul_assoc]

theorem pauli_right_tensor {m n : ℕ} (P : PauliWord n) (v : State m) (w : State n) :
    pauli (rightWord P) (tensor v w) = tensor v (pauli P w) := by
  funext b
  simp [pauli, tensor, wordPhase, splitBits, flipWord, rightWord, Axis.phase, Axis.flip,
    Fin.prod_univ_add]
  ring

theorem pulse_left_tensor {m n : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) (w : State n) :
    pulse (leftWord P) θ (tensor v w) = tensor (pulse P θ v) w := by
  funext b
  unfold pulse
  rw [pauli_left_tensor]
  simp only [tensor]
  ring

theorem pulse_right_tensor {m n : ℕ} (P : PauliWord n) (θ : ℝ) (v : State m) (w : State n) :
    pulse (rightWord P) θ (tensor v w) = tensor v (pulse P θ w) := by
  funext b
  unfold pulse
  rw [pauli_right_tensor]
  simp only [tensor]
  ring

def leftCircuit {m n : ℕ} (c : Circuit m) : Circuit (m + n) :=
  c.map fun g => (leftWord g.1, g.2)

def rightCircuit {m n : ℕ} (c : Circuit n) : Circuit (m + n) :=
  c.map fun g => (rightWord g.1, g.2)

theorem run_left_tensor {m n : ℕ} (c : Circuit m) (v : State m) (w : State n) :
    run (leftCircuit c) (tensor v w) = tensor (run c v) w := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change run (leftCircuit gs) (pulse (leftWord g.1) g.2 (tensor v w)) = _
    rw [pulse_left_tensor, ih]
    rfl

theorem run_right_tensor {m n : ℕ} (c : Circuit n) (v : State m) (w : State n) :
    run (rightCircuit c) (tensor v w) = tensor v (run c w) := by
  induction c generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change run (rightCircuit gs) (pulse (rightWord g.1) g.2 (tensor v w)) = _
    rw [pulse_right_tensor, ih]
    rfl

@[simp] theorem circuitCost_left {m n : ℕ} (c : Circuit m) :
    circuitCost (leftCircuit (n := n) c) = circuitCost c := by
  simp [leftCircuit, circuitCost, List.map_map, Function.comp_def]

@[simp] theorem circuitCost_right {m n : ℕ} (c : Circuit n) :
    circuitCost (rightCircuit (m := m) c) = circuitCost c := by
  simp [rightCircuit, circuitCost, List.map_map, Function.comp_def]


theorem sameRay_tensor {m n : ℕ} {v v' : State m} {w w' : State n}
    (hv : sameRay v v') (hw : sameRay w w') :
    sameRay (tensor v w) (tensor v' w') := by
  obtain ⟨a, ha, hva⟩ := hv
  obtain ⟨b, hb, hwb⟩ := hw
  refine ⟨a * b, by rw [Complex.norm_mul, ha, hb, one_mul], ?_⟩
  intro x
  simp only [tensor, hva, hwb]
  ring

theorem tensor_basis {m n : ℕ} (a : Bits m) (b : Bits n) :
    tensor (basis a) (basis b) = basis ((splitBits m n).symm (a, b)) := by
  classical
  funext x
  have heq : (splitBits m n).symm (a, b) = x ↔ (a, b) = splitBits m n x :=
    Equiv.symm_apply_eq (splitBits m n)
  simp only [tensor, basis, heq, Prod.ext_iff]
  by_cases ha : a = (splitBits m n x).1 <;>
    by_cases hb : b = (splitBits m n x).2 <;> simp [ha, hb]

@[simp] theorem tensor_zeroKet (m n : ℕ) :
    tensor (zeroKet m) (zeroKet n) = zeroKet (m + n) := by
  rw [zeroKet, zeroKet, tensor_basis, zeroKet]
  congr 1
  apply (splitBits m n).injective
  simp [splitBits]

theorem tensor_exactCost {m n : ℕ} {v : State m} {w : State n}
    {a b : ℝ} (ha : a ∈ attainableCosts v) (hb : b ∈ attainableCosts w) :
    a + b ∈ attainableCosts (tensor v w) := by
  obtain ⟨c, hc, rfl⟩ := ha
  obtain ⟨d, hd, rfl⟩ := hb
  refine ⟨leftCircuit c ++ rightCircuit d, ?_, ?_⟩
  · rw [run_append, ← tensor_zeroKet, run_left_tensor, run_right_tensor]
    exact sameRay_tensor hc hd
  · simp [circuitCost_append]

theorem prepCost_tensor_le {m n : ℕ} {v : State m} {w : State n}
    (hv : (attainableCosts v).Nonempty) (hw : (attainableCosts w).Nonempty) :
    prepCost (tensor v w) ≤ prepCost v + prepCost w := by
  by_contra! h
  let e := (prepCost (tensor v w) - (prepCost v + prepCost w)) / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hvlt : sInf (attainableCosts v) < prepCost v + e := lt_add_of_pos_right _ he
  have hwlt : sInf (attainableCosts w) < prepCost w + e := lt_add_of_pos_right _ he
  obtain ⟨a, ha, halt⟩ := exists_lt_of_csInf_lt hv hvlt
  obtain ⟨b, hb, hblt⟩ := exists_lt_of_csInf_lt hw hwlt
  have hc := csInf_le (attainableCosts_bddBelow (tensor v w)) (tensor_exactCost ha hb)
  change prepCost (tensor v w) ≤ a + b at hc
  dsimp [e] at halt hblt
  linarith

end Vienna16
