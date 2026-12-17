module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Vienna16

open scoped BigOperators

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev State (m : ℕ) := Bits m → ℂ

inductive Axis where
  | id | x | y | z
  deriving DecidableEq, Inhabited

def Axis.flip : Axis → Bool → Bool
  | .id, b => b
  | .x, b => !b
  | .y, b => !b
  | .z, b => b

theorem Axis.flip_flip (p : Axis) (b : Bool) : p.flip (p.flip b) = b := by
  cases p <;> cases b <;> rfl

noncomputable def Axis.phase : Axis → Bool → ℂ
  | .id, _ => 1
  | .x, _ => 1
  | .y, false => Complex.I
  | .y, true => -Complex.I
  | .z, false => 1
  | .z, true => -1

theorem complex_norm_one : ‖(1 : ℂ)‖ = 1 := by
  rw [← Complex.ofReal_one, Complex.norm_real]
  norm_num

theorem Axis.phase_norm (p : Axis) (b : Bool) : ‖p.phase b‖ = 1 := by
  cases p <;> cases b <;> simp [Axis.phase, Complex.norm_I, complex_norm_one]

theorem Axis.phase_pair (p : Axis) (b : Bool) :
    p.phase b * p.phase (p.flip b) = 1 := by
  cases p <;> cases b <;> simp [Axis.phase, Axis.flip, Complex.I_mul_I]

abbrev PauliWord (m : ℕ) := Fin m → Axis

def flipWord {m : ℕ} (P : PauliWord m) : Bits m ≃ Bits m where
  toFun b i := (P i).flip (b i)
  invFun b i := (P i).flip (b i)
  left_inv b := funext fun i => (P i).flip_flip (b i)
  right_inv b := funext fun i => (P i).flip_flip (b i)

theorem flipWord_twice {m : ℕ} (P : PauliWord m) (b : Bits m) :
    flipWord P (flipWord P b) = b :=
  (flipWord P).left_inv b

noncomputable def wordPhase {m : ℕ} (P : PauliWord m) (b : Bits m) : ℂ :=
  ∏ i, (P i).phase (b i)

theorem wordPhase_norm {m : ℕ} (P : PauliWord m) (b : Bits m) :
    ‖wordPhase P b‖ = 1 := by
  simp [wordPhase, Complex.norm_prod, Axis.phase_norm]

theorem wordPhase_pair {m : ℕ} (P : PauliWord m) (b : Bits m) :
    wordPhase P (flipWord P b) * wordPhase P b = 1 := by
  rw [wordPhase, wordPhase, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  change (P i).phase ((P i).flip (b i)) * (P i).phase (b i) = 1
  rw [mul_comm]
  exact (P i).phase_pair (b i)

/-- Coordinate action of a tensor product of Pauli matrices. -/
noncomputable def pauli {m : ℕ} (P : PauliWord m) (v : State m) : State m :=
  fun b => wordPhase P (flipWord P b) * v (flipWord P b)

theorem pauli_sq {m : ℕ} (P : PauliWord m) (v : State m) :
    pauli P (pauli P v) = v := by
  funext b
  simp only [pauli, flipWord_twice, ← mul_assoc, wordPhase_pair, one_mul]

/-- The Pauli gate exponential in cosine-sine form. -/
noncomputable def pulse {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) : State m :=
  fun b => (Real.cos θ : ℂ) * v b + Complex.I * (Real.sin θ : ℂ) * pauli P v b

abbrev Gate (m : ℕ) := PauliWord m × ℝ
abbrev Circuit (m : ℕ) := List (Gate m)

noncomputable def run {m : ℕ} : Circuit m → State m → State m
  | [], v => v
  | g :: gs, v => run gs (pulse g.1 g.2 v)

noncomputable def circuitCost {m : ℕ} (c : Circuit m) : ℝ :=
  (c.map fun g => |g.2|).sum

theorem run_append {m : ℕ} (c d : Circuit m) (v : State m) :
    run (c ++ d) v = run d (run c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih => simpa only [List.cons_append, run] using ih (pulse g.1 g.2 v)

theorem circuitCost_append {m : ℕ} (c d : Circuit m) :
    circuitCost (c ++ d) = circuitCost c + circuitCost d := by
  simp [circuitCost, List.sum_append]

theorem circuitCost_nonneg {m : ℕ} (c : Circuit m) : 0 ≤ circuitCost c := by
  induction c with
  | nil => simp [circuitCost]
  | cons g gs ih =>
    change 0 ≤ |g.2| + circuitCost gs
    exact add_nonneg (abs_nonneg _) ih

noncomputable def basis {m : ℕ} (a : Bits m) : State m :=
  fun b => if a = b then 1 else 0

noncomputable def zeroKet (m : ℕ) : State m := basis (fun _ => false)

def sameRay {m : ℕ} (u v : State m) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ b, u b = z * v b

def attainableCosts {m : ℕ} (v : State m) : Set ℝ :=
  {a | ∃ c : Circuit m, sameRay (run c (zeroKet m)) v ∧ a = circuitCost c}

noncomputable def prepCost {m : ℕ} (v : State m) : ℝ :=
  sInf (attainableCosts v)

theorem attainableCosts_bddBelow {m : ℕ} (v : State m) : BddBelow (attainableCosts v) := by
  refine ⟨0, ?_⟩
  rintro a ⟨c, _, rfl⟩
  exact circuitCost_nonneg c

theorem prepCost_le {m : ℕ} {v : State m} (c : Circuit m)
    (h : sameRay (run c (zeroKet m)) v) : prepCost v ≤ circuitCost c :=
  csInf_le (attainableCosts_bddBelow v) ⟨c, h, rfl⟩

theorem zeroKet_prepCost (m : ℕ) : prepCost (zeroKet m) = 0 := by
  have h0 : (0 : ℝ) ∈ attainableCosts (zeroKet m) := by
    exact ⟨[], ⟨1, complex_norm_one, fun b => by simp [run]⟩, rfl⟩
  apply le_antisymm (csInf_le (attainableCosts_bddBelow _) h0)
  apply le_csInf ⟨0, h0⟩
  rintro a ⟨c, _, rfl⟩
  exact circuitCost_nonneg c

end Vienna16
