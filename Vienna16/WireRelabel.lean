module

public import Vienna16.Regroup

@[expose] public section
namespace Vienna16

open scoped BigOperators

def relabelWord {m n : ℕ} (e : Fin m ≃ Fin n) (P : PauliWord m) : PauliWord n :=
  P ∘ e.symm

def relabelState {m n : ℕ} (e : Fin m ≃ Fin n) (v : State m) : State n :=
  fun b => v (b ∘ e)

def relabelCircuit {m n : ℕ} (e : Fin m ≃ Fin n) (c : Circuit m) : Circuit n :=
  c.map (fun g => (relabelWord e g.1,g.2))

theorem flipWord_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (P : PauliWord m) (b : Bits n) :
    flipWord (relabelWord e P) b ∘ e = flipWord P (b ∘ e) := by
  funext i
  simp [Function.comp_def, flipWord, relabelWord]

theorem wordPhase_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (P : PauliWord m) (b : Bits n) :
    wordPhase (relabelWord e P) b = wordPhase P (b ∘ e) := by
  unfold wordPhase relabelWord
  have h := Equiv.prod_comp e.symm (fun i => (P i).phase (b (e i)))
  simpa [Function.comp_def] using h

theorem pauli_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (P : PauliWord m) (v : State m) :
    pauli (relabelWord e P) (relabelState e v) = relabelState e (pauli P v) := by
  funext b
  simp [pauli, relabelState, wordPhase_relabel, flipWord_relabel]

theorem pulse_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (P : PauliWord m) (θ : ℝ) (v : State m) :
    pulse (relabelWord e P) θ (relabelState e v) = relabelState e (pulse P θ v) := by
  funext b
  unfold pulse
  rw [pauli_relabel]
  rfl

theorem run_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (c : Circuit m) (v : State m) :
    run (relabelCircuit e c) (relabelState e v) = relabelState e (run c v) := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change run (relabelCircuit e gs) (pulse (relabelWord e g.1) g.2 (relabelState e v)) = _
    rw [pulse_relabel, ih]
    rfl

theorem relabelCircuit_cost {m n : ℕ} (e : Fin m ≃ Fin n) (c : Circuit m) :
    circuitCost (relabelCircuit e c) = circuitCost c := by
  simp [circuitCost, relabelCircuit, List.map_map, Function.comp_def]

theorem relabelState_basis {m n : ℕ} (e : Fin m ≃ Fin n) (a : Bits m) :
    relabelState e (basis a) = basis (a ∘ e.symm) := by
  classical
  funext b
  have he : a = b ∘ e ↔ a ∘ e.symm = b := by
    constructor
    · intro h
      rw [h]
      funext i
      simp [Function.comp_def]
    · intro h
      rw [← h]
      funext i
      simp [Function.comp_def]
  simp [relabelState, basis, he]

theorem relabelState_zero {m n : ℕ} (e : Fin m ≃ Fin n) :
    relabelState e (zeroKet m) = zeroKet n :=
  relabelState_basis e _

theorem sameRay_relabel {m n : ℕ} (e : Fin m ≃ Fin n) {u v : State m} (h : sameRay u v) :
    sameRay (relabelState e u) (relabelState e v) := by
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨z,hz,fun b => hz' (b ∘ e)⟩

theorem prepCost_relabel_le {m n : ℕ} (e : Fin m ≃ Fin n) (v : State m)
    (hv : (attainableCosts v).Nonempty) : prepCost (relabelState e v) ≤ prepCost v := by
  apply le_csInf hv
  rintro a ⟨c,hc,rfl⟩
  rw [← relabelCircuit_cost e]
  apply prepCost_le
  rw [← relabelState_zero e, run_relabel]
  exact sameRay_relabel e hc

theorem prepCost_pad_le {m n : ℕ} (v : State m) (hv : energy v = 1) :
    prepCost (tensor v (zeroKet n)) ≤ prepCost v := by
  have hz : (attainableCosts (zeroKet n)).Nonempty := reachable_cost_nonempty _ (energy_basis _)
  simpa [zeroKet_prepCost] using prepCost_tensor_le (reachable_cost_nonempty v hv) hz

def interleaveWireEquiv (a h : ℕ) : Fin ((a+a)+(h+h)) ≃ Fin ((a+h)+(a+h)) :=
  finSumFinEquiv.symm.trans <|
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans <|
  (Equiv.sumSumSumComm (Fin a) (Fin a) (Fin h) (Fin h)).trans <|
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

theorem relabel_interleave_two {a h : ℕ} (v : State a) (w : State h) :
    relabelState (interleaveWireEquiv a h) (tensor (tensor v v) (tensor w w)) =
      tensor (tensor v w) (tensor v w) := by
  funext b
  simp only [relabelState, tensor, splitBits, Equiv.coe_fn_mk, Function.comp_apply]
  have hAdd (k : ℕ) (i : Fin k) :
      (finSumFinEquiv (m := k) (n := k)).symm (i.addNat k) = Sum.inr i := by
    rw [← Fin.natAdd_eq_addNat]
    exact finSumFinEquiv_symm_apply_natAdd i
  have hAA (i : Fin a) :
      interleaveWireEquiv a h (Fin.castAdd (h+h) (Fin.castAdd a i)) =
        Fin.castAdd (a+h) (Fin.castAdd h i) := by
    simp only [interleaveWireEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl]
    rfl
  have hAB (i : Fin a) :
      interleaveWireEquiv a h (Fin.castAdd (h+h) (Fin.natAdd a i)) =
        Fin.natAdd (a+h) (Fin.castAdd h i) := by
    simp [interleaveWireEquiv, Equiv.sumSumSumComm, hAdd]
  have hBA (i : Fin h) :
      interleaveWireEquiv a h (Fin.natAdd (a+a) (Fin.castAdd h i)) =
        Fin.castAdd (a+h) (Fin.natAdd a i) := by
    simp [interleaveWireEquiv, Equiv.sumSumSumComm]
  have hBB (i : Fin h) :
      interleaveWireEquiv a h (Fin.natAdd (a+a) (Fin.natAdd h i)) =
        Fin.natAdd (a+h) (Fin.natAdd a i) := by
    simp [interleaveWireEquiv, Equiv.sumSumSumComm, hAdd]
  simp only [hAA, hAB, hBA, hBB]
  ring

theorem copies_one_cast {m : ℕ} (v : State m) :
    castState (Nat.one_mul m) (copies v 1) = v := by
  funext b
  rw [copies, castState_castState, castState_apply, copies]
  simp only [tensor, splitBits, Equiv.coe_fn_mk, castState_apply]
  have hb (hh : 0*m+m=m) (j : Fin m) : Fin.cast hh (Fin.natAdd (0*m) j) = j := by
    apply Fin.ext
    simp
  have hz (p : Bits 0) : zeroKet 0 p = 1 := by
    have he : (fun _ : Fin 0 => false) = p := funext (fun i => Fin.elim0 i)
    simp [zeroKet,basis,he]
  simp only [hb,hz,one_mul]

theorem prepCost_copies_two_eq {m : ℕ} (v : State m) :
    prepCost (copies v 2) = prepCost (tensor v v) := by
  rw [show (2 : ℕ) = 1+1 by norm_num, copies_add_cast, prepCost_castState]
  have hh := congrArg (fun x => prepCost (tensor x x)) (copies_one_cast v)
  rw [castState_tensor, prepCost_castState] at hh
  exact hh

theorem prepCost_two_copies_pad_le {a h : ℕ} (v : State a) (hv : energy v = 1) :
    prepCost (copies (tensor v (zeroKet h)) 2) ≤ prepCost (copies v 2) := by
  rw [prepCost_copies_two_eq, prepCost_copies_two_eq, ← relabel_interleave_two, tensor_zeroKet]
  have hn : energy (tensor (tensor v v) (zeroKet (h+h))) = 1 := by
    rw [energy_tensor, energy_tensor, hv, one_mul, zeroKet, energy_basis, mul_one]
  exact (prepCost_relabel_le _ _ (reachable_cost_nonempty _ hn)).trans
    (prepCost_pad_le _ (by rw [energy_tensor, hv, one_mul]))

end Vienna16

#print axioms Vienna16.prepCost_relabel_le
#print axioms Vienna16.prepCost_two_copies_pad_le

