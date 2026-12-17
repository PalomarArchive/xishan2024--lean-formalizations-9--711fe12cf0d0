module

public import Vienna16.Pulse

@[expose] public section

namespace Vienna16

open scoped BigOperators

def zAt {m : ℕ} (P : PauliWord m) (i : Fin m) : PauliWord m :=
  Function.update P i Axis.z

def zSign (b : Bool) : ℝ := if b then -1 else 1

theorem flipWord_zAt {m : ℕ} (P : PauliWord m) (i : Fin m)
    (hi : P i = Axis.id) (b : Bits m) :
    flipWord (zAt P i) b = flipWord P b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipWord, zAt, hi, Axis.flip]
  · simp [flipWord, zAt, Function.update_of_ne h]

theorem wordPhase_zAt {m : ℕ} (P : PauliWord m) (i : Fin m)
    (hi : P i = Axis.id) (b : Bits m) :
    wordPhase (zAt P i) b = (zSign (b i) : ℂ) * wordPhase P b := by
  classical
  unfold wordPhase
  calc
    ∏ j, (zAt P i j).phase (b j) =
        ∏ j, (if j = i then (zSign (b i) : ℂ) else 1) * (P j).phase (b j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        cases hb : b i <;> simp [zAt, hi, zSign, Axis.phase]
      · simp [h, zAt]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      congr 1
      simp

theorem pulse_zAt_apply {m : ℕ} (P : PauliWord m) (i : Fin m)
    (hi : P i = Axis.id) (t : ℝ) (v : State m) (b : Bits m) :
    pulse (zAt P i) t v b = pulse P (zSign (b i) * t) v b := by
  have hf : flipWord P b i = b i := by simp [flipWord, hi, Axis.flip]
  have hp : pauli (zAt P i) v b = (zSign (b i) : ℂ) * pauli P v b := by
    simp only [pauli, flipWord_zAt P i hi, wordPhase_zAt P i hi, hf, mul_assoc]
  cases hb : b i <;> simp [pulse, hp, hb, zSign, Real.cos_neg, Real.sin_neg]

abbrev Controls (m : ℕ) := List (Fin m × Bool)

def controlsMatch {m : ℕ} (l : Controls m) (b : Bits m) : Bool :=
  l.all fun p => b p.1 == p.2

@[simp] theorem controlsMatch_cons {m : ℕ} (p : Fin m × Bool) (l : Controls m)
    (b : Bits m) : controlsMatch (p :: l) b = ((b p.1 == p.2) && controlsMatch l b) := rfl

theorem controlsMatch_congr {m : ℕ} (l : Controls m) {a b : Bits m}
    (h : ∀ p ∈ l, a p.1 = b p.1) : controlsMatch l a = controlsMatch l b := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [controlsMatch_cons]
    rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]

/-- Expand the controlled pulse into signed halves on Pauli words. -/
noncomputable def controlledCircuit {m : ℕ} (l : Controls m) (P : PauliWord m) (t : ℝ) :
    Circuit m :=
  match l with
  | [] => [(P,t)]
  | (i,s)::l =>
    controlledCircuit l P (t/2) ++ controlledCircuit l (zAt P i) (zSign s * (t/2))

theorem controlledCircuit_apply {m : ℕ} (l : Controls m)
    (hn : (l.map Prod.fst).Nodup) (P : PauliWord m)
    (hP : ∀ p ∈ l, P p.1 = Axis.id) (t : ℝ) (v : State m) (b : Bits m) :
    run (controlledCircuit l P t) v b =
      if controlsMatch l b then pulse P t v b else v b := by
  induction l generalizing P t v b with
  | nil => simp [controlledCircuit, controlsMatch, run]
  | cons p l ih =>
    obtain ⟨i,s⟩ := p
    rw [List.map_cons, List.nodup_cons] at hn
    have hi : P i = Axis.id := hP (i,s) (by simp)
    have hPt : ∀ p ∈ l, P p.1 = Axis.id := fun p hp => hP p (by simp [hp])
    have hPz : ∀ p ∈ l, zAt P i p.1 = Axis.id := by
      intro p hp
      have hne : p.1 ≠ i := by
        intro h
        exact hn.1 (List.mem_map.mpr ⟨p, hp, h⟩)
      simp [zAt, Function.update_of_ne hne, hPt p hp]
    have hm : controlsMatch l (flipWord P b) = controlsMatch l b := by
      apply controlsMatch_congr
      intro p hp
      simp [flipWord, hPt p hp, Axis.flip]
    rw [controlledCircuit, run_append, ih hn.2 _ hPz]
    cases hl : controlsMatch l b with
    | false =>
      simp [hl, ih hn.2 _ hPt]
    | true =>
      rw [pulse_zAt_apply P i hi]
      have h1 := ih hn.2 P hPt (t/2) v b
      have h2 := ih hn.2 P hPt (t/2) v (flipWord P b)
      simp only [hl, ite_true] at h1
      simp only [hm, hl, ite_true] at h2
      have hloc : pulse P (zSign (b i) * (zSign s * (t/2)))
          (run (controlledCircuit l P (t/2)) v) b =
          pulse P (zSign (b i) * (zSign s * (t/2))) (pulse P (t/2) v) b := by
        simp only [pulse, pauli, h1, h2]
      rw [hloc, pulse_add_angles]
      cases hb : b i <;> cases s <;>
        simp [hl, hb, zSign, pulse_zero,
          show t / 2 + t / 2 = t by ring]




/-- The expansion uses the sum of absolute pulse angles \(|t|\), with
arbitrary tensor-product Pauli words allowed as in the paper. -/
theorem controlledCircuit_cost {m : ℕ} (l : Controls m) (P : PauliWord m) (t : ℝ) :
    circuitCost (controlledCircuit l P t) = |t| := by
  induction l generalizing P t with
  | nil => simp [controlledCircuit, circuitCost]
  | cons p l ih =>
    obtain ⟨i,s⟩ := p
    rw [controlledCircuit, circuitCost_append, ih, ih]
    cases s <;> simp [zSign, abs_div]

def singleSite {m : ℕ} (i : Fin m) (p : Axis) : PauliWord m :=
  Function.update (fun _ => Axis.id) i p

noncomputable def pairControls {m : ℕ} (i : Fin m) (a : Bits m) : Controls m :=
  ((Finset.univ.erase i).toList).map fun j => (j,a j)

theorem pairControls_nodup {m : ℕ} (i : Fin m) (a : Bits m) :
    ((pairControls i a).map Prod.fst).Nodup := by
  simp [pairControls, List.map_map, Function.comp_def, Finset.nodup_toList]

theorem pairControls_pauli {m : ℕ} (i : Fin m) (a : Bits m) (p : Axis)
    (q : Fin m × Bool) (hq : q ∈ pairControls i a) : singleSite i p q.1 = Axis.id := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hj' : j ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
  simp [singleSite, Function.update_of_ne hj']

theorem controlsMatch_pairControls {m : ℕ} (i : Fin m) (a b : Bits m) :
    controlsMatch (pairControls i a) b = true ↔ ∀ j, j ≠ i → b j = a j := by
  simp only [controlsMatch, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h j hj
    apply h (j,a j)
    exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩), rfl⟩
  · intro h q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact h j (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1

/-- An actual circuit applying a single-site pulse only on the
two-dimensional coordinate plane specified by all other bits. -/
theorem pairPulse_exact {m : ℕ} (i : Fin m) (a : Bits m) (p : Axis)
    (t : ℝ) (v : State m) (b : Bits m) :
    run (controlledCircuit (pairControls i a) (singleSite i p) t) v b =
      if ∀ j, j ≠ i → b j = a j then pulse (singleSite i p) t v b else v b := by
  classical
  rw [controlledCircuit_apply _ (pairControls_nodup i a) _
    (pairControls_pauli i a p)]
  by_cases h : ∀ j, j ≠ i → b j = a j
  · rw [ite_eq_left ((controlsMatch_pairControls i a b).2 h), ite_eq_left h]
  · have hf : ¬ (controlsMatch (pairControls i a) b = true) :=
      fun hh => h ((controlsMatch_pairControls i a b).1 hh)
    rw [ite_eq_right hf, ite_eq_right h]


theorem flipWord_singleSite_x_y {m : ℕ} (i : Fin m) (b : Bits m) :
    flipWord (singleSite i Axis.y) b = Function.update b i (!(b i)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flipWord, singleSite, Axis.flip]
  · simp [flipWord, singleSite, Axis.flip, Function.update_of_ne h]

theorem wordPhase_singleSite_y {m : ℕ} (i : Fin m) (b : Bits m) :
    wordPhase (singleSite i Axis.y) b = Axis.y.phase (b i) := by
  classical
  unfold wordPhase
  rw [Finset.prod_eq_single i]
  · simp [singleSite]
  · intro j _ h
    simp [singleSite, Function.update_of_ne h, Axis.phase]
  · simp

/-- On its supported planes a Y pulse is a real two-coordinate rotation. -/
theorem pulse_singleSite_y_apply {m : ℕ} (i : Fin m) (t : ℝ) (v : State m)
    (b : Bits m) :
    pulse (singleSite i Axis.y) t v b =
      (Real.cos t : ℂ) * v b +
      (zSign (b i) : ℂ) * (Real.sin t : ℂ) * v (Function.update b i (!(b i))) := by
  unfold pulse pauli
  rw [wordPhase_singleSite_y, flipWord_singleSite_x_y]
  have hs (x y : ℂ) : Complex.I * x * Complex.I * y = -(x * y) := by
    calc
      _ = (Complex.I * Complex.I) * (x * y) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
  cases b i <;> simp [Axis.phase, zSign, ← mul_assoc, hs]




def identityWord (m : ℕ) : PauliWord m := fun _ => Axis.id

@[simp] theorem pauli_identityWord {m : ℕ} (v : State m) :
    pauli (identityWord m) v = v := by
  have hf (b : Bits m) : flipWord (identityWord m) b = b := by rfl
  funext b
  simp [pauli, hf, wordPhase, identityWord, Axis.phase]

noncomputable def fullControls {m : ℕ} (a : Bits m) : Controls m :=
  ((Finset.univ : Finset (Fin m)).toList).map fun j => (j,a j)

theorem fullControls_nodup {m : ℕ} (a : Bits m) :
    ((fullControls a).map Prod.fst).Nodup := by
  simp [fullControls, List.map_map, Function.comp_def, Finset.nodup_toList]

theorem controlsMatch_fullControls {m : ℕ} (a b : Bits m) :
    controlsMatch (fullControls a) b = true ↔ b = a := by
  simp only [controlsMatch, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    funext j
    exact h (j,a j) (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
  · rintro rfl q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    rfl

/-- Phase on one chosen computational coordinate, no action elsewhere. -/
noncomputable def coordinatePhaseCircuit {m : ℕ} (a : Bits m) (t : ℝ) : Circuit m :=
  controlledCircuit (fullControls a) (identityWord m) t

theorem coordinatePhaseCircuit_apply {m : ℕ} (a : Bits m) (t : ℝ) (v : State m)
    (b : Bits m) :
    run (coordinatePhaseCircuit a t) v b =
      if b = a then Complex.exp ((t : ℂ) * Complex.I) * v b else v b := by
  classical
  have hI : ∀ p ∈ fullControls a, identityWord m p.1 = Axis.id := fun _ _ => rfl
  rw [coordinatePhaseCircuit, controlledCircuit_apply _ (fullControls_nodup a) _ hI]
  by_cases h : b = a
  · rw [ite_eq_left ((controlsMatch_fullControls a b).2 h), ite_eq_left h]
    simp only [pulse, pauli_identityWord, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  · have hn : ¬ controlsMatch (fullControls a) b = true :=
      fun hh => h ((controlsMatch_fullControls a b).1 hh)
    rw [ite_eq_right hn, ite_eq_right h]

theorem coordinatePhaseCircuit_cost {m : ℕ} (a : Bits m) (t : ℝ) :
    circuitCost (coordinatePhaseCircuit a t) = |t| :=
  controlledCircuit_cost _ _ _




/-- Reverse a circuit and invert every pulse, without increasing cost. -/
def inverseCircuit {m : ℕ} : Circuit m → Circuit m
  | [] => []
  | g :: gs => inverseCircuit gs ++ [(g.1, -g.2)]

theorem inverseCircuit_run {m : ℕ} (c : Circuit m) (v : State m) :
    run (inverseCircuit c) (run c v) = v := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rw [inverseCircuit, run_append]
    change pulse g.1 (-g.2) (run (inverseCircuit gs) (run gs (pulse g.1 g.2 v))) = v
    rw [ih, pulse_inv]

theorem inverseCircuit_cost {m : ℕ} (c : Circuit m) :
    circuitCost (inverseCircuit c) = circuitCost c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    rw [inverseCircuit, circuitCost_append, ih]
    simp [circuitCost, add_comm]

end Vienna16

#print axioms Vienna16.inverseCircuit_run

#print axioms Vienna16.controlledCircuit_apply
#print axioms Vienna16.controlledCircuit_cost
#print axioms Vienna16.pairPulse_exact
#print axioms Vienna16.pulse_singleSite_y_apply
#print axioms Vienna16.coordinatePhaseCircuit_apply
