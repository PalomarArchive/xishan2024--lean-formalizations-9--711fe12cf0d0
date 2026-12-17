module
public import Vienna16.ReversibleNetwork
@[expose] public section
namespace Vienna16

/-- Disjoint zones for live records and per-comparator clean scratch. -/
abbrev NetworkWire (N w L : ℕ) := (Fin N × Fin w) ⊕ (Fin L × Option (Fin w))

noncomputable def networkWireLabel (N w L : ℕ) :
    NetworkWire N w L ≃ Fin (Fintype.card (NetworkWire N w L)) := Fintype.equivFin _

theorem networkWire_count (N w L : ℕ) :
    Fintype.card (NetworkWire N w L) = N*w+L*(w+1) := by
  simp [NetworkWire,Fintype.card_sum,Fintype.card_prod,Fintype.card_option]

noncomputable def networkRecordWire {N w L : ℕ} (j : Fin N) (i : Fin w) :
    Fin (Fintype.card (NetworkWire N w L)) := networkWireLabel N w L (.inl (j,i))

noncomputable def networkStepWire {N w L : ℕ} (step : Fin L) (i : Option (Fin w)) :
    Fin (Fintype.card (NetworkWire N w L)) := networkWireLabel N w L (.inr (step,i))

theorem networkRecordWire_inj {N w L : ℕ} {j j' : Fin N} {i i' : Fin w} :
    networkRecordWire (L := L) j i = networkRecordWire j' i' ↔ j=j' ∧ i=i' := by
  simp [networkRecordWire]

theorem networkStepWire_inj {N w L : ℕ} {q q' : Fin L} {i i' : Option (Fin w)} :
    networkStepWire (N := N) q i = networkStepWire q' i' ↔ q=q' ∧ i=i' := by
  simp [networkStepWire]

theorem networkRecordWire_ne_step {N w L : ℕ} (j : Fin N) (i : Fin w) (q : Fin L) (o : Option (Fin w)) :
    networkRecordWire j i ≠ networkStepWire q o := by simp [networkRecordWire,networkStepWire]

noncomputable def allocatedStep {N w L : ℕ} (q : Fin L) (ab : Fin N × Fin N) :
    NetworkStep N w (Fintype.card (NetworkWire N w L)) :=
  ⟨ab.1,ab.2,networkStepWire q none,fun i => networkStepWire q (some i)⟩

theorem mem_allocated_recordWires {N w L : ℕ} (q : Fin L) (ab : Fin N × Fin N)
    (j : Fin (Fintype.card (NetworkWire N w L))) :
    j ∈ recordWires ((allocatedStep (w := w) q ab).record networkRecordWire) ↔
      ∃ i, j = networkRecordWire ab.1 i ∨ j = networkRecordWire ab.2 i := by
  rw [recordWires,List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hj⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨i,by simpa [allocatedStep] using hj⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simpa [allocatedStep] using hi⟩

theorem mem_allocated_scratch {N w L : ℕ} (q : Fin L) (ab : Fin N × Fin N)
    (j : Fin (Fintype.card (NetworkWire N w L))) :
    j ∈ ((allocatedStep (w := w) q ab).key networkRecordWire).map (fun r => r.2.2) ↔
      ∃ i, networkStepWire q (some i) = j := by
  rw [NetworkStep.key,List.map_ofFn,List.mem_ofFn]
  rfl

theorem allocated_recordWires_nodup {N w L : ℕ} (q : Fin L) (ab : Fin N × Fin N)
    (h : ab.1 ≠ ab.2) :
    (recordWires ((allocatedStep (w := w) q ab).record networkRecordWire)).Nodup := by
  rw [recordWires,List.nodup_flatMap]
  constructor
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simpa [allocatedStep,networkRecordWire_inj]
  · rw [NetworkStep.record,List.pairwise_ofFn]
    intro i j hij r hi hj
    simp only [allocatedStep,List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with he|he <;> rcases hj with hf|hf <;>
      have hb := networkRecordWire_inj.mp (he.symm.trans hf) <;>
      exact (hij.ne hb.2).elim

theorem allocatedStep_valid {N w L : ℕ} (q : Fin L) (ab : Fin N × Fin N)
    (h : ab.1 ≠ ab.2) :
    (allocatedStep (w := w) q ab).Valid networkRecordWire := by
  constructor
  · rw [mem_allocated_recordWires]
    rintro ⟨i,he|he⟩
    · exact networkRecordWire_ne_step _ _ _ _ he.symm
    · exact networkRecordWire_ne_step _ _ _ _ he.symm
  · exact allocated_recordWires_nodup q ab h
  · rw [NetworkStep.key,List.map_ofFn,List.nodup_ofFn]
    intro i j hij
    exact Option.some.inj (networkStepWire_inj.mp hij).2
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    constructor <;> rw [mem_allocated_scratch] <;> rintro ⟨j,he⟩ <;>
      exact networkRecordWire_ne_step _ _ _ _ he.symm
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨fun he => h (networkRecordWire_inj.mp he).1,
      networkRecordWire_ne_step _ _ _ _,networkRecordWire_ne_step _ _ _ _,
      fun he => by cases (networkStepWire_inj.mp he).2⟩
  · intro j h1 h2 i he
    rcases he with he|he
    · exact networkRecordWire_ne_step _ _ _ _ he
    · obtain ⟨k,he|he⟩ := (mem_allocated_recordWires q ab _).mp he
      · exact h1 (networkRecordWire_inj.mp he).1
      · exact h2 (networkRecordWire_inj.mp he).1

noncomputable def allocatedNetwork {N w L : ℕ} (net : Fin L → Fin N × Fin N) :
    List (NetworkStep N w (Fintype.card (NetworkWire N w L))) :=
  List.ofFn (fun i => allocatedStep i (net i))

theorem allocatedNetwork_pairwise {N w L : ℕ} (net : Fin L → Fin N × Fin N) :
    (allocatedNetwork (w := w) net).Pairwise (fun s t =>
      ¬s.touches networkRecordWire t.flag ∧ ∀ i, ¬s.touches networkRecordWire (t.diff i)) := by
  rw [allocatedNetwork,List.pairwise_ofFn]
  intro i j hij
  have H (a : Option (Fin w)) : ¬ (allocatedStep (w := w) i (net i)).touches networkRecordWire
      (networkStepWire (N := N) j a) := by
    rintro (he|he)
    · exact hij.ne (networkStepWire_inj.mp he).1.symm
    · obtain ⟨k,he|he⟩ := (mem_allocated_recordWires i (net i) _).mp he
      · exact networkRecordWire_ne_step _ _ _ _ he.symm
      · exact networkRecordWire_ne_step _ _ _ _ he.symm
  exact ⟨H none,fun k => H (some k)⟩

theorem allocatedNetwork_eval {N w L : ℕ} (net : Fin L → Fin N × Fin N)
    (hd : ∀ i, (net i).1 ≠ (net i).2)
    (v : Bits (Fintype.card (NetworkWire N w L)))
    (hv : ∀ i j, v (networkStepWire i j) = false) :
    observeRecord networkRecordWire (evalFlipProgram (networkProgram networkRecordWire
      (allocatedNetwork net)) v) = evalNetwork (allocatedNetwork net) (observeRecord networkRecordWire v) := by
  apply networkProgram_eval
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact allocatedStep_valid i (net i) (hd i)
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨hv i none,fun j => hv i (some j)⟩
  · exact allocatedNetwork_pairwise net

theorem allocatedNetwork_cost {N w L : ℕ} (net : Fin L → Fin N × Fin N) :
    circuitCost (flipProgramCircuit (networkProgram networkRecordWire
      (allocatedNetwork (w := w) net))) = L*(8*w)*Real.pi := by
  rw [networkProgram_cost,allocatedNetwork,List.length_ofFn]

end Vienna16


