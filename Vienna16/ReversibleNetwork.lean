module
public import Vienna16.ReversibleCompareExchange
@[expose] public section
namespace Vienna16

structure NetworkStep (N w m : ℕ) where
  left : Fin N
  right : Fin N
  flag : Fin m
  diff : Fin w → Fin m

def NetworkStep.record {N w m : ℕ} (R : Fin N → Fin w → Fin m) (s : NetworkStep N w m) :
    List (Fin m × Fin m) := List.ofFn (fun i => (R s.left i,R s.right i))

def NetworkStep.key {N w m : ℕ} (R : Fin N → Fin w → Fin m) (s : NetworkStep N w m) :
    List (Fin m × Fin m × Fin m) := List.ofFn (fun i => (R s.left i,R s.right i,s.diff i))

def NetworkStep.program {N w m : ℕ} (R : Fin N → Fin w → Fin m) (s : NetworkStep N w m) :
    List (FlipInstr m) := compareExchangeProgram s.flag (s.key R) (s.record R)

def NetworkStep.touches {N w m : ℕ} (R : Fin N → Fin w → Fin m) (s : NetworkStep N w m)
    (j : Fin m) : Prop := j = s.flag ∨ j ∈ recordWires (s.record R)

structure NetworkStep.Valid {N w m : ℕ} (R : Fin N → Fin w → Fin m) (s : NetworkStep N w m) : Prop where
  flags : s.flag ∉ recordWires (s.record R)
  records : (recordWires (s.record R)).Nodup
  scratch : ((s.key R).map (fun r => r.2.2)).Nodup
  offScratch : ∀ r ∈ s.key R, r.1 ∉ (s.key R).map (fun r => r.2.2) ∧ r.2.1 ∉ (s.key R).map (fun r => r.2.2)
  offFlag : ∀ r ∈ s.key R, r.1 ≠ r.2.1 ∧ r.1 ≠ s.flag ∧ r.2.1 ≠ s.flag ∧ r.2.2 ≠ s.flag
  outside : ∀ j, j ≠ s.left → j ≠ s.right → ∀ i, ¬ s.touches R (R j i)

def NetworkStep.Fresh {N w m : ℕ} (s : NetworkStep N w m) (v : Bits m) : Prop :=
    v s.flag = false ∧ ∀ i, v (s.diff i) = false

def observeRecord {N w m : ℕ} (R : Fin N → Fin w → Fin m) (v : Bits m) :
    Fin N → Fin w → Bool := fun j i => v (R j i)

def NetworkStep.orderedStep {N w m : ℕ} (s : NetworkStep N w m) (v : Fin N → Fin w → Bool) :
    Fin N → Fin w → Bool := fun j i =>
  if lexGreater (List.ofFn (fun k => (v s.left k,v s.right k))) then
    if j = s.left then v s.right i else if j = s.right then v s.left i else v j i
  else v j i

theorem NetworkStep.program_valid {N w m : ℕ} {R : Fin N → Fin w → Fin m}
    {s : NetworkStep N w m} (h : s.Valid R) :
    ∀ p ∈ s.program R, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst :=
  compareExchangeProgram_valid _ _ _ h.flags h.records h.scratch h.offScratch h.offFlag

theorem NetworkStep.program_cost {N w m : ℕ} (R : Fin N → Fin w → Fin m)
    (s : NetworkStep N w m) : circuitCost (flipProgramCircuit (s.program R)) = 8*w*Real.pi := by
  rw [program,compareExchangeProgram_cost]
  simp only [key,record,List.length_ofFn]
  ring

theorem NetworkStep.program_spec {N w m : ℕ} {R : Fin N → Fin w → Fin m}
    {s : NetworkStep N w m} {v : Bits m} (h : s.Valid R) (hf : s.Fresh v) :
    observeRecord R (evalFlipProgram (s.program R) v) = s.orderedStep (observeRecord R v) ∧
    ∀ i, ¬ s.touches R i → evalFlipProgram (s.program R) v i = v i := by
  have hd (r : Fin m × Fin m × Fin m) (hr : r ∈ s.key R) : v r.2.2 = false := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hf.2 i
  obtain ⟨_,hp,hout⟩ := compareExchangeProgram_eval s.flag (s.key R) (s.record R) v h.flags h.records
    h.scratch h.offScratch (fun r hr => ⟨(h.offFlag r hr).2.1,(h.offFlag r hr).2.2.1,(h.offFlag r hr).2.2.2⟩) hf.1 hd
  have hg : ((s.key R).map (fun r => (v r.1,v r.2.1))) =
      List.ofFn (fun k => (observeRecord R v s.left k,observeRecord R v s.right k)) := by
    rw [key,List.map_ofFn]
    rfl
  refine ⟨?_,fun i hi => hout i (fun e => hi (Or.inl e)) (fun e => hi (Or.inr e))⟩
  funext j i
  have hm : (R s.left i,R s.right i) ∈ s.record R := List.mem_ofFn.mpr ⟨i,rfl⟩
  have hpair := hp _ _ hm
  dsimp only [observeRecord,orderedStep,program] at *
  rw [hg] at hpair
  by_cases hL : j = s.left
  · subst j
    simpa only [ite_true] using hpair.1
  · by_cases hR : j = s.right
    · subst j
      simp only [hL,ite_false,ite_true]
      exact hpair.2
    · have ho := h.outside j hL hR i
      rw [hout _ (fun e => ho (Or.inl e)) (fun e => ho (Or.inr e))]
      simp [hL,hR]

def networkProgram {N w m : ℕ} (R : Fin N → Fin w → Fin m)
    (net : List (NetworkStep N w m)) : List (FlipInstr m) :=
  net.reverse.flatMap (fun s => s.program R)

def evalNetwork {N w m : ℕ} (net : List (NetworkStep N w m))
    (v : Fin N → Fin w → Bool) : Fin N → Fin w → Bool :=
  net.foldl (fun data s => s.orderedStep data) v

theorem networkProgram_valid {N w m : ℕ} {R : Fin N → Fin w → Fin m}
    {net : List (NetworkStep N w m)} (h : ∀ s ∈ net, s.Valid R) :
    ∀ p ∈ networkProgram R net, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst := by
  intro p hp
  obtain ⟨s,hs,hp⟩ := List.mem_flatMap.mp hp
  exact NetworkStep.program_valid (h s (List.mem_reverse.mp hs)) _ hp

theorem networkProgram_eval {N w m : ℕ} (R : Fin N → Fin w → Fin m)
    (net : List (NetworkStep N w m)) (v : Bits m)
    (h : ∀ s ∈ net, s.Valid R) (hf : ∀ s ∈ net, s.Fresh v)
    (H : net.Pairwise (fun s t => ¬s.touches R t.flag ∧ ∀ i, ¬s.touches R (t.diff i))) :
    observeRecord R (evalFlipProgram (networkProgram R net) v) =
      evalNetwork net (observeRecord R v) := by
  induction net generalizing v with
  | nil => rfl
  | cons s net ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp H
    obtain ⟨hs,hu⟩ := NetworkStep.program_spec (h s (by simp)) (hf s (by simp))
    let v' := evalFlipProgram (s.program R) v
    have hFresh (t : NetworkStep N w m) (ht : t ∈ net) : t.Fresh v' := by
      obtain ⟨hflag,hdiff⟩ := first t ht
      have hf' := hf t (List.mem_cons_of_mem _ ht)
      exact ⟨(hu _ hflag).trans hf'.1, fun i => (hu _ (hdiff i)).trans (hf'.2 i)⟩
    simp only [networkProgram,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,evalFlipProgram_append,evalNetwork,List.foldl_cons]
    change observeRecord R (evalFlipProgram (networkProgram R net) v') =
      evalNetwork net (s.orderedStep (observeRecord R v))
    rw [ih v' (fun s hs => h s (List.mem_cons_of_mem _ hs)) hFresh rest,hs]

theorem networkProgram_cost {N w m : ℕ} (R : Fin N → Fin w → Fin m)
    (net : List (NetworkStep N w m)) :
    circuitCost (flipProgramCircuit (networkProgram R net)) = net.length*(8*w)*Real.pi := by
  have hs (s : NetworkStep N w m) : (s.program R).length = 8*w := by
    simp only [NetworkStep.program,compareExchangeProgram,List.length_append,swapRecordProgram_length,
      cleanLexCompare_length,NetworkStep.key,NetworkStep.record,List.length_ofFn]
    omega
  rw [flipProgramCircuit_cost]
  have hl (xs : List (NetworkStep N w m)) : (xs.flatMap (fun s => s.program R)).length = xs.length*(8*w) := by
    induction xs with
    | nil => simp
    | cons a as ih => simp [hs,ih,Nat.add_mul,Nat.add_comm]
  rw [networkProgram,hl,List.length_reverse]
  push_cast
  rfl

end Vienna16


