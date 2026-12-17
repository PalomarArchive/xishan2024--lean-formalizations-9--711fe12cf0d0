module
public import Vienna16.ReversibleLexCompare
public import Vienna16.ReversibleRecordSwap
@[expose] public section
namespace Vienna16

/-- Read the leading key, save one comparison bit, then use it to swap
all corresponding record bits. The retained flag makes the sort reversible. -/
def compareExchangeProgram {m : ℕ} (flag : Fin m)
    (key : List (Fin m × Fin m × Fin m)) (record : List (Fin m × Fin m)) : List (FlipInstr m) :=
  swapRecordProgram flag record ++ cleanLexCompare flag key

theorem compareExchangeProgram_cost {m : ℕ} (flag : Fin m)
    (key : List (Fin m × Fin m × Fin m)) (record : List (Fin m × Fin m)) :
    circuitCost (flipProgramCircuit (compareExchangeProgram flag key record)) =
      (5*key.length+3*record.length)*Real.pi := by
  simp only [flipProgramCircuit_cost,compareExchangeProgram,List.length_append,
    cleanLexCompare_length,swapRecordProgram_length]
  push_cast
  ring

theorem compareExchangeProgram_valid {m : ℕ} (flag : Fin m)
    (key : List (Fin m × Fin m × Fin m)) (record : List (Fin m × Fin m))
    (hFlags : flag ∉ recordWires record)
    (hRecord : (recordWires record).Nodup)
    (hDiff : (key.map (fun r => r.2.2)).Nodup)
    (hOffScratch : ∀ r ∈ key, r.1 ∉ key.map (fun r => r.2.2) ∧ r.2.1 ∉ key.map (fun r => r.2.2))
    (hOffFlag : ∀ r ∈ key, r.1 ≠ r.2.1 ∧ r.1 ≠ flag ∧ r.2.1 ≠ flag ∧ r.2.2 ≠ flag) :
    ∀ p ∈ compareExchangeProgram flag key record,
      (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact swapRecordProgram_valid flag record hRecord hFlags p hp
  · exact cleanLexCompare_valid flag key hDiff hOffScratch hOffFlag p hp

theorem compareExchangeProgram_eval {m : ℕ} (flag : Fin m)
    (key : List (Fin m × Fin m × Fin m)) (record : List (Fin m × Fin m))
    (w : Bits m) (hFlags : flag ∉ recordWires record)
    (hRecord : (recordWires record).Nodup)
    (hDiff : (key.map (fun r => r.2.2)).Nodup)
    (hOffScratch : ∀ r ∈ key, r.1 ∉ key.map (fun r => r.2.2) ∧ r.2.1 ∉ key.map (fun r => r.2.2))
    (hOffFlag : ∀ r ∈ key, r.1 ≠ flag ∧ r.2.1 ≠ flag ∧ r.2.2 ≠ flag)
    (hz : w flag = false) (hz' : ∀ r ∈ key, w r.2.2 = false) :
    let v := evalFlipProgram (compareExchangeProgram flag key record) w
    let greater := lexGreater (key.map (fun r => (w r.1,w r.2.1)))
    v flag = greater ∧
    (∀ a b, (a,b) ∈ record → v a = (if greater then w b else w a) ∧
      v b = (if greater then w a else w b)) ∧
    ∀ i, i ≠ flag → i ∉ recordWires record → v i = w i := by
  let u := evalFlipProgram (cleanLexCompare flag key) w
  let v := evalFlipProgram (swapRecordProgram flag record) u
  let greater := lexGreater (key.map (fun r => (w r.1,w r.2.1)))
  have hFlag : u flag = greater := by
    have hh := cleanLexCompare_eval_flag flag key w hDiff hOffScratch hz' hOffFlag
    rw [hz] at hh
    simpa using hh
  have hRest (i : Fin m) (hi : i ≠ flag) : u i = w i :=
    cleanLexCompare_preserves_other_wires _ _ _ hOffScratch
      (fun r hr => ⟨(hOffFlag r hr).1,(hOffFlag r hr).2.1⟩) _ hi
  dsimp only [compareExchangeProgram]
  rw [evalFlipProgram_append]
  change v flag = greater ∧ _ ∧ _
  refine ⟨(swapRecordProgram_preserve_outside _ _ _ hRecord hFlags hFlags u).trans hFlag, ?_,?_⟩
  · intro a b hab
    have hA : a ≠ flag := fun e => hFlags (List.mem_flatMap.mpr ⟨(a,b),hab,by simp [e]⟩)
    have hB : b ≠ flag := fun e => hFlags (List.mem_flatMap.mpr ⟨(a,b),hab,by simp [e]⟩)
    have hh := swapRecordProgram_pair_eval _ _ hRecord hFlags u a b hab
    rw [hFlag,hRest _ hA,hRest _ hB] at hh
    exact hh
  · intro i hi hr
    exact (swapRecordProgram_preserve_outside _ _ _ hRecord hFlags hr u).trans (hRest i hi)

end Vienna16


