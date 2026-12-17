module
public import Vienna16.ReversiblePhaseProgram
@[expose] public section
namespace Vienna16

def controlledSwapProgram {m : ℕ} (f a b : Fin m) : List (FlipInstr m) :=
  [([(f,true),(a,true)],b), ([(f,true),(b,true)],a), ([(f,true),(a,true)],b)]

theorem controlledSwapProgram_eval {m : ℕ} (f a b : Fin m) (hab : a ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (w : Bits m) (i : Fin m) :
    evalFlipProgram (controlledSwapProgram f a b) w i =
      if w f then if i = a then w b else if i = b then w a else w i else w i := by
  let R := controlledFlip [(f,true),(a,true)] b w
  let S := controlledFlip [(f,true),(b,true)] a R
  let T := controlledFlip [(f,true),(a,true)] b S
  change T i = _
  have hflip (x y : Fin m) (u : Bits m) :
      controlledFlip [(f,true),(x,true)] y u =
      if u f && u x then Function.update u y (!u y) else u := by
    unfold controlledFlip
    simp only [controlsMatch_cons]
    have he : controlsMatch ([] : Controls m) u = true := rfl
    simp [he]
  have rF : R f = w f := by
    dsimp only [R]; rw [hflip,apply_ite (fun a : Bits m => a f), Function.update_of_ne hfb]; simp
  have rA : R a = w a := by
    dsimp only [R]; rw [hflip,apply_ite (fun z : Bits m => z a), Function.update_of_ne hab]; simp
  have rB : R b = if w f && w a then !w b else w b := by
    dsimp only [R]; rw [hflip,apply_ite (fun a : Bits m => a b), Function.update_self]
  have sF : S f = w f := by
    dsimp only [S]; rw [hflip,apply_ite (fun z : Bits m => z f), Function.update_of_ne hfa,rF]; simp
  have sA : S a = if w f && R b then !w a else w a := by
    dsimp only [S]; rw [hflip,apply_ite (fun z : Bits m => z a), Function.update_self,rF,rA]
  have sB : S b = R b := by
    dsimp only [S]; rw [hflip,apply_ite (fun z : Bits m => z b), Function.update_of_ne hab.symm]; simp
  by_cases hia : i=a
  · subst i
    dsimp only [T]
    rw [hflip,apply_ite (fun z : Bits m => z a), Function.update_of_ne hab,sA,rB]
    simp only [ite_self,ite_true]
    cases w f <;> cases w a <;> cases w b <;> decide
  · by_cases hib : i=b
    · subst i
      dsimp only [T]
      rw [hflip,apply_ite (fun z : Bits m => z b), Function.update_self,sF,sA,sB,rB]
      simp only [hia,ite_true,ite_false]
      cases w f <;> cases w a <;> cases w b <;> decide
    · dsimp only [T,S,R]
      rw [hflip,apply_ite (fun z : Bits m => z i), Function.update_of_ne hib,ite_self]
      rw [hflip,apply_ite (fun z : Bits m => z i), Function.update_of_ne hia,ite_self]
      rw [hflip,apply_ite (fun z : Bits m => z i), Function.update_of_ne hib,ite_self]
      simp [hia,hib]

theorem controlledSwapProgram_valid {m : ℕ} (f a b : Fin m)
    (hab : a ≠ b) (hfa : f ≠ a) (hfb : f ≠ b) :
    ∀ i ∈ controlledSwapProgram f a b, (i.1.map Prod.fst).Nodup ∧ i.2 ∉ i.1.map Prod.fst := by
  intro i hi
  simp only [controlledSwapProgram,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simp [hab,hab.symm,hfa,hfa.symm,hfb,hfb.symm]

def swapRecordProgram {m : ℕ} (f : Fin m) (pairs : List (Fin m × Fin m)) : List (FlipInstr m) :=
  pairs.flatMap (fun q => controlledSwapProgram f q.1 q.2)

theorem swapRecordProgram_length {m : ℕ} (f : Fin m) (pairs : List (Fin m × Fin m)) :
    (swapRecordProgram f pairs).length = 3*pairs.length := by
  induction pairs with
  | nil => rfl
  | cons a as ih =>
    simp [swapRecordProgram,controlledSwapProgram] at ih ⊢
    omega

theorem swapRecordProgram_angle_cost {m : ℕ} (f : Fin m) (pairs : List (Fin m × Fin m)) :
    circuitCost (flipProgramCircuit (swapRecordProgram f pairs)) = 3*pairs.length*Real.pi := by
  rw [flipProgramCircuit_cost,swapRecordProgram_length]
  push_cast
  rfl

def recordWires {m : ℕ} (pairs : List (Fin m × Fin m)) : List (Fin m) :=
  pairs.flatMap (fun q => [q.1,q.2])

theorem swapRecordProgram_preserve_outside {m : ℕ} (f i : Fin m)
    (pairs : List (Fin m × Fin m)) (hn : (recordWires pairs).Nodup)
    (hf : f ∉ recordWires pairs) (hi : i ∉ recordWires pairs) (v : Bits m) :
    evalFlipProgram (swapRecordProgram f pairs) v i = v i := by
  induction pairs with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨a,b⟩
    simp only [recordWires,List.flatMap_cons,List.cons_append,List.nil_append,
      List.mem_cons,not_or,List.nodup_cons] at hn hf hi
    simp only [swapRecordProgram,List.flatMap_cons,evalFlipProgram_append]
    rw [controlledSwapProgram_eval _ _ _ hn.1.1 hf.1 hf.2.1]
    simp only [hi.1,hi.2.1,ite_false,ite_self]
    exact ih hn.2.2 hf.2.2 hi.2.2

theorem swapRecordProgram_pair_eval {m : ℕ} (f : Fin m)
    (pairs : List (Fin m × Fin m)) (hn : (recordWires pairs).Nodup)
    (hf : f ∉ recordWires pairs) (v : Bits m) (a b : Fin m) (hp : (a,b) ∈ pairs) :
    evalFlipProgram (swapRecordProgram f pairs) v a = (if v f then v b else v a) ∧
    evalFlipProgram (swapRecordProgram f pairs) v b = (if v f then v a else v b) := by
  induction pairs with
  | nil => simp at hp
  | cons q qs ih =>
    rcases q with ⟨x,y⟩
    simp only [recordWires,List.flatMap_cons,List.cons_append,List.nil_append,
      List.mem_cons,not_or,List.nodup_cons] at hn hf
    have hxy : x ≠ y := hn.1.1
    let W := evalFlipProgram (swapRecordProgram f qs) v
    have hW : W f = v f := swapRecordProgram_preserve_outside _ _ _ hn.2.2 hf.2.2 hf.2.2 v
    simp only [swapRecordProgram,List.flatMap_cons,evalFlipProgram_append]
    change evalFlipProgram (controlledSwapProgram f x y) W a = _ ∧
      evalFlipProgram (controlledSwapProgram f x y) W b = _
    simp only [controlledSwapProgram_eval _ _ _ hxy hf.1 hf.2.1,hW]
    rcases List.mem_cons.mp hp with h | h
    · injection h with hx hy
      subst x y
      have ha : W a = v a := swapRecordProgram_preserve_outside _ _ _ hn.2.2 hf.2.2
        hn.1.2 v
      have hb : W b = v b := swapRecordProgram_preserve_outside _ _ _ hn.2.2 hf.2.2 hn.2.1 v
      simp [hxy.symm,ha,hb]
    · have hmA : a ∈ recordWires qs := List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩
      have hmB : b ∈ recordWires qs := List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩
      have hax : a ≠ x := fun e => hn.1.2 (e ▸ hmA)
      have hbx : b ≠ x := fun e => hn.1.2 (e ▸ hmB)
      have hay : a ≠ y := fun e => hn.2.1 (e ▸ hmA)
      have hby : b ≠ y := fun e => hn.2.1 (e ▸ hmB)
      simpa only [hax,hbx,hay,hby,ite_false,ite_self] using ih hn.2.2 hf.2.2 h

theorem swapRecordProgram_valid {m : ℕ} (f : Fin m)
    (pairs : List (Fin m × Fin m)) (hn : (recordWires pairs).Nodup)
    (hf : f ∉ recordWires pairs) :
    ∀ i ∈ swapRecordProgram f pairs, (i.1.map Prod.fst).Nodup ∧ i.2 ∉ i.1.map Prod.fst := by
  induction pairs with
  | nil => simp [swapRecordProgram]
  | cons q qs ih =>
    rcases q with ⟨x,y⟩
    simp only [recordWires,List.flatMap_cons,List.cons_append,List.nil_append,
      List.mem_cons,not_or,List.nodup_cons] at hn hf
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact controlledSwapProgram_valid _ _ _ hn.1.1 hf.1 hf.2.1 i hi
    · exact ih hn.2.2 hf.2.2 i hi

end Vienna16


