module
public import Vienna16.ReversiblePhaseProgram
@[expose] public section
namespace Vienna16

/-- Most-significant-first comparison. -/
def lexGreater : List (Bool × Bool) → Bool
  | [] => false
  | (x,y)::ps => if x = y then lexGreater ps else x

def differenceTests {m : ℕ} (prior : Controls m) (flag : Fin m) :
    List (Fin m × Fin m × Fin m) → List (FlipInstr m)
  | [] => []
  | (a,b,d)::rs =>
    ((a,true)::(b,false)::prior,flag) :: differenceTests ((d,false)::prior) flag rs

@[simp] theorem differenceTests_length {m : ℕ} (prior : Controls m) (flag : Fin m)
    (rs : List (Fin m × Fin m × Fin m)) :
    (differenceTests prior flag rs).length = rs.length := by
  induction rs generalizing prior with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨a,b,d⟩
    simp [differenceTests,ih]

theorem evalFlipProgram_outside_targets {m : ℕ} (l : List (FlipInstr m))
    (b : Bits m) (i : Fin m) (hi : ∀ p ∈ l, p.2 ≠ i) :
    evalFlipProgram l b i = b i := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [evalFlipProgram,controlledFlip]
    have hn : i ≠ p.2 := Ne.symm (hi p (by simp))
    by_cases h : controlsMatch p.1 (evalFlipProgram ps b) = true
    · rw [ite_eq_left h,Function.update_of_ne hn]
      exact ih (fun q hq => hi q (by simp [hq]))
    · rw [ite_eq_right h]
      exact ih (fun q hq => hi q (by simp [hq]))

theorem differenceTests_only_flag {m : ℕ} (prior : Controls m) (flag : Fin m)
    (rs : List (Fin m × Fin m × Fin m)) (p : FlipInstr m)
    (hp : p ∈ differenceTests prior flag rs) : p.2 = flag := by
  induction rs generalizing prior with
  | nil => simp [differenceTests] at hp
  | cons r rs ih =>
    rcases r with ⟨a,b,d⟩
    simp only [differenceTests,List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih _ hp

/-- Once supplied with scratch difference bits, the comparison joins one
controlled XOR per address bit. It flips the flag exactly when the prefix
conditions hold and the left address exceeds the right. -/
theorem differenceTests_eval_flag {m : ℕ} (prior : Controls m) (flag : Fin m)
    (rs : List (Fin m × Fin m × Fin m)) (w : Bits m)
    (hPrior : flag ∉ prior.map Prod.fst)
    (hSites : ∀ r ∈ rs, r.1 ≠ flag ∧ r.2.1 ≠ flag ∧ r.2.2 ≠ flag)
    (hDiff : ∀ r ∈ rs, w r.2.2 = xor (w r.1) (w r.2.1)) :
    evalFlipProgram (differenceTests prior flag rs) w flag =
      xor (w flag) (controlsMatch prior w && lexGreater (rs.map (fun r => (w r.1,w r.2.1)))) := by
  induction rs generalizing prior with
  | nil => simp [differenceTests,evalFlipProgram,lexGreater]
  | cons r rs ih =>
    rcases r with ⟨a,b,d⟩
    obtain ⟨ha,hb,hd⟩ := hSites (a,b,d) (by simp)
    have hdiff := hDiff (a,b,d) (by simp)
    let tail := differenceTests ((d,false)::prior) flag rs
    let W := evalFlipProgram tail w
    have hPres (i : Fin m) (hi : i ≠ flag) : W i = w i :=
      evalFlipProgram_outside_targets tail w i (fun p hp =>
        (differenceTests_only_flag _ _ _ _ hp) ▸ hi.symm)
    have hmt : controlsMatch prior W = controlsMatch prior w := by
      apply controlsMatch_congr
      intro p hp
      exact hPres _ (by intro h; exact hPrior (List.mem_map.mpr ⟨p,hp,h⟩))
    have ht : W flag = xor (w flag)
        (controlsMatch ((d,false)::prior) w && lexGreater (rs.map (fun r => (w r.1,w r.2.1)))) :=
      ih ((d,false)::prior) (by simp [hd.symm,hPrior])
        (fun x hx => hSites x (by simp [hx])) (fun x hx => hDiff x (by simp [hx]))
    change controlledFlip ((a,true)::(b,false)::prior) flag W flag = _
    unfold controlledFlip
    rw [apply_ite (fun a : Bits m => a flag)]
    simp only [controlsMatch_cons,Function.update_self,List.map_cons,lexGreater,hPres _ ha,hPres _ hb,hmt,ht,hdiff]
    cases w a <;> cases w b <;> cases w flag <;> cases controlsMatch prior w <;>
      cases lexGreater (rs.map (fun r => (w r.1,w r.2.1))) <;> decide

def initializeDifferenceBits {m : ℕ} (rs : List (Fin m × Fin m × Fin m)) :
    List (FlipInstr m) :=
  rs.flatMap (fun r => [([(r.1,true)],r.2.2), ([(r.2.1,true)],r.2.2)])

@[simp] theorem initializeDifferenceBits_length {m : ℕ} (rs : List (Fin m × Fin m × Fin m)) :
    (initializeDifferenceBits rs).length = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [initializeDifferenceBits]; omega

theorem initializeDifferenceBits_mem_target {m : ℕ} (rs : List (Fin m × Fin m × Fin m))
    (p : FlipInstr m) (hp : p ∈ initializeDifferenceBits rs) : p.2 ∈ rs.map (fun r => r.2.2) := by
  rw [initializeDifferenceBits,List.mem_flatMap] at hp
  obtain ⟨r,hr,hp⟩ := hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl <;> exact List.mem_map.mpr ⟨r,hr,rfl⟩

theorem initializeDifferenceBits_preserve {m : ℕ} (rs : List (Fin m × Fin m × Fin m))
    (w : Bits m) (i : Fin m) (hi : i ∉ rs.map (fun r => r.2.2)) :
    evalFlipProgram (initializeDifferenceBits rs) w i = w i :=
  evalFlipProgram_outside_targets _ _ _ fun p hp e =>
    hi (e ▸ initializeDifferenceBits_mem_target rs p hp)

theorem initializeDifferenceBits_eval {m : ℕ} (rs : List (Fin m × Fin m × Fin m))
    (w : Bits m) (hn : (rs.map (fun r => r.2.2)).Nodup)
    (hd : ∀ r ∈ rs, r.1 ∉ rs.map (fun r => r.2.2) ∧ r.2.1 ∉ rs.map (fun r => r.2.2))
    (hz : ∀ r ∈ rs, w r.2.2 = false) :
    ∀ r ∈ rs, evalFlipProgram (initializeDifferenceBits rs) w r.2.2 =
      xor (w r.1) (w r.2.1) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨a,b,d⟩
    simp only [List.map_cons,List.nodup_cons] at hn
    obtain ⟨ha,hb⟩ := hd (a,b,d) (by simp)
    have hnA : a ≠ d := by intro h; exact ha (by simp [h])
    have hnB : b ≠ d := by intro h; exact hb (by simp [h])
    have ha' : a ∉ rs.map (fun r => r.2.2) := fun h => ha (by simp [h])
    have hb' : b ∉ rs.map (fun r => r.2.2) := fun h => hb (by simp [h])
    let V := evalFlipProgram (initializeDifferenceBits rs) w
    have hvd : V d = false := (initializeDifferenceBits_preserve rs w d hn.1).trans (hz (a,b,d) (by simp))
    have hva : V a = w a := initializeDifferenceBits_preserve rs w a ha'
    have hvb : V b = w b := initializeDifferenceBits_preserve rs w b hb'
    have hVs : ∀ r ∈ rs, V r.2.2 = xor (w r.1) (w r.2.1) :=
      ih hn.2 (fun x hx => ⟨fun h => (hd x (by simp [hx])).1 (by simp [h]),
        fun h => (hd x (by simp [hx])).2 (by simp [h])⟩) (fun x hx => hz x (by simp [hx]))
    intro q hq
    simp only [initializeDifferenceBits,List.flatMap_cons,evalFlipProgram,
      List.cons_append,List.nil_append]
    change controlledFlip [(a,true)] d (controlledFlip [(b,true)] d V) q.2.2 = _
    rcases List.mem_cons.mp hq with rfl | hq
    · have hbit (x : Fin m) (u : Bits m) : controlledFlip [(x,true)] d u d = xor (u d) (u x) := by
        unfold controlledFlip
        rw [apply_ite (fun z : Bits m => z d)]
        cases hd' : u d <;> cases hx' : u x <;> simp [controlsMatch,hx']
      have hstay : controlledFlip [(b,true)] d V a = V a := by
        unfold controlledFlip
        split
        · exact Function.update_of_ne hnA _ _
        · rfl
      rw [hbit,hbit,hstay,hva,hvb,hvd]
      cases w a <;> cases w b <;> decide
    · have hne : q.2.2 ≠ d := fun e => hn.1 (List.mem_map.mpr ⟨q,hq,e⟩)
      have hflip (l : Controls m) (v : Bits m) : controlledFlip l d v q.2.2 = v q.2.2 := by
        unfold controlledFlip
        split
        · exact Function.update_of_ne hne _ _
        · rfl
      rw [hflip,hflip,hVs q hq]

def cleanLexCompare {m : ℕ} (flag : Fin m) (rs : List (Fin m × Fin m × Fin m)) :
    List (FlipInstr m) :=
  (initializeDifferenceBits rs).reverse ++ differenceTests [] flag rs ++ initializeDifferenceBits rs

@[simp] theorem cleanLexCompare_length {m : ℕ} (flag : Fin m) (rs : List (Fin m × Fin m × Fin m)) :
    (cleanLexCompare flag rs).length = 5*rs.length := by
  simp [cleanLexCompare]
  omega

theorem cleanLexCompare_eval_flag {m : ℕ} (flag : Fin m) (rs : List (Fin m × Fin m × Fin m))
    (w : Bits m) (hn : (rs.map (fun r => r.2.2)).Nodup)
    (hd : ∀ r ∈ rs, r.1 ∉ rs.map (fun r => r.2.2) ∧ r.2.1 ∉ rs.map (fun r => r.2.2))
    (hz : ∀ r ∈ rs, w r.2.2 = false)
    (hf : ∀ r ∈ rs, r.1 ≠ flag ∧ r.2.1 ≠ flag ∧ r.2.2 ≠ flag) :
    evalFlipProgram (cleanLexCompare flag rs) w flag =
      xor (w flag) (lexGreater (rs.map (fun r => (w r.1,w r.2.1)))) := by
  let V := evalFlipProgram (initializeDifferenceBits rs) w
  have hF : flag ∉ rs.map (fun r => r.2.2) := by
    rintro hh
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hh
    exact (hf r hr).2.2 he
  have hF' (p : FlipInstr m) (hp : p ∈ (initializeDifferenceBits rs).reverse) : p.2 ≠ flag := by
    intro he
    apply hF
    rw [← he]
    exact initializeDifferenceBits_mem_target rs p (List.mem_reverse.mp hp)
  rw [cleanLexCompare,List.append_assoc,evalFlipProgram_append,evalFlipProgram_append,
    evalFlipProgram_outside_targets _ _ _ hF']
  change evalFlipProgram (differenceTests [] flag rs) V flag = _
  have hPres (i : Fin m) (hi : i ∉ rs.map (fun r => r.2.2)) : V i = w i :=
    initializeDifferenceBits_preserve rs w i hi
  rw [differenceTests_eval_flag _ _ _ _ (by simp) hf (fun r hr => by
    have he : V r.2.2 = xor (w r.1) (w r.2.1) := initializeDifferenceBits_eval rs w hn hd hz r hr
    rw [he, hPres _ (hd r hr).1, hPres _ (hd r hr).2]),
    hPres _ hF]
  have ha : (rs.map (fun r => (V r.1,V r.2.1))) = rs.map (fun r => (w r.1,w r.2.1)) := by
    apply List.map_congr_left
    intro r hr
    rw [hPres _ (hd r hr).1,hPres _ (hd r hr).2]
  simp [ha,controlsMatch]

theorem differenceTests_valid {m : ℕ} (prior : Controls m) (flag : Fin m)
    (rs : List (Fin m × Fin m × Fin m))
    (hn : ((prior.map Prod.fst) ++ rs.map (fun r => r.2.2)).Nodup)
    (hPrior : flag ∉ prior.map Prod.fst)
    (hSites : ∀ r ∈ rs, r.1 ≠ r.2.1 ∧ r.1 ≠ flag ∧ r.2.1 ≠ flag ∧ r.2.2 ≠ flag ∧
      r.1 ∉ prior.map Prod.fst ++ rs.map (fun r => r.2.2) ∧
      r.2.1 ∉ prior.map Prod.fst ++ rs.map (fun r => r.2.2)) :
    ∀ p ∈ differenceTests prior flag rs, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst := by
  induction rs generalizing prior with
  | nil => simp [differenceTests]
  | cons r rs ih =>
    rcases r with ⟨a,b,d⟩
    obtain ⟨hab,ha,hb,hd,ha',hb'⟩ := hSites (a,b,d) (by simp)
    intro p hp
    simp only [differenceTests,List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [List.map_cons,List.nodup_cons,List.mem_cons]
      refine ⟨⟨fun e => e.elim hab (fun h => ha' (List.mem_append_left _ h)), ?_⟩,?_⟩
      · exact ⟨fun h => hb' (List.mem_append_left _ h),hn.sublist (List.sublist_append_left _ _)⟩
      · intro e
        rcases e with e | e | e
        · exact ha e.symm
        · exact hb e.symm
        · exact hPrior e
    · have hperm : (prior.map Prod.fst ++ d :: rs.map (fun r => r.2.2)).Perm
          (d :: prior.map Prod.fst ++ rs.map (fun r => r.2.2)) := List.perm_middle
      have hn' : (((d,false)::prior).map Prod.fst ++ rs.map (fun r => r.2.2)).Nodup :=
        hperm.nodup_iff.mp hn
      have hsites' (q : Fin m × Fin m × Fin m) (hq : q ∈ rs) := hSites q (List.mem_cons_of_mem _ hq)
      apply ih ((d,false)::prior) hn' (by simp [hd.symm,hPrior]) _ p hp
      intro q hq
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hsites' q hq
      exact ⟨h1,h2,h3,h4,fun hm => h5 (hperm.mem_iff.mpr hm),
        fun hm => h6 (hperm.mem_iff.mpr hm)⟩

theorem initializeDifferenceBits_valid {m : ℕ} (rs : List (Fin m × Fin m × Fin m))
    (hd : ∀ r ∈ rs, r.1 ∉ rs.map (fun r => r.2.2) ∧ r.2.1 ∉ rs.map (fun r => r.2.2)) :
    ∀ p ∈ initializeDifferenceBits rs, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst := by
  intro p hp
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨ha,hb⟩ := hd r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨by simp,?_⟩
    simpa using (show r.2.2 ≠ r.1 from fun he => ha (List.mem_map.mpr ⟨r,hr,he⟩))
  · refine ⟨by simp,?_⟩
    simpa using (show r.2.2 ≠ r.2.1 from fun he => hb (List.mem_map.mpr ⟨r,hr,he⟩))

theorem cleanLexCompare_valid {m : ℕ} (flag : Fin m) (rs : List (Fin m × Fin m × Fin m))
    (hn : (rs.map (fun r => r.2.2)).Nodup)
    (hd : ∀ r ∈ rs, r.1 ∉ rs.map (fun r => r.2.2) ∧ r.2.1 ∉ rs.map (fun r => r.2.2))
    (hf : ∀ r ∈ rs, r.1 ≠ r.2.1 ∧ r.1 ≠ flag ∧ r.2.1 ≠ flag ∧ r.2.2 ≠ flag) :
    ∀ p ∈ cleanLexCompare flag rs, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst := by
  intro p hp
  simp only [cleanLexCompare,List.mem_append,List.mem_reverse] at hp
  rcases hp with (hp | hp) | hp
  · exact initializeDifferenceBits_valid rs hd p hp
  · exact differenceTests_valid [] flag rs hn (by simp)
      (fun r hr => let H := hf r hr; let H' := hd r hr;
        ⟨H.1,H.2.1,H.2.2.1,H.2.2.2,H'.1,H'.2⟩) p hp
  · exact initializeDifferenceBits_valid rs hd p hp

theorem evalFlipProgram_congr_off_wire {m : ℕ} (p : List (FlipInstr m))
    (i : Fin m) (h : ∀ a ∈ p, i ∉ a.1.map Prod.fst)
    {u v : Bits m} (huv : ∀ j ≠ i, u j = v j) :
    ∀ j ≠ i, evalFlipProgram p u j = evalFlipProgram p v j := by
  induction p with
  | nil => exact huv
  | cons a p ih =>
    have H := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc : controlsMatch a.1 (evalFlipProgram p u) = controlsMatch a.1 (evalFlipProgram p v) := by
      apply controlsMatch_congr
      intro x hx
      apply H
      intro he
      exact h a (List.mem_cons_self) (List.mem_map.mpr ⟨x,hx,he⟩)
    intro j hj
    simp only [evalFlipProgram,controlledFlip,hc]
    split
    · by_cases he : j = a.2
      · subst j
        simp only [Function.update_self,H _ hj]
      · simp only [Function.update_of_ne he,H _ hj]
    · exact H _ hj

theorem initializeDifferenceBits_no_flag_control {m : ℕ} (flag : Fin m)
    (rs : List (Fin m × Fin m × Fin m))
    (hf : ∀ r ∈ rs, r.1 ≠ flag ∧ r.2.1 ≠ flag) :
    ∀ p ∈ initializeDifferenceBits rs, flag ∉ p.1.map Prod.fst := by
  intro p hp
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl <;> simp [(hf r hr).1.symm,(hf r hr).2.symm]

theorem cleanLexCompare_preserves_other_wires {m : ℕ} (flag : Fin m)
    (rs : List (Fin m × Fin m × Fin m)) (w : Bits m)
    (hd : ∀ r ∈ rs, r.1 ∉ rs.map (fun r => r.2.2) ∧ r.2.1 ∉ rs.map (fun r => r.2.2))
    (hf : ∀ r ∈ rs, r.1 ≠ flag ∧ r.2.1 ≠ flag) (i : Fin m) (hi : i ≠ flag) :
    evalFlipProgram (cleanLexCompare flag rs) w i = w i := by
  let p := initializeDifferenceBits rs
  let v := evalFlipProgram p w
  let ww := evalFlipProgram (differenceTests [] flag rs) v
  have he (j : Fin m) (hj : j ≠ flag) : ww j = v j := by
    exact evalFlipProgram_outside_targets _ _ _ (fun a ha =>
      (differenceTests_only_flag _ _ _ _ ha) ▸ hj.symm)
  have he' := evalFlipProgram_congr_off_wire p.reverse flag
    (fun a ha => initializeDifferenceBits_no_flag_control flag rs hf a (List.mem_reverse.mp ha)) he i hi
  have hr : evalFlipProgram p.reverse v = w := by
    simpa [v] using evalFlipProgram_reverse_cancel p.reverse
      (fun a ha => (initializeDifferenceBits_valid rs hd a (List.mem_reverse.mp ha)).2) w
  rw [hr] at he'
  simpa only [cleanLexCompare,List.append_assoc,evalFlipProgram_append] using he'

theorem cleanLexCompare_angle_cost {m : ℕ} (flag : Fin m) (rs : List (Fin m × Fin m × Fin m)) :
    circuitCost (flipProgramCircuit (cleanLexCompare flag rs)) = 5*rs.length*Real.pi := by
  rw [flipProgramCircuit_cost,cleanLexCompare_length]
  push_cast
  rfl

end Vienna16


