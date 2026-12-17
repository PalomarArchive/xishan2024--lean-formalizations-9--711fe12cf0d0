module
public import Vienna16.ReversibleLexCompare
@[expose] public section
namespace Vienna16

structure ScanRow (m : ℕ) where
  flag : Fin m
  data : Fin m
  out : Fin m

def scanPrevious {m : ℕ} (v : Bits m) : Option (Fin m) → Bool
  | none => false
  | some p => v p

def scanRowProgram {m : ℕ} (p : Option (Fin m)) (r : ScanRow m) : List (FlipInstr m) :=
  ([(r.flag,false),(r.data,true)],r.out) ::
    (p.toList.map (fun a => ([(r.flag,true),(a,true)],r.out)))

def scanPayload {m : ℕ} (r : ScanRow m) (v : Bits m) (previous : Bool) : Bool :=
  if v r.flag then previous else v r.data

def scanRowValid {m : ℕ} (p : Option (Fin m)) (r : ScanRow m) : Prop :=
  r.flag ≠ r.data ∧ r.flag ≠ r.out ∧ r.data ≠ r.out ∧
  ∀ a ∈ p, r.flag ≠ a ∧ a ≠ r.out

theorem scanRowProgram_valid {m : ℕ} {p : Option (Fin m)} {r : ScanRow m} (h : scanRowValid p r) :
    ∀ i ∈ scanRowProgram p r, (i.1.map Prod.fst).Nodup ∧ i.2 ∉ i.1.map Prod.fst := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · simp [h.1,h.2.1.symm,h.2.2.1.symm]
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    have hh := h.2.2.2 a (by simpa using ha)
    simp [hh.1,h.2.1.symm,hh.2.symm]

theorem scanRowProgram_preserve {m : ℕ} (p : Option (Fin m)) (r : ScanRow m)
    (v : Bits m) (i : Fin m) (hi : i ≠ r.out) :
    evalFlipProgram (scanRowProgram p r) v i = v i := by
  apply evalFlipProgram_outside_targets
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact hi.symm
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact hi.symm

theorem conditionalFlip_bit {m : ℕ} (l : Controls m) (i : Fin m) (v : Bits m) :
    controlledFlip l i v i = xor (v i) (controlsMatch l v) := by
  unfold controlledFlip
  rw [apply_ite (fun v : Bits m => v i)]
  simp only [Function.update_self]
  cases v i <;> cases controlsMatch l v <;> decide

@[simp] theorem controlsMatch_no_controls {m : ℕ} (v : Bits m) : controlsMatch [] v = true := rfl

theorem scanRowProgram_eval {m : ℕ} (p : Option (Fin m)) (r : ScanRow m)
    (v : Bits m) (h : scanRowValid p r) :
    evalFlipProgram (scanRowProgram p r) v r.out =
      xor (v r.out) (scanPayload r v (scanPrevious v p)) := by
  cases p with
  | none =>
    simp only [scanRowProgram,Option.toList,List.map_nil,evalFlipProgram,conditionalFlip_bit,
      controlsMatch_cons,controlsMatch_no_controls,scanPayload,scanPrevious]
    cases v r.out <;> cases v r.flag <;> cases v r.data <;> decide
  | some a =>
    let V := controlledFlip [(r.flag,true),(a,true)] r.out v
    have hr (j : Fin m) (hj : j ≠ r.out) : V j = v j := by
      unfold V controlledFlip
      split
      · exact Function.update_of_ne hj _ _
      · rfl
    change controlledFlip [(r.flag,false),(r.data,true)] r.out V r.out = _
    rw [conditionalFlip_bit]
    simp only [controlsMatch_cons,controlsMatch_no_controls,hr _ h.2.1,hr _ h.2.2.1,V,conditionalFlip_bit,
      scanPayload,scanPrevious]
    cases v r.out <;> cases v r.flag <;> cases v r.data <;> cases v a <;> decide

def scanWiring {m : ℕ} (p : Option (Fin m)) : List (ScanRow m) → List (FlipInstr m)
  | [] => []
  | r::rs => scanWiring (some r.out) rs ++ scanRowProgram p r

def scanExpected {m : ℕ} (v : Bits m) (previous : Bool) : List (ScanRow m) → List (Fin m × Bool)
  | [] => []
  | r::rs =>
    let b := scanPayload r v previous
    (r.out,b) :: scanExpected v b rs

def scanWiringValid {m : ℕ} (p : Option (Fin m)) (rs : List (ScanRow m)) : Prop :=
  (rs.map ScanRow.out).Nodup ∧
  (∀ r ∈ rs, r.flag ≠ r.data ∧ r.flag ∉ rs.map ScanRow.out ∧ r.data ∉ rs.map ScanRow.out) ∧
  ∀ a ∈ p, a ∉ rs.map ScanRow.out ∧ ∀ r ∈ rs, r.flag ≠ a

theorem scanWiringValid_cons {m : ℕ} (p : Option (Fin m)) (r : ScanRow m) (rs : List (ScanRow m))
    (h : scanWiringValid p (r::rs)) : scanRowValid p r ∧ scanWiringValid (some r.out) rs := by
  obtain ⟨hn,hf,hp⟩ := h
  obtain ⟨hfd,hfo,hdo⟩ := hf r List.mem_cons_self
  have hf' (t : ScanRow m) (ht : t ∈ rs) := hf t (List.mem_cons_of_mem _ ht)
  refine ⟨⟨hfd,fun he => hfo (by simp [he]),fun he => hdo (by simp [he]),?_⟩,?_⟩
  · intro a ha
    exact ⟨(hp a ha).2 r List.mem_cons_self,fun he => (hp a ha).1 (by simp [he])⟩
  · rw [List.map_cons,List.nodup_cons] at hn
    exact ⟨hn.2,fun t ht => ⟨(hf' t ht).1,fun H => (hf' t ht).2.1 (by simp [H]),
      fun H => (hf' t ht).2.2 (by simp [H])⟩,
      fun a ha => by
        obtain rfl : r.out = a := by simpa using ha
        exact ⟨hn.1,fun t ht he => (hf' t ht).2.1 (by simp [he])⟩⟩

theorem scanWiring_valid {m : ℕ} (p : Option (Fin m)) (rs : List (ScanRow m))
    (h : scanWiringValid p rs) :
    ∀ i ∈ scanWiring p rs, (i.1.map Prod.fst).Nodup ∧ i.2 ∉ i.1.map Prod.fst := by
  induction rs generalizing p with
  | nil => simp [scanWiring]
  | cons r rs ih =>
    obtain ⟨hr,hrs⟩ := scanWiringValid_cons p r rs h
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact ih _ hrs i hi
    · exact scanRowProgram_valid hr i hi

theorem scanWiring_preserve {m : ℕ} (p : Option (Fin m)) (rs : List (ScanRow m))
    (v : Bits m) (i : Fin m) (hi : i ∉ rs.map ScanRow.out) :
    evalFlipProgram (scanWiring p rs) v i = v i := by
  induction rs generalizing p v with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hi
    rw [scanWiring,evalFlipProgram_append,ih _ _ hi.2,scanRowProgram_preserve _ _ _ _ hi.1]

theorem scanWiring_eval {m : ℕ} (p : Option (Fin m)) (rs : List (ScanRow m))
    (v : Bits m) (h : scanWiringValid p rs) (hz : ∀ r ∈ rs, v r.out = false) :
    ∀ a b, (a,b) ∈ scanExpected v (scanPrevious v p) rs →
      evalFlipProgram (scanWiring p rs) v a = b := by
  induction rs generalizing p v with
  | nil => simp [scanExpected]
  | cons r rs ih =>
    obtain ⟨hr,hrs⟩ := scanWiringValid_cons p r rs h
    let V := evalFlipProgram (scanRowProgram p r) v
    have hPrev : V r.out = scanPayload r v (scanPrevious v p) := by
      dsimp only [V]
      rw [scanRowProgram_eval _ _ _ hr,hz r List.mem_cons_self]
      simp
    have he (t : ScanRow m) (ht : t ∈ rs) : t.out ≠ r.out := by
      have hn := h.1
      rw [List.map_cons,List.nodup_cons] at hn
      intro he
      exact hn.1 (List.mem_map.mpr ⟨t,ht,he⟩)
    have hz' (t : ScanRow m) (ht : t ∈ rs) : V t.out = false :=
      (scanRowProgram_preserve _ _ _ _ (he t ht)).trans (hz t (List.mem_cons_of_mem _ ht))
    have hh (t : ScanRow m) (ht : t ∈ rs) :
        V t.flag = v t.flag ∧ V t.data = v t.data := by
      obtain ⟨_,h1,h2⟩ := h.2.1 t (List.mem_cons_of_mem _ ht)
      exact ⟨scanRowProgram_preserve _ _ _ _ (fun e => h1 (by simp [e])),
        scanRowProgram_preserve _ _ _ _ (fun e => h2 (by simp [e]))⟩
    have hEq (ws : List (ScanRow m)) (hw : ws ⊆ rs) (q : Bool) :
        scanExpected V q ws = scanExpected v q ws := by
      induction ws generalizing q with
      | nil => rfl
      | cons t ts ih =>
        obtain ⟨h1,h2⟩ := hh t (hw List.mem_cons_self)
        simp only [scanExpected,scanPayload,h1,h2]
        rw [ih (fun x hx => hw (List.mem_cons_of_mem _ hx))]
    intro a b hab
    rcases List.mem_cons.mp hab with e|hab
    · rcases Prod.mk.inj e with ⟨rfl,rfl⟩
      rw [scanWiring,evalFlipProgram_append]
      exact (scanWiring_preserve _ _ _ _ (by
        have hn := h.1
        rw [List.map_cons,List.nodup_cons] at hn
        exact hn.1)).trans hPrev
    · rw [scanWiring,evalFlipProgram_append]
      apply ih _ V hrs hz' a b
      change (a,b) ∈ scanExpected V (V r.out) rs
      rwa [hPrev,hEq rs (fun _ => id)]

theorem scanWiring_length {m : ℕ} (p : Option (Fin m)) (rs : List (ScanRow m)) :
    (scanWiring p rs).length ≤ 2*rs.length := by
  induction rs generalizing p with
  | nil => simp [scanWiring]
  | cons r rs ih =>
    simp only [scanWiring,List.length_append,List.length_cons,scanRowProgram,List.length_map]
    have hh := ih (some r.out)
    cases p <;> simp <;> omega

end Vienna16


