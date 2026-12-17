module
public import Vienna16.WiredSortingContract
@[expose] public section
namespace Vienna16

def programSetOnes {m : ℕ} (wires : List (Fin m)) : List (FlipInstr m) :=
  wires.map (fun i => ([],i))

theorem programSetOnes_valid {m : ℕ} (wires : List (Fin m)) :
    ∀ p ∈ programSetOnes wires, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  simp

theorem programSetOnes_eval {m : ℕ} (wires : List (Fin m)) (hn : wires.Nodup)
    (v : Bits m) (i : Fin m) :
    evalFlipProgram (programSetOnes wires) v i = if i ∈ wires then !v i else v i := by
  induction wires with
  | nil => simp [programSetOnes,evalFlipProgram]
  | cons a as ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    change controlledFlip [] a (evalFlipProgram (programSetOnes as) v) i = _
    have hU (u : Bits m) : controlledFlip [] a u = Function.update u a (!u a) := rfl
    rw [hU]
    by_cases he : i = a
    · subst i
      rw [Function.update_self,ite_eq_left List.mem_cons_self,ih hn',ite_eq_right ha]
    · rw [Function.update_of_ne he]
      simpa only [List.mem_cons,he,false_or] using ih hn'

abbrev LookupSize (h : ℕ) := Fintype.card (Bits h)

noncomputable def tableAddress (h : ℕ) : Fin (LookupSize h) ≃ Bits h :=
  (Fintype.equivFin _).symm

def querySlot {h : ℕ} (i : Fin (LookupSize h)) : Fin (LookupSize h+LookupSize h) :=
  Fin.castAdd (LookupSize h) i

def constantSlot {h : ℕ} (i : Fin (LookupSize h)) : Fin (LookupSize h+LookupSize h) :=
  Fin.natAdd (LookupSize h) i

def lookupIsOriginalAddressWire {h L : ℕ}
    (p : Fin (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L))) : Prop :=
  ∃ i j, p = networkRecordWire (querySlot i) (Fin.castAdd 3 (j : Fin h))

noncomputable def initialRecordBit {h : ℕ} (table : Bits h → Bool)
    (slot : Fin (LookupSize h+LookupSize h)) (column : Fin (h+3)) : Bool :=
  match finSumFinEquiv.symm slot with
  | .inl _ => column == lookupFlag h
  | .inr i =>
    match (finSumFinEquiv (m := h) (n := 3)).symm column with
    | .inl j => tableAddress h i j
    | .inr j => if j = 1 then table (tableAddress h i) else false

noncomputable def initializeLookupWires {h L : ℕ} (table : Bits h → Bool) :
    List (Fin (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L))) :=
  let rows := List.ofFn (fun i : Fin ((LookupSize h+LookupSize h)*(h+3)) => finProdFinEquiv.symm i)
  (rows.filter (fun p => initialRecordBit table p.1 p.2)).map
    (fun p => networkRecordWire p.1 p.2)

theorem initializeLookupWires_length {h L : ℕ} (table : Bits h → Bool) :
    (initializeLookupWires (L := L) table).length ≤ (LookupSize h+LookupSize h)*(h+3) := by
  unfold initializeLookupWires
  simp only [List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_ofFn

theorem initializeLookupWires_nodup {h L : ℕ} (table : Bits h → Bool) :
    (initializeLookupWires (L := L) table).Nodup := by
  unfold initializeLookupWires
  apply List.Nodup.map (fun x y he => Prod.ext (networkRecordWire_inj.mp he).1 (networkRecordWire_inj.mp he).2)
  apply List.Nodup.filter
  exact List.nodup_ofFn.mpr finProdFinEquiv.symm.injective

theorem initialized_record_mem {h L : ℕ} (table : Bits h → Bool)
    (j : Fin (LookupSize h+LookupSize h)) (i : Fin (h+3)) :
    networkRecordWire j i ∈ initializeLookupWires (L := L) table ↔ initialRecordBit table j i = true := by
  change _ ∈ (List.filter _ _).map _ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,hp,he⟩
    obtain ⟨rfl,rfl⟩ := networkRecordWire_inj.mp he
    exact (List.mem_filter.mp hp).2
  · intro h
    exact ⟨(j,i), List.mem_filter.mpr ⟨List.mem_ofFn.mpr (finProdFinEquiv.symm.surjective (j,i)),h⟩,rfl⟩

theorem initialized_scratch_not_mem {h L : ℕ} (table : Bits h → Bool) (q : Fin L) (i : Option (Fin (h+3))) :
    networkStepWire (N := LookupSize h+LookupSize h) q i ∉ initializeLookupWires table := by
  intro hh
  obtain ⟨a,_,he⟩ := List.mem_map.mp hh
  exact networkRecordWire_ne_step _ _ _ _ he

noncomputable def preloadLookup {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L))) :
    Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)) :=
  evalFlipProgram (programSetOnes (initializeLookupWires table)) v

theorem preloadLookup_scratch_zero {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hZero : ∀ p, ¬ lookupIsOriginalAddressWire p → v p = false) (q : Fin L) (i : Option (Fin (h+3))) :
    preloadLookup table v (networkStepWire q i) = false := by
  rw [preloadLookup,programSetOnes_eval _ (initializeLookupWires_nodup _),
    ite_eq_right (initialized_scratch_not_mem table q i)]
  apply hZero
  rintro ⟨a,b,he⟩
  exact networkRecordWire_ne_step _ _ _ _ he.symm

theorem preloadLookup_constant_slot {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hZero : ∀ p, ¬ lookupIsOriginalAddressWire p → v p = false)
    (j : Fin (LookupSize h)) (i : Fin (h+3)) :
    preloadLookup table v (networkRecordWire (constantSlot j) i) = initialRecordBit table (constantSlot j) i := by
  have h : v (networkRecordWire (constantSlot j) i) = false := by
    apply hZero
    rintro ⟨a,b,he⟩
    have hh := (networkRecordWire_inj.mp he).1
    have h1 := congrArg finSumFinEquiv.symm hh
    change finSumFinEquiv.symm (Fin.natAdd (LookupSize h) j) =
      finSumFinEquiv.symm (Fin.castAdd (LookupSize h) a) at h1
    rw [finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd] at h1
    cases h1
  rw [preloadLookup,programSetOnes_eval _ (initializeLookupWires_nodup _),h]
  by_cases hb : initialRecordBit table (constantSlot j) i = true
  · rw [ite_eq_left (initialized_record_mem _ _ _ |>.2 hb),hb]; rfl
  · rw [ite_eq_right (fun H => hb (initialized_record_mem _ _ _ |>.1 H))]
    cases he : initialRecordBit table (constantSlot j) i <;> simp_all

theorem preloadLookup_query_slot {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hZero : ∀ p, ¬ lookupIsOriginalAddressWire p → v p = false)
    (j : Fin (LookupSize h)) (i : Fin (h+3)) :
    preloadLookup table v (networkRecordWire (querySlot j) i) =
      if i = lookupFlag h then true else v (networkRecordWire (querySlot j) i) := by
  rw [preloadLookup,programSetOnes_eval _ (initializeLookupWires_nodup _)]
  have hm : networkRecordWire (querySlot j) i ∈ initializeLookupWires (L := L) table ↔ i = lookupFlag h := by
    simp [initialized_record_mem,initialRecordBit,querySlot]
  by_cases he : i = lookupFlag h
  · rw [ite_eq_left (hm.2 he),ite_eq_left he]
    have hh : v (networkRecordWire (Fin.castAdd (LookupSize h) j) i) = false := by
      apply hZero
      rintro ⟨a,b,he'⟩
      have hV := congrArg Fin.val ((networkRecordWire_inj.mp he').2)
      have hv : i.val = h := by rw [he]; simp [lookupFlag]
      simp [hv] at hV
      exact (Nat.ne_of_lt b.isLt) hV.symm
    exact congrArg Bool.not hh
  · rw [ite_eq_right (fun H => he (hm.1 H)),ite_eq_right he]

theorem lookupSize_eq (h : ℕ) : LookupSize h = 2^h := by
  unfold LookupSize Bits
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

noncomputable def preloadedRecords {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L))) :
    List (LookupRecord (LookupAddress h) Unit) :=
  List.ofFn (fun i => decodeLookupRecord lookupAddress (lookupFlag h) (lookupData h)
    (observeRecord networkRecordWire (preloadLookup table v) i))

theorem preloaded_constant_row {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hz : ∀ p, ¬lookupIsOriginalAddressWire p → v p = false) (i : Fin (LookupSize h)) :
    decodeLookupRecord lookupAddress (lookupFlag h) (lookupData h)
      (observeRecord networkRecordWire (preloadLookup table v) (constantSlot i)) =
      .constant (toLex (tableAddress h i)) (table (tableAddress h i)) := by
  have hh (j : Fin (h+3)) :
      observeRecord networkRecordWire (preloadLookup table v) (constantSlot i) j =
        initialRecordBit table (constantSlot i) j := preloadLookup_constant_slot table v hz i j
  unfold decodeLookupRecord
  rw [hh]
  have hf : initialRecordBit table (constantSlot i) (lookupFlag h) = false := by
    simp only [initialRecordBit,constantSlot,lookupFlag,finSumFinEquiv_symm_apply_natAdd]
    norm_num
  rw [hf]
  simp only [Bool.false_eq_true,ite_false,hh]
  congr 1
  · unfold lookupAddress
    apply congrArg toLex
    funext j
    rw [hh]
    simp only [initialRecordBit,constantSlot,finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd]
  · simp only [initialRecordBit,constantSlot,lookupData,finSumFinEquiv_symm_apply_natAdd,ite_true]

noncomputable def rawQueryAddress {h L : ℕ}
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (i : Fin (LookupSize h)) : Bits h :=
  fun j => v (networkRecordWire (querySlot i) (Fin.castAdd 3 j))

theorem preloaded_query_row {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hz : ∀ p, ¬lookupIsOriginalAddressWire p → v p = false) (i : Fin (LookupSize h)) :
    decodeLookupRecord lookupAddress (lookupFlag h) (lookupData h)
      (observeRecord networkRecordWire (preloadLookup table v) (querySlot i)) =
      .query (toLex (rawQueryAddress v i)) () := by
  have hh (j : Fin (h+3)) :
      observeRecord networkRecordWire (preloadLookup table v) (querySlot i) j =
        if j = lookupFlag h then true else v (networkRecordWire (querySlot i) j) :=
    preloadLookup_query_slot table v hz i j
  unfold decodeLookupRecord
  rw [hh,ite_eq_left rfl,ite_eq_left rfl]
  congr 1
  apply congrArg toLex
  funext j
  rw [hh,ite_eq_right (show Fin.castAdd 3 j ≠ lookupFlag h from fun e => by
    have he := congrArg Fin.val e
    exact (Nat.ne_of_lt j.isLt) he)]
  rfl

theorem preloadedRecords_decompose {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hz : ∀ p, ¬lookupIsOriginalAddressWire p → v p = false) :
    preloadedRecords table v =
      (List.ofFn (fun i => LookupRecord.query (toLex (rawQueryAddress v i)) ())) ++
      List.ofFn (fun i => LookupRecord.constant (toLex (tableAddress h i)) (table (tableAddress h i))) := by
  unfold preloadedRecords
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext i
    exact preloaded_query_row table v hz i
  · congr 1
    funext i
    exact preloaded_constant_row table v hz i

theorem preloadedRecords_full_table {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hz : ∀ p, ¬lookupIsOriginalAddressWire p → v p = false) (a : LookupAddress h) :
    LookupRecord.constant a (table (ofLex a)) ∈ preloadedRecords table v := by
  rw [preloadedRecords_decompose table v hz]
  apply List.mem_append_right
  exact List.mem_ofFn.mpr ⟨(tableAddress h).symm (ofLex a), by simp⟩

theorem preloadedRecords_no_incorrect_table {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hz : ∀ p, ¬lookupIsOriginalAddressWire p → v p = false)
    (a : LookupAddress h) (value : Bool)
    (hm : LookupRecord.constant a value ∈ preloadedRecords table v) :
    value = table (ofLex a) := by
  rw [preloadedRecords_decompose table v hz,List.mem_append] at hm
  rcases hm with hm|hm
  · obtain ⟨i,hh⟩ := List.mem_ofFn.mp hm
    cases hh
  · obtain ⟨i,hh⟩ := List.mem_ofFn.mp hm
    cases hh
    rfl

theorem preloadedRecords_scan_out_zero {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hz : ∀ p, ¬lookupIsOriginalAddressWire p → v p = false)
    (i : Fin (LookupSize h+LookupSize h)) : preloadLookup table v (networkRecordWire i (lookupOut h)) = false := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change preloadLookup table v (networkRecordWire (querySlot j) (lookupOut h)) = false
    rw [preloadLookup_query_slot table v hz j _,ite_eq_right (lookupFlag_ne_out h).symm]
    apply hz
    rintro ⟨a,b,he⟩
    have hV := congrArg Fin.val ((networkRecordWire_inj.mp he).2)
    simp [lookupOut] at hV
    omega
  · change preloadLookup table v (networkRecordWire (constantSlot j) (lookupOut h)) = false
    rw [preloadLookup_constant_slot table v hz]
    simp only [initialRecordBit,constantSlot,lookupOut,finSumFinEquiv_symm_apply_natAdd]
    norm_num

theorem list_sum_ofFn_fin {D : ℕ} (f : Fin D → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction D with
  | zero => simp
  | succ D ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

theorem preloadedRecords_exact_query_count {h L : ℕ} (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hz : ∀ p, ¬lookupIsOriginalAddressWire p → v p = false) :
    phaseCount (idealLookup (table ∘ ofLex) (preloadedRecords table v)) =
      ∑ i, if table (rawQueryAddress v i) then 1 else 0 := by
  rw [preloadedRecords_decompose table v hz]
  have hq (as : List (Bits h)) :
      idealLookup (table ∘ ofLex) (as.map (fun a => LookupRecord.query (toLex a) ())) =
        as.map (fun a => ((),table a)) := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp [idealLookup,Function.comp_def] at ih ⊢
      exact ih
  have hc (as : List (Bits h)) :
      idealLookup (table ∘ ofLex) (as.map (fun a : Bits h =>
        LookupRecord.constant (q := Unit) (toLex a) (table a))) = [] := by
    induction as with
    | nil => rfl
    | cons a as ih => simp [idealLookup,ih]
  have happ (as bs : List (LookupRecord (LookupAddress h) Unit)) :
      idealLookup (table ∘ ofLex) (as++bs) =
        idealLookup (table ∘ ofLex) as ++ idealLookup (table ∘ ofLex) bs := by
    simp [idealLookup_eq_filterMap,List.filterMap_append]
  have hqf : (List.ofFn (rawQueryAddress v)).map (fun a => LookupRecord.query (toLex a) ()) =
      List.ofFn (fun i => LookupRecord.query (toLex (rawQueryAddress v i)) ()) := by rw [List.map_ofFn]; rfl
  have hcf : (List.ofFn (tableAddress h)).map (fun a => LookupRecord.constant (q := Unit) (toLex a) (table a)) =
      List.ofFn (fun i => LookupRecord.constant (toLex (tableAddress h i)) (table (tableAddress h i))) := by
      rw [List.map_ofFn]; rfl
  rw [happ,← hqf,← hcf,hq,hc,List.append_nil]
  simp only [phaseCount,List.map_ofFn,Function.comp_apply,list_sum_ofFn_fin]

noncomputable def lookupCompute {h L : ℕ} (net : Fin L → Fin (LookupSize h+LookupSize h) × Fin (LookupSize h+LookupSize h))
    (table : Bits h → Bool) : List (FlipInstr (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L))) :=
  sortAndScan net (lookupFlag h) (lookupData h) (lookupOut h) ++
    programSetOnes (initializeLookupWires table)

noncomputable def lookupComputePhases (h L : ℕ) (α : ℝ) :
    List (Controls (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)) × ℝ) :=
  lookupPhases α (networkScanRows (lookupFlag h) (lookupData h) (lookupOut h))

theorem lookupCompute_valid {h L : ℕ}
    (net : Fin L → Fin (LookupSize h+LookupSize h) × Fin (LookupSize h+LookupSize h))
    (hd : ∀ i, (net i).1 ≠ (net i).2) (table : Bits h → Bool) :
    ∀ p ∈ lookupCompute net table, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact sortAndScan_valid net hd _ _ _ (lookupFlag_ne_data _) (lookupFlag_ne_out _) (lookupData_ne_out _) _ hp
  · exact programSetOnes_valid _ _ hp

theorem lookupComputePhases_valid (h L : ℕ) (α : ℝ) :
    ∀ q ∈ lookupComputePhases h L α, (q.1.map Prod.fst).Nodup :=
  lookupPhases_valid _ _ (networkScanRows_valid _ _ _ (lookupFlag_ne_data _) (lookupFlag_ne_out _) (lookupData_ne_out _))

theorem lookupCompute_angle_cost {h L : ℕ}
    (net : Fin L → Fin (LookupSize h+LookupSize h) × Fin (LookupSize h+LookupSize h))
    (table : Bits h → Bool) :
    circuitCost (flipProgramCircuit (lookupCompute net table)) ≤
      ((2*(LookupSize h : ℝ)+8*L*(h+3))+(LookupSize h+LookupSize h : ℝ)*(h+3)+2*LookupSize h)*Real.pi := by
  let N := LookupSize h+LookupSize h
  have hs := sortAndScan_angle_cost net (lookupFlag h) (lookupData h) (lookupOut h)
  have hp : circuitCost (flipProgramCircuit ((programSetOnes (initializeLookupWires (L := L) table)))) ≤
      ((N:ℝ)*(h+3))*Real.pi := by
    rw [flipProgramCircuit_cost,programSetOnes,List.length_map]
    have hh : ((initializeLookupWires (L := L) table).length:ℝ) ≤ N*(h+3) := by exact_mod_cast initializeLookupWires_length table
    exact mul_le_mul_of_nonneg_right hh Real.pi_pos.le
  simp only [lookupCompute,flipProgramCircuit_cost,List.length_append,Nat.cast_add] at hs hp ⊢
  rw [add_mul]
  exact (add_le_add hs hp).trans_eq (by dsimp [N]; push_cast; ring)

theorem lookupCompute_phase_count {h L : ℕ}
    (net : Fin L → Fin (LookupSize h+LookupSize h) × Fin (LookupSize h+LookupSize h))
    (hd : ∀ i, (net i).1 ≠ (net i).2) (hSort : LexSortingCertificate (w := h+3) net)
    (table : Bits h → Bool)
    (v : Bits (Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)))
    (hz : ∀ p, ¬lookupIsOriginalAddressWire p → v p = false) (α : ℝ) :
    accumulateConditionalPhases (lookupComputePhases h L α) (evalFlipProgram (lookupCompute net table) v) =
      ((∑ i, if table (rawQueryAddress v i) then (1:ℕ) else 0) : ℝ)*α := by
  simp only [lookupCompute,evalFlipProgram_append]
  change accumulateConditionalPhases _ (evalFlipProgram (sortAndScan net _ _ _) (preloadLookup table v)) = _
  have hh := sortAndScan_phase_correct net hd lookupAddress (lookupFlag h) (lookupData h) (lookupOut h)
    (lookupFlag_ne_data h) (lookupFlag_ne_out h) (lookupData_ne_out h) (table ∘ ofLex) α
    (preloadLookup table v) (preloadLookup_scratch_zero table v hz) (preloadedRecords_scan_out_zero table v hz)
    (hSort.decoded_sorted _) (preloadedRecords_full_table table v hz) (preloadedRecords_no_incorrect_table table v hz)
  have he := congrArg (fun n : ℕ => (n:ℝ)*α) (preloadedRecords_exact_query_count table v hz)
  push_cast at he
  exact hh.trans (by simpa [preloadedRecords] using he)

end Vienna16


