module
public import Vienna16.AllocatedReversibleNetwork
public import Vienna16.ReversibleLookupPhase
public import Vienna16.ReversibleNetworkPermutation
@[expose] public section
namespace Vienna16

noncomputable def networkScanRows {N w L : ℕ} (flag data out : Fin w) :
    List (ScanRow (Fintype.card (NetworkWire N w L))) :=
  List.ofFn (fun i : Fin N =>
    ⟨networkRecordWire i flag,networkRecordWire i data,networkRecordWire i out⟩)

theorem networkScanRows_valid {N w L : ℕ} (flag data out : Fin w)
    (hfd : flag ≠ data) (hfo : flag ≠ out) (hdo : data ≠ out) :
    scanWiringValid none (networkScanRows (N := N) (L := L) flag data out) := by
  refine ⟨?_,?_,?_⟩
  · rw [networkScanRows,List.map_ofFn,List.nodup_ofFn]
    intro x y he
    exact (networkRecordWire_inj.mp he).1
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨fun e => hfd (networkRecordWire_inj.mp e).2, ?_,?_⟩
    · rw [networkScanRows,List.map_ofFn,List.mem_ofFn]
      rintro ⟨j,hj⟩
      exact hfo (networkRecordWire_inj.mp hj).2.symm
    · rw [networkScanRows,List.map_ofFn,List.mem_ofFn]
      rintro ⟨j,hj⟩
      exact hdo (networkRecordWire_inj.mp hj).2.symm
  · simp

def decodeLookupRecord {w : ℕ} {ι : Type*} (address : (Fin w → Bool) → ι)
    (flag data : Fin w) (v : Fin w → Bool) : LookupRecord ι Unit :=
  if v flag then .query (address v) () else .constant (address v) (v data)

def eraseLookupTag {ι q q' : Type*} (tag : q') : LookupRecord ι q → LookupRecord ι q'
  | .constant a b => .constant a b
  | .query a _ => .query a tag

theorem lookupOrder_eraseTag {ι q q' : Type*} [LinearOrder ι] (t : q') (a b : LookupRecord ι q) :
    lookupOrder (eraseLookupTag t a) (eraseLookupTag t b) ↔ lookupOrder a b := by
  cases a <;> cases b <;> rfl

theorem idealLookup_eq_filterMap {ι q : Type*} (table : ι → Bool) (rs : List (LookupRecord ι q)) :
    idealLookup table rs = rs.filterMap (fun a => match a with
      | .constant _ _ => none
      | .query a t => some (t,table a)) := by
  induction rs with
  | nil => rfl
  | cons a rs ih => cases a <;> simp [idealLookup,ih]

theorem idealLookup_phaseCount_perm {ι q : Type*} (table : ι → Bool)
    {rs ss : List (LookupRecord ι q)} (h : rs.Perm ss) :
    phaseCount (idealLookup table rs) = phaseCount (idealLookup table ss) := by
  simp only [idealLookup_eq_filterMap,phaseCount]
  exact ((h.filterMap _).map _).sum_eq

theorem idealLookup_phaseCount_eraseTag {ι q q' : Type*} (table : ι → Bool)
    (tag : q') (rs : List (LookupRecord ι q)) :
    phaseCount (idealLookup table (rs.map (eraseLookupTag tag))) = phaseCount (idealLookup table rs) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    cases a <;> simp_all [eraseLookupTag,idealLookup,phaseCount]

noncomputable def sortAndScan {N w L : ℕ} (net : Fin L → Fin N × Fin N)
    (flag data out : Fin w) : List (FlipInstr (Fintype.card (NetworkWire N w L))) :=
  scanWiring none (networkScanRows flag data out) ++ networkProgram networkRecordWire (allocatedNetwork net)

theorem sortAndScan_valid {N w L : ℕ} (net : Fin L → Fin N × Fin N)
    (hd : ∀ i, (net i).1 ≠ (net i).2) (flag data out : Fin w)
    (hfd : flag ≠ data) (hfo : flag ≠ out) (hdo : data ≠ out) :
    ∀ p ∈ sortAndScan net flag data out, (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact scanWiring_valid _ _ (networkScanRows_valid _ _ _ hfd hfo hdo) _ hp
  · apply networkProgram_valid _ p hp
    intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact allocatedStep_valid i (net i) (hd i)

theorem sortAndScan_angle_cost {N w L : ℕ} (net : Fin L → Fin N × Fin N) (flag data out : Fin w) :
    circuitCost (flipProgramCircuit (sortAndScan net flag data out)) ≤
      (2*N+8*L*w)*Real.pi := by
  rw [flipProgramCircuit_cost]
  have hs := scanWiring_length none (networkScanRows (N := N) (L := L) flag data out)
  rw [networkScanRows,List.length_ofFn] at hs
  have hn : (networkProgram networkRecordWire (allocatedNetwork (w := w) net)).length = L*(8*w) := by
    have h := allocatedNetwork_cost (w := w) net
    rw [flipProgramCircuit_cost] at h
    have he := (mul_left_inj' Real.pi_pos.ne').mp h
    exact_mod_cast he
  rw [sortAndScan,List.length_append,hn]
  push_cast
  have hs' : ((scanWiring none (networkScanRows (N := N) (L := L) flag data out)).length:ℝ) ≤ 2*N := by exact_mod_cast hs
  calc
    _ ≤ (2*(N:ℝ)+(L:ℝ)*(8*w))*Real.pi := mul_le_mul_of_nonneg_right (add_le_add hs' le_rfl) Real.pi_pos.le
    _ = _ := by ring

/-- The allocated compare/exchange network and scan jointly implement a table
phase, on preloaded records. The only sorting hypothesis is that the supplied
network's decoded output is ordered by address and then its query flag. -/
theorem sortAndScan_phase_correct {N w L : ℕ} {ι : Type*} [LinearOrder ι]
    (net : Fin L → Fin N × Fin N) (hd : ∀ i, (net i).1 ≠ (net i).2)
    (address : (Fin w → Bool) → ι) (flag data out : Fin w)
    (hfd : flag ≠ data) (hfo : flag ≠ out) (hdo : data ≠ out)
    (table : ι → Bool) (α : ℝ) (v : Bits (Fintype.card (NetworkWire N w L)))
    (hv : ∀ i j, v (networkStepWire i j) = false)
    (hs : ∀ i, v (networkRecordWire i out) = false)
    (hSorted : (List.ofFn (fun i => decodeLookupRecord address flag data
      (evalNetwork (allocatedNetwork net) (observeRecord networkRecordWire v) i))).Pairwise lookupOrder)
    (hTable : ∀ a, LookupRecord.constant (q := Unit) a (table a) ∈ List.ofFn
      (fun i => decodeLookupRecord address flag data (observeRecord networkRecordWire v i)))
    (hData : ∀ a b, LookupRecord.constant (q := Unit) a b ∈ List.ofFn
      (fun i => decodeLookupRecord address flag data (observeRecord networkRecordWire v i)) → b = table a) :
    accumulateConditionalPhases (lookupPhases α (networkScanRows (N := N) flag data out))
      (evalFlipProgram (sortAndScan net flag data out) v) =
      (phaseCount (idealLookup table (List.ofFn (fun i =>
        decodeLookupRecord address flag data (observeRecord networkRecordWire v i)))) : ℝ)*α := by
  let V := evalFlipProgram (networkProgram networkRecordWire (allocatedNetwork net)) v
  let rs := networkScanRows (N := N) (L := L) flag data out
  let sorted := evalNetwork (allocatedNetwork net) (observeRecord networkRecordWire v)
  have hObs : observeRecord networkRecordWire V = sorted := allocatedNetwork_eval net hd v hv
  let input := List.ofFn (fun i => decodeLookupRecord address flag data (observeRecord networkRecordWire v i))
  let decoded := List.ofFn (fun i => decodeLookupRecord address flag data (sorted i))
  have hPerm : decoded.Perm input := evalNetwork_records_perm _ _ _
  let read (r : ScanRow (Fintype.card (NetworkWire N w L))) : ι :=
    if h : ∃ i : Fin N, networkRecordWire i flag = r.flag then
      address (observeRecord networkRecordWire V (Classical.choose h))
    else address (fun _ => false)
  have hRead (i : Fin N) :
      read ⟨networkRecordWire i flag,networkRecordWire i data,networkRecordWire i out⟩ =
        address (observeRecord networkRecordWire V i) := by
    unfold read
    have H : ∃ j : Fin N, networkRecordWire (L := L) j flag = networkRecordWire i flag := ⟨i,rfl⟩
    rw [dite_eq_left H]
    rw [(networkRecordWire_inj.mp (Classical.choose_spec H)).1]
  let actual := readLookupRecords read V rs
  have hMap : actual.map (eraseLookupTag ()) = decoded := by
    simp only [actual,readLookupRecords,rs,networkScanRows,List.map_ofFn]
    congr 1
    funext i
    change eraseLookupTag () (if V (networkRecordWire i flag) = true
      then LookupRecord.query _ _ else LookupRecord.constant _ _) = _
    rw [hRead]
    rw [← hObs]
    unfold decodeLookupRecord observeRecord
    split <;> rfl
  have hActual : actual.Pairwise lookupOrder := by
    have hh : (actual.map (eraseLookupTag ())).Pairwise lookupOrder := by rwa [hMap]
    rw [List.pairwise_map] at hh
    exact hh.imp (fun H => (lookupOrder_eraseTag () _ _).1 H)
  have hConst (a : ι) (b : Bool) :
      LookupRecord.constant (q := Fin (Fintype.card (NetworkWire N w L))) a b ∈ actual ↔
        LookupRecord.constant (q := Unit) a b ∈ input := by
    rw [← hPerm.mem_iff,hMap.symm,List.mem_map]
    constructor
    · intro h; exact ⟨_,h,rfl⟩
    · rintro ⟨r,hr,he⟩
      cases r with
      | constant x y => cases he; exact hr
      | query x y => cases he
  have hZero (r : ScanRow (Fintype.card (NetworkWire N w L))) (hr : r ∈ rs) : V r.out = false := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    change observeRecord networkRecordWire V i out = false
    rw [hObs]
    exact evalNetwork_preserves_uniform_column _ _ _ false hs i
  rw [sortAndScan,evalFlipProgram_append]
  change accumulateConditionalPhases (lookupPhases α rs) (evalFlipProgram (scanWiring none rs) V) = _
  rw [wired_scan_phase_correct read table rs V (networkScanRows_valid _ _ _ hfd hfo hdo)
    hZero hActual (fun a => (hConst a _).2 (hTable a)) (fun a b hb => hData a b ((hConst _ _).1 hb))]
  rw [← idealLookup_phaseCount_eraseTag table () actual,hMap,idealLookup_phaseCount_perm _ hPerm]

end Vienna16


