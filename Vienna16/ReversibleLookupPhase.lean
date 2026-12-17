module
public import Vienna16.ReversibleLookupScan
public import Vienna16.SortedLookupCorrectness
@[expose] public section
namespace Vienna16

def readLookupRecords {m : ℕ} {ι : Type*} (address : ScanRow m → ι) (v : Bits m)
    (rs : List (ScanRow m)) : List (LookupRecord ι (Fin m)) :=
  rs.map fun r => if v r.flag then .query (address r) r.out else .constant (address r) (v r.data)

noncomputable def lookupPhases {m : ℕ} (α : ℝ) (rs : List (ScanRow m)) : List (Controls m × ℝ) :=
  rs.map (fun r => ([(r.flag,true),(r.out,true)],α))

theorem lookupPhases_valid {m : ℕ} (α : ℝ) (rs : List (ScanRow m))
    (h : scanWiringValid none rs) :
    ∀ a ∈ lookupPhases α rs, (a.1.map Prod.fst).Nodup := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  have hh : r.flag ≠ r.out := fun he => (h.2.1 r hr).2.1 (by
    rw [he]; exact List.mem_map.mpr ⟨r,hr,rfl⟩)
  simp [hh]

theorem lookupPhases_cost {m : ℕ} (α : ℝ) (rs : List (ScanRow m)) :
    ((lookupPhases α rs).map fun p => |p.2|).sum = rs.length*|α| := by
  simp [lookupPhases,List.map_map,Function.comp_def,List.sum_replicate]

theorem scanExpected_consistent_count {m : ℕ} {ι : Type*} (address : ScanRow m → ι)
    (rs : List (ScanRow m)) (before after : Bits m) (previous : Bool)
    (hflags : ∀ r ∈ rs, after r.flag = before r.flag)
    (hvals : ∀ p ∈ scanExpected before previous rs, after p.1 = p.2)
    (α : ℝ) :
    accumulateConditionalPhases (lookupPhases α rs) after =
      (phaseCount (scanLookup previous (readLookupRecords address before rs)) : ℝ)*α := by
  induction rs generalizing previous with
  | nil => simp [lookupPhases,readLookupRecords,scanLookup,phaseCount,accumulateConditionalPhases]
  | cons r rs ih =>
    have hf := hflags r List.mem_cons_self
    have hd : after r.out = scanPayload r before previous := hvals _ List.mem_cons_self
    let t := scanPayload r before previous
    have hnext := ih t (fun r hr => hflags r (List.mem_cons_of_mem _ hr))
      (fun p hp => hvals p (List.mem_cons_of_mem _ hp))
    simp only [lookupPhases,readLookupRecords,List.map_cons,accumulateConditionalPhases,List.sum_cons] at hnext ⊢
    rw [controlsMatch_cons,controlsMatch_cons,controlsMatch_no_controls,hf,hd]
    change (if ((before r.flag == true) && ((t == true) && true)) then α else 0) + _ = _
    rw [hnext]
    cases h : before r.flag
    · simp [h,scanLookup,t,scanPayload]
    · simp only [scanLookup,ite_true,phaseCount,List.map_cons,List.sum_cons,Nat.cast_add]
      cases hh : previous <;> simp [t,scanPayload,h,hh] <;> ring

theorem wired_scan_phase_correct {m : ℕ} {ι : Type*} [LinearOrder ι]
    (address : ScanRow m → ι) (table : ι → Bool) (rs : List (ScanRow m)) (before : Bits m)
    (hValid : scanWiringValid none rs) (hZero : ∀ r ∈ rs, before r.out = false)
    (hSort : (readLookupRecords address before rs).Pairwise lookupOrder)
    (hTable : ∀ a, LookupRecord.constant (q := Fin m) a (table a) ∈ readLookupRecords address before rs)
    (hData : ∀ a b, LookupRecord.constant (q := Fin m) a b ∈ readLookupRecords address before rs → b = table a)
    (α : ℝ) :
    accumulateConditionalPhases (lookupPhases α rs) (evalFlipProgram (scanWiring none rs) before) =
      (phaseCount (idealLookup table (readLookupRecords address before rs)) : ℝ)*α := by
  rw [← sorted_scan_from_full_table table _ hSort hTable hData]
  apply scanExpected_consistent_count
  · exact fun r hr => scanWiring_preserve none rs before _ (hValid.2.1 _ hr).2.1
  · exact fun p hp => scanWiring_eval none rs before hValid hZero _ _ hp

end Vienna16


