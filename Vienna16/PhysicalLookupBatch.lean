module
public import Vienna16.CertifiedPhaseBatch
public import Vienna16.EmbedReversibleProgram
public import Vienna16.PreloadedLookup
@[expose] public section
namespace Vienna16
open scoped BigOperators

theorem coordinateCount_lex_index {m : ℕ} (test : Bits m → Bool) (n : ℕ) (v : Bits (n*m)) :
    coordinateCount test n v =
      ∑ i : Fin n, if test (fun j => v (finProdFinEquiv (i,j))) then 1 else 0 := by
  induction n with
  | zero => simp [coordinateCount]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [coordinateCount]
    rw [ih]
    have hl (i : Fin n) (j : Fin m) :
        Fin.cast (Nat.succ_mul n m).symm (Fin.castAdd m (finProdFinEquiv (i,j))) =
          finProdFinEquiv (i.castSucc,j) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val]
    have hr (j : Fin m) :
        Fin.cast (Nat.succ_mul n m).symm (Fin.natAdd (n*m) j) =
          finProdFinEquiv (Fin.last n,j) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm]
    simp only [splitBits,Equiv.coe_fn_mk,hl,hr]

abbrev LookupWires (h L : ℕ) := Fintype.card (NetworkWire (LookupSize h+LookupSize h) (h+3) L)

noncomputable def queryWire {h L : ℕ} (i : Fin (LookupSize h)) (j : Fin h) : Fin (LookupWires h L) :=
  networkRecordWire (querySlot i) (Fin.castAdd 3 j)

theorem queryWire_inj {h L : ℕ} {i i' : Fin (LookupSize h)} {j j' : Fin h} :
    queryWire (L := L) i j = queryWire i' j' → i=i' ∧ j=j' := by
  intro he
  have hr := networkRecordWire_inj.mp he
  exact ⟨Fin.ext (congrArg (fun q : Fin (LookupSize h+LookupSize h) => q.val) hr.1),
    Fin.ext (congrArg (fun q : Fin (h+3) => q.val) hr.2)⟩

noncomputable def physicalLookupWire (h k L : ℕ) (p : Fin (LookupWires h L)) :
    Fin ((LookupSize h)*(h+k)+LookupWires h L) :=
  if H : ∃ i j, p = queryWire i j then
    Fin.castAdd _ (finProdFinEquiv (Classical.choose H,Fin.castAdd k (Classical.choose (Classical.choose_spec H))))
  else Fin.natAdd _ p

theorem physicalLookupWire_query {h k L : ℕ} (i : Fin (LookupSize h)) (j : Fin h) :
    physicalLookupWire h k L (queryWire i j) =
      Fin.castAdd _ (finProdFinEquiv (i,Fin.castAdd k j)) := by
  unfold physicalLookupWire
  let H : ∃ a b, queryWire (L := L) i j = queryWire a b := ⟨i,j,rfl⟩
  rw [dite_eq_left H]
  have hh := queryWire_inj (Classical.choose_spec (Classical.choose_spec H))
  have ep : (Classical.choose H,Classical.choose (Classical.choose_spec H)) = (i,j) :=
    Prod.ext hh.1.symm hh.2.symm
  exact congrArg (fun p : Fin (LookupSize h) × Fin h =>
    Fin.castAdd (LookupWires h L) (finProdFinEquiv (p.1,Fin.castAdd k p.2))) ep

theorem physicalLookupWire_injective (h k L : ℕ) : Function.Injective (physicalLookupWire h k L) := by
  intro a b he
  by_cases ha : ∃ i j, a = queryWire i j <;> by_cases hb : ∃ i j, b = queryWire i j
  · obtain ⟨i,j,rfl⟩ := ha
    obtain ⟨i',j',rfl⟩ := hb
    rw [physicalLookupWire_query,physicalLookupWire_query] at he
    have hh : (i,Fin.castAdd k j) = (i',Fin.castAdd k j') :=
      finProdFinEquiv.injective (Fin.ext (congrArg (fun q : Fin (LookupSize h*(h+k)+LookupWires h L) => q.val) he))
    have hI : i = i' := congrArg Prod.fst hh
    have hJ : j = j' := Fin.ext (congrArg (fun p : Fin (LookupSize h) × Fin (h+k) => p.2.val) hh)
    rw [hI,hJ]
  · obtain ⟨i,j,rfl⟩ := ha
    rw [physicalLookupWire_query,physicalLookupWire,dite_eq_right hb] at he
    have hh := congrArg finSumFinEquiv.symm he
    rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd] at hh
    cases hh
  · obtain ⟨i,j,rfl⟩ := hb
    rw [physicalLookupWire_query,physicalLookupWire,dite_eq_right ha] at he
    have hh := congrArg finSumFinEquiv.symm he
    rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd] at hh
    cases hh
  · simp only [physicalLookupWire,dite_eq_right ha,dite_eq_right hb] at he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

theorem zeroKet_eq_false_of_nonzero {m : ℕ} (b : Bits m) (h : zeroKet m b ≠ 0) :
    b = fun _ => false := by
  by_contra hn
  exact h (by simp [zeroKet,basis,Ne.symm hn])

theorem restrict_physicalLookup_clean {h k L : ℕ}
    {w : State (LookupSize h*(h+k))} {b : Bits (LookupSize h*(h+k)+LookupWires h L)}
    (hb : tensor w (zeroKet (LookupWires h L)) b ≠ 0) :
    ∀ i, ¬lookupIsOriginalAddressWire i → restrictBits (physicalLookupWire h k L) b i = false := by
  intro i hi
  have hz : zeroKet (LookupWires h L) (splitBits (LookupSize h*(h+k)) (LookupWires h L) b).2 ≠ 0 :=
    (mul_ne_zero_iff.mp hb).2
  have he := congrFun (zeroKet_eq_false_of_nonzero _ hz) i
  change b (Fin.natAdd (LookupSize h*(h+k)) i) = false at he
  change b (physicalLookupWire h k L i) = false
  change ¬ (∃ a j, i = queryWire a j) at hi
  rw [physicalLookupWire,dite_eq_right hi]
  exact he

theorem coordinateCount_physicalLookup {h k L : ℕ} (s : Bits h → Bool)
    (b : Bits (LookupSize h*(h+k)+LookupWires h L)) :
    phaseCountOnCopies s (LookupSize h) b =
      ∑ i, if s (rawQueryAddress (restrictBits (physicalLookupWire h k L) b) i) then 1 else 0 := by
  unfold phaseCountOnCopies
  rw [coordinateCount_lex_index]
  apply Finset.sum_congr rfl
  intro i _
  have he : (splitBits h k (fun j =>
      (splitBits (LookupSize h*(h+k)) (LookupWires h L) b).1 (finProdFinEquiv (i,j)))).1 =
      rawQueryAddress (restrictBits (physicalLookupWire h k L) b) i := by
    funext j
    change b (Fin.castAdd _ (finProdFinEquiv (i,Fin.castAdd k j))) =
      b (physicalLookupWire h k L (queryWire i j))
    rw [physicalLookupWire_query]
  rw [he]

theorem lookupComputePhases_cost (h L : ℕ) (α : ℝ) :
    ((lookupComputePhases h L α).map fun p => |p.2|).sum =
      ((LookupSize h : ℝ)+(LookupSize h : ℝ))*|α| := by
  rw [lookupComputePhases,lookupPhases_cost,networkScanRows,List.length_ofFn,Nat.cast_add]

/-- The actual clean batch on physical copy wires, compiled from a supplied
classical sorting network. The workspace is finite and consists of exactly
the allocated lookup wires, even though address positions are reused. -/
theorem clean_batch_of_lex_sorter {h k L : ℕ}
    (net : Fin L → Fin (LookupSize h+LookupSize h) × Fin (LookupSize h+LookupSize h))
    (hd : ∀ i, (net i).1 ≠ (net i).2) (hSort : LexSortingCertificate (w := h+3) net)
    (s : Bits h → Bool) (α : ℝ) :
    ∃ c : Circuit (LookupSize h*(h+k)+LookupWires h L),
      run c (zeroKet _) =
        tensor (copies (tensor (phaseHead s α) (zeroKet k)) (LookupSize h)) (zeroKet (LookupWires h L)) ∧
      circuitCost c = LookupSize h*(h*(Real.pi/4)) +
        2*circuitCost (flipProgramCircuit (lookupCompute net s)) +
        ((LookupSize h : ℝ)+(LookupSize h : ℝ))*|α| := by
  let f := physicalLookupWire h k L
  have hf := physicalLookupWire_injective h k L
  let P := lookupCompute net s
  let Q := lookupComputePhases h L α
  let p := P.reverse.map (embedFlip f)
  let l := Q.map (embedPhase f)
  have hp : ∀ i ∈ p, (i.1.map Prod.fst).Nodup ∧ i.2 ∉ i.1.map Prod.fst := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact embedFlip_valid f hf q (lookupCompute_valid net hd s q (List.mem_reverse.mp hq))
  have hl : ∀ i ∈ l, (i.1.map Prod.fst).Nodup := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact embedControls_nodup f hf q.1 (lookupComputePhases_valid _ _ _ _ hq)
  have hCert (b : Bits (LookupSize h*(h+k)+LookupWires h L))
      (hb : tensor (copies (tensor (phaseHead s 0) (zeroKet k)) (LookupSize h)) (zeroKet (LookupWires h L)) b ≠ 0) :
      accumulateConditionalPhases l (evalFlipProgram p.reverse b) =
        (phaseCountOnCopies s (LookupSize h) b : ℝ)*α := by
    have hp' : p.reverse = P.map (embedFlip f) := by dsimp only [p]; rw [List.map_reverse,List.reverse_reverse]
    dsimp only [l]
    rw [hp',accumulate_embedPhases,eval_embedProgram f hf]
    have hh := lookupCompute_phase_count net hd hSort s (restrictBits f b)
      (restrict_physicalLookup_clean hb) α
    have he := congrArg (fun n : ℕ => (n:ℝ)*α) (coordinateCount_physicalLookup s b)
    push_cast at he
    exact hh.trans (by simpa using he.symm)
  obtain ⟨c,hc,hcost⟩ := certified_phase_batch s α p l hp hl hCert
  refine ⟨c,hc,?_⟩
  rw [hcost,flipProgramCircuit_cost]
  simp only [p,List.length_map,List.length_reverse,l,sum_embedPhase_cost,Q,lookupComputePhases_cost,P]
  ring

theorem lookup_copy_rate_of_lex_sorter {h k L : ℕ}
    (net : Fin L → Fin (LookupSize h+LookupSize h) × Fin (LookupSize h+LookupSize h))
    (hd : ∀ i, (net i).1 ≠ (net i).2) (hSort : LexSortingCertificate (w := h+3) net)
    (s : Bits h → Bool) {α : ℝ} (ha : α ∈ Set.Icc 0 Real.pi) (hm : 0 < h+k) :
    stateCopyRate (tensor (phaseHead s α) (zeroKet k)) ≤
      h*(Real.pi/4)+(10+4*(h+3)+16*(L:ℝ)/LookupSize h*(h+3))*Real.pi := by
  let D := LookupSize h
  have hD : 0 < D := by rw [show D = LookupSize h by rfl,lookupSize_eq]; positivity
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  obtain ⟨c,hc,hcost⟩ := clean_batch_of_lex_sorter net hd hSort s α
  have hv : energy (tensor (phaseHead s α) (zeroKet k)) = 1 := by
    simp [energy_tensor,energy_phaseHead,zeroKet,energy_basis]
  refine (arbitrary_clean_workspace_copy_rate hv hm hD c hc).trans ?_
  rw [div_le_iff₀ hD', hcost,abs_of_nonneg ha.1]
  have hh := lookupCompute_angle_cost net s
  have hφ := mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ (D:ℝ)+(D:ℝ) by positivity)
  have e : (h*(Real.pi/4)+(10+4*(h+3)+16*(L:ℝ)/D*(h+3))*Real.pi)*(D:ℝ) =
      D*(h*(Real.pi/4))+((10+4*(h+3))*D+16*(L:ℝ)*(h+3))*Real.pi := by
    field_simp
  change _ ≤ (h*(Real.pi/4)+(10+4*(h+3)+16*(L:ℝ)/D*(h+3))*Real.pi)*(D:ℝ)
  rw [e]
  change circuitCost (flipProgramCircuit (lookupCompute net s)) ≤
    ((2*(D:ℝ)+8*L*(h+3))+(D+D : ℝ)*(h+3)+2*D)*Real.pi at hh
  nlinarith

end Vienna16


