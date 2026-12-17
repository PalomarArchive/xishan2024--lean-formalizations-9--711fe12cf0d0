module
public import Vienna46.SchurMIPREBridge
public import Vienna46.SchurRawRational

@[expose] public section
namespace Vienna46
open HaltingGameValue Primrec
open scoped BigOperators

private abbrev Code3 := ℕ × ℕ × ℕ
abbrev Code4 := ℕ × ℕ × ℕ × ℕ

private theorem nx_prim : Primrec GameData.nX :=
  fst.comp (of_equiv (e := GameData.equivTuple))
private theorem na_prim : Primrec GameData.nA :=
  (fst.comp snd).comp (of_equiv (e := GameData.equivTuple))
private theorem w_prim : Primrec GameData.w :=
  (fst.comp (snd.comp snd)).comp (of_equiv (e := GameData.equivTuple))
private theorem a_prim : Primrec GameData.acc :=
  (snd.comp (snd.comp snd)).comp (of_equiv (e := GameData.equivTuple))

theorem mipre_questionWeight_prim :
    Primrec (fun t : GameData × ℕ × ℕ => t.1.questionWeight t.2.1 t.2.2) := by
  let step (t : GameData × ℕ × ℕ) (p : Code3 × ℕ) : ℕ :=
    if p.1.1 = t.2.1 ∧ p.1.2.1 = t.2.2 then p.1.2.2 + p.2 else p.2
  have hp : Primrec₂ step := by
    change Primrec (fun p : (GameData × ℕ × ℕ) × (Code3 × ℕ) => step p.1 p.2)
    dsimp only [step]
    apply Primrec.ite ?_ ?_ (snd.comp snd)
    · exact (Primrec.eq.comp (fst.comp (fst.comp snd)) (fst.comp (snd.comp fst))).and
        (Primrec.eq.comp (fst.comp (snd.comp (fst.comp snd))) (snd.comp (snd.comp fst)))
    · exact nat_add.comp (snd.comp (snd.comp (fst.comp snd))) (snd.comp snd)
  apply (list_foldr (w_prim.comp fst) (const 0) hp).of_eq
  intro t
  simp [step, GameData.questionWeight, List.sum_eq_foldr, List.foldr_map, List.foldr_filter]

private def rangeSum (n : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map f).sum

private theorem rangeSum_fin (n : ℕ) (f : ℕ → ℕ) :
    rangeSum n f = ∑ j : Fin n, f j.val := by
  rw [rangeSum,Finset.sum_list_map_count,List.toFinset_range,Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h : List.count x (List.range n) = 1 :=
    List.count_eq_one_of_mem List.nodup_range (by simpa using hx)
  simp [h]

private theorem primrec_rangeSum {α : Type} [Primcodable α]
    (N : α → ℕ) (f : α → ℕ → ℕ)
    (hN : Primrec N) (hf : Primrec₂ f) :
    Primrec (fun t => rangeSum (N t) (f t)) := by
  let step (t : α) (p : ℕ × ℕ) : ℕ := f t p.1 + p.2
  have hp : Primrec₂ step := (nat_add.comp (hf.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  simpa [rangeSum, List.sum_eq_foldr, List.foldr_map, step] using
    list_foldr (list_range.comp hN) (const 0) hp

theorem mipre_totalWeight_prim : Primrec GameData.totalWeight := by
  let f (g : GameData) (x : ℕ) := rangeSum (g.nX+1) (g.questionWeight x)
  have hf : Primrec₂ f := by
    apply (primrec_rangeSum (fun t : GameData × ℕ => t.1.nX+1)
      (fun t y => t.1.questionWeight t.2 y) (succ.comp (nx_prim.comp fst)) ?_).to₂
    exact (mipre_questionWeight_prim.comp
      ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂
  apply (primrec_rangeSum _ f (succ.comp nx_prim) hf).of_eq
  intro g
  simp [f, rangeSum_fin, GameData.totalWeight]

private theorem mem4_prim : PrimrecRel (fun (L : List Code4) (x : Code4) => x ∈ L) :=
  Primrec.eq.exists_mem_list.of_eq (by intro _ _; simp)

abbrev MIPREWeightQuery := GameData × Code4

def mipreWeightRaw (p : MIPREWeightQuery) : SchurRawRat :=
  let (g,x,y,a,b) := p
  if (x = y ∧ a ≠ b) ∨ p.2 ∉ g.acc then SchurRawRat.zero
  else if g.totalWeight = 0 then
    if x = 0 ∧ y = 0 then SchurRawRat.one else SchurRawRat.zero
  else SchurRawRat.mk (g.questionWeight x y) 0 g.totalWeight

theorem mipreWeightRaw_prim : Primrec mipreWeightRaw := by
  have hx : Primrec (fun p : MIPREWeightQuery => p.2.1) := fst.comp snd
  have hy : Primrec (fun p : MIPREWeightQuery => p.2.2.1) := fst.comp (snd.comp snd)
  have ha : Primrec (fun p : MIPREWeightQuery => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hb : Primrec (fun p : MIPREWeightQuery => p.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hr := ((Primrec.eq.comp hx hy).and (Primrec.eq.comp ha hb).not).or
    (mem4_prim.comp (a_prim.comp fst) snd).not
  exact Primrec.ite hr (const _) (Primrec.ite
    (Primrec.eq.comp (mipre_totalWeight_prim.comp fst) (const 0))
    (Primrec.ite ((Primrec.eq.comp hx (const 0)).and (Primrec.eq.comp hy (const 0)))
      (const _) (const _))
    (SchurRawRat.mk_prim.comp ((mipre_questionWeight_prim.comp (fst.pair (hx.pair hy))).pair
      ((const 0).pair (mipre_totalWeight_prim.comp fst)))))

theorem mipreWeightRaw_value (g : GameData) (x y : Fin (g.nX+1)) (a b : Fin (g.nA+1)) :
    (mipreWeightRaw (g,x.val,y.val,a.val,b.val)).value =
      mipreRationalWeight g ((x,a),(y,b)) := by
  unfold mipreWeightRaw mipreRationalWeight
  dsimp only []
  have hx : x.val = y.val ↔ x = y := Fin.ext_iff.symm
  have ha : a.val = b.val ↔ a = b := Fin.ext_iff.symm
  have h0x : x.val = 0 ↔ x = 0 := by simpa using (Fin.ext_iff (a := x) (b := 0)).symm
  have h0y : y.val = 0 ↔ y = 0 := by simpa using (Fin.ext_iff (a := y) (b := 0)).symm
  have hnat := and_congr hx (not_congr ha)
  simp only [h0x, h0y, hnat]
  by_cases hsyn : x = y ∧ a ≠ b
  · rw [if_pos (Or.inl hsyn), if_pos hsyn, SchurRawRat.value_zero, mul_zero]
  · by_cases hacc : (x.val,y.val,a.val,b.val) ∈ g.acc
    · have hp : ¬((x = y ∧ a ≠ b) ∨ (x.val,y.val,a.val,b.val) ∉ g.acc) :=
        not_or_intro hsyn (not_not_intro hacc)
      rw [if_neg hp,if_neg hsyn,if_pos hacc,mul_one]
      by_cases ht : g.totalWeight = 0
      · rw [if_pos ht, if_pos ht]
        split_ifs <;> simp
      · rw [if_neg ht, if_neg ht, SchurRawRat.value_mk _ _ _ (Nat.pos_of_ne_zero ht)]
        norm_num
    · rw [if_pos (Or.inr hacc), if_neg hsyn, if_neg hacc, SchurRawRat.value_zero, mul_zero]

end Vienna46
