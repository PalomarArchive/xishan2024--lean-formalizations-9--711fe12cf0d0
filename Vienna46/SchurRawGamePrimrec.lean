module
public import Vienna46.SchurRawGameReflect

@[expose] public section
namespace Vienna46
namespace SchurRawGame
set_option maxHeartbeats 400000
set_option Elab.async false

section
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem rangeMap_prim {n : A → ℕ} {f : A → ℕ → B}
    (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun u => (List.range (n u)).map (f u)) :=
  Primrec.list_map (Primrec.list_range.comp hn) hf

theorem rangeFlatMap_prim {n : A → ℕ} {f : A → ℕ → List B}
    (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun u => (List.range (n u)).flatMap (f u)) :=
  Primrec.list_flatMap (Primrec.list_range.comp hn) hf

theorem qsum_prim {n : A → ℕ} {f : A → ℕ → SchurRawQuad}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec (fun u => qsum (n u) (f u)) :=
  Primrec.list_foldr (rangeMap_prim hn hf) (Primrec.const qzero)
    (SchurRawQuad.add_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem qdelta_prim : Primrec₂ qdelta :=
  Primrec.ite Primrec.eq (Primrec.const qone) (Primrec.const qzero)

theorem labelU_prim {a x i : A → ℕ} (ha : Primrec a) (hx : Primrec x) (hi : Primrec i) :
    Primrec (fun u => labelU (a u) (x u) (i u)) :=
  Primrec.succ.comp (Primrec.nat_add.comp hi (Primrec.nat_mul.comp ha hx))

theorem labelV_prim {q a x i : A → ℕ} (hq : Primrec q) (ha : Primrec a)
    (hx : Primrec x) (hi : Primrec i) :
    Primrec (fun u => labelV (q u) (a u) (x u) (i u)) :=
  Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hi (Primrec.nat_mul.comp ha hx))
    (Primrec.nat_mul.comp hq ha))

theorem phase_prim {q a x i j : A → ℕ} (hq : Primrec q) (ha : Primrec a) (hx : Primrec x)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun u => phase (q u) (a u) (x u) (i u) (j u)) :=
  (SchurRawQuad.sub_prim.comp
    (SchurRawQuad.mul_prim.comp (Primrec.const _) (qdelta_prim.comp (Primrec.const 0) hj))
    (qdelta_prim.comp (labelV_prim hq ha hx hi) hj)).pair
    (SchurRawQuad.mul_prim.comp (Primrec.const _) (qdelta_prim.comp (labelU_prim ha hx hi) hj))

theorem proj_prim {a x i j : A → ℕ} (ha : Primrec a) (hx : Primrec x) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun u => proj (a u) (x u) (i u) (j u)) :=
  (SchurRawQuad.mul_prim.comp (Primrec.const _) (SchurRawQuad.sub_prim.comp
    (qdelta_prim.comp (Primrec.const 0) hj) (qdelta_prim.comp (labelU_prim ha hx hi) hj))).pair
    (Primrec.const _)

theorem sumProj_prim {a x j : A → ℕ} (ha : Primrec a) (hx : Primrec x) (hj : Primrec j) :
    Primrec (fun u => sumProj (a u) (x u) (j u)) := by
  have hp : Primrec₂ (fun u (i : ℕ) => (proj (a u) (x u) i (j u)).1) :=
    (Primrec.fst.comp (proj_prim (ha.comp Primrec.fst) (hx.comp Primrec.fst)
      Primrec.snd (hj.comp Primrec.fst))).to₂
  have hs := qsum_prim ha hp
  exact (SchurRawQuad.sub_prim.comp hs (qdelta_prim.comp (Primrec.const 0) hj)).pair
    (Primrec.const _)

theorem pairStar_prim : Primrec₂ pairStar := by
  have ha : Primrec (fun p : QPair × QPair => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : QPair × QPair => p.1.2) := Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun p : QPair × QPair => p.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun p : QPair × QPair => p.2.2) := Primrec.snd.comp Primrec.snd
  exact (SchurRawQuad.add_prim.comp (SchurRawQuad.mul_prim.comp ha hc)
    (SchurRawQuad.mul_prim.comp hb hd)).pair
    (SchurRawQuad.sub_prim.comp (SchurRawQuad.mul_prim.comp ha hd)
      (SchurRawQuad.mul_prim.comp hb hc))

theorem coordI_prim {m k : A → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec (fun u => coordI (m u) (k u)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hk hm) hm

theorem coordJ_prim {m k : A → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec (fun u => coordJ (m u) (k u)) :=
  Primrec.nat_mod.comp hk hm

theorem coordIm_prim {m k : A → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec (fun u => coordIm (m u) (k u)) :=
  (Primrec.nat_le.comp (Primrec.nat_mul.comp hm hm) hk).decide

theorem gramCoeff_prim {m k : A → ℕ} {p q : A → ℕ → QPair}
    (hm : Primrec m) (hk : Primrec k) (hp : Primrec₂ p) (hq : Primrec₂ q) :
    Primrec (fun u => gramCoeff (m u) (k u) (p u) (q u)) := by
  have hf : Primrec (fun u => pairStar (p u (coordI (m u) (k u))) (q u (coordJ (m u) (k u)))) :=
    pairStar_prim.comp (hp.comp Primrec.id (coordI_prim hm hk)) (hq.comp Primrec.id (coordJ_prim hm hk))
  have h := Primrec.cond (coordIm_prim hm hk)
    (SchurRawQuad.negated_prim.comp (Primrec.snd.comp hf)) (Primrec.fst.comp hf)
  exact h.of_eq fun u => by
    unfold gramCoeff
    cases hb : coordIm (m u) (k u) <;> simp [hb]

theorem scoreCoeff_prim {q a m k : A → ℕ} {w : A → WeightTable}
    (hq : Primrec q) (ha : Primrec a) (hm : Primrec m) (hk : Primrec k)
    (hw : Primrec (fun p : ((((A × ℕ) × ℕ) × ℕ) × ℕ) =>
      w p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)) :
    Primrec (fun u => scoreCoeff (q u) (a u) (m u) (k u) (w u)) := by
  let P := (((A × ℕ) × ℕ) × ℕ) × ℕ
  let U : P → A := fun p => p.1.1.1.1
  let X : P → ℕ := fun p => p.1.1.1.2
  let I : P → ℕ := fun p => p.1.1.2
  let Y : P → ℕ := fun p => p.1.2
  let J : P → ℕ := fun p => p.2
  have hU : Primrec U := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hX : Primrec X := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hI : Primrec I := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hY : Primrec Y := Primrec.snd.comp Primrec.fst
  have hJ : Primrec J := Primrec.snd
  have hleft : Primrec₂ (fun p : P => fun l : ℕ => proj (a (U p)) (X p) (I p) l) :=
    (proj_prim (ha.comp (hU.comp Primrec.fst)) (hX.comp Primrec.fst)
      (hI.comp Primrec.fst) Primrec.snd).to₂
  have hright : Primrec₂ (fun p : P => fun l : ℕ => proj (a (U p)) (Y p) (J p) l) :=
    (proj_prim (ha.comp (hU.comp Primrec.fst)) (hY.comp Primrec.fst)
      (hJ.comp Primrec.fst) Primrec.snd).to₂
  have hscalar : Primrec (fun p : P => (SchurRawQuad.rat (w (U p) (X p) (I p) (Y p) (J p))).mul
      (gramCoeff (m (U p)) (k (U p)) (proj (a (U p)) (X p) (I p)) (proj (a (U p)) (Y p) (J p)))) :=
    SchurRawQuad.mul_prim.comp (SchurRawQuad.rat_prim.comp hw)
      (gramCoeff_prim (hm.comp hU) (hk.comp hU) hleft hright)
  exact qsum_prim hq
    ((qsum_prim (ha.comp Primrec.fst)
      ((qsum_prim (hq.comp (Primrec.fst.comp Primrec.fst))
        ((qsum_prim (ha.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          hscalar.to₂).to₂)).to₂)).to₂)

theorem rowDim_prim {m : A → ℕ} (hm : Primrec m) :
    Primrec (fun u => 2*((m u)*(m u))) :=
  Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hm hm)

theorem cons₂_prim {f k : A → B} (hf : Primrec f) (hk : Primrec k) :
    Primrec (fun u => [f u,k u]) :=
  Primrec.list_cons.comp hf (Primrec.list_cons.comp hk (Primrec.const []))

theorem eqRows_prim {n : A → ℕ} {f : A → ℕ → SchurRawQuad}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec (fun u => eqRows (n u) (f u)) :=
  cons₂_prim ((Primrec.const qzero).pair (rangeMap_prim hn hf))
    ((Primrec.const qzero).pair (rangeMap_prim hn (SchurRawQuad.negated_prim.comp₂ hf)))

theorem gameRows_prim {q a m : A → ℕ} {w : A → WeightTable}
    (hq : Primrec q) (ha : Primrec a) (hm : Primrec m)
    (hw : Primrec (fun p : ((((A × ℕ) × ℕ) × ℕ) × ℕ) =>
      w p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)) :
    Primrec (fun u => gameRows (q u) (a u) (m u) (w u)) := by
  let P := (A × ℕ) × ℕ
  have hu : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun p : P => p.2) := Primrec.snd
  let gPhase (p : P) (j : ℕ) := phase (q p.1.1) (a p.1.1) p.1.2 p.2 j
  have hpf : Primrec₂ gPhase :=
    (phase_prim (hq.comp (hu.comp Primrec.fst))
      (ha.comp (hu.comp Primrec.fst)) (hx.comp Primrec.fst)
      (hi.comp Primrec.fst) Primrec.snd).to₂
  have hmp : Primrec (fun p : P × ℕ => m p.1.1.1) := hm.comp (hu.comp Primrec.fst)
  have hpfLift : Primrec₂ (fun p : P × ℕ => gPhase p.1) :=
    (hpf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hgramph : Primrec₂ (fun p : P => fun k : ℕ => gramCoeff (m p.1.1) k (gPhase p) (gPhase p)) :=
    (gramCoeff_prim hmp (Primrec.snd : Primrec (fun p : P × ℕ => p.2))
      hpfLift hpfLift).to₂.of_eq (fun _ _ => rfl)
  have hph : Primrec (fun p : P => eqRows (2*(m p.1.1*m p.1.1))
      (fun k => gramCoeff (m p.1.1) k (gPhase p) (gPhase p))) :=
    eqRows_prim (rowDim_prim (hm.comp hu)) hgramph
  have hPhaseRows : Primrec₂ (fun p : A × ℕ => fun i : ℕ =>
      eqRows (2*(m p.1*m p.1))
        (fun k => gramCoeff (m p.1) k (phase (q p.1) (a p.1) p.2 i) (phase (q p.1) (a p.1) p.2 i))) :=
    hph.to₂.of_eq (fun _ _ => rfl)
  have hPhaseList := rangeFlatMap_prim hq (rangeFlatMap_prim
    (ha.comp (Primrec.fst : Primrec (fun p : A × ℕ => p.1))) hPhaseRows).to₂
  let gSum (p : A × ℕ) (j : ℕ) := sumProj (a p.1) p.2 j
  have hsf : Primrec₂ gSum :=
    (sumProj_prim (ha.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hmss : Primrec (fun p : (A × ℕ) × ℕ => m p.1.1) :=
    hm.comp (Primrec.fst.comp Primrec.fst)
  have hsfLift : Primrec₂ (fun p : (A × ℕ) × ℕ => gSum p.1) :=
    (hsf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hsgram : Primrec₂ (fun p : A × ℕ => fun k : ℕ => gramCoeff (m p.1) k (gSum p) (gSum p)) :=
    (gramCoeff_prim hmss (Primrec.snd : Primrec (fun p : (A × ℕ) × ℕ => p.2))
      hsfLift hsfLift).to₂.of_eq (fun _ _ => rfl)
  have hss : Primrec (fun p : A × ℕ => eqRows (2*(m p.1*m p.1))
      (fun k => gramCoeff (m p.1) k (gSum p) (gSum p))) :=
    eqRows_prim (rowDim_prim (hm.comp Primrec.fst)) hsgram
  have hSumRows : Primrec₂ (fun u (x : ℕ) => eqRows (2*(m u*m u)) (fun k =>
      gramCoeff (m u) k (sumProj (a u) x) (sumProj (a u) x))) :=
    hss.to₂.of_eq (fun _ _ => rfl)
  have hSumList := rangeFlatMap_prim hq hSumRows
  have hw' : Primrec (fun p : (((((A × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
      w p.1.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
    let T := ((((A × ℕ) × ℕ) × ℕ) × ℕ) × ℕ
    let h₁ : T → A × ℕ × ℕ × ℕ × ℕ := fun p =>
      (p.1.1.1.1.1,p.1.1.1.2,p.1.1.2,p.1.2,p.2)
    have hu' : Primrec (fun p : T => p.1.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hx' : Primrec (fun p : T => p.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hi' : Primrec (fun p : T => p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hy' : Primrec (fun p : T => p.1.2) := Primrec.snd.comp Primrec.fst
    have hj' : Primrec (fun p : T => p.2) := Primrec.snd
    exact hw.comp ((((hu'.pair hx').pair hi').pair hy').pair hj')
  let Q := A × ℕ
  have hq' : Primrec (fun p : Q => q p.1) := hq.comp Primrec.fst
  have ha' : Primrec (fun p : Q => a p.1) := ha.comp Primrec.fst
  have hm' : Primrec (fun p : Q => m p.1) := hm.comp Primrec.fst
  have hk' : Primrec (fun p : Q => p.2) := Primrec.snd
  have hScoreRaw := scoreCoeff_prim (w := fun p : Q => w p.1) hq' ha' hm' hk' hw'
  have hScore : Primrec₂ (fun u (k : ℕ) => scoreCoeff (q u) (a u) (m u) k (w u)) :=
    hScoreRaw.to₂.of_eq (fun _ _ => rfl)
  have hScoreList : Primrec (fun u => [(SchurRawQuad.rat (SchurRawRat.mk 0 3 4),
      (List.range (2*(m u*m u))).map fun j => scoreCoeff (q u) (a u) (m u) j (w u))]) :=
    Primrec.list_cons.comp ((Primrec.const _).pair (rangeMap_prim (rowDim_prim hm) hScore))
      (Primrec.const [])
  exact (Primrec.list_append.comp (Primrec.list_append.comp hPhaseList hSumList) hScoreList).of_eq
    (fun _ => rfl)

theorem matCoord_prim {m k : A → ℕ} {M : A → SchurRawMatrix}
    (hm : Primrec m) (hk : Primrec k) (hM : Primrec M) :
    Primrec (fun u => matCoord (m u) (k u) (M u)) := by
  have hv : Primrec (fun u => (M u).entry (coordI (m u) (k u)) (coordJ (m u) (k u))) :=
    SchurRawMatrix.entry_prim.comp (hM.pair ((coordI_prim hm hk).pair (coordJ_prim hm hk)))
  exact (Primrec.cond (coordIm_prim hm hk) (Primrec.snd.comp hv) (Primrec.fst.comp hv)).of_eq
    (fun u => by unfold matCoord; cases h : coordIm (m u) (k u) <;> simp [h])

theorem boxRows_prim {m : A → ℕ} {r : A → SchurRawRat} {M : A → SchurRawMatrix}
    (hm : Primrec m) (hr : Primrec r) (hM : Primrec M) :
    Primrec (fun u => boxRows (m u) (r u) (M u)) := by
  let P := A × ℕ
  have hv : Primrec (fun p : P => matCoord (m p.1) p.2 (M p.1)) :=
    matCoord_prim (hm.comp Primrec.fst) Primrec.snd (hM.comp Primrec.fst)
  have hc₁ := SchurRawQuad.rat_prim.comp (SchurRawRat.sub_prim.comp (hr.comp Primrec.fst) hv)
  have hc₂ := SchurRawQuad.rat_prim.comp (SchurRawRat.add_prim.comp (hr.comp Primrec.fst) hv)
  have hk : Primrec₂ (fun p : P => qdelta p.2) :=
    (qdelta_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hL := rangeMap_prim (rowDim_prim (hm.comp (Primrec.fst : Primrec (fun p : P => p.1)))) hk
  have hU := rangeMap_prim (rowDim_prim (hm.comp (Primrec.fst : Primrec (fun p : P => p.1))))
    (SchurRawQuad.negated_prim.comp₂ hk)
  exact rangeFlatMap_prim (rowDim_prim hm) (cons₂_prim (hc₁.pair hL) (hc₂.pair hU)).to₂

theorem radiusRaw_prim : Primrec radiusRaw :=
  SchurRawRat.mk_prim.comp ((Primrec.const 3).pair ((Primrec.const 0).pair Primrec.succ))

theorem toleranceRaw_prim : Primrec toleranceRaw :=
  SchurRawRat.mk_prim.comp ((Primrec.const 1).pair ((Primrec.const 0).pair Primrec.succ))

theorem boxFeasible_prim {q a m n : A → ℕ} {w : A → WeightTable} {M : A → SchurRawMatrix}
    (hq : Primrec q) (ha : Primrec a) (hm : Primrec m) (hn : Primrec n) (hM : Primrec M)
    (hw : Primrec (fun p : ((((A × ℕ) × ℕ) × ℕ) × ℕ) =>
      w p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)) :
    Primrec (fun u => boxFeasible (q u) (a u) (m u) (w u) (n u) (M u)) :=
  SchurRawRow.feasible_prim.comp (rowDim_prim hm)
    (Primrec.list_append.comp (gameRows_prim hq ha hm hw)
      (boxRows_prim hm (radiusRaw_prim.comp hn) hM))

#print axioms Vienna46.SchurRawGame.boxFeasible_prim
#print axioms Vienna46.SchurRawGame.scoreCoeff_prim
end
end SchurRawGame
end Vienna46
