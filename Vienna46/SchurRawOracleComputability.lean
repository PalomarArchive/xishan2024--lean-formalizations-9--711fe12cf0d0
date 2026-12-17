module
public import Vienna46.SchurRawOracleComposition
public import Vienna46.SchurRawGamePrimrec

@[expose] public section
namespace Vienna46
namespace SchurRawGame
theorem rawReject_computable {A : Type} [Primcodable A] {q a n : A → ℕ}
    {w : A → WeightTable} {keep : A → SchurRawMatrix → Bool}
    (hq : Primrec q) (ha : Primrec a) (hn : Primrec n)
    (hw : Primrec (fun p : ((((A × ℕ) × ℕ) × ℕ) × ℕ) =>
      w p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2))
    (hk : Computable₂ keep) :
    Computable (fun u => rawReject (q u) (a u) (w u) (n u) (keep u)) := by
  let T := A × SchurRawMatrix
  have hw' : Primrec (fun p : ((((T × ℕ) × ℕ) × ℕ) × ℕ) =>
      w p.1.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
    let P := ((((T × ℕ) × ℕ) × ℕ) × ℕ)
    have hu : Primrec (fun p : P => p.1.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hx : Primrec (fun p : P => p.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hi : Primrec (fun p : P => p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hy : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
    have hj : Primrec (fun p : P => p.2) := Primrec.snd
    exact hw.comp ((((hu.pair hx).pair hi).pair hy).pair hj)
  have hr : Primrec (fun p : T => boxFeasible (q p.1) (a p.1) (labelWidth (q p.1) (a p.1))
      (w p.1) (n p.1) p.2) :=
    boxFeasible_prim (hq.comp Primrec.fst) (ha.comp Primrec.fst)
      ((labelWidth_prim hq ha).comp Primrec.fst) (hn.comp Primrec.fst) Primrec.snd hw'
  have hb : Computable₂ (fun u M => !(keep u M) ||
      !(boxFeasible (q u) (a u) (labelWidth (q u) (a u)) (w u) (n u) M)) :=
    (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hk)
      (Primrec.not.to_comp.comp hr.to_comp)).to₂
  exact list_all_computable (gridLevel_prim hq ha hn).to_comp hb

end SchurRawGame
end Vienna46
