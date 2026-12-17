module
public import Vienna46.SchurMIPRERaw
public import Vienna46.SchurRawTotalize

@[expose] public section
namespace Vienna46

open HaltingGameValue

def mipreEffectiveSource : SchurEffectiveGameSource GameData where
  game := mipreSchurGame
  weight g x a y b := mipreWeightRaw (g,x,y,a,b)
  questions_prim := by
    have h : Primrec (fun g : GameData => g.nX) :=
      Primrec.fst.comp (Primrec.of_equiv (e := GameData.equivTuple))
    exact Primrec.succ.comp h
  answers_prim := by
    have h : Primrec (fun g : GameData => g.nA) :=
      (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := GameData.equivTuple))
    exact Primrec.succ.comp h
  weight_prim := by
    let P := ((((GameData × ℕ) × ℕ) × ℕ) × ℕ)
    have hg : Primrec (fun p : P => p.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hx : Primrec (fun p : P => p.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have ha : Primrec (fun p : P => p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hy : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
    have hb : Primrec (fun p : P => p.2) := Primrec.snd
    exact mipreWeightRaw_prim.comp (hg.pair (hx.pair (hy.pair (ha.pair hb))))
  weight_reflect := by
    intro g x y a b
    exact mipreWeightRaw_value g x y a b

theorem schurNoWorkEstimate_of_MIPRE (reduction : HaltingReducesToGameValue) :
    ¬ ∃ canon : RawWorkInput → SchurRawRat, Computable canon ∧ RawWorkAccurate canon := by
  obtain ⟨code,hcode,hp,hn⟩ := mipre_schur_effective_gap_of reduction
  rintro ⟨canon,hcomp,hcorrect⟩
  exact mipreEffectiveSource.no_raw_work_estimate 0 code hcode hp hn canon hcomp hcorrect

theorem schurNoWorkZeroTest_of_MIPRE (reduction : HaltingReducesToGameValue) (infimum : Bool) :
    ¬ ∃ canon : RawZeroInput → Bool, Computable canon ∧ RawZeroAccurate infimum canon := by
  obtain ⟨code,hcode,hp,hn⟩ := mipre_schur_effective_gap_of reduction
  rintro ⟨canon,hcomp,hcorrect⟩
  exact mipreEffectiveSource.no_raw_zero_test infimum 0 code hcode hp hn canon hcomp hcorrect

theorem schurNoPartialWorkEstimate_of_MIPRE (reduction : HaltingReducesToGameValue) :
    ¬ ∃ p : RawWorkInput →. SchurRawRat, Partrec p ∧
      (∀ a, workInputValid a = true → (p a).Dom) ∧ RawWorkPartialAccurate p := by
  obtain ⟨code,hcode,hp,hn⟩ := mipre_schur_effective_gap_of reduction
  rintro ⟨p,hcomp,htotal,hcorrect⟩
  exact mipreEffectiveSource.no_partial_work_estimate 0 code hcode hp hn p hcomp htotal hcorrect

theorem schurNoPartialWorkZeroTest_of_MIPRE (reduction : HaltingReducesToGameValue) (infimum : Bool) :
    ¬ ∃ p : RawZeroInput →. Bool, Partrec p ∧
      (∀ a, a.2.valid a.1 = true → (p a).Dom) ∧ RawZeroPartialAccurate infimum p := by
  obtain ⟨code,hcode,hp,hn⟩ := mipre_schur_effective_gap_of reduction
  rintro ⟨p,hcomp,htotal,hcorrect⟩
  exact mipreEffectiveSource.no_partial_zero_test infimum 0 code hcode hp hn p hcomp htotal hcorrect

end Vienna46
