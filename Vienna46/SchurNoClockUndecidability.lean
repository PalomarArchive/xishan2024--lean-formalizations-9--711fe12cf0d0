module
public import Vienna46.SchurRawOracleEndpoint
public import Vienna46.SchurRawOracleComputability

@[expose] public section
namespace Vienna46
open Nat.Partrec (Code)
open SchurRawGame
set_option maxHeartbeats 500000
set_option Elab.async false

/-- The finite effective part of the synchronous game reduction. Correctness
of the halting gap is separate and comes from the external MIP*=RE theorem. -/
structure SchurEffectiveGameSource (D : Type) [Primcodable D] where
  game : D → SchurCodeGame
  weight : D → WeightTable
  questions_prim : Primrec (fun d => (game d).questions)
  answers_prim : Primrec (fun d => (game d).answers)
  weight_prim : Primrec (fun p : ((((D × ℕ) × ℕ) × ℕ) × ℕ) =>
    weight p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
  weight_reflect : ∀ d (x y : Fin (game d).questions) (i k : Fin (game d).answers),
    (weight d x.val i.val y.val k.val).value = (game d).weight ((x,i),(y,k))

namespace SchurEffectiveGameSource
variable {D : Type} [Primcodable D]

private theorem weight_pair_prim (E : SchurEffectiveGameSource D) :
    Primrec (fun p : (((((D × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
     E.weight p.1.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  let T := ((((D × ℕ) × ℕ) × ℕ) × ℕ) × ℕ
  have hu : Primrec (fun p : T => p.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hx : Primrec (fun p : T => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hi : Primrec (fun p : T => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hy : Primrec (fun p : T => p.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun p : T => p.2) := Primrec.snd
  exact E.weight_prim.comp ((((hu.pair hx).pair hi).pair hy).pair hj)

private theorem no_coded_cover (E : SchurEffectiveGameSource D)
    (input : ℕ) (code : Code → D) (he : Computable code)
    (hpos : ∀ c, (Code.eval c input).Dom → (E.game (code c)).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (E.game (code c)).NonhaltingCase)
    (keep : D → ℕ → SchurRawMatrix → Bool)
    (hk : Computable₂ (fun p : D × ℕ => keep p.1 p.2))
    (K : ℝ) (hK : ∀ d, (E.game d).RatCoverCorrect ((E.game d).retainedRaw (keep d)) K) :
    False := by
  let g := E.game ∘ code
  let P := D × ℕ
  have hq : Primrec (fun p : P => (E.game p.1).questions) := E.questions_prim.comp Primrec.fst
  have ha : Primrec (fun p : P => (E.game p.1).answers) := E.answers_prim.comp Primrec.fst
  have hn : Primrec (fun p : P => p.2) := Primrec.snd
  have hr₁ := rawReject_computable (w := fun p : P => E.weight p.1) hq ha hn
    E.weight_pair_prim hk
  have hr : Computable₂ (fun d n => rawReject (E.game d).questions (E.game d).answers
      (E.weight d) n (keep d n)) := hr₁.to₂.of_eq (fun _ => rfl)
  have hc' : Computable (fun p : Code × ℕ => code p.1) := he.comp Computable.fst
  have hb : Computable₂ (fun c n => (g c).boxReject n ((g c).rawCenters n (keep (code c) n))) :=
    (hr.comp hc' Computable.snd).to₂.of_eq
      (fun p => (g p.1).rawReject_eq (E.weight (code p.1)) (E.weight_reflect (code p.1)) p.2 _)
  apply SchurCodeGame.no_uniform_box_list_with_effective_gap input g
    (fun c => (g c).retainedRaw (keep (code c))) K hpos hneg
    (fun c => hK (code c))
    (fun c n => (g c).rawCenters n (keep (code c) n)) _ hb
  intro c n F
  exact ((g c).retainedRaw_mem _ n F).symm

/-- No uniform approximation algorithm for additional stationary work input
can be correct on rational positive-definite Schur correlations. -/
theorem no_raw_work_estimate (E : SchurEffectiveGameSource D)
    (input : ℕ) (code : Code → D) (he : Computable code)
    (hpos : ∀ c, (Code.eval c input).Dom → (E.game (code c)).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (E.game (code c)).NonhaltingCase)
    (canon : RawWorkInput → SchurRawRat) (hc : Computable canon) (h : RawWorkAccurate canon) :
    False := by
  let keep d := keepRawWork canon (E.game d).labelSize
  let P := (D × ℕ) × SchurRawMatrix
  have hN : Computable (fun p : P => toleranceRaw p.1.2) :=
    (toleranceRaw_prim.comp (Primrec.snd.comp Primrec.fst)).to_comp
  have hM : Computable (fun p : P => (E.game p.1.1).labelSize) :=
    ((labelWidth_prim E.questions_prim E.answers_prim).comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hf : Computable (fun p : P => canon ((E.game p.1.1).labelSize,toleranceRaw p.1.2,p.2)) :=
    hc.comp (hM.pair (hN.pair Computable.snd))
  have hk : Computable₂ (fun p : D × ℕ => keep p.1 p.2) :=
    (SchurRawRat.le_prim.to_comp.comp hf hN).to₂
  exact E.no_coded_cover input code he hpos hneg keep hk 7 (fun d =>
    work_oracle_cover canon h (E.game d))

/-- No uniform decision algorithm for either exact zero work attainability
or zero infimum, on the same rational input domain. -/
theorem no_raw_zero_test (infimum : Bool) (E : SchurEffectiveGameSource D)
    (input : ℕ) (code : Code → D) (he : Computable code)
    (hpos : ∀ c, (Code.eval c input).Dom → (E.game (code c)).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (E.game (code c)).NonhaltingCase)
    (canon : RawZeroInput → Bool) (hc : Computable canon) (h : RawZeroAccurate infimum canon) :
    False := by
  let keep (d : D) (_ : ℕ) (M : SchurRawMatrix) := canon ((E.game d).labelSize,M)
  let P := (D × ℕ) × SchurRawMatrix
  have hM : Computable (fun p : P => (E.game p.1.1).labelSize) :=
    ((labelWidth_prim E.questions_prim E.answers_prim).comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hk : Computable₂ (fun p : D × ℕ => keep p.1 p.2) :=
    (hc.comp (hM.pair Computable.snd)).to₂
  exact E.no_coded_cover input code he hpos hneg keep hk 3 (fun d =>
    zero_oracle_cover infimum canon h (E.game d))

#print axioms Vienna46.SchurEffectiveGameSource.no_raw_work_estimate
#print axioms Vienna46.SchurEffectiveGameSource.no_raw_zero_test
end SchurEffectiveGameSource
end Vienna46
