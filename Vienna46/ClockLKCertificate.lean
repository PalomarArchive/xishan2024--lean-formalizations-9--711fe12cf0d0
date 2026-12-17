module
public import Foundation.FirstOrder.LK.Basic
public import Foundation.FirstOrder.Syntax.Classical.Coding
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List
public import Vienna46.ClockLeastCopySearch

@[expose] public section
namespace FFL.FirstOrder
open Encodable
open Semiformula
set_option maxHeartbeats 1200000

variable {L : Language} [L.Encodable]
variable [∀ k, DecidableEq (L.Func k)] [∀ k, DecidableEq (L.Rel k)]

abbrev ClockDerivItem (L : Language) := Σ Γ : LK.Sequent L, LK.Derivation Γ

def clockCheckTarget (Γ : LK.Sequent L) (s : ClockDerivItem L) :
    Option (LK.Derivation Γ) :=
  if h : s.1 = Γ then some (h ▸ s.2) else none

def clockDecodeContext (c : ℕ) : Option (LK.Sequent L) :=
  (decode (α := List (Proposition L)) c).map (fun s => (s : Multiset _))

def clockProofInstruction (l : List ℕ) (s : List (ClockDerivItem L)) :
    Option (List (ClockDerivItem L)) :=
  match l, s with
  | [0,rc,k,vc], _ => do
      let r ← decode (α := L.Rel k) rc
      let vs ← vc.natToVec k
      let v ← Matrix.getM fun i => decode (α := SyntacticTerm L) (vs i)
      return ⟨_, LK.Derivation.identity r v⟩ :: s
  | [1,g,j,f], a::b::s => do
      let Γ ← clockDecodeContext g
      let Δ ← clockDecodeContext j
      let φ ← decode (α := Proposition L) f
      let db ← clockCheckTarget (Γ + ⦃φ⦄) b
      let da ← clockCheckTarget (Δ + ⦃∼φ⦄) a
      return ⟨_, LK.Derivation.cut db da⟩ :: s
  | [2,g,f], a::s => do
      let Γ ← clockDecodeContext g
      let φ ← decode (α := Proposition L) f
      let da ← clockCheckTarget (Γ + ⦃φ,φ⦄) a
      return ⟨_, LK.Derivation.contraction da⟩ :: s
  | [3,g,f], a::s => do
      let Γ ← clockDecodeContext g
      let φ ← decode (α := Proposition L) f
      let da ← clockCheckTarget Γ a
      return ⟨_, LK.Derivation.weakening (φ := φ) da⟩ :: s
  | [4], _ => some (⟨_,LK.Derivation.verum⟩ :: s)
  | [5,g,f,p], a::s => do
      let Γ ← clockDecodeContext g
      let φ ← decode (α := Proposition L) f
      let ψ ← decode (α := Proposition L) p
      let da ← clockCheckTarget (Γ + ⦃φ,ψ⦄) a
      return ⟨_, LK.Derivation.or da⟩ :: s
  | [6,g,f,p], a::b::s => do
      let Γ ← clockDecodeContext g
      let φ ← decode (α := Proposition L) f
      let ψ ← decode (α := Proposition L) p
      let db ← clockCheckTarget (Γ + ⦃φ⦄) b
      let da ← clockCheckTarget (Γ + ⦃ψ⦄) a
      return ⟨_, LK.Derivation.and db da⟩ :: s
  | [7,g,f], a::s => do
      let Γ ← clockDecodeContext g
      let φ ← decode (α := Semiproposition L 1) f
      let da ← clockCheckTarget (Rewriting.shifts Γ + ⦃φ.free⦄) a
      return ⟨_, LK.Derivation.all da⟩ :: s
  | [8,g,f,t], a::s => do
      let Γ ← clockDecodeContext g
      let φ ← decode (α := Semiproposition L 1) f
      let t ← decode (α := SyntacticTerm L) t
      let da ← clockCheckTarget (Γ + ⦃φ/[t]⦄) a
      return ⟨_, LK.Derivation.exs da⟩ :: s
  | _, _ => none

def clockDerivFromCode (Γ : LK.Sequent L) (code : List (List ℕ)) :
    Option (LK.Derivation Γ) := do
  let s ← code.foldlM (fun s l => clockProofInstruction l s) []
  match s with
  | [d] => clockCheckTarget Γ d
  | _ => none

def clockDerivCodeAccepts (Γ : LK.Sequent L) (code : List (List ℕ)) : Bool :=
  (clockDerivFromCode Γ code).isSome

theorem clockDerivCode_sound (Γ : LK.Sequent L) (code : List (List ℕ))
    (h : clockDerivCodeAccepts Γ code = true) : Nonempty (LK.Derivation Γ) := by
  obtain ⟨d,_⟩ := Option.isSome_iff_exists.mp h
  exact ⟨d⟩

private noncomputable def clockEncodeContext (Γ : LK.Sequent L) : ℕ :=
  encode Γ.toList

private theorem clockDecodeContext_encode (Γ : LK.Sequent L) :
    clockDecodeContext (L := L) (clockEncodeContext Γ) = some Γ := by
  simp [clockDecodeContext,clockEncodeContext]

omit [L.Encodable] in
private theorem clockCheckTarget_self {Γ : LK.Sequent L} (d : LK.Derivation Γ) :
    clockCheckTarget Γ ⟨Γ,d⟩ = some d := by simp [clockCheckTarget]

theorem clockDerivCode_complete_aux {Γ : LK.Sequent L} (d : LK.Derivation Γ) :
    ∃ code : List (List ℕ), ∀ s : List (ClockDerivItem L),
      code.foldlM (fun s l => clockProofInstruction l s) s = some (⟨Γ,d⟩ :: s) := by
  induction d with
  | @identity k r v =>
    exact ⟨[[0,encode r,k,Matrix.vecToNat (fun i => encode (v i))]],fun s => by simp [clockProofInstruction]⟩
  | @cut Γ φ Δ db da hb ha =>
    obtain ⟨b,hb⟩ := hb
    obtain ⟨a,ha⟩ := ha
    exact ⟨b ++ a ++ [[1,clockEncodeContext Γ,clockEncodeContext Δ,encode φ]],fun s => by
      simp only [List.foldlM_append,hb,ha,List.foldlM_cons,List.foldlM_nil]
      simp [clockProofInstruction,clockDecodeContext_encode,clockCheckTarget_self]⟩
  | @contraction Γ φ d ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c ++ [[2,clockEncodeContext Γ,encode φ]],fun s => by
      simp only [List.foldlM_append,hc,List.foldlM_cons,List.foldlM_nil]
      simp [clockProofInstruction,clockDecodeContext_encode,clockCheckTarget_self]⟩
  | @weakening Γ φ d ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c ++ [[3,clockEncodeContext Γ,encode φ]],fun s => by
      simp only [List.foldlM_append,hc,List.foldlM_cons,List.foldlM_nil]
      simp [clockProofInstruction,clockDecodeContext_encode,clockCheckTarget_self]⟩
  | verum =>
    exact ⟨[[4]],fun s => by simp [clockProofInstruction]⟩
  | @or Γ φ ψ d ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c ++ [[5,clockEncodeContext Γ,encode φ,encode ψ]],fun s => by
      simp only [List.foldlM_append,hc,List.foldlM_cons,List.foldlM_nil]
      simp [clockProofInstruction,clockDecodeContext_encode,clockCheckTarget_self]⟩
  | @and Γ φ ψ d₁ d₂ h₁ h₂ =>
    obtain ⟨b,hb⟩ := h₁
    obtain ⟨a,ha⟩ := h₂
    exact ⟨b ++ a ++ [[6,clockEncodeContext Γ,encode φ,encode ψ]],fun s => by
      simp only [List.foldlM_append,hb,ha,List.foldlM_cons,List.foldlM_nil]
      simp [clockProofInstruction,clockDecodeContext_encode,clockCheckTarget_self]⟩
  | @all Γ φ d ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c ++ [[7,clockEncodeContext Γ,encode φ]],fun s => by
      simp only [List.foldlM_append,hc,List.foldlM_cons,List.foldlM_nil]
      simp [clockProofInstruction,clockDecodeContext_encode,clockCheckTarget_self]⟩
  | @exs Γ φ t d ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c ++ [[8,clockEncodeContext Γ,encode φ,encode t]],fun s => by
      simp only [List.foldlM_append,hc,List.foldlM_cons,List.foldlM_nil]
      simp [clockProofInstruction,clockDecodeContext_encode,clockCheckTarget_self]⟩

theorem clockDerivCode_complete {Γ : LK.Sequent L} (d : LK.Derivation Γ) :
    ∃ code : List (List ℕ), clockDerivCodeAccepts Γ code = true := by
  obtain ⟨code,hc⟩ := clockDerivCode_complete_aux d
  refine ⟨code,?_⟩
  simp [clockDerivCodeAccepts,clockDerivFromCode,hc,clockCheckTarget_self]

def clockTheorySequent (ax : ℕ → Sentence L) (is : List ℕ) (f : Sentence L) : LK.Sequent L :=
  ((⦃f⦄ : Multiset (Sentence L)) + ∼((is.map ax : List (Sentence L)) : Multiset (Sentence L))).map Rewriting.emb

def clockTheoryCodeAccepts (ax : ℕ → Sentence L) (f : Sentence L) (n : ℕ) : Bool :=
  match decode (α := List ℕ × List (List ℕ)) n with
  | some (is,code) => clockDerivCodeAccepts (clockTheorySequent ax is f) code
  | none => false

theorem clockTheoryCode_sound (ax : ℕ → Sentence L) (T : Theory L)
    (hax : ∀ i, ax i ∈ T) (f : Sentence L) (n : ℕ)
    (h : clockTheoryCodeAccepts ax f n = true) : Nonempty (Theory.Proof T f) := by
  unfold clockTheoryCodeAccepts at h
  split at h
  · rename_i is code hc
    obtain ⟨d⟩ := clockDerivCode_sound _ _ h
    refine ⟨⟨(is.map ax : Multiset _),?_,?_⟩⟩
    · intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact hax _
    · exact d
  · contradiction

private theorem clockListLift {X : Type} (ax : ℕ → X) (xs : List X)
    (hxs : ∀ x ∈ xs, ∃ n, ax n = x) : ∃ ns : List ℕ, ns.map ax = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a as ih =>
    obtain ⟨i,hi⟩ := hxs a (by simp)
    obtain ⟨is,his⟩ := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    exact ⟨i::is,by simp [hi,his]⟩

theorem clockTheoryCode_complete (ax : ℕ → Sentence L) (T : Theory L)
    (hax : ∀ p ∈ T, ∃ i, ax i = p) (f : Sentence L)
    (h : Nonempty (Theory.Proof T f)) : ∃ n, clockTheoryCodeAccepts ax f n = true := by
  obtain ⟨p⟩ := h
  have hm (q : Sentence L) (hq : q ∈ p.axioms.toList) : ∃ n, ax n = q :=
    hax q (p.axioms_mem _ (Multiset.mem_toList.mp hq))
  obtain ⟨is,his⟩ := clockListLift ax p.axioms.toList hm
  have H : ((is.map ax : List (Sentence L)) : Multiset (Sentence L)) = p.axioms := by
    rw [his,Multiset.coe_toList]
  have d : LK.Derivation (clockTheorySequent ax is f) := by
    rw [clockTheorySequent,H]
    exact p.derivation
  obtain ⟨code,hc⟩ := clockDerivCode_complete d
  exact ⟨encode (is,code),by simpa [clockTheoryCodeAccepts] using hc⟩

def clockFirstOrderProofDovetail (ax : ℕ → Sentence L) (f : Sentence L)
    (hex : ∃ n, clockTheoryCodeAccepts ax f n || clockTheoryCodeAccepts ax (∼f) n = true) : Bool :=
  clockTheoryCodeAccepts ax f
    (Vienna46.firstClockCopyFrom
      (fun n => clockTheoryCodeAccepts ax f n || clockTheoryCodeAccepts ax (∼f) n)
      hex 0 (Nat.zero_le _))

theorem clockFirstOrderProofDovetail_correct (ax : ℕ → Sentence L) (T : Theory L)
    (hax : ∀ i, ax i ∈ T) (hf : Sentence L) (P : Prop)
    (hs : Nonempty (Theory.Proof T hf) → P)
    (hn : Nonempty (Theory.Proof T (∼hf)) → ¬P)
    (hex : ∃ n, clockTheoryCodeAccepts ax hf n || clockTheoryCodeAccepts ax (∼hf) n = true) :
    clockFirstOrderProofDovetail ax hf hex = true ↔ P := by
  let test := fun n => clockTheoryCodeAccepts ax hf n || clockTheoryCodeAccepts ax (∼hf) n
  let i := Vienna46.firstClockCopyFrom test hex 0 (Nat.zero_le _)
  have hi : test i = true := by
    rw [show i = Nat.find hex from Vienna46.firstClockCopyFrom_eq_first _ _ _ _]
    exact Nat.find_spec hex
  change clockTheoryCodeAccepts ax hf i = true ↔ _
  constructor
  · exact fun h => hs (clockTheoryCode_sound ax T hax hf i h)
  · intro h
    have hh : clockTheoryCodeAccepts ax hf i = true ∨ clockTheoryCodeAccepts ax (∼hf) i = true := by
      simpa only [test,Bool.or_eq_true] using hi
    rcases hh with h' | h'
    · exact h'
    · exact False.elim ((hn (clockTheoryCode_sound ax T hax _ i h')) h)

theorem clockFirstOrderProofDovetail_terminates (ax : ℕ → Sentence L) (T : Theory L)
    (hax : ∀ p ∈ T, ∃ i, ax i = p) (hf : Sentence L)
    (h : Nonempty (Theory.Proof T hf) ∨ Nonempty (Theory.Proof T (∼hf))) :
    ∃ n, clockTheoryCodeAccepts ax hf n || clockTheoryCodeAccepts ax (∼hf) n = true := by
  rcases h with hp | hn
  · obtain ⟨n,hn⟩ := clockTheoryCode_complete ax T hax _ hp
    exact ⟨n,by simp [hn]⟩
  · obtain ⟨n,hn⟩ := clockTheoryCode_complete ax T hax _ hn
    exact ⟨n,by simp [hn]⟩

end FFL.FirstOrder
