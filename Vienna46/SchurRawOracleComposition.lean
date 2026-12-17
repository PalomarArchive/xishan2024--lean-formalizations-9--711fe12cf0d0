module
public import Vienna46.SchurRawGameReflect

@[expose] public section
namespace Vienna46
open Nat.Partrec (Code)

namespace SchurRawGame
set_option maxHeartbeats 500000
set_option Elab.async false

def labelWidth (q a : ℕ) := 1+(q*a+q*a)

def gridLevel (q a n : ℕ) :=
  SchurRawMatrix.codedPDGrid (labelWidth q a)
    (schurCoverGridSize (labelWidth q a * labelWidth q a) n)

/-- An effective rejector may call the candidate work algorithm only on
actual positive-definite rational grid matrices. -/
def rawReject (q a : ℕ) (w : WeightTable) (n : ℕ) (keep : SchurRawMatrix → Bool) : Bool :=
  (gridLevel q a n).all fun M => !(keep M) || !(boxFeasible q a (labelWidth q a) w n M)

private def boundedAnd (k : ℕ) (p : ℕ → Bool) : Bool :=
  k.rec true fun i h => h && p i

private theorem boundedAnd_true (k : ℕ) (p : ℕ → Bool) :
    boundedAnd k p = true ↔ ∀ i < k, p i = true := by
  induction k with
  | zero => simp [boundedAnd]
  | succ k ih =>
    simp only [boundedAnd,Nat.rec,Bool.and_eq_true]
    change (boundedAnd k p = true ∧ p k = true) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h₁,h₂⟩ i hi
      by_cases h : i < k
      · exact h₁ i h
      · have he : i = k := by omega
        simpa [he] using h₂
    · intro h
      exact ⟨fun i hi => h i (by omega),h k (Nat.lt_succ_self k)⟩

theorem list_all_computable {A B : Type} [Primcodable A] [Primcodable B]
    [Inhabited B] {S : A → List B} {p : A → B → Bool}
    (hs : Computable S) (hp : Computable₂ p) :
    Computable (fun u => (S u).all (p u)) := by
  have hk : Computable (fun u => (S u).length) := Computable.list_length.comp hs
  have hR : Computable₂ (fun u (z : ℕ × Bool) =>
      z.2 && p u ((S u).getD z.1 default)) :=
    (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst ((Primrec.list_getD default).to_comp.comp
        (hs.comp Computable.fst) (Computable.fst.comp Computable.snd)))).to₂
  refine (Computable.nat_rec hk (Computable.const true) hR).of_eq ?_
  intro u
  apply Bool.eq_iff_iff.mpr
  rw [show ((S u).length.rec true fun i h => h && p u ((S u).getD i default)) =
      boundedAnd (S u).length (fun i => p u ((S u).getD i default)) by rfl,
    boundedAnd_true,List.all_eq_true]
  constructor
  · intro h b hb
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hb
    have hy := h i hi
    simpa [List.getD_eq_getElem?_getD,hi,he] using hy
  · intro h i hi
    have hh := h _ (List.getElem_mem hi)
    simpa [List.getD_eq_getElem?_getD,hi] using hh

theorem labelWidth_prim {A : Type} [Primcodable A] {q a : A → ℕ}
    (hq : Primrec q) (ha : Primrec a) : Primrec (fun u => labelWidth (q u) (a u)) := by
  have h := Primrec.nat_mul.comp hq ha
  exact Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_add.comp h h)

theorem gridLevel_prim {A : Type} [Primcodable A] {q a n : A → ℕ}
    (hq : Primrec q) (ha : Primrec a) (hn : Primrec n) :
    Primrec (fun u => gridLevel (q u) (a u) (n u)) := by
  have hm := labelWidth_prim hq ha
  have h₁ := Primrec.nat_mul.comp hm hm
  have h₂ := Primrec.nat_mul.comp (Primrec.const 2) h₁
  have h₃ := Primrec.nat_mul.comp (Primrec.const 8) (Primrec.succ.comp h₂)
  exact SchurRawMatrix.codedPDGrid_prim.comp hm (Primrec.nat_mul.comp h₃ (Primrec.succ.comp hn))


end SchurRawGame
end Vienna46
