module
public import Vienna46.SchurRawQuad

@[expose] public section
namespace Vienna46

abbrev SchurRawRow := SchurRawQuad × List SchurRawQuad

namespace SchurRawRow
set_option maxHeartbeats 200000
set_option Elab.async false

def reflect (n : ℕ) (r : SchurRawRow) : SchurLinRow SchurQuad n :=
  ⟨r.1.value,fun i => (r.2.getD i.val SchurRawQuad.zero).value⟩
def first (r : SchurRawRow) : SchurRawQuad := r.2.getD 0 SchurRawQuad.zero
def tail (r : SchurRawRow) : SchurRawRow := (r.1,r.2.tail)
def cross (n : ℕ) (p q : SchurRawRow) : SchurRawRow :=
  let a := p.first
  let b := q.first
  let v := fun x y : SchurRawQuad => (a.mul y).sub (b.mul x)
  (v p.1 q.1,(List.range n).map fun j =>
    v (p.2.getD (j+1) SchurRawQuad.zero) (q.2.getD (j+1) SchurRawQuad.zero))

def elim (n : ℕ) (S : List SchurRawRow) : List SchurRawRow :=
  (S.filter fun r => r.first.eq SchurRawQuad.zero).map tail ++
    (S.filter fun r => SchurRawQuad.zero.lt r.first).flatMap fun p =>
      (S.filter fun r => r.first.lt SchurRawQuad.zero).map (cross n p)

@[simp] theorem reflect_first (n : ℕ) (r : SchurRawRow) :
    r.first.value = (reflect (n+1) r).coeff 0 := rfl

@[simp] theorem reflect_tail (n : ℕ) (r : SchurRawRow) :
    reflect n r.tail = (reflect (n+1) r).tail := by
  cases r with
  | mk a b =>
    cases b <;> rfl

@[simp] theorem reflect_cross (n : ℕ) (p q : SchurRawRow) :
    reflect n (cross n p q) = (reflect (n+1) p).cross (reflect (n+1) q) := by
  unfold reflect cross SchurLinRow.cross SchurLinRow.sub SchurLinRow.scale SchurLinRow.tail
  simp only [SchurRawQuad.value_mul,SchurRawQuad.value_sub]
  congr 1
  funext i
  simp [first,List.getD_eq_getElem?_getD, i.isLt]

theorem reflect_elim (n : ℕ) (S : List SchurRawRow) :
    (elim n S).map (reflect n) = SchurLinRow.elim (S.map (reflect (n+1))) := by
  have hZ (r : SchurRawRow) :
      @decide ((reflect (n+1) r).coeff 0 = 0) (SchurQuad.linearOrder.toDecidableEq _ _) =
        r.first.eq SchurRawQuad.zero := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      apply (SchurRawQuad.eq_correct _ _).mpr
      simpa only [SchurRawQuad.value_zero,reflect_first n] using (@of_decide_eq_true _ (SchurQuad.linearOrder.toDecidableEq _ _) h)
    · intro h
      apply @decide_eq_true _ (SchurQuad.linearOrder.toDecidableEq _ _)
      simpa only [SchurRawQuad.value_zero,reflect_first n] using (SchurRawQuad.eq_correct _ _).mp h
  have hP (r : SchurRawRow) :
      decide (0 < (reflect (n+1) r).coeff 0) = SchurRawQuad.zero.lt r.first := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,SchurRawQuad.lt_correct,SchurRawQuad.value_zero,reflect_first n]
  have hN (r : SchurRawRow) :
      decide ((reflect (n+1) r).coeff 0 < 0) = r.first.lt SchurRawQuad.zero := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,SchurRawQuad.lt_correct,SchurRawQuad.value_zero,reflect_first n]
  simp only [elim,SchurLinRow.elim,List.map_append,List.map_flatMap,List.filter_map,Function.comp_def,
    List.flatMap_map,List.map_map,hZ,hP,hN,reflect_tail,reflect_cross]

def allZeroDim (S : List SchurRawRow) : Bool := S.all fun r => r.1.nonneg

def feasible (n : ℕ) (S : List SchurRawRow) : Bool :=
  allZeroDim (n.rec S fun i R => elim (n-1-i) R)

private theorem feasible_step_reflect (S : List SchurRawRow) (n : ℕ) :
    SchurLinRow.feasible (n+1) (S.map (reflect (n+1))) =
      SchurLinRow.feasible n ((elim n S).map (reflect n)) := by
  rw [reflect_elim]
  rfl

private theorem feasible_iteration (S : List SchurRawRow) (n i : ℕ) (hi : i ≤ n) :
    SchurLinRow.feasible (n-i) ((i.rec (motive := fun _ => List SchurRawRow) S fun j R => elim (n-1-j) R).map
      (reflect (n-i))) = SchurLinRow.feasible n (S.map (reflect n)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i ≤ n := by omega
    have hn : n-i = (n-1-i)+1 := by omega
    have hn' : n-(i+1) = n-1-i := by omega
    calc
      _ = SchurLinRow.feasible (n-1-i)
          ((elim (n-1-i) (i.rec (motive := fun _ => List SchurRawRow) S fun j R => elim (n-1-j) R)).map
            (reflect (n-1-i))) := by rw [hn']
      _ = SchurLinRow.feasible ((n-1-i)+1)
          ((i.rec (motive := fun _ => List SchurRawRow) S fun j R => elim (n-1-j) R).map (reflect ((n-1-i)+1))) :=
        (feasible_step_reflect _ _).symm
      _ = SchurLinRow.feasible (n-i)
          ((i.rec (motive := fun _ => List SchurRawRow) S fun j R => elim (n-1-j) R).map (reflect (n-i))) := by rw [← hn]
      _ = _ := ih hi'

private theorem allZeroDim_correct (S : List SchurRawRow) :
    allZeroDim S = true ↔ SchurLinRow.feasible 0 (S.map (reflect 0)) = true := by
  simp only [allZeroDim,SchurLinRow.feasible,List.all_map,Function.comp_def,
    List.all_eq_true,SchurRawQuad.nonneg_correct,reflect]
  constructor
  · intro h r hr
    exact @decide_eq_true _ (SchurQuad.linearOrder.toDecidableLE _ _)
      ((SchurQuad.real_le).mp (by simpa only [SchurQuad.real_zero] using h r hr))
  · intro h r hr
    have hp := @of_decide_eq_true _ (SchurQuad.linearOrder.toDecidableLE _ _) (h r hr)
    simpa only [SchurQuad.real_zero] using (SchurQuad.real_le).mpr hp

theorem feasible_reflect (n : ℕ) (S : List SchurRawRow) :
    feasible n S = true ↔ SchurLinRow.feasible n (S.map (reflect n)) = true := by
  unfold feasible
  rw [allZeroDim_correct]
  have h := feasible_iteration S n n (le_refl n)
  rw [Nat.sub_self] at h
  exact (congrArg (fun b => b = true) h).to_iff

theorem first_prim : Primrec first := (Primrec.list_getD SchurRawQuad.zero).comp
  Primrec.snd (Primrec.const 0)

theorem tail_prim : Primrec tail := Primrec.fst.pair (Primrec.list_tail.comp Primrec.snd)

theorem cross_prim : Primrec (fun p : ℕ × SchurRawRow × SchurRawRow => cross p.1 p.2.1 p.2.2) := by
  have hx : Primrec (fun x : ℕ × SchurRawRow × SchurRawRow => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hy : Primrec (fun x : ℕ × SchurRawRow × SchurRawRow => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have pa := first_prim.comp hx
  have qa := first_prim.comp hy
  have constp := Primrec.fst.comp hx
  have constq := Primrec.fst.comp hy
  have fget (u : (ℕ × SchurRawRow × SchurRawRow) → SchurRawRow) (hu : Primrec u) :
      Primrec₂ (fun p (j : ℕ) => (u p).2.getD (j+1) SchurRawQuad.zero) :=
    (Primrec.list_getD _).comp (Primrec.snd.comp (hu.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd)
  let I := ℕ × SchurRawRow × SchurRawRow
  have hxv : Primrec (fun p : I × ℕ => p.1.2.1.2.getD (p.2+1) SchurRawQuad.zero) :=
    fget (fun x => x.2.1) hx
  have hyv : Primrec (fun p : I × ℕ => p.1.2.2.2.getD (p.2+1) SchurRawQuad.zero) :=
    fget (fun x => x.2.2) hy
  have hpMul : Primrec (fun p : I × ℕ =>
      p.1.2.1.first.mul (p.1.2.2.2.getD (p.2+1) SchurRawQuad.zero)) :=
    SchurRawQuad.mul_prim.comp (pa.comp Primrec.fst) hyv
  have hqMul : Primrec (fun p : I × ℕ =>
      p.1.2.2.first.mul (p.1.2.1.2.getD (p.2+1) SchurRawQuad.zero)) :=
    SchurRawQuad.mul_prim.comp (qa.comp Primrec.fst) hxv
  have hf : Primrec₂ (fun p : I => fun j : ℕ =>
      (p.2.1.first.mul (p.2.2.2.getD (j+1) SchurRawQuad.zero)).sub
        (p.2.2.first.mul (p.2.1.2.getD (j+1) SchurRawQuad.zero))) :=
    SchurRawQuad.sub_prim.comp hpMul hqMul
  have hc : Primrec (fun p : ℕ × SchurRawRow × SchurRawRow =>
      (p.2.1.first.mul p.2.2.1).sub (p.2.2.first.mul p.2.1.1)) :=
    SchurRawQuad.sub_prim.comp (SchurRawQuad.mul_prim.comp pa constq)
      (SchurRawQuad.mul_prim.comp qa constp)
  have hr : Primrec (fun p : ℕ × SchurRawRow × SchurRawRow => List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  exact (hc.pair (Primrec.list_map hr hf)).of_eq (fun _ => rfl)

private theorem filter_prim {p : SchurRawRow → Bool} (hp : Primrec p) :
    Primrec (fun (S : List SchurRawRow) => S.filter p) :=
  Primrec.listFilter (Primrec.eq.comp hp (Primrec.const true))

theorem elim_prim : Primrec₂ elim := by
  have hZ : Primrec (fun r : SchurRawRow => r.first.eq SchurRawQuad.zero) :=
    SchurRawQuad.eq_prim.comp first_prim (Primrec.const _)
  have hP : Primrec (fun r : SchurRawRow => SchurRawQuad.zero.lt r.first) :=
    SchurRawQuad.lt_prim.comp (Primrec.const _) first_prim
  have hN : Primrec (fun r : SchurRawRow => r.first.lt SchurRawQuad.zero) :=
    SchurRawQuad.lt_prim.comp first_prim (Primrec.const _)
  let K := ℕ × List SchurRawRow
  have htail : Primrec₂ (fun (_ : K) (r : SchurRawRow) => r.tail) :=
    (tail_prim.comp (Primrec.snd : Primrec (fun p : K × SchurRawRow => p.2))).to₂
  have hz : Primrec (fun p : K => (p.2.filter fun r => r.first.eq SchurRawQuad.zero).map tail) :=
    Primrec.list_map ((filter_prim hZ).comp Primrec.snd) htail
  have hp : Primrec (fun p : K => p.2.filter fun r => SchurRawQuad.zero.lt r.first) :=
    (filter_prim hP).comp Primrec.snd
  have hn : Primrec (fun p : K × SchurRawRow => p.1.2.filter fun r => r.first.lt SchurRawQuad.zero) :=
    (filter_prim hN).comp (Primrec.snd.comp Primrec.fst)
  let T := (K × SchurRawRow) × SchurRawRow
  have t₁ : Primrec (fun p : T => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have t₂ : Primrec (fun p : T => p.1.2) := Primrec.snd.comp Primrec.fst
  have t₃ : Primrec (fun p : T => p.2) := Primrec.snd
  have htup : Primrec (fun p : T => (p.1.1.1,p.1.2,p.2)) :=
    t₁.pair (t₂.pair t₃)
  have hfun : Primrec (fun p : T => cross p.1.1.1 p.1.2 p.2) :=
    (Primrec.comp cross_prim htup).of_eq (fun _ => rfl)
  have hf : Primrec₂ (fun p : K × SchurRawRow => cross p.1.1 p.2) := hfun.to₂
  have hm : Primrec (fun p : K × SchurRawRow =>
      (p.1.2.filter fun r => r.first.lt SchurRawQuad.zero).map (cross p.1.1 p.2)) :=
    Primrec.list_map hn hf
  have hprod : Primrec₂ (fun p : K => fun r : SchurRawRow =>
      (p.2.filter fun r => r.first.lt SchurRawQuad.zero).map (cross p.1 r)) := hm
  exact (Primrec.list_append.comp hz (Primrec.list_flatMap hp hprod)).of_eq (fun _ => rfl)

theorem allZeroDim_prim : Primrec allZeroDim := by
  unfold allZeroDim
  have h : Primrec₂ (fun (_ : List SchurRawRow) (r : SchurRawRow) => r.1.nonneg) :=
    (SchurRawQuad.nonneg_prim.comp
      (Primrec.fst.comp (Primrec.snd : Primrec (fun p : List SchurRawRow × SchurRawRow => p.2)))).to₂
  exact (primrec_all_flags.comp (Primrec.list_map Primrec.id h)).of_eq (fun _ => by simp)

theorem feasible_prim : Primrec₂ feasible := by
  let T := (ℕ × List SchurRawRow) × (ℕ × List SchurRawRow)
  have tp : Primrec (fun p : T => p.1.1) := Primrec.fst.comp Primrec.fst
  have ti : Primrec (fun p : T => p.2.1) := Primrec.fst.comp Primrec.snd
  have ts : Primrec (fun p : T => p.2.2) := Primrec.snd.comp Primrec.snd
  have hr : Primrec₂ (fun p : ℕ × List SchurRawRow => fun z : ℕ × List SchurRawRow =>
      elim (p.1-1-z.1) z.2) :=
    elim_prim.comp (Primrec.nat_sub.comp
      (Primrec.nat_sub.comp tp (Primrec.const 1)) ti) ts
  exact (allZeroDim_prim.comp (Primrec.nat_rec' Primrec.fst Primrec.snd hr)).of_eq (fun _ => rfl)

#print axioms Vienna46.SchurRawRow.feasible_prim
#print axioms Vienna46.SchurRawRow.feasible_reflect
end SchurRawRow
end Vienna46
