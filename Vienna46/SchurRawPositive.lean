module
public import Vienna46.SchurRawRational

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder

abbrev SchurRawC := SchurRawRat × SchurRawRat

namespace SchurRawC
def value (z : SchurRawC) : SchurRatComplex := (z.1.value,z.2.value)
def zero : SchurRawC := (SchurRawRat.zero,SchurRawRat.zero)
def one : SchurRawC := (SchurRawRat.one,SchurRawRat.zero)
def sub (w z : SchurRawC) : SchurRawC := (w.1.sub z.1,w.2.sub z.2)
def mul (w z : SchurRawC) : SchurRawC :=
  ((w.1.mul z.1).sub (w.2.mul z.2),(w.1.mul z.2).add (w.2.mul z.1))
def conj (z : SchurRawC) : SchurRawC := (z.1,z.2.negated)
def realInv (z : SchurRawC) : SchurRawC := (z.1.inv,SchurRawRat.zero)

@[simp] theorem value_sub (w z : SchurRawC) : (w.sub z).value = w.value.minus z.value :=
  by simp [sub,value,SchurRatComplex.minus]; rfl
@[simp] theorem value_mul (w z : SchurRawC) : (w.mul z).value = w.value.times z.value :=
  by simp [mul,value,SchurRatComplex.times]; rfl
@[simp] theorem value_conj (z : SchurRawC) : z.conj.value = z.value.conj := by
  simp [conj,value,SchurRatComplex.conj]
  rfl
@[simp] theorem value_realInv (z : SchurRawC) : z.realInv.value = z.value.realInv := by
  simp [realInv,value,SchurRatComplex.realInv]
  rfl

theorem sub_prim : Primrec₂ sub :=
  (SchurRawRat.sub_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (SchurRawRat.sub_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
theorem mul_prim : Primrec₂ mul := by
  have xa : Primrec (fun x : SchurRawC × SchurRawC => x.1.1) := Primrec.fst.comp Primrec.fst
  have xb : Primrec (fun x : SchurRawC × SchurRawC => x.1.2) := Primrec.snd.comp Primrec.fst
  have ya : Primrec (fun x : SchurRawC × SchurRawC => x.2.1) := Primrec.fst.comp Primrec.snd
  have yb : Primrec (fun x : SchurRawC × SchurRawC => x.2.2) := Primrec.snd.comp Primrec.snd
  exact (SchurRawRat.sub_prim.comp (SchurRawRat.mul_prim.comp xa ya)
    (SchurRawRat.mul_prim.comp xb yb)).pair
    (SchurRawRat.add_prim.comp (SchurRawRat.mul_prim.comp xa yb) (SchurRawRat.mul_prim.comp xb ya))
theorem conj_prim : Primrec conj :=
  Primrec.fst.pair (SchurRawRat.negated_prim.comp Primrec.snd)
theorem realInv_prim : Primrec realInv :=
  (SchurRawRat.inv_prim.comp Primrec.fst).pair (Primrec.const _)
end SchurRawC

abbrev SchurRawMatrix := List (List SchurRawC)

namespace SchurRawMatrix
def entry (M : SchurRawMatrix) (i j : ℕ) : SchurRawC :=
  (M.getD i []).getD j SchurRawC.zero
def value (n : ℕ) (M : SchurRawMatrix) : SchurRatMatrix n :=
  fun i j => (M.entry i.val j.val).value

def step (n : ℕ) (M : SchurRawMatrix) : SchurRawMatrix :=
  (List.range n).map fun i => (List.range n).map fun j =>
    (M.entry (i+1) (j+1)).sub (((M.entry 0 (i+1)).conj.mul (M.entry 0 0).realInv).mul (M.entry 0 (j+1)))

theorem value_step (n : ℕ) (M : SchurRawMatrix) :
    (M.step n).value n = schurPDStep (M.value (n+1)) := by
  funext i j
  simp [value,entry,step,schurPDStep,List.getD_eq_getElem?_getD,i.isLt,j.isLt]

def iter (n k : ℕ) (M : SchurRawMatrix) : Bool × SchurRawMatrix :=
  k.rec (true,M) fun i p =>
    (p.1 && SchurRawRat.zero.lt (p.2.entry 0 0).1,p.2.step (n-1-i))

def posDef (n : ℕ) (M : SchurRawMatrix) : Bool := (iter n n M).1

private theorem iter_invariant (n k : ℕ) (M : SchurRawMatrix) (h : k ≤ n) :
    ((iter n k M).1 && schurPDTest (n-k) ((iter n k M).2.value (n-k))) =
      schurPDTest n (M.value n) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have hn : n-k = (n-1-k)+1 := by omega
    have hn' : n-(k+1) = n-1-k := by omega
    have hlt (r : SchurRawRat) :
        SchurRawRat.zero.lt r = decide (0 < r.value) := by
      apply Bool.eq_iff_iff.mpr
      simp [SchurRawRat.lt_correct]
    calc
      _ = ((iter n k M).1 && (SchurRawRat.zero.lt ((iter n k M).2.entry 0 0).1 &&
          schurPDTest (n-1-k) (((iter n k M).2.step (n-1-k)).value (n-1-k)))) := by
        rw [hn']
        simp only [iter,Bool.and_assoc]
      _ = ((iter n k M).1 && schurPDTest ((n-1-k)+1)
          ((iter n k M).2.value ((n-1-k)+1))) := by simp [schurPDTest,value_step,hlt,value,SchurRawC.value]; rfl
      _ = _ := by rw [← hn]; exact ih hkn

theorem posDef_reflect (n : ℕ) (M : SchurRawMatrix) :
    M.posDef n = schurPDTest n (M.value n) := by
  have h := iter_invariant n n M (le_refl n)
  rw [Nat.sub_self] at h
  simpa [posDef,schurPDTest] using h

theorem entry_prim : Primrec (fun p : SchurRawMatrix × ℕ × ℕ => p.1.entry p.2.1 p.2.2) :=
  (Primrec.list_getD _).comp ((Primrec.list_getD []).comp Primrec.fst
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

theorem step_prim : Primrec₂ step := by
  let P := ℕ × SchurRawMatrix
  let T := (P × ℕ) × ℕ
  have hM : Primrec (fun p : T => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun p : T => p.1.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have hj : Primrec (fun p : T => p.2+1) :=
    Primrec.succ.comp Primrec.snd
  have ent (i j : T → ℕ) (hI : Primrec i) (hJ : Primrec j) :
      Primrec (fun p : T => p.1.1.2.entry (i p) (j p)) :=
    entry_prim.comp (hM.pair (hI.pair hJ))
  have b₁ : Primrec (fun p : T => (p.1.1.2.entry 0 (p.1.2+1)).conj) :=
    SchurRawC.conj_prim.comp (ent _ _ (Primrec.const 0) hi)
  have b₂ : Primrec (fun p : T => (p.1.1.2.entry 0 0).realInv) :=
    SchurRawC.realInv_prim.comp (ent _ _ (Primrec.const 0) (Primrec.const 0))
  have b₃ : Primrec (fun p : T => p.1.1.2.entry 0 (p.2+1)) :=
    ent _ _ (Primrec.const 0) hj
  have f : Primrec₂ (fun p : P × ℕ => fun j : ℕ =>
      (p.1.2.entry (p.2+1) (j+1)).sub
        (((p.1.2.entry 0 (p.2+1)).conj.mul (p.1.2.entry 0 0).realInv).mul (p.1.2.entry 0 (j+1)))) :=
    SchurRawC.sub_prim.comp (ent _ _ hi hj) (SchurRawC.mul_prim.comp
      (SchurRawC.mul_prim.comp b₁ b₂) b₃)
  have hinner : Primrec₂ (fun p : P => fun i : ℕ =>
      (List.range p.1).map fun j =>
        (p.2.entry (i+1) (j+1)).sub
          (((p.2.entry 0 (i+1)).conj.mul (p.2.entry 0 0).realInv).mul (p.2.entry 0 (j+1)))) :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) f).to₂
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hinner).of_eq (fun _ => rfl)

theorem posDef_prim : Primrec₂ posDef := by
  let P := ℕ × SchurRawMatrix
  let T := P × (ℕ × (Bool × SchurRawMatrix))
  have hn : Primrec (fun p : T => p.1.1) := Primrec.fst.comp Primrec.fst
  have hk : Primrec (fun p : T => p.2.1) := Primrec.fst.comp Primrec.snd
  have hg : Primrec (fun p : T => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hM : Primrec (fun p : T => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have he : Primrec (fun p : T => (p.2.2.2.entry 0 0).1) :=
    Primrec.fst.comp (entry_prim.comp (hM.pair ((Primrec.const 0).pair (Primrec.const 0))))
  have ht : Primrec₂ (fun p : P => fun z : ℕ × (Bool × SchurRawMatrix) =>
      (z.2.1 && SchurRawRat.zero.lt (z.2.2.entry 0 0).1,z.2.2.step (p.1-1-z.1))) :=
    (Primrec.and.comp hg (SchurRawRat.lt_prim.comp (Primrec.const _) he)).pair
      (step_prim.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hn (Primrec.const 1)) hk) hM)
  have hi : Primrec (fun p : P => iter p.1 p.1 p.2) :=
    (Primrec.nat_rec' Primrec.fst ((Primrec.const true).pair Primrec.snd) ht).of_eq (fun _ => rfl)
  exact Primrec.fst.comp hi

#print axioms Vienna46.SchurRawMatrix.posDef_prim
#print axioms Vienna46.SchurRawMatrix.posDef_reflect
end SchurRawMatrix
end Vienna46
