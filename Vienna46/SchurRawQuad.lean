module
public import Vienna46.SchurRawRational

@[expose] public section
namespace Vienna46

abbrev SchurRawQuad := SchurRawRat × SchurRawRat

namespace SchurRawQuad
set_option maxHeartbeats 2500000

def value (x : SchurRawQuad) : SchurQuad := ⟨x.1.value,x.2.value⟩
def rat (x : SchurRawRat) : SchurRawQuad := (x,SchurRawRat.zero)
def zero := rat SchurRawRat.zero
def one := rat SchurRawRat.one
def two := rat (SchurRawRat.mk 2 0 1)

def add (x y : SchurRawQuad) : SchurRawQuad := (x.1.add y.1,x.2.add y.2)
def sub (x y : SchurRawQuad) : SchurRawQuad := (x.1.sub y.1,x.2.sub y.2)
def negated (x : SchurRawQuad) : SchurRawQuad := (x.1.negated,x.2.negated)
def mul (x y : SchurRawQuad) : SchurRawQuad :=
  ((x.1.mul y.1).add ((SchurRawRat.mk 2 0 1).mul (x.2.mul y.2)),
    (x.1.mul y.2).add (x.2.mul y.1))

def nonneg (x : SchurRawQuad) : Bool :=
  let a := x.1
  let b := x.2
  let bb := (SchurRawRat.mk 2 0 1).mul (b.mul b)
  let aa := a.mul a
  if SchurRawRat.zero.le b then
    if SchurRawRat.zero.le a then true else aa.le bb
  else
    if SchurRawRat.zero.le a then bb.le aa else false

def eq (x y : SchurRawQuad) : Bool := x.1.eq y.1 && x.2.eq y.2
def le (x y : SchurRawQuad) : Bool := (y.sub x).nonneg
def lt (x y : SchurRawQuad) : Bool := !(y.le x)

@[simp] theorem value_rat (x : SchurRawRat) : (rat x).value = SchurQuad.ofRat x.value := by
  simp [rat,value,SchurQuad.ofRat]
@[simp] theorem value_zero : zero.value = 0 := by rw [zero,value_rat,SchurRawRat.value_zero]; rfl
@[simp] theorem value_one : one.value = 1 := by rw [one,value_rat,SchurRawRat.value_one]; rfl
@[simp] theorem value_add (x y : SchurRawQuad) : (x.add y).value = x.value + y.value := by
  simp [add,value]
  rfl
@[simp] theorem value_sub (x y : SchurRawQuad) : (x.sub y).value = x.value - y.value := by
  simp [sub,value]
  rfl
@[simp] theorem value_negated (x : SchurRawQuad) : x.negated.value = -x.value := by
  simp [negated,value]
  rfl
@[simp] theorem value_mul (x y : SchurRawQuad) : (x.mul y).value = x.value * y.value := by
  simp [mul,value,SchurRawRat.value_mk]
  change SchurQuad.mk _ _ = SchurQuad.mk _ _
  congr 1
  ring

theorem nonneg_correct (x : SchurRawQuad) : x.nonneg = true ↔ 0 ≤ x.value.real := by
  rw [← SchurQuad.nonneg_correct]
  by_cases hb : 0 ≤ x.2.value <;> by_cases ha : 0 ≤ x.1.value <;>
    simp [nonneg,SchurQuad.nonneg,SchurRawRat.le_correct,SchurRawRat.value_mk,
      value,hb,ha,pow_two]

theorem eq_correct (x y : SchurRawQuad) : x.eq y = true ↔ x.value = y.value := by
  simp [eq,value,Bool.and_eq_true,SchurRawRat.eq_correct,SchurQuad.mk.injEq]

theorem le_correct (x y : SchurRawQuad) : x.le y = true ↔ x.value ≤ y.value := by
  rw [le,nonneg_correct,value_sub,SchurQuad.real_sub,sub_nonneg,SchurQuad.real_le]

theorem lt_correct (x y : SchurRawQuad) : x.lt y = true ↔ x.value < y.value := by
  simp [lt,Bool.eq_false_iff,le_correct]

theorem rat_prim : Primrec rat := Primrec.id.pair (Primrec.const SchurRawRat.zero)
theorem negated_prim : Primrec negated :=
  (SchurRawRat.negated_prim.comp Primrec.fst).pair (SchurRawRat.negated_prim.comp Primrec.snd)

theorem add_prim : Primrec₂ add :=
  (SchurRawRat.add_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (SchurRawRat.add_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
theorem sub_prim : Primrec₂ sub :=
  (SchurRawRat.sub_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (SchurRawRat.sub_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem mul_prim : Primrec₂ mul := by
  have xa : Primrec (fun x : SchurRawQuad × SchurRawQuad => x.1.1) := Primrec.fst.comp Primrec.fst
  have xb : Primrec (fun x : SchurRawQuad × SchurRawQuad => x.1.2) := Primrec.snd.comp Primrec.fst
  have ya : Primrec (fun x : SchurRawQuad × SchurRawQuad => x.2.1) := Primrec.fst.comp Primrec.snd
  have yb : Primrec (fun x : SchurRawQuad × SchurRawQuad => x.2.2) := Primrec.snd.comp Primrec.snd
  exact (SchurRawRat.add_prim.comp (SchurRawRat.mul_prim.comp xa ya)
    (SchurRawRat.mul_prim.comp (Primrec.const _) (SchurRawRat.mul_prim.comp xb yb))).pair
    (SchurRawRat.add_prim.comp (SchurRawRat.mul_prim.comp xa yb) (SchurRawRat.mul_prim.comp xb ya))

theorem nonneg_prim : Primrec nonneg := by
  have ha : Primrec (fun x : SchurRawQuad => SchurRawRat.zero.le x.1) :=
    SchurRawRat.le_prim.comp (Primrec.const _) Primrec.fst
  have hb : Primrec (fun x : SchurRawQuad => SchurRawRat.zero.le x.2) :=
    SchurRawRat.le_prim.comp (Primrec.const _) Primrec.snd
  have haa : Primrec (fun x : SchurRawQuad => x.1.mul x.1) :=
    SchurRawRat.mul_prim.comp Primrec.fst Primrec.fst
  have hbb : Primrec (fun x : SchurRawQuad => (SchurRawRat.mk 2 0 1).mul (x.2.mul x.2)) :=
    SchurRawRat.mul_prim.comp (Primrec.const _) (SchurRawRat.mul_prim.comp Primrec.snd Primrec.snd)
  apply (Primrec.cond hb (Primrec.cond ha (Primrec.const true) (SchurRawRat.le_prim.comp haa hbb))
    (Primrec.cond ha (SchurRawRat.le_prim.comp hbb haa) (Primrec.const false))).of_eq
  intro x
  unfold nonneg
  cases ha' : SchurRawRat.zero.le x.1 <;> cases hb' : SchurRawRat.zero.le x.2 <;> simp [ha',hb']

theorem eq_prim : Primrec₂ eq :=
  Primrec.and.comp
    (SchurRawRat.eq_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (SchurRawRat.eq_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem le_prim : Primrec₂ le := nonneg_prim.comp sub_prim.swap
theorem lt_prim : Primrec₂ lt := Primrec.not.comp le_prim.swap

#print axioms Vienna46.SchurRawQuad.nonneg_prim
#print axioms Vienna46.SchurRawQuad.nonneg_correct
end SchurRawQuad
end Vienna46
