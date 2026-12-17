module
public import Vienna46.SchurPDExecutableGrid
public import Mathlib.Computability.Primrec.List

@[expose] public section
namespace Vienna46

/-- Signed numerator as a difference of naturals and strictly positive
denominator as a successor. The encoding is intentionally noncanonical. -/
abbrev SchurRawRat := ℕ × ℕ × ℕ

namespace SchurRawRat
def pos (x : SchurRawRat) := x.1
def neg (x : SchurRawRat) := x.2.1
def den (x : SchurRawRat) := x.2.2 + 1
def value (x : SchurRawRat) : ℚ := ((x.pos : ℚ) - (x.neg : ℚ)) / x.den

def zero : SchurRawRat := (0,0,0)
def one : SchurRawRat := (1,0,0)
def mk (p n d : ℕ) : SchurRawRat := (p,n,d-1)

def add (x y : SchurRawRat) : SchurRawRat :=
  mk (x.pos*y.den+y.pos*x.den) (x.neg*y.den+y.neg*x.den) (x.den*y.den)
def negated (x : SchurRawRat) : SchurRawRat := (x.neg,x.pos,x.2.2)
def sub (x y : SchurRawRat) : SchurRawRat := x.add y.negated
def mul (x y : SchurRawRat) : SchurRawRat :=
  mk (x.pos*y.pos+x.neg*y.neg) (x.pos*y.neg+x.neg*y.pos) (x.den*y.den)
def le (x y : SchurRawRat) : Bool :=
  decide (x.pos*y.den+y.neg*x.den ≤ y.pos*x.den+x.neg*y.den)
def lt (x y : SchurRawRat) : Bool := !(y.le x)
def eq (x y : SchurRawRat) : Bool := x.le y && y.le x

def inv (x : SchurRawRat) : SchurRawRat :=
  if x.neg < x.pos then mk x.den 0 (x.pos-x.neg)
  else if x.pos < x.neg then mk 0 x.den (x.neg-x.pos)
  else zero

theorem den_pos (x : SchurRawRat) : 0 < x.den := Nat.succ_pos _
theorem den_posQ (x : SchurRawRat) : 0 < (x.den : ℚ) := by exact_mod_cast den_pos x
theorem mk_den (p n d : ℕ) (hd : 0 < d) : (mk p n d).den = d := by
  change d-1+1=d
  omega

@[simp] theorem value_zero : zero.value = 0 := by norm_num [zero,value,pos,neg,den]
@[simp] theorem value_one : one.value = 1 := by norm_num [one,value,pos,neg,den]
@[simp] theorem value_negated (x : SchurRawRat) : x.negated.value = -x.value := by
  simp [negated,value,pos,neg,den]
  ring

theorem value_mk (p n d : ℕ) (hd : 0 < d) :
    (mk p n d).value = ((p : ℚ) - n) / d := by
  rw [value,mk_den _ _ _ hd]
  rfl

@[simp] theorem value_add (x y : SchurRawRat) : (x.add y).value = x.value + y.value := by
  rw [add,value_mk _ _ _ (Nat.mul_pos (den_pos _) (den_pos _))]
  unfold value
  push_cast
  field_simp [ne_of_gt (den_posQ x),ne_of_gt (den_posQ y)]
  <;> ring

@[simp] theorem value_sub (x y : SchurRawRat) : (x.sub y).value = x.value - y.value := by
  simp [sub,sub_eq_add_neg]

@[simp] theorem value_mul (x y : SchurRawRat) : (x.mul y).value = x.value * y.value := by
  rw [mul,value_mk _ _ _ (Nat.mul_pos (den_pos _) (den_pos _))]
  unfold value
  push_cast
  field_simp [ne_of_gt (den_posQ x),ne_of_gt (den_posQ y)]
  <;> ring

theorem le_correct (x y : SchurRawRat) : x.le y = true ↔ x.value ≤ y.value := by
  simp only [le,decide_eq_true_eq,value]
  rw [div_le_div_iff₀ (den_posQ x) (den_posQ y)]
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

theorem lt_correct (x y : SchurRawRat) : x.lt y = true ↔ x.value < y.value := by
  simp [lt,Bool.not_eq_true',Bool.eq_false_iff,le_correct]

theorem eq_correct (x y : SchurRawRat) : x.eq y = true ↔ x.value = y.value := by
  simp only [eq,Bool.and_eq_true,le_correct]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => by simp [h]⟩

@[simp] theorem value_inv (x : SchurRawRat) : x.inv.value = x.value⁻¹ := by
  unfold inv
  split <;> rename_i h
  · have hp : 0 < x.pos-x.neg := Nat.sub_pos_of_lt h
    rw [value_mk _ _ _ hp,value]
    push_cast [Nat.cast_sub h.le]
    simp
  · split <;> rename_i h'
    · have hp : 0 < x.neg-x.pos := Nat.sub_pos_of_lt h'
      rw [value_mk _ _ _ hp,value]
      push_cast [Nat.cast_sub h'.le]
      have he : (x.pos : ℚ) - (x.neg : ℚ) = -((x.neg : ℚ) - x.pos) := by ring
      rw [inv_div,he]
      simp only [zero_sub,div_eq_mul_inv,inv_neg,neg_mul,mul_neg]
    · have hx : x.pos = x.neg := by omega
      have hv : x.value = 0 := by simp [value,hx]
      simp [hv]

theorem pos_prim : Primrec pos := Primrec.fst
theorem neg_prim : Primrec neg := Primrec.fst.comp Primrec.snd
theorem den_prim : Primrec den := Primrec.succ.comp (Primrec.snd.comp Primrec.snd)

theorem mk_prim : Primrec (fun t : ℕ × ℕ × ℕ => mk t.1 t.2.1 t.2.2) :=
  Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.pred.comp
    (Primrec.snd.comp Primrec.snd)))

theorem negated_prim : Primrec negated :=
  neg_prim.pair (pos_prim.pair (Primrec.snd.comp Primrec.snd))

theorem add_prim : Primrec₂ add := by
  apply mk_prim.comp (g := fun (t : SchurRawRat × SchurRawRat) =>
    (t.1.pos*t.2.den+t.2.pos*t.1.den, t.1.neg*t.2.den+t.2.neg*t.1.den, t.1.den*t.2.den))
  refine (Primrec.nat_add.comp (?_) (?_)).pair ((Primrec.nat_add.comp (?_) (?_)).pair (?_))
  · exact Primrec.nat_mul.comp (pos_prim.comp Primrec.fst) (den_prim.comp Primrec.snd)
  · exact Primrec.nat_mul.comp (pos_prim.comp Primrec.snd) (den_prim.comp Primrec.fst)
  · exact Primrec.nat_mul.comp (neg_prim.comp Primrec.fst) (den_prim.comp Primrec.snd)
  · exact Primrec.nat_mul.comp (neg_prim.comp Primrec.snd) (den_prim.comp Primrec.fst)
  · exact Primrec.nat_mul.comp (den_prim.comp Primrec.fst) (den_prim.comp Primrec.snd)

theorem sub_prim : Primrec₂ sub :=
  add_prim.comp Primrec.fst (negated_prim.comp Primrec.snd)

theorem mul_prim : Primrec₂ mul := by
  apply mk_prim.comp (g := fun (t : SchurRawRat × SchurRawRat) =>
    (t.1.pos*t.2.pos+t.1.neg*t.2.neg, t.1.pos*t.2.neg+t.1.neg*t.2.pos, t.1.den*t.2.den))
  refine (Primrec.nat_add.comp (?_) (?_)).pair ((Primrec.nat_add.comp (?_) (?_)).pair (?_))
  · exact Primrec.nat_mul.comp (pos_prim.comp Primrec.fst) (pos_prim.comp Primrec.snd)
  · exact Primrec.nat_mul.comp (neg_prim.comp Primrec.fst) (neg_prim.comp Primrec.snd)
  · exact Primrec.nat_mul.comp (pos_prim.comp Primrec.fst) (neg_prim.comp Primrec.snd)
  · exact Primrec.nat_mul.comp (neg_prim.comp Primrec.fst) (pos_prim.comp Primrec.snd)
  · exact Primrec.nat_mul.comp (den_prim.comp Primrec.fst) (den_prim.comp Primrec.snd)

theorem le_prim : Primrec₂ le := by
  apply (Primrec.nat_le.comp (?_) (?_)).decide
  · exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pos_prim.comp Primrec.fst) (den_prim.comp Primrec.snd))
      (Primrec.nat_mul.comp (neg_prim.comp Primrec.snd) (den_prim.comp Primrec.fst))
  · exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (pos_prim.comp Primrec.snd) (den_prim.comp Primrec.fst))
      (Primrec.nat_mul.comp (neg_prim.comp Primrec.fst) (den_prim.comp Primrec.snd))

theorem lt_prim : Primrec₂ lt := Primrec.not.comp le_prim.swap
theorem eq_prim : Primrec₂ eq := Primrec.and.comp le_prim le_prim.swap

theorem inv_prim : Primrec inv :=
  Primrec.ite (Primrec.nat_lt.comp neg_prim pos_prim)
    (mk_prim.comp (den_prim.pair ((Primrec.const 0).pair (Primrec.nat_sub.comp pos_prim neg_prim))))
    (Primrec.ite (Primrec.nat_lt.comp pos_prim neg_prim)
      (mk_prim.comp ((Primrec.const 0).pair (den_prim.pair (Primrec.nat_sub.comp neg_prim pos_prim))))
      (Primrec.const zero))

#print axioms Vienna46.SchurRawRat.inv_prim
#print axioms Vienna46.SchurRawRat.value_inv
end SchurRawRat
end Vienna46
