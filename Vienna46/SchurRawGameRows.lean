module
public import Vienna46.SchurRawElimination
public import Vienna46.SchurRawGridReflect

@[expose] public section
namespace Vienna46

namespace SchurRawGame

abbrev QPair := SchurRawQuad × SchurRawQuad
abbrev WeightTable := ℕ → ℕ → ℕ → ℕ → SchurRawRat

def qzero := SchurRawQuad.zero
def qone := SchurRawQuad.one
def qhalf := SchurRawQuad.rat (SchurRawRat.mk 1 0 2)
def qinvSqrt : SchurRawQuad := (SchurRawRat.zero,SchurRawRat.mk 1 0 2)

def qdelta (i j : ℕ) : SchurRawQuad := if i = j then qone else qzero

def labelU (a x i : ℕ) : ℕ := (i+a*x)+1
def labelV (q a x i : ℕ) : ℕ := (i+a*x)+(q*a)+1

def phase (q a x i j : ℕ) : QPair :=
  ((qinvSqrt.mul (qdelta 0 j)).sub (qdelta (labelV q a x i) j),
    qinvSqrt.mul (qdelta (labelU a x i) j))

def proj (a x i j : ℕ) : QPair :=
  (qhalf.mul ((qdelta 0 j).sub (qdelta (labelU a x i) j)),qzero)

def qsum (n : ℕ) (f : ℕ → SchurRawQuad) : SchurRawQuad :=
  ((List.range n).map f).foldr SchurRawQuad.add qzero

def sumProj (a x j : ℕ) : QPair :=
  ((qsum a (fun i => (proj a x i j).1)).sub (qdelta 0 j),qzero)

def pairStar (z w : QPair) : QPair :=
  ((z.1.mul w.1).add (z.2.mul w.2),(z.1.mul w.2).sub (z.2.mul w.1))

def coordI (m k : ℕ) : ℕ := k / m % m
def coordJ (m k : ℕ) : ℕ := k % m
def coordIm (m k : ℕ) : Bool := decide (m*m ≤ k)

def gramCoeff (m k : ℕ) (p q : ℕ → QPair) : SchurRawQuad :=
  let z := pairStar (p (coordI m k)) (q (coordJ m k))
  if coordIm m k then z.2.negated else z.1

def scoreCoeff (q a m k : ℕ) (w : WeightTable) : SchurRawQuad :=
  qsum q fun x => qsum a fun i => qsum q fun y => qsum a fun j =>
    (SchurRawQuad.rat (w x i y j)).mul (gramCoeff m k (proj a x i) (proj a y j))

def eqRows (N : ℕ) (f : ℕ → SchurRawQuad) : List SchurRawRow :=
  [(qzero,(List.range N).map f),(qzero,(List.range N).map fun j => (f j).negated)]

def gameRows (q a m : ℕ) (w : WeightTable) : List SchurRawRow :=
  let N := 2*(m*m)
  ((List.range q).flatMap fun x => (List.range a).flatMap fun i =>
    eqRows N (fun j => gramCoeff m j (phase q a x i) (phase q a x i))) ++
  ((List.range q).flatMap fun x => eqRows N (fun j => gramCoeff m j (sumProj a x) (sumProj a x))) ++
  [(SchurRawQuad.rat (SchurRawRat.mk 0 3 4),(List.range N).map fun j => scoreCoeff q a m j w)]

def matCoord (m k : ℕ) (M : SchurRawMatrix) : SchurRawRat :=
  let z := M.entry (coordI m k) (coordJ m k)
  if coordIm m k then z.2 else z.1

def boxRows (m : ℕ) (r : SchurRawRat) (M : SchurRawMatrix) : List SchurRawRow :=
  let N := 2*(m*m)
  (List.range N).flatMap fun i =>
    [(SchurRawQuad.rat (r.sub (matCoord m i M)),(List.range N).map fun j => qdelta i j),
     (SchurRawQuad.rat (r.add (matCoord m i M)),(List.range N).map fun j => (qdelta i j).negated)]

def radiusRaw (n : ℕ) : SchurRawRat := SchurRawRat.mk 3 0 (n+1)
def toleranceRaw (n : ℕ) : SchurRawRat := SchurRawRat.mk 1 0 (n+1)

def boxFeasible (q a m : ℕ) (w : WeightTable) (n : ℕ) (M : SchurRawMatrix) : Bool :=
  SchurRawRow.feasible (2*(m*m)) (gameRows q a m w ++ boxRows m (radiusRaw n) M)

theorem qzero_value : qzero.value = 0 := SchurRawQuad.value_zero
theorem qone_value : qone.value = 1 := SchurRawQuad.value_one
theorem qhalf_value : qhalf.value = qHalf := by
  simp [qhalf,qHalf,SchurRawRat.value_mk]
theorem qinvSqrt_value : qinvSqrt.value = qInvSqrtTwo := by
  simp [qinvSqrt,qInvSqrtTwo,SchurRawQuad.value,SchurRawRat.value_mk]
theorem radiusRaw_value (n : ℕ) : (radiusRaw n).value = SchurCodeGame.rationalRadius n := by
  rw [radiusRaw,SchurRawRat.value_mk _ _ _ (Nat.succ_pos _)]
  simp [SchurCodeGame.rationalRadius]
theorem toleranceRaw_value (n : ℕ) : (toleranceRaw n).value = (1 : ℚ) / ((n : ℚ)+1) := by
  rw [toleranceRaw,SchurRawRat.value_mk _ _ _ (Nat.succ_pos _)]
  simp

theorem qdelta_value (m : ℕ) (i j : Fin m) : (qdelta i.val j.val).value = qDelta i j := by
  by_cases h : i = j
  · subst j
    simp [qdelta,qDelta,qone_value,SchurQuad.instOne]
    rfl
  · have hn : i.val ≠ j.val := (fun e => h (Fin.ext e))
    simp [qdelta,qDelta,hn,h,Ne.symm h,qzero_value,SchurQuad.instZero]
    rfl

theorem map_range_eq_ofFn {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem qsum_value (n : ℕ) (f : ℕ → SchurRawQuad) :
    (qsum n f).value = ((List.ofFn (fun i : Fin n => (f i.val).value)).foldr (· + ·) (0 : SchurQuad)) := by
  have he (l : List SchurRawQuad) :
      (l.foldr SchurRawQuad.add qzero).value = (l.map SchurRawQuad.value).foldr (· + ·) 0 := by
    induction l <;> simp_all [qzero_value]
  rw [qsum,he,List.map_map,map_range_eq_ofFn]
  rfl

#print axioms Vienna46.SchurRawGame.qsum_value
end SchurRawGame
end Vienna46
