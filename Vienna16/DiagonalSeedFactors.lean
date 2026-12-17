module
public import Vienna16.DiagonalSeedTaylorCertificate
@[expose] public section
namespace Vienna16

def qSqrtHalf := QComplex.rad (1/2)
def qOne := QComplex.ofRat 1
def qZero := QComplex.ofRat 0
def qI := qOne.imag
def jetMonomial (d : ℕ) (q : QComplex) : ShortcutJet := jetOf (fun n => if n=d then q else qZero)
def jetPower (p : ShortcutJet) : ℕ → ShortcutJet
  | 0 => jetMonomial 0 qOne
  | n+1 => jetMul p (jetPower p n)

def aJet : ShortcutJet := jetAdd (jetMonomial 2 (QComplex.rad (1/4))) (jetMonomial 8 (QComplex.rad (-11/48)))
def bJet : ShortcutJet := jetAdd (jetAdd (jetMonomial 2 (QComplex.rad (1/4))) (jetMonomial 4 (QComplex.rad (-1/4)))) (jetMonomial 8 (QComplex.rad (11/48)))
def cJet : ShortcutJet := jetAdd (jetAdd (jetMonomial 2 qSqrtHalf) (jetMonomial 3 (QComplex.ofRat (-1/2)))) (jetAdd (jetMonomial 5 (QComplex.ofRat (-1/2))) (jetMonomial 9 (QComplex.ofRat (-3/8))))
def fJet : ShortcutJet := jetAdd (jetAdd (jetMonomial 2 qSqrtHalf) (jetMonomial 3 (QComplex.ofRat (-1/2)))) (jetMonomial 9 (QComplex.ofRat (-7/24)))
def αJet : ShortcutJet := jetMonomial 3 (QComplex.ofRat (1/2))
def βJet : ShortcutJet := jetMonomial 5 (QComplex.ofRat (1/2))
def εJet : ShortcutJet := jetMonomial 2 (QComplex.ofRat (1/2))
def δJet : ShortcutJet := jetMonomial 4 (QComplex.rad (1/4))
def κJet : ShortcutJet := jetMonomial 9 (QComplex.rad (1/4))

def qXI : Fin 4 → Fin 4 → QComplex := ![![qZero,qZero,qOne,qZero],![qZero,qZero,qZero,qOne],![qOne,qZero,qZero,qZero],![qZero,qOne,qZero,qZero]]
def qYI : Fin 4 → Fin 4 → QComplex := ![![qZero,qZero,qI.neg,qZero],![qZero,qZero,qZero,qI.neg],![qI,qZero,qZero,qZero],![qZero,qI,qZero,qZero]]
def qIX : Fin 4 → Fin 4 → QComplex := ![![qZero,qOne,qZero,qZero],![qOne,qZero,qZero,qZero],![qZero,qZero,qZero,qOne],![qZero,qZero,qOne,qZero]]
def qIY : Fin 4 → Fin 4 → QComplex := ![![qZero,qI.neg,qZero,qZero],![qI,qZero,qZero,qZero],![qZero,qZero,qZero,qI.neg],![qZero,qZero,qI,qZero]]
def qXZ : Fin 4 → Fin 4 → QComplex := ![![qZero,qZero,qOne,qZero],![qZero,qZero,qZero,qOne.neg],![qOne,qZero,qZero,qZero],![qZero,qOne.neg,qZero,qZero]]
def qYZ : Fin 4 → Fin 4 → QComplex := ![![qZero,qZero,qI.neg,qZero],![qZero,qZero,qZero,qI],![qI,qZero,qZero,qZero],![qZero,qI.neg,qZero,qZero]]
def qXX : Fin 4 → Fin 4 → QComplex := ![![qZero,qZero,qZero,qOne],![qZero,qZero,qOne,qZero],![qZero,qOne,qZero,qZero],![qOne,qZero,qZero,qZero]]
def qHC (i j : Fin 4) := qSqrtHalf.mul ((qXZ i j).add (qYI i j).neg)

def singleSeedGen (x : ShortcutJet) (P : Fin 4 → Fin 4 → QComplex) (i j : Fin 4) :=
  jetScale x (P i j)
def doubleSeedGen (a b : ShortcutJet) (P Q : Fin 4 → Fin 4 → QComplex) (i j : Fin 4) :=
  jetAdd (jetScale a (P i j)) (jetScale b (Q i j).neg)
def doubleSeedSq (a b : ShortcutJet) : ShortcutJet := jetAdd (jetPower a 2) (jetPower b 2)

def jetExpCubic
    (q : ShortcutJet) (H : Fin 4 → Fin 4 → ShortcutJet) (i j : Fin 4) : ShortcutJet :=
  let even := if i=j then jetAdd (jetMonomial 0 qOne) (jetAdd (jetScale q (QComplex.ofRat (-1/2)))
      (jetScale (jetPower q 2) (QComplex.ofRat (1/24)))) else jetZero
  let odd := jetMul (jetAdd (jetMonomial 0 qOne) (jetScale q (QComplex.ofRat (-1/6)))) (H i j)
  jetAdd even (jetScale odd qI)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetFactor1 (i j : Fin 4) :
    diagonalJetMatrix1 i j = jetExpCubic (doubleSeedSq aJet bJet) (doubleSeedGen aJet bJet qXI qYI) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetFactor2 (i j : Fin 4) :
    diagonalJetMatrix2 i j = jetExpCubic (jetPower βJet 2) (singleSeedGen βJet qIX) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetFactor3 (i j : Fin 4) :
    diagonalJetMatrix3 i j = jetExpCubic (jetPower εJet 2) (singleSeedGen εJet qHC) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetFactor4 (i j : Fin 4) :
    diagonalJetMatrix4 i j = jetExpCubic (jetPower αJet 2) (singleSeedGen (jetNeg αJet) qIY) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetFactor5 (i j : Fin 4) :
    diagonalJetMatrix5 i j = jetExpCubic (jetPower δJet 2) (singleSeedGen (jetNeg δJet) qYZ) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetFactor6 (i j : Fin 4) :
    diagonalJetMatrix6 i j = jetExpCubic (jetPower αJet 2) (singleSeedGen αJet qIX) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetFactor7 (i j : Fin 4) :
    diagonalJetMatrix7 i j = jetExpCubic (doubleSeedSq cJet fJet) (doubleSeedGen cJet fJet qIX qIY) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetFactor8 (i j : Fin 4) :
    diagonalJetMatrix8 i j = jetExpCubic (jetPower κJet 2) (singleSeedGen κJet qXX) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end Vienna16

