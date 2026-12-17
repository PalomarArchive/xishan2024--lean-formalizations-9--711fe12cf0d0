module
public import Vienna16.DiagonalSeedFactors
@[expose] public section
namespace Vienna16

def diagonalZeta : QComplex := qSqrtHalf.add qSqrtHalf.imag
def diagonalCosJet := jetAdd (jetMonomial 0 qOne)
    (jetAdd (jetMonomial 4 (QComplex.ofRat (-1/2))) (jetMonomial 8 (QComplex.ofRat (1/24))))
def diagonalSinJet := jetAdd (jetMonomial 2 qOne)
    (jetMonomial 6 (QComplex.ofRat (-1/6)))
def diagonalSineJet := jetScale diagonalSinJet diagonalZeta
def diagonalPhaseJet :=
  jetAdd (jetMonomial 0 qOne)
    (jetAdd (jetMonomial 6 ((QComplex.ofRat (-1/8)).imag))
      (jetAdd (jetMonomial 7 ((QComplex.rad (-1/4)).imag))
        (jetMonomial 8 ((QComplex.ofRat (-1/4)).imag))))

def diagonalProductJet : Fin 4 → ShortcutJet :=
  ![jetMul diagonalCosJet diagonalCosJet, jetMul diagonalCosJet diagonalSineJet,
    jetMul diagonalSineJet diagonalCosJet, jetMul diagonalSineJet diagonalSineJet]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem diagonalJetMatchesRay (i : Fin 4) :
    diagonalJetState8 i = jetMul diagonalPhaseJet (diagonalProductJet i) := by
  fin_cases i <;> decide +kernel

end Vienna16

