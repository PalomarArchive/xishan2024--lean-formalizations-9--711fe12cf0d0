module
public import Vienna16.ShortcutJets
@[expose] public section
namespace Vienna16
def jetMatVec (M : Fin 4 → Fin 4 → ShortcutJet) (u : Fin 4 → ShortcutJet) (i : Fin 4) : ShortcutJet :=
  jetAdd (jetAdd (jetMul (M i 0) (u 0)) (jetMul (M i 1) (u 1)))
    (jetAdd (jetMul (M i 2) (u 2)) (jetMul (M i 3) (u 3)))
def diagonalJetState0 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero, jetZero]

def diagonalJetMatrix1 : Fin 4 → Fin 4 → ShortcutJet := ![
  ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-23/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 2 => ⟨⟨0,(-1/4)⟩,⟨0,(1/4)⟩⟩
    | 4 => ⟨⟨0,(1/4)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,(1/96)⟩,⟨0,(-1/96)⟩⟩
    | 8 => ⟨⟨0,(-1/4)⟩,⟨0,(-7/32)⟩⟩
    | _ => QComplex.ofRat 0), jetZero],
  ![jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-23/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 2 => ⟨⟨0,(-1/4)⟩,⟨0,(1/4)⟩⟩
    | 4 => ⟨⟨0,(1/4)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,(1/96)⟩,⟨0,(-1/96)⟩⟩
    | 8 => ⟨⟨0,(-1/4)⟩,⟨0,(-7/32)⟩⟩
    | _ => QComplex.ofRat 0)],
  ![jetOf (fun
    | 2 => ⟨⟨0,(1/4)⟩,⟨0,(1/4)⟩⟩
    | 4 => ⟨⟨0,(-1/4)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,(-1/96)⟩,⟨0,(-1/96)⟩⟩
    | 8 => ⟨⟨0,(1/4)⟩,⟨0,(-7/32)⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-23/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero],
  ![jetZero, jetOf (fun
    | 2 => ⟨⟨0,(1/4)⟩,⟨0,(1/4)⟩⟩
    | 4 => ⟨⟨0,(-1/4)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,(-1/96)⟩,⟨0,(-1/96)⟩⟩
    | 8 => ⟨⟨0,(1/4)⟩,⟨0,(-7/32)⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-23/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)]]

def diagonalJetState1 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-23/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 2 => ⟨⟨0,(1/4)⟩,⟨0,(1/4)⟩⟩
    | 4 => ⟨⟨0,(-1/4)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,(-1/96)⟩,⟨0,(-1/96)⟩⟩
    | 8 => ⟨⟨0,(1/4)⟩,⟨0,(-7/32)⟩⟩
    | _ => QComplex.ofRat 0), jetZero]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem diagonalJetStep1 (i : Fin 4) :
    jetMatVec diagonalJetMatrix1 diagonalJetState0 i = diagonalJetState1 i := by
  revert i
  decide +kernel

def diagonalJetMatrix2 : Fin 4 → Fin 4 → ShortcutJet := ![
  ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero],
  ![jetOf (fun
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero],
  ![jetZero, jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | _ => QComplex.ofRat 0)],
  ![jetZero, jetZero, jetOf (fun
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)]]

def diagonalJetState2 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-23/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨(-1/16),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/4)⟩,⟨0,(1/4)⟩⟩
    | 4 => ⟨⟨0,(-1/4)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,(-1/96)⟩,⟨0,(-1/96)⟩⟩
    | 8 => ⟨⟨0,(1/4)⟩,⟨0,(-7/32)⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 7 => ⟨⟨0,(-1/8)⟩,⟨0,(1/8)⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨0,(-1/8)⟩⟩
    | _ => QComplex.ofRat 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem diagonalJetStep2 (i : Fin 4) :
    jetMatVec diagonalJetMatrix2 diagonalJetState1 i = diagonalJetState2 i := by
  revert i
  decide +kernel

def diagonalJetMatrix3 : Fin 4 → Fin 4 → ShortcutJet := ![
  ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(1/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 2 => ⟨⟨0,(-1/4)⟩,⟨0,(1/4)⟩⟩
    | 6 => ⟨⟨0,(1/96)⟩,⟨0,(-1/96)⟩⟩
    | _ => QComplex.ofRat 0), jetZero],
  ![jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(1/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 2 => ⟨⟨0,(-1/4)⟩,⟨0,(-1/4)⟩⟩
    | 6 => ⟨⟨0,(1/96)⟩,⟨0,(1/96)⟩⟩
    | _ => QComplex.ofRat 0)],
  ![jetOf (fun
    | 2 => ⟨⟨0,(1/4)⟩,⟨0,(1/4)⟩⟩
    | 6 => ⟨⟨0,(-1/96)⟩,⟨0,(-1/96)⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(1/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero],
  ![jetZero, jetOf (fun
    | 2 => ⟨⟨0,(1/4)⟩,⟨0,(-1/4)⟩⟩
    | 6 => ⟨⟨0,(-1/96)⟩,⟨0,(1/96)⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(1/384),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)]]

def diagonalJetState3 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(1/4),0⟩,⟨(-1/8),0⟩⟩
    | 8 => ⟨⟨(-1/48),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 9 => ⟨⟨(1/8),0⟩,⟨(-1/8),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 4 => ⟨⟨0,(-1/4)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,(-1/12)⟩,⟨0,(-1/12)⟩⟩
    | 8 => ⟨⟨0,(5/16)⟩,⟨0,(-3/16)⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 7 => ⟨⟨0,0⟩,⟨0,(1/4)⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨0,(-1/8)⟩⟩
    | _ => QComplex.ofRat 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem diagonalJetStep3 (i : Fin 4) :
    jetMatVec diagonalJetMatrix3 diagonalJetState2 i = diagonalJetState3 i := by
  revert i
  decide +kernel

def diagonalJetMatrix4 : Fin 4 → Fin 4 → ShortcutJet := ![
  ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 3 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨(1/48),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero],
  ![jetOf (fun
    | 3 => ⟨⟨(1/2),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨(-1/48),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero],
  ![jetZero, jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 3 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨(1/48),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)],
  ![jetZero, jetZero, jetOf (fun
    | 3 => ⟨⟨(1/2),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨(-1/48),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)]]

def diagonalJetState4 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(1/8),0⟩,⟨(-1/8),0⟩⟩
    | 8 => ⟨⟨(-1/48),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 3 => ⟨⟨(1/2),0⟩,⟨0,0⟩⟩
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 7 => ⟨⟨(-1/4),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨(11/48),0⟩,⟨(-3/16),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 4 => ⟨⟨0,(-1/4)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,(-1/12)⟩,⟨0,(-1/12)⟩⟩
    | 8 => ⟨⟨0,(1/4)⟩,⟨0,(-1/4)⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 5 => ⟨⟨0,(1/4)⟩,⟨0,(1/4)⟩⟩
    | 7 => ⟨⟨0,(-1/8)⟩,⟨0,(1/4)⟩⟩
    | 9 => ⟨⟨0,(-1/24)⟩,⟨0,(-1/6)⟩⟩
    | _ => QComplex.ofRat 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem diagonalJetStep4 (i : Fin 4) :
    jetMatVec diagonalJetMatrix4 diagonalJetState3 i = diagonalJetState4 i := by
  revert i
  decide +kernel

def diagonalJetMatrix5 : Fin 4 → Fin 4 → ShortcutJet := ![
  ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-1/16),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 4 => ⟨⟨0,(-1/4)⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero],
  ![jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-1/16),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 4 => ⟨⟨0,(1/4)⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)],
  ![jetOf (fun
    | 4 => ⟨⟨0,(1/4)⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-1/16),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero],
  ![jetZero, jetOf (fun
    | 4 => ⟨⟨0,(-1/4)⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-1/16),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)]]

def diagonalJetState5 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨(-3/8),0⟩⟩
    | 8 => ⟨⟨(1/24),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 3 => ⟨⟨(1/2),0⟩,⟨0,0⟩⟩
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 7 => ⟨⟨(-1/4),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨(17/48),0⟩,⟨(-1/16),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 6 => ⟨⟨0,(-1/12)⟩,⟨0,(-1/12)⟩⟩
    | 8 => ⟨⟨0,(1/8)⟩,⟨0,(-1/4)⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 5 => ⟨⟨0,(1/4)⟩,⟨0,(1/4)⟩⟩
    | 7 => ⟨⟨0,(-1/4)⟩,⟨0,(1/4)⟩⟩
    | 9 => ⟨⟨0,(-1/24)⟩,⟨0,(-7/24)⟩⟩
    | _ => QComplex.ofRat 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem diagonalJetStep5 (i : Fin 4) :
    jetMatVec diagonalJetMatrix5 diagonalJetState4 i = diagonalJetState5 i := by
  revert i
  decide +kernel

def diagonalJetMatrix6 : Fin 4 → Fin 4 → ShortcutJet := ![
  ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 3 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨(-1/48),0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero],
  ![jetOf (fun
    | 3 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨(-1/48),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero],
  ![jetZero, jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 3 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨(-1/48),0⟩⟩
    | _ => QComplex.ofRat 0)],
  ![jetZero, jetZero, jetOf (fun
    | 3 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨(-1/48),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/8),0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)]]

def diagonalJetState6 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/4),0⟩,⟨(-1/8),0⟩⟩
    | 8 => ⟨⟨(-5/24),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 3 => ⟨⟨(1/2),0⟩,⟨(1/2),0⟩⟩
    | 5 => ⟨⟨0,0⟩,⟨(1/2),0⟩⟩
    | 7 => ⟨⟨(-1/4),0⟩,⟨(-1/4),0⟩⟩
    | 9 => ⟨⟨(23/48),0⟩,⟨(-7/48),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 6 => ⟨⟨0,(-1/12)⟩,⟨0,(-1/12)⟩⟩
    | 8 => ⟨⟨0,(-1/16)⟩,⟨0,(-3/16)⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 5 => ⟨⟨0,0⟩,⟨0,(1/2)⟩⟩
    | 7 => ⟨⟨0,(-1/4)⟩,⟨0,(1/4)⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨0,(-1/3)⟩⟩
    | _ => QComplex.ofRat 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem diagonalJetStep6 (i : Fin 4) :
    jetMatVec diagonalJetMatrix6 diagonalJetState5 i = diagonalJetState6 i := by
  revert i
  decide +kernel

def diagonalJetMatrix7 : Fin 4 → Fin 4 → ShortcutJet := ![
  ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 5 => ⟨⟨0,(1/2)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/4),0⟩,⟨0,0⟩⟩
    | 7 => ⟨⟨0,(1/4)⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-5/24),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨0,(-1/12)⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(-1/2)⟩,⟨0,(1/2)⟩⟩
    | 3 => ⟨⟨(1/2),0⟩,⟨(-1/2),0⟩⟩
    | 5 => ⟨⟨0,0⟩,⟨(-1/2),0⟩⟩
    | 6 => ⟨⟨0,(1/12)⟩,⟨0,(-1/12)⟩⟩
    | 7 => ⟨⟨(-1/4),0⟩,⟨(1/4),0⟩⟩
    | 8 => ⟨⟨0,(1/8)⟩,⟨0,(-1/8)⟩⟩
    | 9 => ⟨⟨(1/6),0⟩,⟨(-1/6),0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero],
  ![jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 3 => ⟨⟨(-1/2),0⟩,⟨(-1/2),0⟩⟩
    | 5 => ⟨⟨0,0⟩,⟨(-1/2),0⟩⟩
    | 6 => ⟨⟨0,(-1/12)⟩,⟨0,(-1/12)⟩⟩
    | 7 => ⟨⟨(1/4),0⟩,⟨(1/4),0⟩⟩
    | 8 => ⟨⟨0,(-1/8)⟩,⟨0,(-1/8)⟩⟩
    | 9 => ⟨⟨(-1/6),0⟩,⟨(-1/6),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 5 => ⟨⟨0,(1/2)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/4),0⟩,⟨0,0⟩⟩
    | 7 => ⟨⟨0,(1/4)⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-5/24),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨0,(-1/12)⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero],
  ![jetZero, jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 5 => ⟨⟨0,(1/2)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/4),0⟩,⟨0,0⟩⟩
    | 7 => ⟨⟨0,(1/4)⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-5/24),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨0,(-1/12)⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(-1/2)⟩,⟨0,(1/2)⟩⟩
    | 3 => ⟨⟨(1/2),0⟩,⟨(-1/2),0⟩⟩
    | 5 => ⟨⟨0,0⟩,⟨(-1/2),0⟩⟩
    | 6 => ⟨⟨0,(1/12)⟩,⟨0,(-1/12)⟩⟩
    | 7 => ⟨⟨(-1/4),0⟩,⟨(1/4),0⟩⟩
    | 8 => ⟨⟨0,(1/8)⟩,⟨0,(-1/8)⟩⟩
    | 9 => ⟨⟨(1/6),0⟩,⟨(-1/6),0⟩⟩
    | _ => QComplex.ofRat 0)],
  ![jetZero, jetZero, jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 3 => ⟨⟨(-1/2),0⟩,⟨(-1/2),0⟩⟩
    | 5 => ⟨⟨0,0⟩,⟨(-1/2),0⟩⟩
    | 6 => ⟨⟨0,(-1/12)⟩,⟨0,(-1/12)⟩⟩
    | 7 => ⟨⟨(1/4),0⟩,⟨(1/4),0⟩⟩
    | 8 => ⟨⟨0,(-1/8)⟩,⟨0,(-1/8)⟩⟩
    | 9 => ⟨⟨(-1/6),0⟩,⟨(-1/6),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1/2),0⟩,⟨0,0⟩⟩
    | 5 => ⟨⟨0,(1/2)⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨(-1/4),0⟩,⟨0,0⟩⟩
    | 7 => ⟨⟨0,(1/4)⟩,⟨0,0⟩⟩
    | 8 => ⟨⟨(-5/24),0⟩,⟨0,0⟩⟩
    | 9 => ⟨⟨0,(-1/12)⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)]]

def diagonalJetState7 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,0⟩,⟨(-1/8),0⟩⟩
    | 7 => ⟨⟨0,0⟩,⟨0,(-1/4)⟩⟩
    | 8 => ⟨⟨(1/3),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 6 => ⟨⟨0,(-1/3)⟩,⟨0,(-1/3)⟩⟩
    | 8 => ⟨⟨0,(1/16)⟩,⟨0,(-1/16)⟩⟩
    | 9 => ⟨⟨(1/4),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 6 => ⟨⟨0,(-1/3)⟩,⟨0,(-1/3)⟩⟩
    | 8 => ⟨⟨0,(1/16)⟩,⟨0,(-1/16)⟩⟩
    | 9 => ⟨⟨(1/4),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 4 => ⟨⟨0,0⟩,⟨1,0⟩⟩
    | 8 => ⟨⟨0,0⟩,⟨(-1/3),0⟩⟩
    | 9 => ⟨⟨0,0⟩,⟨0,(-1/4)⟩⟩
    | _ => QComplex.ofRat 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem diagonalJetStep7 (i : Fin 4) :
    jetMatVec diagonalJetMatrix7 diagonalJetState6 i = diagonalJetState7 i := by
  revert i
  decide +kernel

def diagonalJetMatrix8 : Fin 4 → Fin 4 → ShortcutJet := ![
  ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero, jetOf (fun
    | 9 => ⟨⟨0,0⟩,⟨0,(1/4)⟩⟩
    | _ => QComplex.ofRat 0)],
  ![jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 9 => ⟨⟨0,0⟩,⟨0,(1/4)⟩⟩
    | _ => QComplex.ofRat 0), jetZero],
  ![jetZero, jetOf (fun
    | 9 => ⟨⟨0,0⟩,⟨0,(1/4)⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0), jetZero],
  ![jetOf (fun
    | 9 => ⟨⟨0,0⟩,⟨0,(1/4)⟩⟩
    | _ => QComplex.ofRat 0), jetZero, jetZero, jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | _ => QComplex.ofRat 0)]]

def diagonalJetState8 : Fin 4 → ShortcutJet := ![jetOf (fun
    | 0 => ⟨⟨1,0⟩,⟨0,0⟩⟩
    | 4 => ⟨⟨(-1),0⟩,⟨0,0⟩⟩
    | 6 => ⟨⟨0,0⟩,⟨(-1/8),0⟩⟩
    | 7 => ⟨⟨0,0⟩,⟨0,(-1/4)⟩⟩
    | 8 => ⟨⟨(1/3),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 6 => ⟨⟨0,(-1/3)⟩,⟨0,(-1/3)⟩⟩
    | 8 => ⟨⟨0,(1/16)⟩,⟨0,(-1/16)⟩⟩
    | 9 => ⟨⟨(1/4),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 2 => ⟨⟨0,(1/2)⟩,⟨0,(1/2)⟩⟩
    | 6 => ⟨⟨0,(-1/3)⟩,⟨0,(-1/3)⟩⟩
    | 8 => ⟨⟨0,(1/16)⟩,⟨0,(-1/16)⟩⟩
    | 9 => ⟨⟨(1/4),0⟩,⟨(-1/4),0⟩⟩
    | _ => QComplex.ofRat 0), jetOf (fun
    | 4 => ⟨⟨0,0⟩,⟨1,0⟩⟩
    | 8 => ⟨⟨0,0⟩,⟨(-1/3),0⟩⟩
    | _ => QComplex.ofRat 0)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem diagonalJetStep8 (i : Fin 4) :
    jetMatVec diagonalJetMatrix8 diagonalJetState7 i = diagonalJetState8 i := by
  revert i
  decide +kernel

end Vienna16


