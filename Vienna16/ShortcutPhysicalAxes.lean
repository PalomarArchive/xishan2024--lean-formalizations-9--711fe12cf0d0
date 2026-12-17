module
public import Vienna16.ExactCubicCost
public import Vienna16.DiagonalSeedFactors
@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix

def shortBit (i : Fin 4) : Bits 2 := ![decide (2 ≤ i.val), decide (i.val % 2 = 1)]

theorem shortBit_inj : Function.Injective shortBit := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | exact False.elim (by
        have hi := congrFun h (0 : Fin 2)
        have hj := congrFun h (1 : Fin 2)
        simp [shortBit] at hi hj)

def shortBitEquiv : Fin 4 ≃ Bits 2 where
  toFun := shortBit
  invFun b := if b 0 then if b 1 then 3 else 2 else if b 1 then 1 else 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by
    intro b
    funext i
    fin_cases i <;> cases h0 : b 0 <;> cases h1 : b 1 <;> simp [shortBit,h0,h1]

def sXI : PauliWord 2 := ![Axis.x,Axis.id]
def sYI : PauliWord 2 := ![Axis.y,Axis.id]
def sIX : PauliWord 2 := ![Axis.id,Axis.x]
def sIY : PauliWord 2 := ![Axis.id,Axis.y]
def sXZ : PauliWord 2 := ![Axis.x,Axis.z]
def sYZ : PauliWord 2 := ![Axis.y,Axis.z]
def sXX : PauliWord 2 := ![Axis.x,Axis.x]

set_option maxHeartbeats 650000 in
theorem diagonalAxes_anticommute (P Q : PauliWord 2)
    (h : (P=sXI ∧ Q=sYI) ∨ (P=sIX ∧ Q=sIY) ∨ (P=sXZ ∧ Q=sYI)) :
    pauliGenerator P*pauliGenerator Q + pauliGenerator Q*pauliGenerator P = 0 := by
  have hsum (f : Bits 2 → ℂ) : (∑ b, f b) = ∑ i : Fin 4, f (shortBit i) := by
    exact Fintype.sum_equiv shortBitEquiv.symm f _ (fun x => congrArg f (shortBitEquiv.apply_symm_apply x).symm)
  apply Matrix.ext
  intro x y
  obtain ⟨u, rfl⟩ := shortBitEquiv.surjective x
  obtain ⟨v, rfl⟩ := shortBitEquiv.surjective y
  simp only [shortBitEquiv]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    fin_cases u <;> fin_cases v <;>
    norm_num [Matrix.mul_apply,pauliGenerator,pauliMatrix,hsum,Fin.sum_univ_four,Fin.prod_univ_two,
      Axis.entry,Axis.flip,Axis.phase, shortBit,sXI,sYI,sIX,sIY,sXZ,Complex.I_mul_I]

theorem xi_entry_shortBit (i j : Fin 4) :
    pauliMatrix sXI (shortBit i) (shortBit j) = (qXI i j).eval := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Fin.prod_univ_two, Axis.entry, Axis.flip, Axis.phase,
      shortBit, sXI, qXI, qZero, qOne, qI, QComplex.eval_imag, QComplex.eval_neg, QComplex.eval_ofRat]

theorem yi_entry_shortBit (i j : Fin 4) :
    pauliMatrix sYI (shortBit i) (shortBit j) = (qYI i j).eval := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Fin.prod_univ_two, Axis.entry, Axis.flip, Axis.phase,
      shortBit, sYI, qYI, qZero, qOne, qI, QComplex.eval_imag, QComplex.eval_neg, QComplex.eval_ofRat]

theorem ix_entry_shortBit (i j : Fin 4) :
    pauliMatrix sIX (shortBit i) (shortBit j) = (qIX i j).eval := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Fin.prod_univ_two, Axis.entry, Axis.flip, Axis.phase,
      shortBit, sIX, qIX, qZero, qOne, qI, QComplex.eval_imag, QComplex.eval_neg, QComplex.eval_ofRat]

theorem iy_entry_shortBit (i j : Fin 4) :
    pauliMatrix sIY (shortBit i) (shortBit j) = (qIY i j).eval := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Fin.prod_univ_two, Axis.entry, Axis.flip, Axis.phase,
      shortBit, sIY, qIY, qZero, qOne, qI, QComplex.eval_imag, QComplex.eval_neg, QComplex.eval_ofRat]

theorem xz_entry_shortBit (i j : Fin 4) :
    pauliMatrix sXZ (shortBit i) (shortBit j) = (qXZ i j).eval := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Fin.prod_univ_two, Axis.entry, Axis.flip, Axis.phase,
      shortBit, sXZ, qXZ, qZero, qOne, qI, QComplex.eval_imag, QComplex.eval_neg, QComplex.eval_ofRat]

theorem yz_entry_shortBit (i j : Fin 4) :
    pauliMatrix sYZ (shortBit i) (shortBit j) = (qYZ i j).eval := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Fin.prod_univ_two, Axis.entry, Axis.flip, Axis.phase,
      shortBit, sYZ, qYZ, qZero, qOne, qI, QComplex.eval_imag, QComplex.eval_neg, QComplex.eval_ofRat]

theorem xx_entry_shortBit (i j : Fin 4) :
    pauliMatrix sXX (shortBit i) (shortBit j) = (qXX i j).eval := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Fin.prod_univ_two, Axis.entry, Axis.flip, Axis.phase,
      shortBit, sXX, qXX, qZero, qOne, qI, QComplex.eval_imag, QComplex.eval_neg, QComplex.eval_ofRat]

end Vienna16

