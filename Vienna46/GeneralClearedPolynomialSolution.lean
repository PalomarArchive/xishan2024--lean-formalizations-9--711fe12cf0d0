module
public import Vienna46.MaximalBorderedMinor

@[expose] public section
namespace Vienna46
open scoped Matrix
open Polynomial
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

/-- A common-denominator witness for a consistent polynomial system
can be replaced by a polynomial solution with denominator of degree
at most the number of unknowns times the coefficient degree. -/
theorem polynomial_cleared_solution (T : Matrix I J K[X]) (d : ℕ)
    (hD : ∀ i j, (T i j).natDegree≤d)
    (f : I → K[X]) (w : J → K[X]) (q : K[X]) (hq : q≠0)
    (hw : T.mulVec w = q • f) :
    ∃ δ : K[X], δ≠0 ∧ δ.natDegree≤Fintype.card J*d ∧
      ∃ w', T.mulVec w'=δ • f := by
  classical
  obtain ⟨m,a,b,hm,hδ,hborder⟩ := exists_maximal_bordered_minor T
  let ea := minorComplEquiv a
  let eb := minorComplEquiv b
  let V := T.submatrix a b
  let U : Matrix (Fin m) {j : J // j∉Set.range b} K[X] := T.submatrix a Subtype.val
  let W : Matrix {i : I // i∉Set.range a} (Fin m) K[X] := T.submatrix Subtype.val b
  let Z : Matrix {i : I // i∉Set.range a} {j : J // j∉Set.range b} K[X] := T.submatrix Subtype.val Subtype.val
  have heq : Matrix.fromBlocks V U W Z = T.submatrix ea eb := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> rfl
  have hb : ∀ i : {i : I // i∉Set.range a}, ∀ j : {j : J // j∉Set.range b},
      (Matrix.fromBlocks V (Matrix.of fun l (_ : Unit) => U l j)
        (Matrix.of fun (_ : Unit) l => W i l) (Matrix.of fun (_ _ : Unit) => Z i j)).det=0 := by
    intro i j
    have H : Matrix.fromBlocks V (Matrix.of fun l (_ : Unit) => U l j)
        (Matrix.of fun (_ : Unit) l => W i l) (Matrix.of fun (_ _ : Unit) => Z i j) =
        T.submatrix (extendMinor a i.val i.property) (extendMinor b j.val j.property) := by
      apply Matrix.ext
      intro x y
      cases x <;> cases y <;> rfl
    rw [H]
    exact hborder i.val j.val i.property j.property
  have HF : Sum.elim (f ∘ a) (f ∘ (Subtype.val : {i : I // i∉Set.range a} → I)) = f ∘ ea := by
    funext i
    cases i <;> rfl
  have Hre (w : J → K[X]) :
      (Matrix.fromBlocks V U W Z).mulVec (w ∘ eb) = (T.mulVec w) ∘ ea := by
    have HE : (w ∘ (eb : _ → J)) ∘ (eb.symm : J → _) = w := by
      funext j
      change w (eb (eb.symm j)) = w j
      rw [Equiv.apply_symm_apply]
    rw [heq,Matrix.submatrix_mulVec_equiv,HE]
  have HW : (Matrix.fromBlocks V U W Z).mulVec (w ∘ eb) = q •
      Sum.elim (f ∘ a) (f ∘ (Subtype.val : {i : I // i∉Set.range a} → I)) := by
    rw [Hre,hw,HF]
    rfl
  obtain ⟨δ,hδ',hdeg,z,hz⟩ := polynomial_cleared_solution_from_pivot V U W Z d hδ
    (fun i j=>hD (a i) (b j)) hb _ _ _ q hq HW
  let w' := z ∘ eb.symm
  have HZ : w' ∘ eb = z := by funext i; simp [w']
  rw [HF,← HZ,Hre] at hz
  refine ⟨δ,hδ',hdeg.trans (Nat.mul_le_mul_right _ (by simpa using hm)),w',?_⟩
  funext i
  have HH := congrFun hz (ea.symm i)
  simpa using HH

#print axioms Vienna46.polynomial_cleared_solution
end Vienna46

