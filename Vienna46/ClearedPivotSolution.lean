module
public import Vienna46.BorderedPivot

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
open Polynomial
variable {K P A B : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype A]

theorem bordered_minors_schur (V : Matrix P P K[X]) (U : Matrix P A K[X])
    (W : Matrix B P K[X]) (Z : Matrix B A K[X]) (hδ : V.det≠0)
    (hb : ∀ i : B, ∀ j : A,
      (Matrix.fromBlocks V (Matrix.of fun l (_ : Unit) => U l j)
        (Matrix.of fun (_ : Unit) l => W i l) (Matrix.of fun (_ _ : Unit) => Z i j)).det=0) :
    V.det • Z=W*V.adjugate*U := by
  classical
  apply Matrix.ext
  intro i j
  have H := bordered_det_formula V (Matrix.of fun l (_ : Unit) => U l j)
    (Matrix.of fun (_ : Unit) l => W i l) (Matrix.of fun (_ _ : Unit) => Z i j) hδ
  rw [hb i j, Matrix.sub_apply,eq_comm,sub_eq_zero] at H
  simpa [Matrix.mul_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul] using H

/-- Clear denominators in an inhomogeneous polynomial block system
without multiplying by a factor of degree larger than the pivot bound.
The supplied rational witness is presented by its common denominator. -/
theorem polynomial_cleared_solution_from_pivot (V : Matrix P P K[X]) (U : Matrix P A K[X])
    (W : Matrix B P K[X]) (Z : Matrix B A K[X]) (d : ℕ) (hδ : V.det≠0)
    (hV : ∀ i j, (V i j).natDegree≤d)
    (hb : ∀ i : B, ∀ j : A,
      (Matrix.fromBlocks V (Matrix.of fun l (_ : Unit) => U l j)
        (Matrix.of fun (_ : Unit) l => W i l) (Matrix.of fun (_ _ : Unit) => Z i j)).det=0)
    (f : P → K[X]) (g : B → K[X]) (w : P ⊕ A → K[X]) (q : K[X]) (hq : q≠0)
    (hw : (Matrix.fromBlocks V U W Z).mulVec w = q • Sum.elim f g) :
    ∃ δ : K[X], δ ≠ 0 ∧ δ.natDegree≤Fintype.card P*d ∧
      ∃ w', (Matrix.fromBlocks V U W Z).mulVec w' = δ • Sum.elim f g := by
  classical
  let δ := V.det
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  have hp : V.mulVec x+U.mulVec y=q • f := by
    funext i
    simpa [x,y,Matrix.fromBlocks_mulVec] using congrFun hw (Sum.inl i)
  have hq' : W.mulVec x+Z.mulVec y=q • g := by
    funext i
    simpa [x,y,Matrix.fromBlocks_mulVec] using congrFun hw (Sum.inr i)
  have Hcomp : δ • g = (W * V.adjugate).mulVec f := by
    have H := congrArg (fun z => δ • z) hq'
    have HH := congrArg (W*V.adjugate).mulVec hp
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      Matrix.mul_assoc W,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mulVec,
      Matrix.mulVec_smul,← bordered_minors_schur V U W Z hδ hb,Matrix.smul_mulVec] at HH
    change δ • W.mulVec x + δ • Z.mulVec y = q • (W*V.adjugate).mulVec f at HH
    rw [smul_add,HH,smul_comm δ q] at H
    funext i
    have H' := congrFun H i
    change q * ((W*V.adjugate).mulVec f i) = q * (δ*g i) at H'
    exact (mul_left_cancel₀ hq H').symm
  refine ⟨δ,hδ,polynomial_det_natDegree_le V d hV,
    Sum.elim (V.adjugate.mulVec f) 0,?_⟩
  rw [Matrix.fromBlocks_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr,Matrix.mulVec_zero,
    Matrix.mulVec_zero,add_zero,add_zero,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,← Hcomp]
  funext i
  cases i <;> rfl

#print axioms Vienna46.polynomial_cleared_solution_from_pivot
end Vienna46

