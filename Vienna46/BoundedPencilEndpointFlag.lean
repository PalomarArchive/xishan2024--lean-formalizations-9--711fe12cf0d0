module
public import Vienna46.BoundedAdaptedEndpointPattern
public import Vienna46.BernsteinEndpointPolynomial

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
open Polynomial
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem matrixPolyTaylor_pencil (E : I → Matrix J J ℂ) (w : I → ℝ[X]) (n : ℕ) :
    matrixPolyTaylor (polynomialHermitianPencil E w) n = hermitianPencil E (fun i=>(w i).coeff n) := by
  ext x y
  simp only [matrixPolyTaylor,polynomialHermitianPencil,hermitianPencil,Matrix.of_apply,Matrix.sum_apply,
    finsetSum_coeff,coeff_C_mul,coeff_map,Matrix.smul_apply,Complex.real_smul]
  exact Finset.sum_congr rfl (fun i _=>by rw [mul_comm]; rfl)

omit [DecidableEq J] in
theorem hermitianPencil_congr (E : I → Matrix J J ℂ) (U : Matrix J J ℂ) (v : I → ℝ) :
    hermitianPencil (fun i=>Uᴴ*E i*U) v = Uᴴ*hermitianPencil E v*U := by
  simp only [hermitianPencil,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem boundedPolynomialPencil_endpoint_flag (E : I → Matrix J J ℂ)
    (T : Matrix A I ℝ[X]) (D L : ℕ) (hT : ∀ a x, (T a x).natDegree≤L)
    (w : I → ℝ[X]) (hw : T *ᵥ w=0) (U V : Matrix J J ℂ) (d : J → ℕ)
    (hF : bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E w)) D U V d)
    (h0 : ∃ x, d x=0) :
    ∃ (w' : I → ℝ[X]) (d' : J → ℕ), T *ᵥ w'=0 ∧
      (∀ x, (w' x).eval 0=(w x).eval 0) ∧
      bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E w'))
        (Fintype.card J*(1+Fintype.card I*L)) U V d' := by
  classical
  let E' (i : I) := Uᴴ*E i*U
  have hh (w : I → ℝ[X]) (n : ℕ) : matrixPolyTaylor (polynomialHermitianPencil E' w) n =
      Uᴴ * matrixPolyTaylor (polynomialHermitianPencil E w) n * U := by
    rw [matrixPolyTaylor_pencil,matrixPolyTaylor_pencil]
    exact hermitianPencil_congr E U _
  have hfun (w : I → ℝ[X]) : matrixPolyTaylor (polynomialHermitianPencil E' w) =
      (fun n=>Uᴴ * matrixPolyTaylor (polynomialHermitianPencil E w) n * U) := funext (hh w)
  have hp : adaptedEndpointPattern (polynomialHermitianPencil E' w) d := by
    refine ⟨fun x y=>X_pow_dvd_iff.2 (fun n hn=>?_ ),?_⟩
    · have H := congrFun (congrFun (hh w n) x) y
      exact H.trans (hF.2.2.1 n x y hn)
    · simpa only [hfun] using hF.2.2.2
  obtain ⟨w',d',hw',hEq,hpat,_,hd'⟩ := boundedAdaptedEndpointPattern E' T w L hT hw d hp h0
  refine ⟨w',d',hw',hEq,hF.1,hd',?_,?_⟩
  · intro n x y hn
    have H := congrFun (congrFun (hh w' n) x) y
    exact H.symm.trans (X_pow_dvd_iff.1 (hpat.1 x y) _ hn)
  · rw [← hfun w']
    exact hpat.2

#print axioms Vienna46.boundedPolynomialPencil_endpoint_flag

omit [DecidableEq J] [Fintype J] in
theorem matrixPolyFlip_pencil (E : I → Matrix J J ℂ) (w : I → ℝ[X]) :
    matrixPolyFlip (polynomialHermitianPencil E w) =
      polynomialHermitianPencil E (fun i=>(w i).comp (1-X)) := by
  apply Matrix.ext
  intro x y
  simp [matrixPolyFlip,polynomialHermitianPencil,Polynomial.sum_comp,mul_comp,map_comp]

omit [DecidableEq J] [Fintype J] [Fintype A] in
theorem polynomialKernel_flip (T : Matrix A I ℝ[X]) (w : I → ℝ[X])
    (hw : T *ᵥ w=0) :
    (T.map (fun p=>p.comp (1-X))) *ᵥ (fun i=>(w i).comp (1-X))=0 := by
  funext a
  have H := congrArg (compRingHom (1-X : ℝ[X])) (congrFun hw a)
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,← mul_comp,← Polynomial.sum_comp]
  change (∑ i, T a i * w i).comp (1-X)=(0:ℝ[X]).comp (1-X) at H
  simpa only [Pi.zero_apply,zero_comp] using H

omit [DecidableEq J] [Fintype J] in
theorem polynomial_inward_reflection_involution (p : ℝ[X]) :
    (p.comp (1-X)).comp (1-X)=p := by
  rw [comp_assoc,sub_comp,one_comp,X_comp,sub_sub_cancel,comp_X]

/-- The same finite jet cap applies in the inward coordinate at the
right endpoint, with the original kernel and its value at one preserved. -/
theorem boundedPolynomialPencil_right_endpoint_flag (E : I → Matrix J J ℂ)
    (T : Matrix A I ℝ[X]) (D L : ℕ) (hT : ∀ a x, (T a x).natDegree≤L)
    (w : I → ℝ[X]) (hw : T *ᵥ w=0) (U V : Matrix J J ℂ) (d : J → ℕ)
    (hF : bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E w))) D U V d)
    (h0 : ∃ x, d x=0) :
    ∃ (w' : I → ℝ[X]) (d' : J → ℕ), T *ᵥ w'=0 ∧
      (∀ x, (w' x).eval 1=(w x).eval 1) ∧
      bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E w')))
        (Fintype.card J*(1+Fintype.card I*L)) U V d' := by
  classical
  let T' := T.map (fun p=>p.comp (1-X))
  let v (x : I) := (w x).comp (1-X)
  have hDeg (a : A) (x : I) : (T' a x).natDegree≤L := by
    have h1 : (1-X : ℝ[X]).natDegree≤1 := by
      exact (natDegree_sub_le (p:=1) (q:=X)).trans (by simp)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (hT a x) h1).trans_eq (mul_one _))
  have hv : T' *ᵥ v=0 := polynomialKernel_flip T w hw
  rw [matrixPolyFlip_pencil] at hF
  obtain ⟨v',d',hv',hev,hflag⟩ := boundedPolynomialPencil_endpoint_flag E T' D L hDeg v hv U V d hF h0
  let w' (x : I) := (v' x).comp (1-X)
  have hT' : T'.map (fun p=>p.comp (1-X))=T := by
    apply Matrix.ext
    intro a x
    exact polynomial_inward_reflection_involution _
  have hw' := polynomialKernel_flip T' v' hv'
  rw [hT'] at hw'
  refine ⟨w',d',hw',?_,?_⟩
  · intro x
    have hx := hev x
    simp [v,eval_comp] at hx
    simpa [w',eval_comp] using hx
  · rw [matrixPolyFlip_pencil]
    simpa only [w',polynomial_inward_reflection_involution] using hflag

#print axioms Vienna46.boundedPolynomialPencil_right_endpoint_flag

end Vienna46

