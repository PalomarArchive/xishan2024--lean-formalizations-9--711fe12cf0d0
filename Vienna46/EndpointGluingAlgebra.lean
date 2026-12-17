module
public import Vienna46.HermitianPolynomialPencil
public import Vienna46.NormalizedKernelSpliceUniform

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial Filter Topology
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

theorem posDef_of_pos_weighted_sum (F : A → Matrix J J ℂ) (p : A → ℝ)
    (hp : ∀ a, 0≤p a) (hF : ∀ a, 0<p a → (F a).PosDef) (h : ∃ a, 0<p a) :
    (∑ a, p a • F a).PosDef := by
  classical
  obtain ⟨a,ha⟩ := h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),add_comm]
  apply ((hF a ha).smul ha).add_posSemidef
  apply Matrix.posSemidef_sum
  intro b _
  by_cases h : p b=0
  · simpa [h] using (Matrix.PosSemidef.zero : (0 : Matrix J J ℂ).PosSemidef)
  · exact ((hF b (lt_of_le_of_ne (hp b) (Ne.symm h))).smul (lt_of_le_of_ne (hp b) (Ne.symm h))).posSemidef

theorem hermitianPencil_congruence (E : I → Matrix J J ℂ) (x : I → ℝ) (U : Matrix J J ℂ) :
    Uᴴ*hermitianPencil E x*U = hermitianPencil (fun i=>Uᴴ*E i*U) x := by
  simp [hermitianPencil,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]

omit [Fintype J] [Fintype A] in
theorem polynomialHermitianPencil_jet (E : I → Matrix J J ℂ) (v w : I → ℝ[X]) (p : ℝ[X])
    (s : ℝ) (n : ℕ) (h : ∀ i, endpointJetModulus s n ∣ v i-p*w i) (j j' : J) :
    (X-C (s:ℂ))^n ∣ polynomialHermitianPencil E v j j' -
      p.map Complex.ofRealHom*polynomialHermitianPencil E w j j' := by
  classical
  simp only [polynomialHermitianPencil,Matrix.of_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have H := map_dvd (Polynomial.mapRingHom Complex.ofRealHom) (h i)
  change Polynomial.map Complex.ofRealHom (endpointJetModulus s n) ∣ Polynomial.map Complex.ofRealHom (v i-p*w i) at H
  simp only [endpointJetModulus,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,Polynomial.map_mul] at H
  have HH : C (E i j j')*((v i).map Complex.ofRealHom) -
      (p.map Complex.ofRealHom)*(C (E i j j')*((w i).map Complex.ofRealHom)) =
      (((v i).map Complex.ofRealHom)-p.map Complex.ofRealHom*(w i).map Complex.ofRealHom)*C (E i j j') := by ring
  rw [HH]
  exact H.mul_right _

omit [Fintype J] [Fintype A] in
theorem polynomialHermitianPencil_flip (E : I → Matrix J J ℂ) (v : I → ℝ[X]) :
    matrixPolyFlip (polynomialHermitianPencil E v) =
      polynomialHermitianPencil E (fun i => (v i).comp (1-X)) := by
  ext j j'
  simp [matrixPolyFlip,polynomialHermitianPencil,Polynomial.sum_comp,mul_comp,C_comp,map_comp]

omit [Fintype I] [Fintype J] [Fintype A] in
theorem matrixPolyEval_flip (F : Matrix J J ℂ[X]) (t : ℝ) :
    matrixPolyEval (matrixPolyFlip F) t = matrixPolyEval F (1-t) := by
  ext i j
  simp [matrixPolyEval,matrixPolyFlip,eval_comp]

#print axioms Vienna46.polynomialHermitianPencil_jet
end Vienna46

