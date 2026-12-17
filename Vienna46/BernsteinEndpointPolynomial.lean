module
public import Vienna46.EndpointBernsteinPSD
public import Vienna46.ComplexBernsteinFlip
public import Vienna46.MatrixCompactMargin

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {I : Type} [Fintype I]

noncomputable def matrixPolyTaylor (F : Matrix I I ℂ[X]) (j : ℕ) : Matrix I I ℂ :=
  Matrix.of fun i i' => (F i i').coeff j

noncomputable def matrixPolyEval (F : Matrix I I ℂ[X]) (t : ℝ) : Matrix I I ℂ :=
  Matrix.of fun i i' => (F i i').eval (t:ℂ)

noncomputable def matrixPolyFlip (F : Matrix I I ℂ[X]) : Matrix I I ℂ[X] :=
  Matrix.of fun i i' => (F i i').comp (1-X)

variable [DecidableEq I] in
def bernsteinEndpointFlag (H : ℕ → Matrix I I ℂ) (D : ℕ) (U V : Matrix I I ℂ)
    (d : I → ℕ) : Prop :=
  U*V=1 ∧ (∀ i, d i≤D) ∧
  (∀ j i i', j<max (d i) (d i') → (Uᴴ*H j*U) i i'=0) ∧
  (Matrix.of (endpointLeadingEntry (fun j => Uᴴ*H j*U) d)).PosDef

omit [Fintype I] in
theorem endpointBernMatrix_hermitian (H : ℕ → Matrix I I ℂ) (D N k : ℕ)
    (hH : ∀ j, (H j).IsHermitian) : (endpointBernMatrix H D N k).IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i i'
  simp only [endpointBernMatrix,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,star_sum,
    star_mul,Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.star_def,(hH j).apply i i',mul_comm]

theorem endpointBernMatrix_congruence (H : ℕ → Matrix I I ℂ) (D N k : ℕ) (U : Matrix I I ℂ) :
    endpointBernMatrix (fun j => Uᴴ*H j*U) D N k = Uᴴ*endpointBernMatrix H D N k*U := by
  simp [endpointBernMatrix,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

variable [DecidableEq I] in
theorem bernsteinEndpointFlag.near {H : ℕ → Matrix I I ℂ} {D : ℕ} {U V : Matrix I I ℂ} {d : I → ℕ}
    (h : bernsteinEndpointFlag H D U V d) (hH : ∀ j, (H j).IsHermitian) :
    ∃ δ>0, ∀ N k : ℕ, 0<N → k≤N → (k:ℝ)/N≤δ → (endpointBernMatrix H D N k).PosSemidef := by
  classical
  obtain ⟨hUV,hD,hzero,hLead⟩ := h
  obtain ⟨δ,hδ,HH⟩ := endpointBernMatrix_posSemidef_near (fun j => Uᴴ*H j*U) d D
    (fun j => Matrix.isHermitian_conjTranspose_mul_mul _ (hH j)) hzero hD hLead
  refine ⟨δ,hδ,fun N k hN hk hg => ?_⟩
  have HS := HH N k hN hk hg
  rw [endpointBernMatrix_congruence] at HS
  have W := HS.conjTranspose_mul_mul_same V
  let M := endpointBernMatrix H D N k
  have hEq : Vᴴ*(Uᴴ*M*U)*V=(U*V)ᴴ*M*(U*V) := by simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  change (Vᴴ*(Uᴴ*M*U)*V).PosSemidef at W
  simpa [hEq,hUV,M] using W

omit [Fintype I] in
theorem endpointBernMatrix_poly_apply (F : Matrix I I ℂ[X]) (D N k : ℕ) (i i' : I) :
    endpointBernMatrix (matrixPolyTaylor F) D N k i i' = complexBernCoeff (F i i') D N k := by
  simp only [endpointBernMatrix,matrixPolyTaylor,Matrix.sum_apply,Matrix.of_apply,Matrix.smul_apply,
    Complex.real_smul,complexBernCoeff]

omit [Fintype I] in
theorem endpointBernMatrix_flip (F : Matrix I I ℂ[X]) (D N : ℕ) (q : Fin (N+1))
    (hF : ∀ i i', (F i i').natDegree≤D) (hN : D≤N) :
    endpointBernMatrix (matrixPolyTaylor (matrixPolyFlip F)) D N q.val =
      endpointBernMatrix (matrixPolyTaylor F) D N q.rev.val := by
  ext i i'
  rw [endpointBernMatrix_poly_apply,endpointBernMatrix_poly_apply]
  exact complexBernCoeff_flip _ _ _ (hF i i') hN q

#print axioms Vienna46.endpointBernMatrix_flip
end Vienna46

