module
public import Vienna46.NormalizeEndpointFlag
public import Vienna46.NormalizedKernelSpliceUniform

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial Filter Topology
variable {I J : Type} [Fintype I]

noncomputable def hermitianPencil (E : I → Matrix J J ℂ) (x : I → ℝ) : Matrix J J ℂ :=
  ∑ i, x i • E i

noncomputable def polynomialHermitianPencil (E : I → Matrix J J ℂ)
    (v : I → ℝ[X]) : Matrix J J ℂ[X] :=
  Matrix.of fun j j' => ∑ i, C (E i j j')*(v i).map Complex.ofRealHom

theorem hermitianPencil_isHermitian (E : I → Matrix J J ℂ)
    (hE : ∀ i, (E i).IsHermitian) (x : I → ℝ) : (hermitianPencil E x).IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro j j'
  simp only [hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,star_sum,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  exact Finset.sum_congr rfl (fun i _ => by rw [← Complex.star_def,(hE i).apply j j',mul_comm])

theorem polynomialHermitianPencil_eval (E : I → Matrix J J ℂ) (v : I → ℝ[X]) (t : ℝ) :
    matrixPolyEval (polynomialHermitianPencil E v) t = hermitianPencil E (fun i => (v i).eval t) := by
  ext j j'
  simp only [matrixPolyEval,polynomialHermitianPencil,Matrix.of_apply,eval_finsetSum,eval_mul,eval_C,
    hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,eval_map]
  apply Finset.sum_congr rfl
  intro i _
  have H := eval₂_at_apply (p := v i) Complex.ofRealHom t
  rw [show (t:ℂ)=Complex.ofRealHom t from rfl,H,mul_comm]
  rfl

theorem polynomialHermitianPencil_taylor (E : I → Matrix J J ℂ) (v : I → ℝ[X]) (n : ℕ) :
    matrixPolyTaylor (polynomialHermitianPencil E v) n = hermitianPencil E (fun i => (v i).coeff n) := by
  ext j j'
  simp only [matrixPolyTaylor,polynomialHermitianPencil,Matrix.of_apply,finsetSum_coeff,coeff_C_mul,
    coeff_map,hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem hermitianPencil_error (E : I → Matrix J J ℂ) (x y : I → ℝ) (u : ℝ) (B : I → ℝ)
    (h : ∀ i, |x i-y i|≤u*B i) (j j' : J) :
    ‖hermitianPencil E x j j'-hermitianPencil E y j j'‖≤u*(∑ i, B i*‖E i j j'‖) := by
  simp only [hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,← Finset.sum_sub_distrib,
    ← sub_mul,← Complex.ofReal_sub,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem hermitianPencil_combination {A : Type} [Fintype A]
    (E : I → Matrix J J ℂ) (v : A → I → ℝ) (f : A → ℝ) :
    hermitianPencil E (fun i => ∑ a, f a*v a i) = ∑ a, f a • hermitianPencil E (v a) := by
  ext j j'
  simp only [hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem hermitianPencil_div (E : I → Matrix J J ℂ) (v : I → ℝ) (p : ℝ) :
    hermitianPencil E (fun i => v i/p) = p⁻¹ • hermitianPencil E v := by
  ext j j'
  simp only [hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_inv,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

#print axioms Vienna46.polynomialHermitianPencil_taylor
omit [Fintype I] in
theorem matrixPolyEval_series [Fintype J] (F : Matrix J J ℂ[X]) (D : ℕ)
    (hD : ∀ i i', (F i i').natDegree≤D) (t : ℝ) :
    matrixPolyEval F t = endpointEvalSeries (matrixPolyTaylor F) D t := by
  ext i i'
  simp only [matrixPolyEval,Matrix.of_apply,endpointEvalSeries,Matrix.sum_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.ofReal_pow,matrixPolyTaylor]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hD i i')))]
  · conv_lhs => rw [(F i i').as_sum_range_C_mul_X_pow]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · intro j _ hj
    have hh : (F i i').natDegree<j := by simpa using hj
    simp [coeff_eq_zero_of_natDegree_lt hh]

omit [Fintype I] in
theorem endpointEvalSeries_congruence [Fintype J] (H : ℕ → Matrix J J ℂ) (D : ℕ) (t : ℝ)
    (U : Matrix J J ℂ) :
    endpointEvalSeries (fun j => Uᴴ*H j*U) D t = Uᴴ*endpointEvalSeries H D t*U := by
  simp [endpointEvalSeries,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype I] in
theorem bernsteinEndpointFlag.eval_near [Fintype J] [DecidableEq J]
    {F : Matrix J J ℂ[X]} {D : ℕ} {U V : Matrix J J ℂ} {d : J → ℕ}
    (h : bernsteinEndpointFlag (matrixPolyTaylor F) D U V d)
    (D' n : ℕ) (hDegree : ∀ i i', (F i i').natDegree≤D') (hD : D≤D') (hn : ∀ i, d i<n) :
    ∃ δ>0, ∀ t, 0<t → t≤δ → ∀ C : Matrix J J ℂ, C.IsHermitian →
      (∀ i i', ‖(Uᴴ * (C-matrixPolyEval F t) * U) i i'‖≤t^n) → C.PosDef := by
  classical
  obtain ⟨hUV,hd,hzero,hLead⟩ := h
  obtain ⟨δ,hδ,H⟩ := endpointEvalSeries_robust_pd (fun j => Uᴴ*matrixPolyTaylor F j*U) d D' n
    hzero (fun i => (hd i).trans hD) hn hLead
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ C hC hClose
  have hc (i i' : J) :
      ‖(Uᴴ*C*U) i i' - endpointEvalSeries (fun j => Uᴴ*matrixPolyTaylor F j*U) D' t i i'‖≤t^n := by
    rw [endpointEvalSeries_congruence,← matrixPolyEval_series F D' hDegree]
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply] using hClose i i'
  have HP := H t ht htδ (Uᴴ*C*U) (Matrix.isHermitian_conjTranspose_mul_mul U hC) hc
  have hV : Function.Injective V.mulVec := by
    intro x y he
    have H := congrArg U.mulVec he
    rw [Matrix.mulVec_mulVec,hUV,Matrix.one_mulVec,Matrix.mulVec_mulVec,hUV,Matrix.one_mulVec] at H
    exact H
  have HH := HP.conjTranspose_mul_mul_same hV
  have hEq : Vᴴ*(Uᴴ*C*U)*V=(U*V)ᴴ*C*(U*V) := by simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simpa [hEq,hUV] using HH

#print axioms Vienna46.bernsteinEndpointFlag.eval_near
end Vienna46

