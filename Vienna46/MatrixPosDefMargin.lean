module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {I : Type} [Fintype I]

noncomputable def matrixQuadRe (M : Matrix I I ℂ) (x : I → ℂ) : ℝ :=
  (star x ⬝ᵥ M.mulVec x).re

theorem matrixQuadRe_continuous (M : Matrix I I ℂ) : Continuous (matrixQuadRe M) := by
  unfold matrixQuadRe Matrix.mulVec dotProduct
  fun_prop

theorem matrixQuadRe_smul_real (M : Matrix I I ℂ) (x : I → ℂ) (c : ℝ) :
    matrixQuadRe M (c • x) = c^2 * matrixQuadRe M x := by
  simp only [matrixQuadRe,Matrix.mulVec_smul,star_smul,star_trivial,dotProduct_smul,smul_dotProduct,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem matrixQuadRe_error_le (M C : Matrix I I ℂ) (x : I → ℂ) (hx : ‖x‖≤1)
    (ε : ℝ) (hε : 0≤ε) (h : ∀ i j, ‖C i j-M i j‖≤ε) :
    |matrixQuadRe C x-matrixQuadRe M x| ≤ (Fintype.card I : ℝ)^2*ε := by
  have H : matrixQuadRe C x-matrixQuadRe M x = matrixQuadRe (C-M) x := by
    simp [matrixQuadRe,Matrix.sub_mulVec,dotProduct_sub]
  rw [H]
  apply (Complex.abs_re_le_norm _).trans
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Pi.star_apply]
  calc
    _ ≤ ∑ i : I, ∑ j : I, ‖star (x i) * ((C-M) i j * x j)‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      exact norm_sum_le _ _
    _ ≤ ∑ _i : I, ∑ _j : I, ε := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul,norm_star,Matrix.sub_apply]
      calc
        _ ≤ 1 * (ε * 1) := mul_le_mul ((norm_le_pi_norm x i).trans hx)
          (mul_le_mul (h i j) ((norm_le_pi_norm x j).trans hx) (norm_nonneg _) hε)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = _ := by ring
    _ = _ := by simp [pow_two,mul_assoc]

theorem matrixPosDef_entry_margin (M : Matrix I I ℂ) (hM : M.PosDef) :
    ∃ ε > 0, ∀ C : Matrix I I ℂ, C.IsHermitian →
      (∀ i j, ‖C i j-M i j‖≤ε) → C.PosDef := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
    refine ⟨1,zero_lt_one,fun C hC _ => Matrix.PosDef.of_dotProduct_mulVec_pos hC ?_⟩
    intro x hx
    exact False.elim (hx (Subsingleton.elim _ _))
  | inr hI =>
    let x₀ : I → ℂ := fun _ => 1
    have h0 : ‖x₀‖=1 := by
      have H := norm_le_pi_norm x₀ (Classical.choice hI)
      apply le_antisymm _ (by simpa only [x₀,norm_one] using H)
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp [x₀])
    have hx₀ : x₀ ∈ Metric.sphere (0 : I→ℂ) 1 := by simpa [Metric.mem_sphere,dist_zero_right] using h0
    obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:I→ℂ) 1).exists_isMinOn ⟨x₀,hx₀⟩
      (matrixQuadRe_continuous M).continuousOn
    let δ := matrixQuadRe M v
    have hv0 : v≠0 := by
      intro H
      simp [H] at hv
    have hδ : 0<δ := (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hv0)).1
    let ε := δ/(2*((Fintype.card I : ℝ)^2+1))
    have hε : 0<ε := by dsimp [ε]; positivity
    have hεδ : (Fintype.card I : ℝ)^2*ε < δ := by
      dsimp [ε]
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith
    refine ⟨ε,hε,fun C hC hε' => Matrix.PosDef.of_dotProduct_mulVec_pos hC ?_⟩
    intro x hx
    let y : I→ℂ := ‖x‖⁻¹ • x
    have hx0 : 0<‖x‖ := norm_pos_iff.mpr hx
    have hy : ‖y‖=1 := by simp [y,norm_smul,hx0.ne']
    have hy' : y∈Metric.sphere (0:I→ℂ) 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hy
    have HE := matrixQuadRe_error_le M C y hy.le ε hε.le hε'
    have Hmin : δ≤matrixQuadRe M y := hmin hy'
    have HP : 0<matrixQuadRe C y := by linarith [(abs_le.mp HE).1]
    rw [show y=‖x‖⁻¹ • x from rfl,matrixQuadRe_smul_real] at HP
    rw [Complex.pos_iff]
    refine ⟨pos_of_mul_pos_right HP (by positivity : 0≤‖x‖⁻¹ ^ 2),?_⟩
    have H := congrArg Complex.im (hC.star_dotProduct_mulVec_comm x x)
    simp at H
    linarith

#print axioms Vienna46.matrixPosDef_entry_margin
end Vienna46

