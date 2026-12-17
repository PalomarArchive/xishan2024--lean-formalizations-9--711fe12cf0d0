module
public import Vienna46.MatrixPosDefMargin

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {I : Type} [Fintype I]

/-- Uniform entrywise perturbation bound for a compact positive-definite
matrix family. In particular this applies on interior subintervals where
the limiting endpoint matrices can be singular. -/
theorem matrixPosDef_compact_family_margin_on (M : ℝ → Matrix I I ℂ) (K : Set ℝ)
    (hK : IsCompact K) (hNE : K.Nonempty) (hc : ∀ i j, ContinuousOn (fun t => M t i j) K)
    (hM : ∀ t∈K, (M t).PosDef) :
    ∃ ε > 0, ∀ t∈K, ∀ C : Matrix I I ℂ, C.IsHermitian →
      (∀ i j, ‖C i j-M t i j‖≤ε) → C.PosDef := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
    refine ⟨1,zero_lt_one,fun _ _ C hC _ => Matrix.PosDef.of_dotProduct_mulVec_pos hC ?_⟩
    intro x hx
    exact False.elim (hx (Subsingleton.elim _ _))
  | inr hI =>
    let x₀ : I → ℂ := fun _ => 1
    have h0 : ‖x₀‖=1 := by
      have H := norm_le_pi_norm x₀ (Classical.choice hI)
      apply le_antisymm _ (by simpa only [x₀,norm_one] using H)
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp [x₀])
    have hx₀ : x₀ ∈ Metric.sphere (0 : I→ℂ) 1 := by simpa [Metric.mem_sphere,dist_zero_right] using h0
    have hcont : ContinuousOn (fun z : ℝ × (I→ℂ) => matrixQuadRe (M z.1) z.2) (K ×ˢ Metric.sphere (0:I→ℂ) 1) := by
      unfold matrixQuadRe Matrix.mulVec dotProduct
      have H (i j : I) : ContinuousOn (fun z : ℝ × (I→ℂ) => M z.1 i j) (K ×ˢ Metric.sphere (0:I→ℂ) 1) :=
        (hc i j).comp continuous_fst.continuousOn (fun z hz=>hz.1)
      apply Complex.continuous_re.comp_continuousOn
      apply continuousOn_finsetSum
      intro i _
      have HQ : Continuous (fun z : ℝ × (I→ℂ) => star (z.2 i)) := by fun_prop
      apply HQ.continuousOn.mul
      apply continuousOn_finsetSum
      intro j _
      have Hj : Continuous (fun z : ℝ × (I→ℂ) => z.2 j) := by fun_prop
      exact (H i j).mul Hj.continuousOn
    have HNE : (K ×ˢ Metric.sphere (0:I→ℂ) 1).Nonempty := hNE.prod ⟨x₀,hx₀⟩
    obtain ⟨v,hv,hmin⟩ := (hK.prod (isCompact_sphere (0:I→ℂ) 1)).exists_isMinOn HNE hcont
    let δ := matrixQuadRe (M v.1) v.2
    have hv0 : v.2≠0 := by
      intro H
      have HH := hv.2
      simp [H] at HH
    have hδ : 0<δ := (Complex.pos_iff.mp ((hM _ hv.1).dotProduct_mulVec_pos hv0)).1
    let ε := δ/(2*((Fintype.card I : ℝ)^2+1))
    have hε : 0<ε := by dsimp [ε]; positivity
    have hεδ : (Fintype.card I : ℝ)^2*ε < δ := by
      dsimp [ε]
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith
    refine ⟨ε,hε,fun t ht C hC hε' => Matrix.PosDef.of_dotProduct_mulVec_pos hC ?_⟩
    intro x hx
    let y : I→ℂ := ‖x‖⁻¹ • x
    have hx0 : 0<‖x‖ := norm_pos_iff.mpr hx
    have hy : ‖y‖=1 := by simp [y,norm_smul,hx0.ne']
    have hy' : y∈Metric.sphere (0:I→ℂ) 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hy
    have HE := matrixQuadRe_error_le (M t) C y hy.le ε hε.le hε'
    have Hmin : δ≤matrixQuadRe (M t) y := hmin (show (t,y)∈K ×ˢ Metric.sphere (0:I→ℂ) 1 from ⟨ht,hy'⟩)
    have HP : 0<matrixQuadRe C y := by linarith [(abs_le.mp HE).1]
    rw [show y=‖x‖⁻¹ • x from rfl,matrixQuadRe_smul_real] at HP
    rw [Complex.pos_iff]
    refine ⟨pos_of_mul_pos_right HP (by positivity : 0≤‖x‖⁻¹ ^ 2),?_⟩
    have H := congrArg Complex.im (hC.star_dotProduct_mulVec_comm x x)
    simp at H
    linarith

#print axioms Vienna46.matrixPosDef_compact_family_margin_on
end Vienna46

