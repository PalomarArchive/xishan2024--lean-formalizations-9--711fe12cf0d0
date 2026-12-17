module
public import Vienna16.RateIntervalLowConditional
public import Vienna16.ExactCubicCost
public import Vienna16.WedgeRotation
public import Vienna16.SmallRayTransport

@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix

private def dFalse : Bits 1 := fun _ => false
private def dTrue : Bits 1 := fun _ => true
private noncomputable def dPhase : ℂ :=
  Complex.exp (((Real.pi/4 : ℝ) : ℂ) * Complex.I)
private noncomputable def dScale : ℝ := Real.sqrt 2 / 2
private noncomputable def dNorth : State 1 := basis dFalse
private noncomputable def dSouth : State 1 := dPhase • basis dTrue
private noncomputable def dGenerator : MatrixState 1 := wedgeGenerator dNorth dSouth

private theorem dCases (b : Bits 1) : b = dFalse ∨ b = dTrue := by
  cases hb : b 0
  · left; funext j; fin_cases j; exact hb
  · right; funext j; fin_cases j; exact hb

private theorem dNe : dFalse ≠ dTrue := by
  intro H
  exact Bool.noConfusion (congrFun H 0)

private theorem dPhase_expanded :
    dPhase = (dScale : ℂ) + (dScale : ℂ)*Complex.I := by
  rw [dPhase, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rfl

private theorem diagonalHead_real_plane (t : ℝ) :
    diagonalHead t = Real.cos t • dNorth + Real.sin t • dSouth := by
  funext b
  have hn : dFalse ≠ (fun _ => true) := dNe
  obtain rfl | rfl := dCases b <;>
    simp [diagonalHead_apply, dFalse, dNorth,dSouth,dPhase,basis,angleProduct,bitAmplitude,
      hn, Ne.symm hn, show dTrue = (fun _ => true) from rfl, mul_comm]

private noncomputable def dCoefficients (P : PauliWord 1) : ℝ :=
  if P = (fun _ => Axis.x) then dScale else if P = (fun _ => Axis.y) then -dScale else 0

private theorem dCoeff_norm : (∑ P, |dCoefficients P|) = Real.sqrt 2 := by
  classical
  have hn : (fun _ : Fin 1 => Axis.x) ≠ (fun _ => Axis.y) := by
    intro H
    exact Axis.noConfusion (congrFun H 0)
  have hs : 0 ≤ dScale := by unfold dScale; positivity
  have H (P : PauliWord 1) : |dCoefficients P| =
      (if P = (fun _ => Axis.x) then dScale else 0) +
      (if P = (fun _ => Axis.y) then dScale else 0) := by
    by_cases hx : P = (fun _ => Axis.x)
    · subst P; simp [dCoefficients,hn,abs_of_nonneg hs]
    · by_cases hy : P = (fun _ => Axis.y) <;> simp [dCoefficients,hx,hy,Ne.symm hn,abs_of_nonneg hs]
  simp_rw [H, Finset.sum_add_distrib]
  simp [dScale]

private theorem dGenerator_repr : (∑ P, dCoefficients P • pauliGenerator P) = dGenerator := by
  classical
  have hn : (fun _ : Fin 1 => Axis.x) ≠ (fun _ => Axis.y) := by
    intro H
    exact Axis.noConfusion (congrFun H 0)
  have H (P : PauliWord 1) :
      dCoefficients P • pauliGenerator P =
        (if P = (fun _ => Axis.x) then dScale • pauliGenerator P else 0) +
        (if P = (fun _ => Axis.y) then (-dScale) • pauliGenerator P else 0) := by
    by_cases hx : P = (fun _ => Axis.x)
    · subst P; simp [dCoefficients,hn]
    · simp [dCoefficients,hx,ite_smul]
  simp_rw [H,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ext b a
  obtain rfl | rfl := dCases b <;> obtain rfl | rfl := dCases a <;>
    simp [dGenerator,wedgeGenerator,dNorth,dSouth,dFalse,dTrue,basis,dPhase_expanded,
      pauliGenerator,pauliMatrix,Axis.entry,Axis.phase,Axis.flip,Matrix.vecMulVec_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Complex.real_smul, Complex.I_mul_I,
      dNe, Ne.symm dNe] <;> ring


private theorem dNorth_norm : star dNorth ⬝ᵥ dNorth = 1 := by
  simp [state_normSq_dot,dNorth,energy_basis]

private theorem dSouth_norm : star dSouth ⬝ᵥ dSouth = 1 := by
  have H : energy dSouth = 1 := by
    unfold dSouth
    rw [energy_complex_smul,energy_basis,Complex.normSq_eq_norm_sq,
      show ‖dPhase‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
    norm_num
  simp [state_normSq_dot,H]

private theorem dOrth : star dNorth ⬝ᵥ dSouth = 0 := by
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro b _
  obtain rfl | rfl := dCases b <;> simp [dNorth,dSouth,basis,dNe,Ne.symm dNe]

private theorem dOrth' : star dSouth ⬝ᵥ dNorth = 0 := by
  rw [← star_dot_star_comm,dOrth,star_zero]

private theorem dCube : dGenerator * dGenerator * dGenerator = -dGenerator :=
  wedgeGenerator_cube dNorth dSouth dNorth_norm dSouth_norm dOrth dOrth'

private theorem dFlow (t : ℝ) : cubicRotation dGenerator t *ᵥ dNorth = diagonalHead t :=
  (wedgeRotation_mulVec dNorth dSouth dNorth_norm dSouth_norm dOrth dOrth' t).trans
    (diagonalHead_real_plane t).symm

/-- Exact finite one-qubit transport along the diagonal meridian, with
arbitrarily small slack above √2 times the meridian parameter increment. -/
theorem diagonalHead_exact_transport (s t ε : ℝ) (hε : 0 < ε) :
    ∃ c : Circuit 1, run c (diagonalHead s) = diagonalHead t ∧
      circuitCost c < Real.sqrt 2 * |t-s| + ε := by
  obtain ⟨c,hC,hEq⟩ := exists_exact_cubicRotation_circuit dCoefficients dGenerator
    dGenerator_repr dCube (wedgeGenerator_star _ _) (t-s) ε hε
  refine ⟨c, ?_, ?_⟩
  · rw [hEq, ← dFlow s, Matrix.mulVec_mulVec, cubicRotation_add _ dCube, sub_add_cancel, dFlow]
  · rwa [dCoeff_norm,mul_comm] at hC


theorem diagonalHead_prepCost_upper {t : ℝ} (ht : 0 ≤ t) :
    prepCost (diagonalHead t) ≤ Real.sqrt 2 * t := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c,hc,hcost⟩ := diagonalHead_exact_transport 0 t ε hε
  rw [diagonalHead_zero] at hc
  have H := prepCost_le c (show sameRay (run c (zeroKet 1)) (diagonalHead t) from
    ⟨1,complex_norm_one,fun b => by simp [hc]⟩)
  rw [sub_zero,abs_of_nonneg ht] at hcost
  exact H.trans hcost.le

theorem diagonalHead_optimal_transport_of_calibrated {s t : ℝ} (hst : s ≤ t)
    (hs : prepCost (diagonalHead s) = Real.sqrt 2 * s)
    (ht : prepCost (diagonalHead t) = Real.sqrt 2 * t) :
    ∀ ε : ℝ, 0 < ε → ∃ c : Circuit 1,
      sameRay (run c (diagonalHead s)) (diagonalHead t) ∧
        circuitCost c < prepCost (diagonalHead t)-prepCost (diagonalHead s)+ε := by
  intro ε hε
  obtain ⟨c,hc,hcost⟩ := diagonalHead_exact_transport s t ε hε
  refine ⟨c,⟨1,complex_norm_one,fun b => by simp [hc]⟩,?_⟩
  rw [hs,ht,← mul_sub,← abs_of_nonneg (sub_nonneg.mpr hst)]
  exact hcost

end Vienna16

#print axioms Vienna16.diagonalHead_exact_transport
#print axioms Vienna16.diagonalHead_prepCost_upper
