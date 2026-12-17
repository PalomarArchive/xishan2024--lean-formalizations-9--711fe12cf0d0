module
public import Vienna16.DiagonalShortcutPhaseRepair
public import Vienna16.DiagonalPhysicalEndpoint
@[expose] public section
namespace Vienna16
open scoped BigOperators

theorem shortBit_target (t : ℝ) (i : Fin 4) :
    tensor (diagonalHead (t^2)) (diagonalHead (t^2)) (shortBit i) =
      diagonalTargetProduct t i := by
  have hζ : diagonalZeta.eval = Complex.exp (((Real.pi/4 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_pi_div_four,Real.sin_pi_div_four]
    simp only [diagonalZeta,QComplex.eval_add,QComplex.eval_imag,qSqrtHalf,QComplex.eval_rad]
    push_cast
    ring
  suffices h : ∀ (b : Bits 1), diagonalHead (t^2) b =
      if b 0 then diagonalZeta.eval*(Real.sin (t^2):ℂ) else (Real.cos (t^2):ℂ) by
    simp only [tensor,h]
    fin_cases i <;>
      simp [diagonalTargetProduct,shortBit,splitBits]
  intro b
  classical
  have hh : (b = fun _ => true) ↔ b 0 = true := by
    constructor
    · intro he; rw [he]
    · intro hb; funext j; fin_cases j; exact hb
  rw [diagonalHead_apply,← hζ]
  simp only [angleProduct,Fin.prod_univ_one,bitAmplitude,hh]
  cases b 0 <;> simp

theorem shortBit_L2_le {u v : State 2} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖u (shortBit i)-v (shortBit i)‖ ≤ M) :
    ‖stateAsL2 u-stateAsL2 v‖ ≤ 2*M := by
  have hs : (stateAsL2 u-stateAsL2 v) = stateAsL2 (fun b => u b-v b) := rfl
  rw [hs,EuclideanSpace.norm_eq]
  simp only [stateAsL2,WithLp.ofLp_toLp]
  have hsum : (∑ b : Bits 2, ‖u b-v b‖^2) = ∑ i : Fin 4, ‖u (shortBit i)-v (shortBit i)‖^2 :=
    Fintype.sum_equiv shortBitEquiv.symm _ _ (fun b =>
      congrArg (fun k => ‖u k-v k‖^2) (shortBitEquiv.apply_symm_apply b).symm)
  rw [hsum]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 4, M^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = (2*M)^2 := by norm_num; ring

theorem diagonalAnalyticEndpoint_uniform :
    ∃ B e : ℝ, 0 ≤ B ∧ 0 < e ∧ ∀ t, 0 < t → t < e → ∀ i,
      ‖diagonalAnalyticEndpoint t i - diagonalActualPhase t*diagonalTargetProduct t i‖ ≤ B*t^10 := by
  obtain ⟨A,a,ha,hA⟩ := diagonalAnalyticEndpoint_orderTen 0
  obtain ⟨B,b,hb,hB⟩ := diagonalAnalyticEndpoint_orderTen 1
  obtain ⟨C,c,hc,hC⟩ := diagonalAnalyticEndpoint_orderTen 2
  obtain ⟨D,d,hd,hD⟩ := diagonalAnalyticEndpoint_orderTen 3
  let N := |A|+|B|+|C|+|D|
  refine ⟨N,min (min a b) (min c d),by unfold N; positivity,
    lt_min (lt_min ha hb) (lt_min hc hd),?_⟩
  intro t ht hlt i
  have hab := hlt.trans_le (min_le_left _ _)
  have hcd := hlt.trans_le (min_le_right _ _)
  have bound (Z : ℝ) (hZ : Z ≤ N) :
      Z*t^10 ≤ N*t^10 := mul_le_mul_of_nonneg_right hZ (pow_nonneg ht.le _)
  fin_cases i
  · exact (hA t ht (hab.trans_le (min_le_left _ _))).trans (bound A (by
      unfold N; linarith [le_abs_self A,abs_nonneg B,abs_nonneg C,abs_nonneg D]))
  · exact (hB t ht (hab.trans_le (min_le_right _ _))).trans (bound B (by
      unfold N; linarith [le_abs_self B,abs_nonneg A,abs_nonneg C,abs_nonneg D]))
  · exact (hC t ht (hcd.trans_le (min_le_left _ _))).trans (bound C (by
      unfold N; linarith [le_abs_self C,abs_nonneg A,abs_nonneg B,abs_nonneg D]))
  · exact (hD t ht (hcd.trans_le (min_le_right _ _))).trans (bound D (by
      unfold N; linarith [le_abs_self D,abs_nonneg A,abs_nonneg B,abs_nonneg C]))

theorem diagonal_seed_strict_upper :
    ∃ e : ℝ, 0 < e ∧ ∀ t, 0 < t → t < e →
      prepCost (copies (diagonalHead (t^2)) 2) < 2*Real.sqrt 2*t^2 := by
  obtain ⟨B,e,hB,he,hU⟩ := diagonalAnalyticEndpoint_uniform
  let a : ℝ := (2/3-Real.sqrt 2/4)/2
  have ha : 0 < a := half_pos diagonalSeedDeficit_pos
  refine diagonal_seed_of_phase_polynomial_approximation (a:=a) (B:=2*B) (δ:=min e (1/4))
    ha (by positivity) (lt_min he (by norm_num)) diagonalActualPhase diagonalActualPhase_norm ?_
  intro t ht hlt
  have hlim := hlt.trans_le (min_le_right _ _)
  have hd : 0 < a*t^9 := mul_pos ha (pow_pos ht _)
  obtain ⟨c,hc,hRun⟩ := infimalSegments_realizable (diagonalSeedSegments t ht hlim) (a*t^9) hd
  refine ⟨c,?_,?_⟩
  · rw [diagonalSeedSegments_cost,diagonalSeedSignedLength_eq] at hc
    unfold a at hc ⊢
    linarith
  · rw [show 2*B*t^10=2*(B*t^10) by ring]
    refine shortBit_L2_le (by positivity) (fun i => ?_)
    have hW := congrFun (diagonalSeedSegments_endpoint t ht hlim) i
    rw [hRun,hW,shortBit_target]
    exact hU t ht (hlt.trans_le (min_le_left _ _)) i

end Vienna16

