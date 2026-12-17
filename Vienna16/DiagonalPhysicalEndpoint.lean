module
public import Vienna16.DiagonalAnalyticEndpoint
public import Vienna16.DiagonalSeedSegments
public import Vienna16.ShortcutPhysicalEntry
@[expose] public section
namespace Vienna16
open scoped Matrix BigOperators

theorem shortBit_mulVec (A : MatrixState 2) (v : State 2) :
    (fun i => (A *ᵥ v) (shortBit i)) =
      applyShortcutMatrix (fun i j => A (shortBit i) (shortBit j)) (fun i => v (shortBit i)) := by
  funext i
  unfold applyShortcutMatrix
  change (∑ a, A (shortBit i) a * v a) = _
  exact Fintype.sum_equiv shortBitEquiv.symm _ _ (fun b =>
    congrArg (fun k => A (shortBit i) k * v k) (shortBitEquiv.apply_symm_apply b).symm)

theorem shortBit_zero : (fun i => zeroKet 2 (shortBit i)) = seedInitialVector := by
  funext i
  simp only [seedInitialVector,zeroKet,basis]
  have h : (fun _ : Fin 2 => false) = shortBit 0 := by funext j; fin_cases j <;> decide
  rw [h]
  simp [shortBit_inj.eq_iff,eq_comm]

theorem shortBit_pair_rot (a b r : ℝ) (P Q : PauliWord 2)
    (hAnti : pauliGenerator P * pauliGenerator Q + pauliGenerator Q * pauliGenerator P = 0)
    (hr : r ≠ 0) (hsq : r^2 = a^2+b^2) (i j : Fin 4) :
    cubicRotation (normalizedPair P Q a b r) r (shortBit i) (shortBit j) =
      cubicEntry r (if i=j then 1 else 0)
      ((a:ℂ)*pauliMatrix P (shortBit i) (shortBit j)+(b:ℂ)*pauliMatrix Q (shortBit i) (shortBit j)) := by
  rw [exactPair_rotation_entry P Q a b r hAnti hr hsq]
  simp only [shortBit_inj.eq_iff]

theorem shortBit_single_rot (r : ℝ) (P : PauliWord 2)
    (hr : r ≠ 0) (i j : Fin 4) :
    cubicRotation (pauliGenerator P) r (shortBit i) (shortBit j) =
      cubicEntry r (if i=j then 1 else 0) ((r:ℂ)*pauliMatrix P (shortBit i) (shortBit j)) := by
  rw [exactSingle_rotation_entry P r hr]
  simp only [shortBit_inj.eq_iff]

theorem seedSingle_apply {r : ℝ → ℝ} (P : PauliWord 2) (Q : Fin 4 → Fin 4 → QComplex)
    (hQ : ∀ i j, pauliMatrix P (shortBit i) (shortBit j) = (Q i j).eval) (t : ℝ)
    (ht : r t ≠ 0) (v : State 2) :
    (fun i => pulse P (r t) v (shortBit i)) =
      applyShortcutMatrix (seedSingleMatrix r Q t) (fun i => v (shortBit i)) := by
  rw [← pauliGenerator_cubicRotation_mulVec P (r t) v]
  rw [shortBit_mulVec]
  unfold seedSingleMatrix
  simp only [shortBit_single_rot _ _ ht,hQ]

theorem seedDouble_apply (a b : ℝ → ℝ) (P Q : PauliWord 2)
    (X Y : Fin 4 → Fin 4 → QComplex)
    (hX : ∀ i j, pauliMatrix P (shortBit i) (shortBit j) = (X i j).eval)
    (hY : ∀ i j, pauliMatrix Q (shortBit i) (shortBit j) = (Y i j).eval)
    (hAnti : pauliGenerator P * pauliGenerator Q + pauliGenerator Q * pauliGenerator P = 0)
    (t : ℝ) (ha : 0 < a t) (v : State 2) :
    (fun i => (localPairInfimalSegment P Q (a t) (-b t) hAnti ha).action v (shortBit i)) =
      applyShortcutMatrix (seedDoubleMatrix a b X Y t) (fun i => v (shortBit i)) := by
  unfold localPairInfimalSegment pairInfimalSegment
  simp only [neg_sq]
  rw [shortBit_mulVec]
  have h0 : Real.sqrt ((a t)^2+(b t)^2) ≠ 0 :=
    (Real.sqrt_pos_of_pos (by nlinarith [sq_pos_of_pos ha,sq_nonneg (b t)])).ne'
  have hsq : (Real.sqrt ((a t)^2+(b t)^2))^2=(a t)^2+(-b t)^2 := by
    rw [neg_sq,Real.sq_sqrt (by positivity)]
  unfold seedDoubleMatrix
  simp only [shortBit_pair_rot _ _ _ P Q hAnti h0 hsq,hX,hY,
    Complex.ofReal_neg,neg_mul,sub_eq_add_neg]

theorem seedHC_apply (e : ℝ) (he : 0 < e) (v : State 2) :
    (fun i => (hcInfimalSegment e he).action v (shortBit i)) =
      applyShortcutMatrix (seedSingleMatrix (fun _ => e) qHC 0) (fun i => v (shortBit i)) := by
  unfold hcInfimalSegment pairInfimalSegment
  rw [shortBit_mulVec]
  have hh : e^2=(e/Real.sqrt 2)^2+(-e/Real.sqrt 2)^2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring
  simp only [shortBit_pair_rot _ _ _ sXZ sYI
    (diagonalAxes_anticommute _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))) he.ne' hh,
    xz_entry_shortBit, yi_entry_shortBit]
  congr 1
  funext i j
  congr 1
  simp only [qHC,QComplex.eval_mul,QComplex.eval_add,QComplex.eval_neg,qSqrtHalf,QComplex.eval_rad,
    Complex.ofReal_div,Complex.ofReal_neg]
  have hs : (↑(Real.sqrt 2):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn : (↑(Real.sqrt 2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  linear_combination (((e:ℂ)*((qYI i j).eval-(qXZ i j).eval))/2)*hs

theorem diagonalSeedSegments_endpoint (t : ℝ) (ht : 0 < t) (hlim : t < 1/4) :
    (fun i => runInfimalSegments (diagonalSeedSegments t ht hlim) (zeroKet 2) (shortBit i)) =
      diagonalAnalyticEndpoint t := by
  have hβ : seedBeta t ≠ 0 := (show 0 < seedBeta t by unfold seedBeta; positivity).ne'
  have hα : seedAlpha t ≠ 0 := (show 0 < seedAlpha t by unfold seedAlpha; positivity).ne'
  have hδ : seedDelta t ≠ 0 := (show 0 < seedDelta t by unfold seedDelta; positivity).ne'
  have hκ : seedKappa t ≠ 0 := (show 0 < seedKappa t by unfold seedKappa; positivity).ne'
  have hA := (diagonalSeed_parameters_pos ht hlim).1
  have hC := (diagonalSeed_parameters_pos ht hlim).2.2.1
  have he : t^2/2 = seedEpsilon t := by unfold seedEpsilon; ring
  have hb : t^5/2 = seedBeta t := by unfold seedBeta; ring
  have ha : t^3/2 = seedAlpha t := by unfold seedAlpha; ring
  have hd : (Real.sqrt 2/4)*t^4 = seedDelta t := rfl
  have hk : (Real.sqrt 2/4)*t^9 = seedKappa t := rfl
  unfold diagonalAnalyticEndpoint
  unfold diagonalSeedSegments runInfimalSegments
  simp only [List.foldl_cons,List.foldl_nil,pauliInfimalSegment]
  simp_rw [hb,ha,hd,hk]
  rw [seedSingle_apply sXX qXX xx_entry_shortBit t hκ]
  rw [seedDouble_apply diagonalSeedC diagonalSeedF sIX sIY qIX qIY
    ix_entry_shortBit iy_entry_shortBit _ t hC]
  rw [seedSingle_apply sIX qIX ix_entry_shortBit t hα]
  rw [seedSingle_apply (r:=fun t => -seedDelta t) sYZ qYZ yz_entry_shortBit t (neg_ne_zero.mpr hδ)]
  rw [seedSingle_apply (r:=fun t => -seedAlpha t) sIY qIY iy_entry_shortBit t (neg_ne_zero.mpr hα)]
  rw [show (hcInfimalSegment (t^2/2) (by positivity)).action =
      (hcInfimalSegment (seedEpsilon t) (by rw [← he]; positivity)).action by
        dsimp [hcInfimalSegment,pairInfimalSegment]
        rw [he]]
  rw [seedHC_apply]
  rw [seedSingle_apply sIX qIX ix_entry_shortBit t hβ]
  rw [seedDouble_apply diagonalSeedA diagonalSeedB sXI sYI qXI qYI
    xi_entry_shortBit yi_entry_shortBit _ t hA]
  rw [shortBit_zero]
  rfl

end Vienna16

