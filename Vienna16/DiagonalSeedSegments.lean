module
public import Vienna16.ShortcutSegments
public import Vienna16.ShortcutPhysicalAxes
public import Vienna16.ShortcutExactPair
public import Vienna16.DiagonalSeedAngles
@[expose] public section
namespace Vienna16
open scoped Matrix

noncomputable def pairInfimalSegment {m : ℕ} (P Q : PauliWord m) (a b r : ℝ)
    (hAnti : pauliGenerator P * pauliGenerator Q + pauliGenerator Q * pauliGenerator P = 0)
    (hr : 0 < r) (hsq : r^2=a^2+b^2) : InfimalSegment m :=
  ⟨fun v => cubicRotation (normalizedPair P Q a b r) r *ᵥ v, |a|+|b|,
    fun ε hε => exactPair_circuit P Q a b r hAnti hr hsq ε hε⟩

noncomputable def localPairInfimalSegment {m : ℕ} (P Q : PauliWord m) (a b : ℝ)
    (hAnti : pauliGenerator P * pauliGenerator Q + pauliGenerator Q * pauliGenerator P = 0)
    (ha : 0 < a) : InfimalSegment m :=
  pairInfimalSegment P Q a b (Real.sqrt (a^2+b^2)) hAnti
    (Real.sqrt_pos_of_pos (by nlinarith [sq_pos_of_pos ha,sq_nonneg b]))
    (Real.sq_sqrt (by positivity))

noncomputable def hcInfimalSegment (ε : ℝ) (hε : 0 < ε) : InfimalSegment 2 :=
  pairInfimalSegment sXZ sYI (ε/Real.sqrt 2) (-ε/Real.sqrt 2) ε
    (diagonalAxes_anticommute _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))) hε (by
      have hS : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      ring)

noncomputable def diagonalSeedSegments (t : ℝ) (ht : 0 < t) (hlim : t < 1/4) :
    List (InfimalSegment 2) :=
  [localPairInfimalSegment sXI sYI (diagonalSeedA t) (-diagonalSeedB t)
      (diagonalAxes_anticommute _ _ (Or.inl ⟨rfl,rfl⟩)) (diagonalSeed_parameters_pos ht hlim).1,
    pauliInfimalSegment sIX (t^5/2),
    hcInfimalSegment (t^2/2) (by positivity),
    pauliInfimalSegment sIY (-(t^3/2)),
    pauliInfimalSegment sYZ (-((Real.sqrt 2/4)*t^4)),
    pauliInfimalSegment sIX (t^3/2),
    localPairInfimalSegment sIX sIY (diagonalSeedC t) (-diagonalSeedF t)
      (diagonalAxes_anticommute _ _ (Or.inr (Or.inl ⟨rfl,rfl⟩)))
      (diagonalSeed_parameters_pos ht hlim).2.2.1,
    pauliInfimalSegment sXX ((Real.sqrt 2/4)*t^9)]

theorem diagonalSeedSegments_cost (t : ℝ) (ht : 0 < t) (hlim : t < 1/4) :
    infimalSegmentsCost (diagonalSeedSegments t ht hlim) = diagonalSeedSignedLength t := by
  obtain ⟨hA,hB,hC,hF⟩ := diagonalSeed_parameters_pos ht hlim
  have hs : 0 < Real.sqrt 2 := by positivity
  have hm : t^2/2/Real.sqrt 2 + t^2/2/Real.sqrt 2 = Real.sqrt 2*(t^2/2) := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [diagonalSeedSegments,infimalSegmentsCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    pauliInfimalSegment,hcInfimalSegment,localPairInfimalSegment,pairInfimalSegment,abs_neg,abs_div,
    abs_of_nonneg (le_of_lt hA),abs_of_nonneg (le_of_lt hB),abs_of_nonneg (le_of_lt hC),
    abs_of_nonneg (le_of_lt hF),abs_of_nonneg hs.le, abs_of_nonneg (show 0 ≤ t^2/2 by positivity),
    abs_of_nonneg (show 0 ≤ t^3/2 by positivity),abs_of_nonneg (show 0 ≤ t^5/2 by positivity),
    abs_of_nonneg (show 0 ≤ (Real.sqrt 2/4)*t^4 by positivity),
    abs_of_nonneg (show 0 ≤ (Real.sqrt 2/4)*t^9 by positivity), diagonalSeedSignedLength]
  linarith

end Vienna16

