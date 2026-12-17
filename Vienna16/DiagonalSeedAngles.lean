module
public import Vienna16.DiagonalShortcutRepair
public import Mathlib.Analysis.Asymptotics.Lemmas
@[expose] public section
namespace Vienna16
open Filter Topology
open scoped Asymptotics

noncomputable def diagonalSeedA (l : ℝ) : ℝ :=
  Real.sqrt 2/4*l^2 - 11*(Real.sqrt 2/4)/12*l^8
noncomputable def diagonalSeedB (l : ℝ) : ℝ :=
  Real.sqrt 2/4*l^2 - Real.sqrt 2/4*l^4 + 11*(Real.sqrt 2/4)/12*l^8
noncomputable def diagonalSeedC (l : ℝ) : ℝ :=
  Real.sqrt 2/2*l^2 - l^3/2 - l^5/2 - 3/8*l^9
noncomputable def diagonalSeedF (l : ℝ) : ℝ :=
  Real.sqrt 2/2*l^2 - l^3/2 - 7/24*l^9

noncomputable def diagonalSeedSignedLength (l : ℝ) : ℝ :=
  diagonalSeedA l+diagonalSeedB l+diagonalSeedC l+diagonalSeedF l+
    l^5/2+l^3+Real.sqrt 2*(l^2/2)+(Real.sqrt 2/4)*l^4+(Real.sqrt 2/4)*l^9

theorem diagonalSeedSignedLength_eq (l : ℝ) :
    diagonalSeedSignedLength l = 2*Real.sqrt 2*l^2-(2/3-Real.sqrt 2/4)*l^9 := by
  unfold diagonalSeedSignedLength diagonalSeedA diagonalSeedB diagonalSeedC diagonalSeedF
  ring

theorem diagonalSeedDeficit_pos : 0 < (2/3-Real.sqrt 2/4 : ℝ) := by
  have hh : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  linarith

theorem diagonalSeed_parameters_pos {l : ℝ} (hl : 0 < l) (hu : l < 1/4) :
    0 < diagonalSeedA l ∧ 0 < diagonalSeedB l ∧ 0 < diagonalSeedC l ∧ 0 < diagonalSeedF l := by
  have h1 : (1:ℝ) < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have h21 : l^2 ≤ 1/16 := by nlinarith
  have h31 : l^3 ≤ l^2/4 := by nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hu.le)]
  have h41 : l^4 ≤ l^2/16 := by nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.mpr h21)]
  have h51 : l^5 ≤ l^2/64 := by
    nlinarith [mul_le_mul_of_nonneg_right h41 hl.le, mul_le_mul_of_nonneg_right hu.le (show 0 ≤ l^2/16 by positivity)]
  have h81 : l^8 ≤ l^2/16 := by
    have hh := pow_le_pow_of_le_one hl.le (show l ≤ 1 by linarith) (show (4:ℕ) ≤ 8 by decide)
    exact hh.trans h41
  have h91 : l^9 ≤ l^2/64 := by
    have hh := pow_le_pow_of_le_one hl.le (show l ≤ 1 by linarith) (show (5:ℕ) ≤ 9 by decide)
    exact hh.trans h51
  have hs : 0 < Real.sqrt 2/4 := by positivity
  refine ⟨by
    unfold diagonalSeedA
    nlinarith [mul_le_mul_of_nonneg_right h81 hs.le, mul_pos (sq_pos_of_pos hl) hs],
    by
    unfold diagonalSeedB
    nlinarith [mul_le_mul_of_nonneg_right h41 hs.le, mul_pos (sq_pos_of_pos hl) hs,
      mul_nonneg hs.le (show 0 ≤ l^8 by positivity)],
    by
    unfold diagonalSeedC
    nlinarith [mul_pos (sq_pos_of_pos hl) (sub_pos.mpr h1),sq_pos_of_pos hl],
    by
    unfold diagonalSeedF
    nlinarith [mul_pos (sq_pos_of_pos hl) (sub_pos.mpr h1),sq_pos_of_pos hl]⟩

end Vienna16


