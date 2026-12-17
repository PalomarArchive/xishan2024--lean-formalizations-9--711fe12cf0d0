module
public import Vienna16.DiagonalSouthernPulse
public import Vienna16.DiagonalGateCalibration
@[expose] public section
namespace Vienna16

noncomputable def diagonalCalibrationRaw (t : ℝ) : ℝ :=
  northernSectorCalibration (Real.sin (2*t)/Real.sqrt 2) (Real.cos (2*t))

theorem diagonalCalibrationRaw_north {s : ℝ} (hs : 0 ≤ s) (hsπ : s ≤ Real.pi/4) :
    diagonalCalibrationRaw s = Real.sqrt 2*s := by
  rcases hs.eq_or_lt with h0|h0
  · have hs0 : s=0 := h0.symm
    subst s
    simp [diagonalCalibrationRaw,northernSectorCalibration,northCalibrationB,Real.arcsin_one]
    ring
  obtain ⟨hθ,hR,_,hCos⟩ := southernSwitch_trig h0 hsπ
  let y := Real.sin (2*s)/Real.sqrt 2
  let r := Real.sqrt (1-y^2)
  let θ := southernSwitchAngle s
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hy : y = Real.sqrt 2*Real.cos s*Real.sin s := by
    dsimp [y]
    rw [Real.sin_two_mul]
    field_simp
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [congrArg (fun x : ℝ => Real.cos s * Real.sin s * x) hh]
  have hCos' : Real.cos θ = y/r := by
    rw [hy]
    exact hCos
  have hArcsin : Real.arcsin (y/r)=Real.pi/2-θ := by
    rw [← hCos',← Real.sin_pi_div_two_sub,Real.arcsin_sin]
    · have hmax : θ ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
      linarith [Real.pi_pos]
    · linarith
  have hysin : Real.sqrt 2*y=Real.sin (2*s) := by
    dsimp [y]
    field_simp
  have hAsin : Real.arcsin (Real.sqrt 2*y)=2*s := by
    rw [hysin,Real.arcsin_sin]
    · linarith [Real.pi_pos]
    · linarith
  change northernSectorCalibration y (Real.cos (2*s)) = _
  unfold northernSectorCalibration northCalibrationB
  change Real.pi/4 + (Real.arcsin (Real.sqrt 2*y)/Real.sqrt 2 - Real.arcsin (y/r)/2) -
    θ/2 = _
  rw [hArcsin,hAsin]
  field_simp
  nlinarith [congrArg (fun x : ℝ => s*x) (Real.sq_sqrt (by norm_num : (0:ℝ)≤2))]

theorem diagonalCalibrationRaw_south (s : ℝ) :
    diagonalCalibrationRaw (Real.pi/2-s)=diagonalCalibrationRaw s+southernSwitchAngle s := by
  unfold diagonalCalibrationRaw northernSectorCalibration southernSwitchAngle
  rw [show 2*(Real.pi/2-s)=Real.pi-2*s by ring,Real.sin_pi_sub,Real.cos_pi_sub,
    neg_div,Real.arcsin_neg]
  ring

end Vienna16

