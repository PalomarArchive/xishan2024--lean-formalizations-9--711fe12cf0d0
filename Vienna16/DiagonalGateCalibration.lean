module
public import Vienna16.DiagonalCalibrationInterior

@[expose] public section
namespace Vienna16

/-- The calibration on the closed sector where x is the larger horizontal
coordinate and y the smaller nonnegative horizontal coordinate. -/
noncomputable def northernSectorCalibration (y z : ℝ) : ℝ :=
  Real.pi/4 + northCalibrationB y - Real.arcsin (z / Real.sqrt (1-y^2))/2

theorem sectorCalibration_path_deriv
    {Y Z : ℝ → ℝ} {t y z dy dz x : ℝ}
    (hY : HasDerivAt Y dy t) (hZ : HasDerivAt Z dz t)
    (hy' : Y t = y) (hz' : Z t = z)
    (hx : 0 < x) (hy : 0 ≤ y) (hy2 : y^2 < 1/2)
    (hsph : x^2 + z^2 = 1-y^2) :
    HasDerivAt (fun t => northernSectorCalibration (Y t) (Z t))
      (((x*Real.sqrt (1-2*y^2)-y*z)/(2*(1-y^2)*x))*dy - dz/(2*x)) t := by
  let R := Real.sqrt (1-y^2)
  let G := Real.sqrt (1-2*y^2)
  have hR2 : R^2 = 1-y^2 := Real.sq_sqrt (by linarith)
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hq : (z/R)^2 < 1 := by
    rw [div_pow,div_lt_one (by positivity),hR2]
    linarith [sq_pos_of_pos hx]
  have ha : Real.sqrt (1-(z/R)^2) = x/R := by
    have H : 1-(z/R)^2 = x^2/R^2 := by
      rw [div_pow]
      field_simp
      linarith
    rw [H,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hx.le,Real.sqrt_sq hR.le]
  have hroot := (Real.hasDerivAt_sqrt (x := 1-(Y t)^2)
    (by rw [hy']; linarith)).comp t ((hasDerivAt_const t (1:ℝ)).sub (hY.pow 2))
  have hroot' : HasDerivAt (fun u => Real.sqrt (1-(Y u)^2)) (-y*dy/R) t := by
    convert hroot using 1
    · rfl
    · rw [hy']
      norm_num
      change -(y*dy)/R = -(R⁻¹ * (1/2) * (2*y*dy))
      ring
  have hdiv := hZ.div hroot' (by simpa only [hy'] using hR.ne')
  have hArc := (Real.hasDerivAt_arcsin (x := Z t / Real.sqrt (1-(Y t)^2))
    (by rw [hy',hz']; change z/R ≠ _; intro h; rw [h] at hq; norm_num at hq)
    (by rw [hy',hz']; change z/R ≠ _; intro h; rw [h] at hq; norm_num at hq)).comp t hdiv
  have hB := (northCalibrationB_deriv (y := Y t) (hy' ▸ hy) (hy' ▸ hy2)).comp t hY
  convert ((hasDerivAt_const t (Real.pi/4)).add hB).sub (hArc.div_const 2) using 1
  · rfl
  · simp only [hy',hz',zero_add]
    rw [← hR2,Real.sqrt_sq hR.le]
    change ((x*G-y*z)/(2*R^2*x))*dy - dz/(2*x) =
      (G/(2*R^2))*dy - ((1/Real.sqrt (1-(z/R)^2))*((dz*R-z*(-y*dy/R))/R^2))/2
    rw [ha]
    field_simp
    <;> ring

noncomputable def sectorCalibrationDerivative (x y z dy dz : ℝ) : ℝ :=
  ((x*Real.sqrt (1-2*y^2)-y*z)/(2*(1-y^2)*x))*dy - dz/(2*x)

theorem sectorCalibration_X_slope {x y z : ℝ} (hx : 0 < x) (hy2 : y^2 < 1/2)
    (hsph : x^2+z^2 = 1-y^2) :
    sectorCalibrationDerivative x y z (2*z) (-2*y) =
      (z*Real.sqrt (1-2*y^2)+x*y)/(1-y^2) := by
  unfold sectorCalibrationDerivative
  have hy : (1-y^2) ≠ 0 := by linarith
  field_simp
  nlinarith [congrArg (fun A : ℝ => y*A) hsph]

theorem sectorCalibration_Y_slope {x y z : ℝ} (hx : 0 < x) :
    sectorCalibrationDerivative x y z 0 (2*x) = -1 := by
  simp only [sectorCalibrationDerivative, mul_zero,zero_sub,neg_inj]
  exact div_self (mul_ne_zero (by norm_num) hx.ne')

theorem sectorCalibration_Z_slope {x y z : ℝ} (hx : 0 < x) (hy2 : y^2 < 1/2) :
    sectorCalibrationDerivative x y z (-2*x) 0 =
      -(x*Real.sqrt (1-2*y^2)-y*z)/(1-y^2) := by
  unfold sectorCalibrationDerivative
  have hy : (1-y^2) ≠ 0 := by linarith
  field_simp
  <;> ring

end Vienna16
