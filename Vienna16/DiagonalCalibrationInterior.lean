module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace Vienna16

noncomputable def northCalibrationB (y : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt 2 * y) / Real.sqrt 2 -
    Real.arcsin (y / Real.sqrt (1-y^2)) / 2

theorem northCalibrationB_deriv {y : ℝ} (_hy : 0 ≤ y) (hy' : y^2 < 1/2) :
    HasDerivAt northCalibrationB (Real.sqrt (1-2*y^2) / (2*(1-y^2))) y := by
  let R := Real.sqrt (1-y^2)
  let G := Real.sqrt (1-2*y^2)
  have hR2 : R^2 = 1-y^2 := Real.sq_sqrt (by linarith)
  have hG2 : G^2 = 1-2*y^2 := Real.sq_sqrt (by linarith)
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hG : 0 < G := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h22 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : (Real.sqrt 2*y)^2 < 1 := by rw [mul_pow,h22]; linarith
  have hc : (y/R)^2 < 1 := by rw [div_pow,div_lt_one (by positivity),hR2]; linarith
  have hyb : Real.sqrt (1-(Real.sqrt 2*y)^2) = G := by rw [mul_pow,h22]
  have hyc : Real.sqrt (1-(y/R)^2) = G/R := by
    have H : 1-(y/R)^2 = G^2/R^2 := by
      rw [div_pow,hG2]
      field_simp
      linarith [hR2]
    rw [H,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hG.le,Real.sqrt_sq hR.le]
  have Ha := (Real.hasDerivAt_arcsin (x := Real.sqrt 2*y)
    (by intro h; rw [h] at hb; norm_num at hb) (by intro h; rw [h] at hb; norm_num at hb)).comp y
    ((hasDerivAt_id y).const_mul (Real.sqrt 2))
  have Hb := (Real.hasDerivAt_sqrt (show 1-y^2 ≠ 0 by linarith)).comp y
    ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id y).pow 2))
  have Hd : HasDerivAt (fun x : ℝ => x / Real.sqrt (1-x^2)) (1/R^3) y := by
    convert (hasDerivAt_id y).div Hb hR.ne' using 1
    · rfl
    · simp only [Function.comp_apply,id_eq,zero_sub]
      change 1/R^3 = (1*R - y*(1/(2*R) * -(2*y^1*1)))/R^2
      field_simp
      nlinarith [hR2]
  have Hc := (Real.hasDerivAt_arcsin (x := y/R)
    (by intro h; rw [h] at hc; norm_num at hc) (by intro h; rw [h] at hc; norm_num at hc)).comp y Hd
  convert (Ha.div_const (Real.sqrt 2)).sub (Hc.div_const 2) using 1
  · rfl
  · change G/(2*(1-y^2)) =
      ((1 / Real.sqrt (1-(Real.sqrt 2*y)^2))*(Real.sqrt 2*1)) / Real.sqrt 2 -
      ((1 / Real.sqrt (1-(y/R)^2)) * (1/R^3))/2
    rw [hyb,hyc]
    rw [← hR2]
    field_simp
    nlinarith [hG2,hR2]


/-- The interior slope pair is a rotation: this algebra is independent of
which of x and y has been selected by the symmetry-reduced chart. -/
theorem northCalibration_slope_pair {x y z g R : ℝ}
    (hR : R ≠ 0) (h1 : x^2+z^2 = R) (h2 : y^2+g^2 = R) :
    ((x*y+z*g)/R)^2 + ((x*g-y*z)/R)^2 = 1 := by
  rw [div_pow,div_pow,← add_div]
  have H : (x*y+z*g)^2 + (x*g-y*z)^2 = R^2 := by
    calc
      _ = (x^2+z^2)*(y^2+g^2) := by ring
      _ = R^2 := by rw [h1,h2,pow_two]
  rw [H,div_self (pow_ne_zero _ hR)]

end Vienna16
