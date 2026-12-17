module
public import Vienna16.RateIntervalLowConditional
public import Vienna16.SmallRayTransport
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
@[expose] public section
namespace Vienna16

noncomputable def southernSwitchAngle (s : ℝ) : ℝ :=
  Real.arcsin (Real.cos (2*s) / Real.sqrt (1-(Real.sin (2*s)/Real.sqrt 2)^2))

theorem southernSwitch_trig {s : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi/4) :
    let x := Real.sqrt 2*Real.cos s*Real.sin s
    let z := (Real.cos s)^2-(Real.sin s)^2
    let r := Real.sqrt (1-(Real.sin (2*s)/Real.sqrt 2)^2)
    0 ≤ southernSwitchAngle s ∧ 0 < r ∧
    Real.sin (southernSwitchAngle s)=z/r ∧ Real.cos (southernSwitchAngle s)=x/r := by
  dsimp
  let x := Real.sqrt 2*Real.cos s*Real.sin s
  let z := (Real.cos s)^2-(Real.sin s)^2
  let r := Real.sqrt (1-(Real.sin (2*s)/Real.sqrt 2)^2)
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hx : 0 < x := by dsimp [x]; positivity
  have hsin2 : Real.sin (2*s)/Real.sqrt 2 = x := by
    dsimp [x]
    rw [Real.sin_two_mul]
    have hS : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [congrArg (fun x : ℝ => Real.cos s * Real.sin s * x) hh]
  have hz' : Real.cos (2*s) = z := by
    rw [Real.cos_two_mul]
    dsimp [z]
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hz : 0 ≤ z := by
    rw [← hz']
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have hSphere : x^2+z^2 = 1-x^2 := by
    have hS := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hTrig := Real.sin_sq_add_cos_sq s
    dsimp [x,z]
    linear_combination
      ((Real.cos s)^2*(Real.sin s)^2)*2*hS +
      ((Real.sin s)^2+(Real.cos s)^2+1)*hTrig
  have hR : 0 < r := by
    unfold r
    rw [hsin2,← hSphere]
    positivity
  have hR2 : r^2=x^2+z^2 := by
    unfold r
    rw [hsin2,← hSphere,Real.sq_sqrt (by positivity)]
  have hzr : z/r ≤ 1 := (div_le_one hR).mpr (by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hR.le
    nlinarith [sq_nonneg x])
  have hz0 : 0 ≤ z/r := div_nonneg hz hR.le
  change 0 ≤ southernSwitchAngle s ∧ 0 < r ∧
    Real.sin (southernSwitchAngle s) = z/r ∧ Real.cos (southernSwitchAngle s)=x/r
  have hangle : southernSwitchAngle s = Real.arcsin (z/r) := by unfold southernSwitchAngle r; rw [hz']
  rw [hangle]
  refine ⟨Real.arcsin_nonneg.mpr hz0,hR,Real.sin_arcsin (by linarith) hzr,?_⟩
  rw [Real.cos_arcsin,show 1-(z/r)^2=(x/r)^2 by
    rw [div_pow,div_pow]
    field_simp
    linarith,Real.sqrt_sq (div_nonneg hx.le hR.le)]

private theorem diagonal_one_coordinate (s : ℝ) (b : Bits 1) :
    diagonalHead s b = if b 0 then Complex.exp (((Real.pi/4 : ℝ):ℂ)*Complex.I)*(Real.sin s:ℂ)
      else (Real.cos s:ℂ) := by
  rw [diagonalHead_apply]
  have h : (b=fun _ => true) ↔ b 0=true := by
    constructor
    · intro H; rw [H]
    · intro H; funext j; fin_cases j; exact H
  simp only [angleProduct,Fin.prod_univ_one,bitAmplitude,h]
  cases b 0 <;> simp

private theorem pulseY_coords (v : State 1) (θ : ℝ) :
    let y : PauliWord 1 := fun _ => Axis.y
    let z : Bits 1 := fun _ => false
    let o : Bits 1 := fun _ => true
    pulse y (-θ) v z = (Real.cos θ:ℂ)*v z-(Real.sin θ:ℂ)*v o ∧
    pulse y (-θ) v o = (Real.sin θ:ℂ)*v z+(Real.cos θ:ℂ)*v o := by
  dsimp
  constructor <;> simp only [pulse,pauli,wordPhase,Fin.prod_univ_one]
  · change (Real.cos (-θ):ℂ)*v (fun _=>false) +
      Complex.I*(Real.sin (-θ):ℂ)*((-Complex.I)*v (fun _=>true)) = _
    rw [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    linear_combination (↑(Real.sin θ)*v (fun _ : Fin 1 => true))*Complex.I_mul_I
  · change (Real.cos (-θ):ℂ)*v (fun _=>true) +
      Complex.I*(Real.sin (-θ):ℂ)*(Complex.I*v (fun _=>false)) = _
    rw [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    linear_combination -(↑(Real.sin θ)*v (fun _ : Fin 1 => false))*Complex.I_mul_I

theorem southern_diagonal_one_pulse {s : ℝ} (hs : 0 < s) (hπ : s ≤ Real.pi/4) :
    ∃ c : Circuit 1, circuitCost c = southernSwitchAngle s ∧
      sameRay (run c (diagonalHead s)) (diagonalHead (Real.pi/2-s)) := by
  let c : Circuit 1 := [(fun _ => Axis.y, -southernSwitchAngle s)]
  let ζ := Complex.exp (((Real.pi/4 : ℝ):ℂ)*Complex.I)
  let a := Real.cos s
  let b := Real.sin s
  let v := diagonalHead (Real.pi/2-s)
  let w := run c (diagonalHead s)
  let z : Bits 1 := fun _ => false
  let o : Bits 1 := fun _ => true
  obtain ⟨hθ,hr,hSin,hCos⟩ := southernSwitch_trig hs hπ
  refine ⟨c, by simp [c,circuitCost,abs_of_nonneg hθ],?_⟩
  have hb : 0 < b := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  have hζ : ζ = (↑(Real.sqrt 2):ℂ)/2*(1+Complex.I) := by
    unfold ζ
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      Real.cos_pi_div_four,Real.sin_pi_div_four]
    push_cast
    ring
  have hζSq : ζ^2 = Complex.I := by
    have hS : (↑(Real.sqrt 2):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    rw [hζ]
    linear_combination ((1+Complex.I)^2/4)*hS+(1/2:ℂ)*Complex.I_sq
  have hζr : ζ*(↑(Real.sqrt 2):ℂ) = 1+Complex.I := by
    rw [hζ]
    have hS : (↑(Real.sqrt 2):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    linear_combination ((1+Complex.I)/2)*hS
  have hvz : v z = b := by simp [v,z,diagonal_one_coordinate,Real.cos_pi_div_two_sub,b]
  have hvo : v o = ζ*a := by simp [v,o,diagonal_one_coordinate,Real.sin_pi_div_two_sub,a,ζ]
  have hwz : w z = (Real.cos (southernSwitchAngle s):ℂ)*(a:ℂ) -
      (Real.sin (southernSwitchAngle s):ℂ)*ζ*(b:ℂ) := by
    have hh := (pulseY_coords (diagonalHead s) (southernSwitchAngle s)).1
    change pulse (fun _ => Axis.y) (-southernSwitchAngle s) (diagonalHead s) z = _
    simpa [diagonal_one_coordinate,a,b,ζ,mul_assoc,z] using hh
  have hwo : w o = (Real.sin (southernSwitchAngle s):ℂ)*(a:ℂ) +
      (Real.cos (southernSwitchAngle s):ℂ)*ζ*(b:ℂ) := by
    have hh := (pulseY_coords (diagonalHead s) (southernSwitchAngle s)).2
    change pulse (fun _ => Axis.y) (-southernSwitchAngle s) (diagonalHead s) o = _
    simpa [diagonal_one_coordinate,a,b,ζ,mul_assoc,o] using hh
  have hcross : w o * v z = w z * v o := by
    let R : ℂ := (Real.sqrt (1-(Real.sin (2*s)/Real.sqrt 2)^2):ℂ)
    have hSin' : (Real.sin (southernSwitchAngle s):ℂ) = ((a:ℂ)^2-(b:ℂ)^2)/R := by
      change _ = ((Real.cos s:ℂ)^2-(Real.sin s:ℂ)^2)/R
      simpa only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow] using
        congrArg (fun x : ℝ => (x:ℂ)) hSin
    have hCos' : (Real.cos (southernSwitchAngle s):ℂ) = (↑(Real.sqrt 2):ℂ)*(a:ℂ)*(b:ℂ)/R := by
      change _ = (↑(Real.sqrt 2):ℂ)*(Real.cos s:ℂ)*(Real.sin s:ℂ)/R
      simpa only [Complex.ofReal_div,Complex.ofReal_mul] using
        congrArg (fun x : ℝ => (x:ℂ)) hCos
    rw [hvz,hvo,hwz,hwo,hSin',hCos']
    generalize hR : R = r
    have hn : r ≠ 0 := by rw [← hR]; exact Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
    linear_combination 
      ((a:ℂ)^2-(b:ℂ)^2)*(a:ℂ)*(b:ℂ)*hζSq -
      ((a:ℂ)^2-(b:ℂ)^2)*(a:ℂ)*(b:ℂ)*hζr
  let p := w z / v z
  have hb' : v z ≠ 0 := hvz ▸ Complex.ofReal_ne_zero.mpr hb.ne'
  have eqz : w z = p * v z := by rw [mul_comm]; exact (mul_div_cancel₀ _ hb').symm
  have eqo : w o = p * v o := by
    apply (mul_left_inj' hb').mp
    calc
      _ = w z * v o := hcross
      _ = _ := by rw [eqz]; ring
  have hstate : ∀ j, w j = p * v j := by
    intro j
    cases H : j 0
    · have J : j=z := by funext k; fin_cases k; exact H
      rw [J,eqz]
    · have J : j=o := by funext k; fin_cases k; exact H
      rw [J,eqo]
  have hp : ‖p‖ = 1 := by
    have hew : energy w = 1 := by simp [w,energy_run,norm_diagonalHead]
    have hev : energy v = 1 := norm_diagonalHead _
    have H : w = p • v := funext hstate
    rw [H,energy_complex_smul,hev,mul_one,Complex.normSq_eq_norm_sq] at hew
    nlinarith [norm_nonneg p]
  exact ⟨p,hp,hstate⟩

end Vienna16


