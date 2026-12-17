module
public import Vienna16.CalibrationOrbit
public import Vienna16.CalibrationSingular
public import Vienna16.CalibrationFiniteCrossings

@[expose] public section
namespace Vienna16
open Set Filter
open scoped Topology

noncomputable def blochCalibration (x y z : ℝ) : ℝ :=
  northernSectorCalibration (min |x| |y|) z

theorem sorted_bloch_sphere {x y z : ℝ} (hs : x^2+y^2+z^2=1) :
    (max |x| |y|)^2+(min |x| |y|)^2+z^2=1 := by
  rcases le_total |x| |y| with h|h <;>
    simp [max_eq_left h,max_eq_right h,min_eq_left h,min_eq_right h,sq_abs,add_comm,hs]

theorem blochCalibration_continuous_path {x y z : ℝ → ℝ} (hx : Continuous x)
    (hy : Continuous y) (hz : Continuous z) (hs : ∀ t, x t^2+y t^2+z t^2=1) :
    Continuous (fun t => blochCalibration (x t) (y t) (z t)) := by
  let Y := fun t => min |x t| |y t|
  have hY : Continuous Y := hx.abs.min hy.abs
  have H (t : ℝ) : Real.sqrt (1-(Y t)^2) ≠ 0 := by
    have H1 := sorted_bloch_sphere (hs t)
    have H2 := pow_le_pow_left₀ (le_min (abs_nonneg (x t)) (abs_nonneg (y t)))
      ((min_le_left |x t| |y t|).trans (le_max_left |x t| |y t|)) 2
    change (Y t)^2 ≤ (max |x t| |y t|)^2 at H2
    change (max |x t| |y t|)^2+(Y t)^2+z t^2=1 at H1
    exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (z t)])).ne'
  have hc : Continuous (fun t => Real.sqrt (1-(Y t)^2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hY.pow 2))
  have h1 : Continuous (fun t => Real.arcsin (Real.sqrt 2 * Y t) / Real.sqrt 2) :=
    (Real.continuous_arcsin.comp (continuous_const.mul hY)).div_const _
  have h2 : Continuous (fun t => Real.arcsin (Y t / Real.sqrt (1-(Y t)^2)) / 2) :=
    (Real.continuous_arcsin.comp (hY.div hc H)).div_const _
  have h3 : Continuous (fun t => Real.arcsin (z t / Real.sqrt (1-(Y t)^2)) / 2) :=
    (Real.continuous_arcsin.comp (hz.div hc H)).div_const _
  exact (continuous_const.add (h1.sub h2)).sub h3

theorem calibration_path_one_lipschitz {x y z : ℝ → ℝ}
    (hx : CalibTrig x) (hy : CalibTrig y) (hz : CalibTrig z)
    (hs : ∀ t, x t^2+y t^2+z t^2=1)
    (H : (∀ t, x t=x 0 ∧ y t=y 0 ∧ z t=z 0) ∨
      ∀ t, ∃ dx dy dz, HasDerivAt x dx t ∧ HasDerivAt y dy t ∧ HasDerivAt z dz t ∧
        RawPauliVelocity (x t) (y t) (z t) dx dy dz)
    (a b : ℝ) (hab : a ≤ b) :
    |blochCalibration (x b) (y b) (z b) - blochCalibration (x a) (y a) (z a)| ≤ b-a := by
  classical
  rcases H with hconst|hd
  · rw [(hconst a).1,(hconst a).2.1,(hconst a).2.2,(hconst b).1,(hconst b).2.1,(hconst b).2.2,
      sub_self,abs_zero]
    exact sub_nonneg.mpr hab
  rcases calibration_interior_off_finite hx hy hz hs a b with h|⟨bad,hbad⟩
  · rw [(h a).1,(h a).2.1,(h a).2.2,(h b).1,(h b).2.1,(h b).2.2,sub_self,abs_zero]
    exact sub_nonneg.mpr hab
  obtain ⟨A,hA⟩ := hx.exceptionalSet a b
  obtain ⟨B,hB⟩ := hy.exceptionalSet a b
  obtain ⟨C,hC⟩ := (hx.add hy).exceptionalSet a b
  obtain ⟨D,hD⟩ := (hx.sub hy).exceptionalSet a b
  let F := fun t => blochCalibration (x t) (y t) (z t)
  have HC : ContinuousOn F (Icc a b) := (blochCalibration_continuous_path hx.continuous hy.continuous hz.continuous hs).continuousOn
  have Hder (t : ℝ) (ht : t ∈ Ioo a b) (ht' : t ∉ bad ∪ A ∪ B ∪ C ∪ D) :
      ∃ d, HasDerivAt F d t ∧ |d| ≤ 1 := by
    have hTab : t ∈ Icc a b := Ioo_subset_Icc_self ht
    simp only [Finset.mem_union,not_or] at ht'
    have Hmem : t ∉ bad ∧ t ∉ A ∧ t ∉ B ∧ t ∉ C ∧ t ∉ D := by tauto
    obtain ⟨hbad',ha,hb,hc,he⟩ := Hmem
    obtain ⟨hpos,hstrict⟩ := hbad t hTab hbad'
    obtain ⟨swap,sx,sy,hsx,hsy,hsel⟩ :=
      sorted_abs_local (hA t hTab ha) (hB t hTab hb) (hC t hTab hc) (hD t hTab he)
    obtain ⟨dx,dy,dz,hx',hy',hz',hV⟩ := hd t
    let X := max |x t| |y t|
    let Y := min |x t| |y t|
    let DY := if swap then sx*dx else sy*dy
    have Eq := hsel.self_of_nhds
    have hyDer : HasDerivAt (fun u => min |x u| |y u|) DY t := by
      have htmp : HasDerivAt (fun u => if swap then sx*x u else sy*y u) DY t := by
        cases swap
        · exact hy'.const_mul sy
        · exact hx'.const_mul sx
      exact htmp.congr_of_eventuallyEq (hsel.mono fun u hu => hu.2)
    have hhSphere := sorted_bloch_sphere (hs t)
    have Hlocal := sectorCalibration_path_deriv hyDer hz' (y := Y) (z := z t)
      rfl rfl hpos (le_min (abs_nonneg _) (abs_nonneg _)) hstrict (by linarith)
    have hv := sorted_signed_velocity swap hsx hsy hV
    change ∃ k : ℝ, |k|=1 ∧ ((DY=k*(2*z t) ∧ dz=k*(-2*(if swap then sx*x t else sy*y t))) ∨
      (DY=0 ∧ dz=k*(2*(if swap then sy*y t else sx*x t))) ∨
      (DY=k*(-2*(if swap then sy*y t else sx*x t)) ∧ dz=0)) at hv
    rw [← Eq.1,← Eq.2] at hv
    exact ⟨_,Hlocal,sectorCalibrationDerivative_bound hpos hstrict hhSphere hv⟩
  simpa only [one_mul] using calibration_crossings_le F (bad ∪ A ∪ B ∪ C ∪ D) 1 a b hab HC Hder

theorem blochCalibration_pulse_one_lipschitz (a : Axis) (v : State 1) (t : ℝ) (hv : energy v=1) :
    let w := pulse (fun _ => a) t v
    |blochCalibration (blochX w) (blochY w) (blochZ w) -
      blochCalibration (blochX v) (blochY v) (blochZ v)| ≤ |t| := by
  let w := fun t => pulse (fun _ => a) t v
  obtain ⟨hx,hy,hz,H⟩ := bloch_pulse_orbit a v
  have hs (s : ℝ) := bloch_sphere (w s) ((energy_pulse _ _ _).trans hv)
  have Hlip (s t : ℝ) (hst : s ≤ t) :=
    calibration_path_one_lipschitz hx hy hz hs H s t hst
  rcases le_total 0 t with hp|hp
  · simpa [w,abs_of_nonneg hp] using Hlip 0 t hp
  · have h := Hlip t 0 hp
    rw [abs_sub_comm] at h
    simpa [w,abs_of_nonpos hp] using h

end Vienna16
