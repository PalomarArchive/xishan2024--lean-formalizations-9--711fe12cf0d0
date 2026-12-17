module
public import Vienna16.CalibrationGlobal
public import Vienna16.DiagonalBlochValues
public import Vienna16.DiagonalCalibrationValues

@[expose] public section
namespace Vienna16

noncomputable def oneQubitCalibration (v : State 1) : ℝ :=
  blochCalibration (blochX v) (blochY v) (blochZ v)

theorem oneQubitCalibration_sameRay {v w : State 1} (H : sameRay v w) :
    oneQubitCalibration v = oneQubitCalibration w := by
  obtain ⟨z,hz,H⟩ := H
  have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq,hz,one_pow]
  have hz' : (star z)*z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hn]
    rfl
  have hxy : star (v (oneBit false)) * v (oneBit true) =
      star (w (oneBit false)) * w (oneBit true) := by
    simp_rw [H,star_mul]
    calc
      _ = (star z*z)*(star (w (oneBit false)) * w (oneBit true)) := by ring
      _ = _ := by rw [hz',one_mul]
  unfold oneQubitCalibration blochX blochY blochZ
  simp only [hxy]
  congr 1
  simp only [H,map_mul,hn,one_mul]

theorem oneQubitCalibration_zero : oneQubitCalibration (zeroKet 1) = 0 := by
  have hn : (fun _ : Fin 1 => false) ≠ oneBit true := by
    intro H; exact Bool.noConfusion (congrFun H 0)
  have Hl : zeroKet 1 (oneBit false) = 1 := by unfold zeroKet basis; rw [ite_eq_left (show (fun _ : Fin 1 => false) = oneBit false from rfl)]
  have Hr : zeroKet 1 (oneBit true) = 0 := by unfold zeroKet basis; rw [ite_eq_right hn]
  simp [oneQubitCalibration,blochCalibration,blochX,blochY,blochZ,northernSectorCalibration,
    northCalibrationB,Hl,Hr,Real.arcsin_one]
  ring

theorem oneQubitCalibration_run_le (c : Circuit 1) (v : State 1) (hv : energy v=1) :
    oneQubitCalibration (run c v) - oneQubitCalibration v ≤ circuitCost c := by
  induction c generalizing v with
  | nil => simp [run,circuitCost]
  | cons g c ih =>
    have hP : g.1 = (fun _ => g.1 0) := by
      funext j
      fin_cases j
      rfl
    have hh := blochCalibration_pulse_one_lipschitz (g.1 0) v g.2 hv
    have H := ih (pulse g.1 g.2 v) ((energy_pulse _ _ _).trans hv)
    have hG : (oneQubitCalibration (pulse g.1 g.2 v) - oneQubitCalibration v) ≤ |g.2| := by
      rw [hP]
      exact (le_abs_self _).trans hh
    change oneQubitCalibration (run c (pulse g.1 g.2 v)) - oneQubitCalibration v ≤
      |g.2|+circuitCost c
    linarith

theorem oneQubitCalibration_le_prepCost (v : State 1) (hv : energy v=1) :
    oneQubitCalibration v ≤ prepCost v := by
  apply le_csInf (reachable_cost_nonempty _ hv)
  rintro a ⟨c,hc,rfl⟩
  have H := oneQubitCalibration_run_le c (zeroKet 1) (energy_basis _)
  rw [oneQubitCalibration_sameRay hc,oneQubitCalibration_zero,sub_zero] at H
  exact H

theorem diagonalCalibrationRaw_le_prepCost (t : ℝ) (ht : 0 ≤ t) (ht' : t < Real.pi/2) :
    diagonalCalibrationRaw t ≤ prepCost (diagonalHead t) := by
  have H := oneQubitCalibration_le_prepCost (diagonalHead t) (norm_diagonalHead t)
  obtain ⟨hx,hy,hz⟩ := diagonalHead_bloch t
  have ha : 0 ≤ diagonalLatitude t := by
    unfold diagonalLatitude
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (Real.sqrt_nonneg _)
  unfold oneQubitCalibration blochCalibration at H
  rw [hx,hy,hz,min_self,abs_of_nonneg ha] at H
  exact H

end Vienna16

#print axioms Vienna16.diagonalCalibrationRaw_le_prepCost
