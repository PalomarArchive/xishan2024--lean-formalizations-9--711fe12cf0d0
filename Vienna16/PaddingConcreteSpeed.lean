module
public import Vienna16.PaddingNormalizedSpeed
public import Vienna16.PaddingCoordinateSplit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
namespace Vienna16
open scoped BigOperators

noncomputable def projectedCoordinates {m : ℕ} (A : Finset (Bits m)) (v : State m) :
    EuclideanSpace ℂ {b // b ∈ A} :=
  WithLp.toLp 2 (fun b => v b.1)

theorem projectedCoordinates_norm_sq {m : ℕ} (A : Finset (Bits m)) (v : State m) :
    ‖projectedCoordinates A v‖ ^ 2 = coordinateEnergy A v := by
  classical
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [projectedCoordinates, WithLp.ofLp_toLp, ← Complex.normSq_eq_norm_sq]
  exact Finset.sum_attach A (fun b => Complex.normSq (v b))

theorem projectedCoordinates_pulse_derivative {m : ℕ} (A : Finset (Bits m)) (P : PauliWord m)
    (v : State m) (t : ℝ) :
    HasDerivAt (fun s => projectedCoordinates A (pulse P s v))
      (projectedCoordinates A (fun b => Complex.I * pauli P (pulse P t v) b)) t := by
  classical
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : {b // b ∈ A} => ℂ)).symm
  have h : HasDerivAt (fun s (b : {b // b ∈ A}) => pulse P s v b.1)
      (fun b => Complex.I * pauli P (pulse P t v) b.1) t :=
    hasDerivAt_pi.mpr fun b => hasDerivAt_pulse_coordinate P v b.1 t
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem concrete_normalized_leaking_speed {m : ℕ} (aux : Finset (Fin m))
    (P : PauliWord m) (v : State m) (t : ℝ) (hv : energy v = 1)
    {j : Fin m} (hj : j ∈ aux) (h : (P j).flip false = true)
    (hn : projectedCoordinates (zeroAuxCoordinates aux) (pulse P t v) ≠ 0) :
    ∃ d : EuclideanSpace ℂ {b // b ∈ zeroAuxCoordinates aux},
      HasDerivAt (fun s =>
        ‖projectedCoordinates (zeroAuxCoordinates aux) (pulse P s v)‖⁻¹ •
          projectedCoordinates (zeroAuxCoordinates aux) (pulse P s v)) d t ∧
      ‖d‖ ≤ Real.sqrt (1 - coordinateEnergy (zeroAuxCoordinates aux) (pulse P t v)) /
        ‖projectedCoordinates (zeroAuxCoordinates aux) (pulse P t v)‖ := by
  obtain ⟨d, hd, hb⟩ := normalize_path_speed
    (projectedCoordinates_pulse_derivative (zeroAuxCoordinates aux) P v t) hn
  refine ⟨d, hd, hb.trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))⟩
  apply (Real.le_sqrt (norm_nonneg _) ?_).mpr
  · rw [projectedCoordinates_norm_sq]
    exact projected_leaking_pauli_speed_sq aux P v t hv hj h
  · have H := projected_leaking_pauli_speed_sq aux P v t hv hj h
    exact (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).trans H

end Vienna16
