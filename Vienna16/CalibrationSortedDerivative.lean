module
public import Vienna16.DiagonalGateCalibration
public import Vienna16.CalibrationLocalCharts

@[expose] public section
namespace Vienna16

/-- Raw derivatives for the three Pauli generators at Bloch coordinates. -/
def RawPauliVelocity (x y z dx dy dz : ℝ) : Prop :=
  (dx=0 ∧ dy=2*z ∧ dz=-2*y) ∨
  (dx=-2*z ∧ dy=0 ∧ dz=2*x) ∨
  (dx=2*y ∧ dy=-2*x ∧ dz=0)

theorem sectorCalibrationDerivative_bound {x y z dy dz : ℝ}
    (hx : 0 < x) (hy2 : y^2 < 1/2) (hs : x^2+y^2+z^2 = 1)
    (H : ∃ k : ℝ, |k|=1 ∧ ((dy=k*(2*z) ∧ dz=k*(-2*y)) ∨
      (dy=0 ∧ dz=k*(2*x)) ∨ (dy=k*(-2*x) ∧ dz=0))) :
    |sectorCalibrationDerivative x y z dy dz| ≤ 1 := by
  let g := Real.sqrt (1-2*y^2)
  have hg : g^2 = 1-2*y^2 := Real.sq_sqrt (by linarith)
  have hsph : x^2+z^2 = 1-y^2 := by linarith
  have q := northCalibration_slope_pair (x := x) (y := y) (z := z) (g := g) (R := 1-y^2)
      (by linarith) hsph (by linarith)
  have Hx := sectorCalibration_X_slope hx hy2 hsph
  have Hy := sectorCalibration_Y_slope (y := y) (z := z) hx
  have Hz := sectorCalibration_Z_slope (z := z) hx hy2
  obtain ⟨k,hk,h|h|h⟩ := H
  · obtain ⟨rfl,rfl⟩ := h
    have Hscale : sectorCalibrationDerivative x y z (k*(2*z)) (k*(-2*y)) =
        k * sectorCalibrationDerivative x y z (2*z) (-2*y) := by
      unfold sectorCalibrationDerivative
      ring
    rw [Hscale, abs_mul,hk,one_mul,Hx]
    rw [show z*Real.sqrt (1-2*y^2)+x*y=x*y+z*g by unfold g; ring]
    nlinarith [sq_nonneg ((x*g-y*z)/(1-y^2)),sq_abs ((x*y+z*g)/(1-y^2))]
  · obtain ⟨rfl,rfl⟩ := h
    have Hscale : sectorCalibrationDerivative x y z 0 (k*(2*x)) =
        k * sectorCalibrationDerivative x y z 0 (2*x) := by
      unfold sectorCalibrationDerivative
      ring
    rw [Hscale,abs_mul,hk,one_mul,Hy,abs_neg,abs_one]
  · obtain ⟨rfl,rfl⟩ := h
    have Hscale : sectorCalibrationDerivative x y z (k*(-2*x)) 0 =
        k * sectorCalibrationDerivative x y z (-2*x) 0 := by
      unfold sectorCalibrationDerivative
      ring
    rw [Hscale,abs_mul,hk,one_mul,Hz,neg_div,abs_neg]
    change |(x*g-y*z)/(1-y^2)| ≤ 1
    nlinarith [sq_nonneg ((x*y+z*g)/(1-y^2)),sq_abs ((x*g-y*z)/(1-y^2))]

theorem sorted_signed_velocity (swap : Bool) {sx sy x y z dx dy dz : ℝ}
    (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1)
    (H : RawPauliVelocity x y z dx dy dz) :
    let X := if swap then sy*y else sx*x
    let Y := if swap then sx*x else sy*y
    let DY := if swap then sx*dx else sy*dy
    ∃ k : ℝ, |k|=1 ∧ ((DY=k*(2*z) ∧ dz=k*(-2*Y)) ∨
      (DY=0 ∧ dz=k*(2*X)) ∨ (DY=k*(-2*X) ∧ dz=0)) := by
  have hsx : sx^2=1 := by rcases hx with rfl|rfl <;> norm_num
  have hsy : sy^2=1 := by rcases hy with rfl|rfl <;> norm_num
  have hax : |sx|=1 := by rcases hx with rfl|rfl <;> norm_num
  have hay : |sy|=1 := by rcases hy with rfl|rfl <;> norm_num
  cases swap <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨sy,hay,Or.inl ⟨rfl,by nlinarith [congrArg (fun t : ℝ => t*y) hsy]⟩⟩
    · exact ⟨sx,hax,Or.inr (Or.inl ⟨by ring,by nlinarith [congrArg (fun t : ℝ => t*x) hsx]⟩)⟩
    · exact ⟨sx*sy,by simp [abs_mul,hax,hay],
        Or.inr (Or.inr ⟨by nlinarith [congrArg (fun t : ℝ => t*(x*sy)) hsx],rfl⟩)⟩
  · rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨-sy,by simp [hay],Or.inr (Or.inl ⟨by ring,
        by nlinarith [congrArg (fun t : ℝ => t*y) hsy]⟩)⟩
    · exact ⟨-sx,by simp [hax],Or.inl ⟨by ring,
        by nlinarith [congrArg (fun t : ℝ => t*x) hsx]⟩⟩
    · exact ⟨-(sx*sy),by simp [abs_mul,hax,hay],
        Or.inr (Or.inr ⟨by nlinarith [congrArg (fun t : ℝ => t*(y*sx)) hsy],rfl⟩)⟩

end Vienna16
