module
public import Vienna46.ClockHermitianCoordinates
public import Vienna46.ClockMatrixPolyLift
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix Polynomial
open Polynomial

abbrev ClockHermSupport (A : Type) (s : A → ℕ) := Σ a : A, ClockHermCoord (Fin (s a))
abbrev ClockTailCoord (ι : Type) := (ι×ι) × (ι×ι) × Bool
abbrev ClockPencilCoord (ι A : Type) (s : A → ℕ) :=
  Option (ClockHermSupport A s) ⊕ ClockTailCoord ι
abbrev ClockEquation (ι T : Type) := (T × ι × ι) ⊕ ((ι×ι) × (ι×ι))

def clockScalarCoord {ι A : Type} {s : A → ℕ} : ClockPencilCoord ι A s := Sum.inl none
def clockBlockCoord {ι A : Type} {s : A → ℕ} (a : A) (k : ClockHermCoord (Fin (s a))) :
    ClockPencilCoord ι A s := Sum.inl (some ⟨a,k⟩)
def clockTailIndex {ι A : Type} {s : A → ℕ} (x y : ι×ι) (b : Bool) :
    ClockPencilCoord ι A s := Sum.inr (x,y,b)

noncomputable def clockSupportedPoly {ι A : Type} {s : A → ℕ}
    (v : ClockPencilCoord ι A s → ℂ[X]) (a : A) : Matrix (Fin (s a)) (Fin (s a)) ℂ[X] :=
  Matrix.of fun i j => ∑ k, C (clockHermBasis k i j)*v (clockBlockCoord a k)

noncomputable def clockPencilLift {ι A : Type} {s : A → ℕ} (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (v : ClockPencilCoord ι A s → ℂ[X]) : ClockPolyMatrix ι A :=
  fun a => matrixPolyLift (W a) (clockSupportedPoly v a)

noncomputable def clockPencilTail {ι A : Type} {s : A → ℕ}
    (v : ClockPencilCoord ι A s → ℂ[X]) (x y : ι×ι) : ℂ[X] :=
  v (clockTailIndex x y false) + C Complex.I*v (clockTailIndex x y true)

section
variable {ι A T : Type} [Fintype ι] [Fintype A] {s : A → ℕ}
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
variable (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
variable (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)

noncomputable def clockPencilResidual (r : ClockEquation ι T)
    (v : ClockPencilCoord ι A s → ℂ[X]) : ℂ[X] :=
  match r with
  | Sum.inl (τ,i,i') =>
    clockClearedLHS Q P (clockClearingBound Q P) (clockPencilLift W v) τ i i' -
      v clockScalarCoord * clockClearedRHS Q P (clockClearingBound Q P) τ i i'
  | Sum.inr (x,y) =>
    (∑ a, clockPencilLift W v a (row x.1 () () x.2) (row y.1 () () y.2)) -
      C (((1/(4^M) : ℝ):ℂ) * J x y)*v clockScalarCoord -
      (X-C (1/((2:ℕ):ℂ)))*clockPencilTail v x y

theorem clockPencilResidual_zero_iff (v : ClockPencilCoord ι A s → ℂ[X]) :
    (∀ r, clockPencilResidual Q P J W r v=0) ↔
      PlusClockPolynomialKernel Q P J (v clockScalarCoord) (clockPencilLift W v) (clockPencilTail v) := by
  constructor
  · intro h
    exact ⟨fun τ i i' => sub_eq_zero.mp (h (Sum.inl (τ,i,i'))),
      fun x y => sub_eq_zero.mp (h (Sum.inr (x,y)))⟩
  · rintro ⟨h1,h2⟩ (⟨τ,i,i'⟩|⟨x,y⟩)
    · exact sub_eq_zero.mpr (h1 τ i i')
    · exact sub_eq_zero.mpr (h2 x y)


omit [Fintype ι] [Fintype A] in
theorem clockSupportedPoly_add (v w : ClockPencilCoord ι A s → ℂ[X]) (a : A) :
    clockSupportedPoly (v+w) a = clockSupportedPoly v a + clockSupportedPoly w a := by
  ext i j
  simp [clockSupportedPoly,mul_add,Finset.sum_add_distrib]

omit [Fintype ι] [Fintype A] in
theorem clockSupportedPoly_smul (b : ℂ[X]) (v : ClockPencilCoord ι A s → ℂ[X]) (a : A) :
    clockSupportedPoly (b • v) a = b • clockSupportedPoly v a := by
  apply Matrix.ext
  intro i j
  simp only [clockSupportedPoly,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

omit [Fintype ι] [Fintype A] in
theorem clockPencilLift_add (v w : ClockPencilCoord ι A s → ℂ[X]) (a : A) :
    clockPencilLift W (v+w) a = clockPencilLift W v a + clockPencilLift W w a := by
  simp [clockPencilLift,clockSupportedPoly_add,matrixPolyLift,Matrix.mul_add,Matrix.add_mul] <;> rfl

omit [Fintype ι] [Fintype A] in
theorem clockPencilLift_smul (b : ℂ[X]) (v : ClockPencilCoord ι A s → ℂ[X]) (a : A) :
    clockPencilLift W (b • v) a = b • clockPencilLift W v a := by
  simp [clockPencilLift,clockSupportedPoly_smul,matrixPolyLift,Matrix.mul_smul,Matrix.smul_mul] <;> rfl

theorem clock_ite_distrib {R : Type*} [AddZeroClass R] {p : Prop} [Decidable p] (x y : R) :
    (if p then x+y else 0)=(if p then x else 0)+(if p then y else 0) := by
  by_cases h : p <;> simp [h]

theorem clockPencilResidual_add (r : ClockEquation ι T) (v w : ClockPencilCoord ι A s → ℂ[X]) :
    clockPencilResidual Q P J W r (v+w) = clockPencilResidual Q P J W r v +
      clockPencilResidual Q P J W r w := by
  classical
  rcases r with ⟨τ,i,i'⟩|⟨x,y⟩ <;>
    simp only [clockPencilResidual,clockPencilLift_add,clockPencilTail,clockClearedLHS,
      Pi.add_apply,mul_add,add_mul,clock_ite_distrib,Finset.sum_add_distrib] <;> ring

theorem clockPencilResidual_smul (r : ClockEquation ι T) (b : ℂ[X]) (v : ClockPencilCoord ι A s → ℂ[X]) :
    clockPencilResidual Q P J W r (b • v) = b * clockPencilResidual Q P J W r v := by
  classical
  have H (b d p : ℂ[X]) : b*(d*p) = d*(b*p) := by ring
  rcases r with ⟨τ,i,i'⟩|⟨x,y⟩ <;>
    simp only [clockPencilResidual,clockPencilLift_smul,clockPencilTail,clockClearedLHS,
      Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_sub,mul_add,mul_ite,mul_zero] <;>
    try simp only [H] <;> ring_nf

noncomputable def clockPencilResidualLinear (r : ClockEquation ι T) :
    (ClockPencilCoord ι A s → ℂ[X]) →ₗ[ℂ[X]] ℂ[X] where
  toFun := clockPencilResidual Q P J W r
  map_add' v w := clockPencilResidual_add Q P J W r v w
  map_smul' a v := clockPencilResidual_smul Q P J W r a v

noncomputable def clockPencilComplex (r : ClockEquation ι T) (k : ClockPencilCoord ι A s) : ℂ[X] := by
  classical
  exact clockPencilResidualLinear Q P J W r (Pi.single k 1)

theorem clockPencilResidual_eq_sum (r : ClockEquation ι T) (v : ClockPencilCoord ι A s → ℂ[X]) :
    clockPencilResidual Q P J W r v = ∑ k, clockPencilComplex Q P J W r k * v k := by
  classical
  let f := clockPencilResidualLinear Q P J W r
  have hv : (∑ k, v k • (Pi.single k (1:ℂ[X]) : ClockPencilCoord ι A s → ℂ[X])) = v := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  change f v = _
  rw [← hv,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,hv,mul_comm]
  rfl

end

end Vienna46

