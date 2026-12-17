module
public import Vienna46.ClockBlockPathPencil
public import Vienna46.FinitePencilGluing
public import Vienna46.FiniteCoefficientPencilTests

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
open Polynomial
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ} {s : A → ℕ}

noncomputable def polynomialPencilDegree {R C : Type} [Fintype R] [Fintype C]
    (M : Matrix R C ℝ[X]) : ℕ :=
  Finset.univ.sup (fun z : R × C => (M z.1 z.2).natDegree)

theorem polynomialPencilDegree_entry_le {R C : Type} [Fintype R] [Fintype C]
    (M : Matrix R C ℝ[X]) (r : R) (x : C) :
    (M r x).natDegree ≤ polynomialPencilDegree M :=
  Finset.le_sup (f:=fun z : R × C => (M z.1 z.2).natDegree) (Finset.mem_univ (r,x))

noncomputable def clockRealPencilDegree (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) : ℕ :=
  polynomialPencilDegree (clockRealPencil Q P J W)

theorem clockRealPencilDegree_le (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (a : ClockRealEquation ι T) (x : ClockPencilCoord ι A s) :
    ((clockRealPencil Q P J W) a x).natDegree≤clockRealPencilDegree Q P J W :=
  polynomialPencilDegree_entry_le (clockRealPencil Q P J W) a x

/-- Bounded tests for one gap and one choice of orthonormal support frames.
The gap and sector grids are held fixed in this predicate. -/
def ClockFixedGapFiniteCoefficientTest (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) : Prop := by
  classical
  let n := Fintype.card (ClockPencilCoord ι A s)
  let r := Fintype.card (ClockPencilSupport A s)
  let L := n*clockRealPencilDegree Q P J W
  exact FiniteCoefficientPencilTests clockPathBasis (clockRealPencil Q P J W) clockScalarCoord L
    (r*(1+L))

theorem clockFixedGapFiniteCoefficientTest_iff_endpointTests
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) : by
      classical
      exact ClockFixedGapFiniteCoefficientTest Q P J W ↔
        FinitePencilEndpointTests clockPathBasis (clockRealPencil Q P J W) clockScalarCoord
          (Fintype.card (ClockPencilSupport A s) *
            (1+Fintype.card (ClockPencilCoord ι A s)*clockRealPencilDegree Q P J W)) := by
  classical
  exact finiteCoefficientPencilTests_iff clockPathBasis (clockRealPencil Q P J W) clockScalarCoord
    (clockRealPencilDegree Q P J W) _ (clockRealPencilDegree_le Q P J W)

theorem clockPath_scalar_eval (v : ClockPencilCoord ι A s → ℝ[X]) (t : ℝ) :
    matrixPolyEval (polynomialHermitianPencil clockPathBasis v) t (Sum.inl ()) (Sum.inl ()) =
      (((v clockScalarCoord).eval t:ℝ):ℂ) := by
  simp only [matrixPolyEval,Matrix.of_apply,clockPath_scalar,eval_map]
  exact eval₂_at_apply (p:=v clockScalarCoord) Complex.ofRealHom t

theorem clockPath_supported_bernstein (v : ClockPencilCoord ι A s → ℝ[X]) (a : A) (D N k : ℕ) :
    endpointBernMatrix (matrixPolyTaylor (clockSupportedPoly (clockPencilRealify v) a)) D N k =
      (endpointBernMatrix (matrixPolyTaylor (polynomialHermitianPencil clockPathBasis v)) D N k).submatrix
        (fun i=>Sum.inr ⟨a,i⟩) (fun i=>Sum.inr ⟨a,i⟩) := by
  apply Matrix.ext
  intro i j
  simp only [endpointBernMatrix,matrixPolyTaylor,Matrix.submatrix_apply,Matrix.sum_apply,
    Matrix.smul_apply,Matrix.of_apply,clockPath_supported]

/-- Passing the fixed-gap finite coefficient test on the chosen supports
produces an actual finite-dimensional Gram implementation. -/
theorem plusClock_of_fixedGapFiniteCoefficientTest
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0<Δ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (hTest : ClockFixedGapFiniteCoefficientTest Q P J W) :
    ∃ m S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim) := by
  classical
  let R := clockRealPencil Q P J W
  have H := (clockFixedGapFiniteCoefficientTest_iff_endpointTests Q P J W).mp hTest
  obtain ⟨v,B,N₀,hv,hs,hBN₀,hB,hPSD⟩ := psd_bernstein_pencil_of_finite_tests
    clockPathBasis clockPathBasis_hermitian R clockScalarCoord _ (Sum.inl ()) clockPath_scalar_eval H
  let F (a : A) := clockSupportedPoly (clockPencilRealify v) a
  let G (a : A) := matrixPolyLift (W a) (F a)
  let N := max N₀ (2*M)
  have hN₀ : N₀≤N := le_max_left _ _
  have hBN : B≤N := hBN₀.le.trans hN₀
  have hG (a : A) (i j : ClockRow ι) : (G a i j).natDegree≤B := by
    have hFa (i j : Fin (s a)) : (F a i j).natDegree≤B := by
      simpa only [clockPath_supported,F] using hB (Sum.inr ⟨a,i⟩) (Sum.inr ⟨a,j⟩)
    exact matrixPolyLift_degree_le (W a) (F a) B hFa i j
  have hK : PlusClockPolynomialKernel Q P J 1 (fun a i j=>G a i j) (clockPencilTail (clockPencilRealify v)) := by
    have h := (clockRealPencil_kernel_iff Q P J W v).mp hv
    rw [hs,Polynomial.map_one] at h
    change PlusClockPolynomialKernel Q P J 1 (clockPencilLift W (clockPencilRealify v))
      (clockPencilTail (clockPencilRealify v))
    exact h
  let C : BernsteinFamily ι A N := fun a k=>endpointBernMatrix (matrixPolyTaylor (G a)) B N k.val
  apply (exists_plusClock_iff_polyKernel Q P hΔ J).mpr
  refine ⟨N,le_max_right _ _,C,?_,clockPencilTail (clockPencilRealify v),?_⟩
  · intro a k
    change (endpointBernMatrix (matrixPolyTaylor (matrixPolyLift (W a) (F a))) B N k.val).PosSemidef
    rw [endpointBernMatrix_lift]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same _ (W a)
    rw [show endpointBernMatrix (matrixPolyTaylor (F a)) B N k.val = _ from
      clockPath_supported_bernstein v a B N k.val]
    exact (hPSD N hN₀ k.val (Nat.le_of_lt_succ k.isLt)).submatrix (fun i=>Sum.inr ⟨a,i⟩)
  · rw [show clockBernsteinPoly N C = fun a i j=>G a i j from clockBernsteinPoly_of_Taylor G B N hG hBN]
    exact hK

#print axioms Vienna46.plusClock_of_fixedGapFiniteCoefficientTest
end Vienna46

