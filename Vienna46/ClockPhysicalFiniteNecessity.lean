module
public import Vienna46.ClockSupportedBernstein
public import Vienna46.PsdFamilySupportCompression
public import Vienna46.FinitePencilEndpointTests
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial

variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T] [DecidableEq A]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

noncomputable def clockEndpointOrderBudget (ι A : Type) [Fintype ι] [Fintype A]
    (s : A → ℕ) (d : ℕ) : ℕ :=
  Fintype.card (ClockPencilSupport A s) * (1 + Fintype.card (ClockPencilCoord ι A s) * d)

theorem finitePencilEndpointTests_of_physical_plusClock
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∃ m S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)) :
    ∃ (s : A → ℕ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ),
      (∀ a, s a ≤ Fintype.card (ClockRow ι)) ∧ (∀ a, (W a)ᴴ*W a=1) ∧
      ∀ d : ℕ,
        (∀ r k, ((clockRealPencil Q P J W) r k).natDegree ≤ d) →
        FinitePencilEndpointTests clockPathBasis (clockRealPencil Q P J W) clockScalarCoord
          (clockEndpointOrderBudget ι A s d) := by
  classical
  obtain ⟨N,_,F,hF,D,hK⟩ := (exists_plusClock_iff_polyKernel Q P hΔ J).mp h
  have H (a : A) := psdFamily_support_compression N (F a) (hF a)
  choose s W hd hi hPSD hLift hCommon using H
  let G (a : A) (k : Fin (N+1)) := (W a)ᴴ * F a k * W a
  let Gp (a : A) := psdBernsteinPoly N (G a)
  let B (k : Fin (N+1)) := clockGlobalBlock (fun a => G a k)
  let v := clockEncodePolynomials 1 Gp D
  have hG (a : A) (k : Fin (N+1)) : (G a k).PosSemidef := hPSD a k
  have hGp (a : A) (n : ℕ) : (matrixPolyTaylor (Gp a) n).IsHermitian :=
    psdBernsteinPoly_hermitian_coeff N (G a) (fun k => (hG a k).isHermitian) n
  have hBack : clockPencilLift W (clockPencilRealify v) = clockBernsteinPoly N F := by
    funext a
    change matrixPolyLift (W a) (clockSupportedPoly (clockPencilRealify v) a) = _
    rw [clockEncodePolynomials_block _ _ _ hGp]
    change matrixPolyLift (W a) (psdBernsteinPoly N (G a)) = _
    rw [psdBernsteinPoly_lift]
    have hh : (fun k => W a * G a k * (W a)ᴴ) = F a := funext (hLift a)
    rw [hh]
    rfl
  have hv : v clockScalarCoord=1 := rfl
  have hT : clockRealPencil Q P J W *ᵥ v=0 := by
    apply (clockRealPencil_kernel_iff Q P J W v).2
    rw [hv,Polynomial.map_one,hBack,clockEncodePolynomials_tail]
    exact hK
  have hP : polynomialHermitianPencil clockPathBasis v = psdBernsteinPoly N B :=
    clockGlobalBernstein_of_encoded N G hG D
  refine ⟨s,W,hd,hi,fun d hD => ?_⟩
  exact finitePencilEndpointTests_of_psd clockPathBasis (clockRealPencil Q P J W)
    clockScalarCoord d hD v hT hv N B (fun k => clockGlobalBlock_psd (fun a => G a k) (fun a => hG a k))
    (clockGlobalBlock_nonzero _) (clockGlobalBlock_nonzero _)
    (clockGlobalBlock_common_kernel G hCommon) hP

end Vienna46

