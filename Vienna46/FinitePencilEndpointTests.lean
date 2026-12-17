module
public import Vienna46.BoundedPencilEndpointFlag
public import Vienna46.PsdBernsteinInterior

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
open Polynomial
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]

def FinitePencilEndpointTests (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (J₀ : ℕ) : Prop :=
  (∃ w : I → ℝ[X], T *ᵥ w=0 ∧ w i₀=1) ∧
  (∀ t : ℝ, 0<t → t<1 → ∃ w : I → ℝ[X], T *ᵥ w=0 ∧
    (matrixPolyEval (polynomialHermitianPencil E w) t).PosDef) ∧
  (∃ (w : I → ℝ[X]) (U V : Matrix J J ℂ) (order : J → ℕ),
    T *ᵥ w=0 ∧ 0<(w i₀).eval 0 ∧
    bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E w)) J₀ U V order) ∧
  (∃ (w : I → ℝ[X]) (U V : Matrix J J ℂ) (order : J → ℕ),
    T *ᵥ w=0 ∧ 0<(w i₀).eval 1 ∧
    bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E w))) J₀ U V order)

/-- A normalized PSD Bernstein witness on the chosen supports satisfies the
necessary pointwise and bounded-jet tests in the manuscript. -/
theorem finitePencilEndpointTests_of_psd (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (L : ℕ) (hL : ∀ a x, (T a x).natDegree≤L)
    (w : I → ℝ[X]) (hw : T *ᵥ w=0) (hi : w i₀=1)
    (N : ℕ) (F : Fin (N+1) → Matrix J J ℂ)
    (hF : ∀ k, (F k).PosSemidef) (hF0 : F 0≠0) (hF1 : F (0 : Fin (N+1)).rev≠0)
    (hcommon : ∀ z : J → ℂ, (∀ k, F k *ᵥ z=0) → z=0)
    (hP : polynomialHermitianPencil E w = psdBernsteinPoly N F) :
    FinitePencilEndpointTests E T i₀ (Fintype.card J*(1+Fintype.card I*L)) := by
  classical
  obtain ⟨UL,dL,hfl,h0⟩ := psdBernsteinPoly_endpointFlag N F hF hF0 hcommon
  have hrev (z : J → ℂ) (hz : ∀ k : Fin (N+1), F k.rev *ᵥ z=0) : z=0 :=
    hcommon z (fun k=>by simpa using hz k.rev)
  obtain ⟨UR,dR,hfr,h1⟩ := psdBernsteinPoly_endpointFlag N (fun k=>F k.rev) (fun k=>hF k.rev) hF1 hrev
  have hPL : bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E w)) N UL ULᴴ dL := by
    rw [hP]; exact hfl
  have hPR : bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E w))) N UR URᴴ dR := by
    rw [hP,psdBernsteinPoly_flip]; exact hfr
  obtain ⟨wL,dL',hwL,heL,hL'⟩ := boundedPolynomialPencil_endpoint_flag E T N L hL w hw UL ULᴴ dL hPL h0
  obtain ⟨wR,dR',hwR,heR,hR'⟩ := boundedPolynomialPencil_right_endpoint_flag E T N L hL w hw UR URᴴ dR hPR h1
  refine ⟨⟨w,hw,hi⟩,?_,⟨wL,UL,ULᴴ,dL',hwL,?_,hL'⟩,⟨wR,UR,URᴴ,dR',hwR,?_,hR'⟩⟩
  · intro t ht ht'
    refine ⟨w,hw,?_⟩
    rw [hP]
    exact psdBernsteinPoly_posDef_interior N F hF hcommon t ht ht'
  · rw [heL i₀,hi,eval_one]
    exact zero_lt_one
  · rw [heR i₀,hi,eval_one]
    exact zero_lt_one

#print axioms Vienna46.finitePencilEndpointTests_of_psd
end Vienna46

