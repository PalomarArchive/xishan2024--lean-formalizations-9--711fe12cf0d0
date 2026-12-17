module
public import Vienna46.ClockPencilRingPredicates

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
set_option maxHeartbeats 1200000

abbrev ClockRealMatrix (I J : Type) := Matrix I J (ℝ × ℝ)

def clockMatrixFromReIm {I J : Type} (X : ClockRealMatrix I J) : Matrix I J ℂ :=
  fun i j => ⟨(X i j).1,(X i j).2⟩

def clockMatrixToReIm {I J : Type} (X : Matrix I J ℂ) : ClockRealMatrix I J :=
  fun i j => ((X i j).re,(X i j).im)

@[simp] theorem clockMatrixFromToReIm {I J : Type} (X : Matrix I J ℂ) :
    clockMatrixFromReIm (clockMatrixToReIm X) = X := rfl

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]

/-- Real-array tests for the finite pencil criterion. Degrees, the number of
kernel vectors and endpoint orders are finite indices. Positivity uses real
ring predicates, and all polynomial identities have bounded coefficient tests. -/
def FinitePencilRingTests (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (d L D : ℕ) : Prop :=
  let K := Fintype.card I*(L+1)
  let B := K*(L+1)
  ∃ k : Fin (K+1), ∃ G : Fin k.val → I → Fin (L+1) → ℝ,
    let g := fun a x => clockPolyOf L (G a x)
    (∀ q a (j : Fin (d+L+1)), ((T *ᵥ g q) a).coeff j.val = 0) ∧
    (∃ C : Fin k.val → Fin (B+1) → ℝ,
      ∀ j : Fin (B+L+1), (pencilPolyCombo g (fun q => clockPolyOf B (C q)) i₀).coeff j.val =
        if j.val = 0 then 1 else 0) ∧
    (∀ t : ℝ, 0<t → t<1 → ∃ c : Fin k.val → ℝ,
      ClockMatrixRealPositive
        (matrixPolyEval (polynomialHermitianPencil E (pencilPolyCombo g (fun q=>Polynomial.C (c q)))) t)) ∧
    (∃ (C : Fin k.val → Fin (D+1) → ℝ) (U V : ClockRealMatrix J J) (ord : J → Fin (D+1)),
      let c := fun q => clockPolyOf D (C q)
      0<(pencilPolyCombo g c i₀).eval 0 ∧
      ClockRealEndpointTest (matrixPolyTaylor (polynomialHermitianPencil E (pencilPolyCombo g c)))
        D (clockMatrixFromReIm U) (clockMatrixFromReIm V) ord) ∧
    (∃ (C : Fin k.val → Fin (D+1) → ℝ) (U V : ClockRealMatrix J J) (ord : J → Fin (D+1)),
      let c := fun q => clockPolyOf D (C q)
      0<(pencilPolyCombo g c i₀).eval 1 ∧
      ClockRealEndpointTest (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E (pencilPolyCombo g c))))
        D (clockMatrixFromReIm U) (clockMatrixFromReIm V) ord)

omit [Fintype A] in
theorem finitePencilRingTests_iff (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (d L D : ℕ) (hT : ∀ a x, (T a x).natDegree ≤ d) :
    FinitePencilRingTests E T i₀ d L D ↔ FinitePencilVectorTests E T i₀ L D := by
  constructor
  · rintro ⟨k,G,hT',⟨C,hC⟩,hInt,⟨CL,UL,VL,dL,pL,fL⟩,⟨CR,UR,VR,dR,pR,fR⟩⟩
    refine ⟨k.val,Nat.le_of_lt_succ k.isLt,G,?_,⟨C,?_⟩,?_,?_,?_⟩
    · intro q
      exact (clockPencilKernel_coeff_iff T _ d L hT (fun _ => clockPolyOf_degree _ _)).mpr (hT' q)
    · exact (clockPencilNormalizer_coeff_iff _ _ i₀ L _ (fun _ => clockPolyOf_degree _ _)
        (fun _ => clockPolyOf_degree _ _)).mpr hC
    · intro t ht ht'
      obtain ⟨c,hc⟩ := hInt t ht ht'
      exact ⟨c,(clockMatrixRealPositive_iff _).mp hc⟩
    · exact ⟨CL,clockMatrixFromReIm UL,clockMatrixFromReIm VL,dL,pL,
        (clockRealEndpointTest_iff _ _ _ _ _).mp fL⟩
    · exact ⟨CR,clockMatrixFromReIm UR,clockMatrixFromReIm VR,dR,pR,
        (clockRealEndpointTest_iff _ _ _ _ _).mp fR⟩
  · rintro ⟨k,hk,G,hT',⟨C,hC⟩,hInt,⟨CL,UL,VL,dL,pL,fL⟩,⟨CR,UR,VR,dR,pR,fR⟩⟩
    refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,G,?_,⟨C,?_⟩,?_,?_,?_⟩
    · intro q
      exact (clockPencilKernel_coeff_iff T _ d L hT (fun _ => clockPolyOf_degree _ _)).mp (hT' q)
    · exact (clockPencilNormalizer_coeff_iff _ _ i₀ L _ (fun _ => clockPolyOf_degree _ _)
        (fun _ => clockPolyOf_degree _ _)).mp hC
    · intro t ht ht'
      obtain ⟨c,hc⟩ := hInt t ht ht'
      exact ⟨c,(clockMatrixRealPositive_iff _).mpr hc⟩
    · exact ⟨CL,clockMatrixToReIm UL,clockMatrixToReIm VL,dL,pL,
        (clockRealEndpointTest_iff _ _ _ _ _).mpr fL⟩
    · exact ⟨CR,clockMatrixToReIm UR,clockMatrixToReIm VR,dR,pR,
        (clockRealEndpointTest_iff _ _ _ _ _).mpr fR⟩

section
variable {ι T₀ : Type} [Fintype ι] [Fintype T₀]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

def ClockFixedGapRingTest (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T₀)
    (J₀ : Matrix (ι×ι) (ι×ι) ℂ) : Prop := by
  classical
  let d := clockUniformPencilDegree Q P
  exact ∃ (s : A → Fin (Fintype.card (ClockRow ι)+1))
    (W₀ : ∀ a, ClockRealMatrix (ClockRow ι) (Fin (s a).val)),
    let r : A → ℕ := fun a => (s a).val
    let W := fun a => clockMatrixFromReIm (W₀ a)
    let L := Fintype.card (ClockPencilCoord ι A r)*d
    let B := Fintype.card (ClockPencilSupport A r)*(1+L)
    (∀ a, (W a)ᴴ*W a = 1) ∧
    FinitePencilRingTests clockPathBasis (clockRealPencil Q P J₀ W) clockScalarCoord d L B

theorem plusClock_iff_fixedGapRingTest (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T₀)
    (hΔ : 0<Δ) (J₀ : Matrix (ι×ι) (ι×ι) ℂ) :
    (∃ m S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J₀) S dim)) ↔
    ClockFixedGapRingTest Q P J₀ := by
  classical
  rw [plusClock_iff_uniformClockGapCoefficientTest Q P hΔ J₀]
  constructor
  · rintro ⟨s,W,hs,hW,hTest⟩
    refine ⟨fun a => ⟨s a,Nat.lt_succ_of_le (hs a)⟩,fun a => clockMatrixToReIm (W a),hW,?_⟩
    exact (finitePencilRingTests_iff _ _ _ _ _ _ (clockRealPencil_degree_uniform Q P J₀ W)).mpr
      ((finitePencilVectorTests_iff _ _ _ _ _).mpr hTest)
  · rintro ⟨s,W,hW,hTest⟩
    let S (a : A) := (s a).val
    let W' (a : A) : Matrix (ClockRow ι) (Fin (S a)) ℂ := clockMatrixFromReIm (W a)
    refine ⟨S,W',fun a => Nat.le_of_lt_succ (s a).isLt,hW,?_⟩
    exact (finitePencilVectorTests_iff _ _ _ _ _).mp
      ((finitePencilRingTests_iff _ _ _ _ _ _ (clockRealPencil_degree_uniform Q P J₀ W')).mp hTest)
end

#print axioms plusClock_iff_fixedGapRingTest
end Vienna46
