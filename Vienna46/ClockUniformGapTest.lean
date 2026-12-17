module
public import Vienna46.ClockFixedGapFiniteTest

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial

theorem clockClearingTerm_degree_le (B : ℕ) (q : ℤ) (hq : |q| ≤ (B : ℤ)) :
    (clockClearingTerm B q).natDegree ≤ 2*B := by
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  have hA : 0 ≤ (B:ℤ)+q := by omega
  have hB : 0 ≤ (B:ℤ)-q := by omega
  have hsum : ((B:ℤ)+q).toNat + ((B:ℤ)-q).toNat = 2*B := by omega
  unfold clockClearingTerm
  apply natDegree_mul_le.trans
  have h1 : ((1:ℂ[X])-X).natDegree ≤ 1 := (natDegree_sub_le (p := (1:ℂ[X])) (q := X)).trans (by simp)
  have hx : (X : ℂ[X]).natDegree ≤ 1 := by simp
  have hL := natDegree_pow_le_of_le ((B:ℤ)+q).toNat hx
  have hR := natDegree_pow_le_of_le ((B:ℤ)-q).toNat h1
  exact (Nat.add_le_add hL hR).trans (by simp [hsum])

variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ} {s : A → ℕ}

noncomputable def clockUniformPencilDegree (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) : ℕ :=
  2*clockClearingBound Q P + 2*M + 1

omit [Fintype T] in
theorem clockRealPencil_degree_uniform (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (r : ClockRealEquation ι T) (k : ClockPencilCoord ι A s) :
    ((clockRealPencil Q P J W) r k).natDegree ≤ clockUniformPencilDegree Q P := by
  classical
  let B := clockClearingBound Q P
  let v : ClockPencilCoord ι A s → ℂ[X] := Pi.single k 1
  have hv (x : ClockPencilCoord ι A s) : (v x).natDegree ≤ 0 := by
    by_cases h : x=k <;> simp [v,h]
  have hF (a : A) (i j : ClockRow ι) : (clockPencilLift W v a i j).natDegree ≤ 0 := by
    apply matrixPolyLift_degree_le
    intro i j
    simp only [clockSupportedPoly,Matrix.of_apply]
    apply natDegree_sum_le_of_forall_le
    intro l _
    exact (natDegree_C_mul_le _ _).trans (hv _)
  have hD (x y : ι×ι) : (clockPencilTail v x y).natDegree ≤ 0 := by
    exact (natDegree_add_le _ _).trans (max_le (hv _) ((natDegree_C_mul_le _ _).trans (hv _)))
  have hb : (clockPencilComplex Q P J W r.1 k).natDegree ≤ 2*B+2*M+1 := by
    change (clockPencilResidual Q P J W r.1 v).natDegree ≤ _
    rcases r.1 with ⟨t,i,i'⟩ | ⟨x,y⟩
    · simp only [clockPencilResidual]
      apply le_trans (natDegree_sub_le _ _)
      apply max_le
      · have hh : (clockClearedLHS Q P B (clockPencilLift W v) t i i').natDegree ≤ 2*B := by
          unfold clockClearedLHS
          apply natDegree_sum_le_of_forall_le
          intro j _
          apply natDegree_sum_le_of_forall_le
          intro a _
          split_ifs
          · exact natDegree_mul_le.trans
              ((Nat.add_le_add (clockClearingTerm_degree_le B _ (clockClearingBound_out Q P _ _))
                (hF _ _ _)).trans_eq (Nat.add_zero _))
          · simp
        exact hh.trans (by omega)
      · apply natDegree_mul_le.trans
        have H : (clockClearedRHS Q P B t i i').natDegree ≤ 2*B+2*M := by
          unfold clockClearedRHS
          split_ifs
          · have h1 : ((1:ℂ[X])-X).natDegree ≤ 1 := (natDegree_sub_le (p := (1:ℂ[X])) (q := X)).trans (by simp)
            have h2 : ((X:ℂ[X])^M).natDegree ≤ M :=
              by simp
            have h3 : (((1:ℂ[X])-X)^M).natDegree ≤ M := by simpa using natDegree_pow_le_of_le M h1
            apply natDegree_mul_le.trans
            have h4 : (clockClearingTerm B (P.inQuot i) * (X:ℂ[X])^M).natDegree ≤ 2*B+M :=
              natDegree_mul_le.trans (Nat.add_le_add
              (clockClearingTerm_degree_le B _ (clockClearingBound_in Q P i)) h2)
            exact (Nat.add_le_add h4 h3).trans (by omega)
          · simp
        exact (Nat.add_le_add (hv _) H).trans (by omega)
    · simp only [clockPencilResidual]
      apply le_trans (natDegree_sub_le _ _)
      apply max_le
      · apply le_trans (natDegree_sub_le _ _)
        apply max_le
        · apply (show (∑ a, clockPencilLift W v a (row x.1 () () x.2)
                  (row y.1 () () y.2)).natDegree ≤ 0 from
                    natDegree_sum_le_of_forall_le _ _ fun _ _ => hF _ _ _).trans
          omega
        · exact ((natDegree_C_mul_le _ _).trans (hv _)).trans (by omega)
      · have hx : (((X:ℂ[X])-C (1/2))).natDegree ≤ 1 := (natDegree_sub_le (p := (X:ℂ[X])) (q := C (1/2))).trans (by simp)
        exact (natDegree_mul_le.trans (Nat.add_le_add hx (hD _ _))).trans (by omega)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  change (clockPolyPart r.2 (clockPencilComplex Q P J W r.1 k)).coeff n = 0
  rw [clockPolyPart_coeff,coeff_eq_zero_of_natDegree_lt (hb.trans_lt hn),clockPart_zero]


/-- Any finite accepted endpoint order suffices, independently of how the
bound was obtained. -/
theorem plusClock_of_anyFiniteEndpointTests
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0<Δ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (D : ℕ)
    (H : by classical exact FinitePencilEndpointTests clockPathBasis (clockRealPencil Q P J W) clockScalarCoord D) :
    ∃ m S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim) := by
  classical
  let R := clockRealPencil Q P J W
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

/-- The same degree cap is valid for every support frame; the sizes depend
only on the discrete grids and chosen support ranks. -/
def UniformClockGapCoefficientTest (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) : Prop := by
  classical
  let L := Fintype.card (ClockPencilCoord ι A s) * clockUniformPencilDegree Q P
  exact FiniteCoefficientPencilTests clockPathBasis (clockRealPencil Q P J W)
    clockScalarCoord L (Fintype.card (ClockPencilSupport A s)*(1+L))

theorem plusClock_iff_uniformClockGapCoefficientTest
    (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0<Δ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) :
    (∃ m S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)) ↔
      ∃ (s : A → ℕ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ),
        (∀ a, s a≤Fintype.card (ClockRow ι)) ∧ (∀ a, (W a)ᴴ*W a=1) ∧
          UniformClockGapCoefficientTest Q P J W := by
  classical
  have H (s : A → ℕ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) :
      UniformClockGapCoefficientTest Q P J W ↔
        FinitePencilEndpointTests clockPathBasis (clockRealPencil Q P J W) clockScalarCoord
          (Fintype.card (ClockPencilSupport A s) * 
            (1 + Fintype.card (ClockPencilCoord ι A s) * clockUniformPencilDegree Q P)) :=
    finiteCoefficientPencilTests_iff clockPathBasis (clockRealPencil Q P J W) clockScalarCoord
      (clockUniformPencilDegree Q P) _ (clockRealPencil_degree_uniform Q P J W)
  constructor
  · intro h
    obtain ⟨s,W,hs,hW,hTests⟩ := finitePencilEndpointTests_of_physical_plusClock Q P hΔ J h
    refine ⟨s,W,hs,hW,(H s W).mpr ?_⟩
    exact hTests (clockUniformPencilDegree Q P) (clockRealPencil_degree_uniform Q P J W)
  · rintro ⟨s,W,_,_,h⟩
    exact plusClock_of_anyFiniteEndpointTests Q P hΔ J W _ ((H s W).mp h)

#print axioms plusClock_iff_uniformClockGapCoefficientTest

#print axioms clockRealPencil_degree_uniform
end Vienna46
