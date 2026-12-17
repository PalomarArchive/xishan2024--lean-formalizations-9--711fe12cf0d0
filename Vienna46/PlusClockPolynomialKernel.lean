module
public import Vienna46.ClockClearedPolynomial

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {ι A T : Type} [Fintype ι] [Fintype A]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

noncomputable def clockClearingBound (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) : ℕ :=
  max (Finset.univ.sup fun a : A × ι => (P.outQuot a.1 a.2).natAbs)
    (Finset.univ.sup fun i => (P.inQuot i).natAbs)

theorem clockClearingBound_out (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (a : A) (j : ι) :
    |P.outQuot a j| ≤ (clockClearingBound Q P : ℤ) := by
  rw [← Int.natCast_natAbs]
  have H : (P.outQuot a j).natAbs ≤ Finset.univ.sup (fun a : A × ι => (P.outQuot a.1 a.2).natAbs) :=
    Finset.le_sup (f := fun a : A × ι => (P.outQuot a.1 a.2).natAbs) (b := (a,j)) (Finset.mem_univ _)
  exact_mod_cast (show (P.outQuot a j).natAbs ≤ clockClearingBound Q P from H.trans (le_max_left _ _))

theorem clockClearingBound_in (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (i : ι) :
    |P.inQuot i| ≤ (clockClearingBound Q P : ℤ) := by
  rw [← Int.natCast_natAbs]
  have H : (P.inQuot i).natAbs ≤ Finset.univ.sup (fun i => (P.inQuot i).natAbs) :=
    Finset.le_sup (f := fun i => (P.inQuot i).natAbs) (b := i) (Finset.mem_univ _)
  exact_mod_cast (show (P.inQuot i).natAbs ≤ clockClearingBound Q P from H.trans (le_max_right _ _))

abbrev ClockKernelTail (ι : Type) := (ι × ι) → (ι × ι) → ℂ[X]

/-- Homogeneous polynomial equations; setting the scalar polynomial to
one recovers the original isometry and midpoint constraints. -/
def PlusClockPolynomialKernel (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (p : ℂ[X]) (F : ClockPolyMatrix ι A)
    (D : ClockKernelTail ι) : Prop :=
  (∀ τ i i', clockClearedLHS Q P (clockClearingBound Q P) F τ i i' =
    p * clockClearedRHS Q P (clockClearingBound Q P) τ i i') ∧
  (∀ x y, (∑ a, F a (row x.1 () () x.2) (row y.1 () () y.2)) -
      C (((1/(4^M) : ℝ):ℂ) * J x y) * p = (X-C (1/2))*D x y)

theorem plusClockPolynomialKernel_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (N : ℕ) (F : BernsteinFamily ι A N) :
    (∃ D, PlusClockPolynomialKernel Q P J 1 (clockBernsteinPoly N F) D) ↔
      (∀ τ i i' t, 0<t → t<1 → bernsteinCondition Q P N F τ i i' t) ∧
      (∀ x y, (∑ a, bernsteinFamilyValue N F a (1/2)
        (row x.1 () () x.2) (row y.1 () () y.2)) = ((1/(4^M):ℝ):ℂ)*J x y) := by
  classical
  let B := clockClearingBound Q P
  constructor
  · rintro ⟨D,his,hch⟩
    constructor
    · intro τ i i'
      exact (clockClearedPolynomial_iff Q P B N F (clockClearingBound_out Q P)
        (clockClearingBound_in Q P) τ i i').1 (by simpa using his τ i i')
    · intro x y
      have H := congrArg (eval (1/2:ℂ)) (hch x y)
      rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by push_cast; norm_num] at H
      simp only [eval_sub,eval_finsetSum,eval_mul,eval_C,mul_one,eval_X,sub_self,
        zero_mul,sub_eq_zero] at H
      simpa only [clockBernsteinPoly_eval] using H
  · rintro ⟨his,hch⟩
    have HH (x y : ι × ι) : (X-C (1/2:ℂ)) ∣
        (∑ a, clockBernsteinPoly N F a (row x.1 () () x.2) (row y.1 () () y.2)) -
        C (((1/(4^M) : ℝ):ℂ) * J x y) := by
      apply dvd_iff_isRoot.mpr
      rw [IsRoot, eval_sub, eval_finsetSum,eval_C,sub_eq_zero,
        show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by push_cast; norm_num]
      simp_rw [clockBernsteinPoly_eval]
      exact hch x y
    choose D hD using HH
    refine ⟨D, ?_,?_⟩
    · intro τ i i'
      simpa only [one_mul] using
        (clockClearedPolynomial_iff Q P B N F (clockClearingBound_out Q P)
          (clockClearingBound_in Q P) τ i i').2 (his τ i i')
    · exact fun x y => by simpa only [mul_one] using hD x y

theorem exists_plusClock_iff_polyKernel (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (hΔ : 0<Δ) (J : Matrix (ι × ι) (ι × ι) ℂ) :
    (∃ m S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)) ↔
    (∃ N, 2*M≤N ∧ ∃ F : BernsteinFamily ι A N, (∀ a k, (F a k).PosSemidef) ∧
      ∃ D, PlusClockPolynomialKernel Q P J 1 (clockBernsteinPoly N F) D) := by
  rw [exists_plusClock_iff_some_bernstein Q P hΔ J]
  constructor
  · rintro ⟨N,hN,F,hpos,hK⟩
    exact ⟨N,hN,F,hpos,(plusClockPolynomialKernel_iff Q P J N F).2 hK⟩
  · rintro ⟨N,hN,F,hpos,hK⟩
    exact ⟨N,hN,F,hpos,(plusClockPolynomialKernel_iff Q P J N F).1 hK⟩

#print axioms Vienna46.exists_plusClock_iff_polyKernel
end Vienna46

