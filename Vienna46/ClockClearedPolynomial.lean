module
public import Vienna46.ClockPolynomialSystem
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial
variable {ι A T : Type} [Fintype ι] [Fintype A]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

noncomputable def clockClearingTerm (B : ℕ) (q : ℤ) : ℂ[X] :=
  X^((B:ℤ)+q).toNat*(1-X)^((B:ℤ)-q).toNat

theorem clockClearingTerm_eval (B : ℕ) (q : ℤ) (hq : |q|≤B)
    (t : ℝ) (ht : 0<t) (ht' : t<1) :
    (clockClearingTerm B q).eval (t:ℂ) =
      (t:ℂ)^B*(1-(t:ℂ))^B * ((t:ℂ)/(1-(t:ℂ)))^q := by
  have h0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1 : (1:ℂ)-(t:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht').ne'
  have hq' := abs_le.mp hq
  have HA : 0≤(B:ℤ)+q := by omega
  have HB : 0≤(B:ℤ)-q := by omega
  simp only [clockClearingTerm,eval_mul,eval_pow,eval_X,eval_sub,eval_one]
  rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg HA, Int.toNat_of_nonneg HB,
    zpow_add₀ h0,zpow_sub₀ h1,div_zpow,zpow_natCast,zpow_natCast]
  ring

abbrev ClockPolyMatrix (ι A : Type) := A → ClockRow ι → ClockRow ι → ℂ[X]

noncomputable def clockClearedLHS (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (B : ℕ) (F : ClockPolyMatrix ι A) (τ : T) (i i' : ι) : ℂ[X] := by
  classical
  exact ∑ j, ∑ a, if P.outLoc a j=τ then
    clockClearingTerm B (P.outQuot a j) * F a (row i () () j) (row i' () () j) else 0

noncomputable def clockClearedRHS (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (B : ℕ) (τ : T) (i i' : ι) : ℂ[X] := by
  classical
  exact if i=i' ∧ P.inLoc i=τ then clockClearingTerm B (P.inQuot i) * X^M*(1-X)^M else 0

noncomputable def clockBernsteinPoly (N : ℕ) (G : BernsteinFamily ι A N) : ClockPolyMatrix ι A :=
  fun a r r' => ∑ k : Fin (N+1),
    C ((N.choose k.val : ℂ) * G a k r r') * X^k.val*(1-X)^(N-k.val)

omit [Fintype ι] [Fintype A] in
theorem clockBernsteinPoly_eval (N : ℕ) (G : BernsteinFamily ι A N)
    (a : A) (r r' : ClockRow ι) (t : ℝ) :
    (clockBernsteinPoly N G a r r').eval (t:ℂ) = bernsteinFamilyValue N G a t r r' := by
  simp only [clockBernsteinPoly,bernsteinFamilyValue,bernsteinMonomial,eval_finsetSum,eval_mul,
    eval_C,eval_pow,eval_X,eval_sub,eval_one,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

theorem clockClearedPolynomial_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (B N : ℕ) (F : BernsteinFamily ι A N) (hout : ∀ a j, |P.outQuot a j|≤B)
    (hin : ∀ i, |P.inQuot i|≤B) (τ : T) (i i' : ι) :
    clockClearedLHS Q P B (clockBernsteinPoly N F) τ i i' = clockClearedRHS Q P B τ i i' ↔
    ∀ t, 0<t → t<1 → bernsteinCondition Q P N F τ i i' t := by
  classical
  let L := clockClearedLHS Q P B (clockBernsteinPoly N F) τ i i'
  let R := clockClearedRHS Q P B τ i i'
  have H (t : ℝ) (ht : 0<t) (ht' : t<1) :
      (L.eval (t:ℂ)=R.eval (t:ℂ)) ↔ bernsteinCondition Q P N F τ i i' t := by
    let c := (t:ℂ)^B*(1-(t:ℂ))^B
    have hc : c≠0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ (by exact_mod_cast ht.ne')
      · exact pow_ne_zero _ (by exact_mod_cast (sub_pos.mpr ht').ne')
    have hL : L.eval (t:ℂ) =
        c * (∑ j, ∑ a, if P.outLoc a j=τ then
          ((t/(1-t) : ℝ):ℂ)^(P.outQuot a j) *
            bernsteinFamilyValue N F a t (row i () () j) (row i' () () j) else 0) := by
      simp only [L,clockClearedLHS,eval_finsetSum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : P.outLoc a j=τ
      · simp [h,clockClearingTerm_eval B _ (hout a j) t ht ht',
          clockBernsteinPoly_eval,c,mul_assoc]
      · simp [h]
    have hR : R.eval (t:ℂ) =
        c * (if i=i' ∧ P.inLoc i=τ then
          ((t/(1-t) : ℝ):ℂ)^(P.inQuot i) * ((t^M*(1-t)^M : ℝ):ℂ) else 0) := by
      by_cases h : i=i' ∧ P.inLoc i=τ
      · simp only [R,clockClearedRHS,ite_eq_left h,eval_mul,eval_pow,eval_sub,eval_one,eval_X,
          clockClearingTerm_eval B _ (hin i) t ht ht',Complex.ofReal_div,Complex.ofReal_sub,
          Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow,c]
        ring
      · simp [R,clockClearedRHS,h]
    rw [hL,hR,bernsteinCondition]
    exact (mul_right_injective₀ hc).eq_iff
  constructor
  · intro h t ht ht'
    exact (H t ht ht').mp (congrArg (eval (t:ℂ)) h)
  · intro h
    apply Polynomial.eq_of_infinite_eval_eq
    have HI : (Set.Ioo (0:ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    apply (HI.image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨t,ht,rfl⟩
    exact (H t ht.1 ht.2).mpr (h t ht.1 ht.2)

#print axioms Vienna46.clockClearedPolynomial_iff
end Vienna46

