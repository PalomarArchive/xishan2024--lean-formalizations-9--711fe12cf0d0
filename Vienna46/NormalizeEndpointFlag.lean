module
public import Vienna46.EndpointEvalRobust
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial

theorem polynomial_normalized_jet {F G p : ℂ[X]} (n j : ℕ) (hj : j<n) (hp : p.eval 0≠0)
    (h : X^n ∣ G-p*F) (hG : X^j ∣ G) :
    X^j ∣ F ∧ G.coeff j = p.eval 0 * F.coeff j := by
  have hX : IsCoprime (X : ℂ[X]) p := by
    have H := (irreducible_X_sub_C (0:ℂ)).isCoprime_or_dvd p
    rcases H with H|H
    · simpa using H
    · exact False.elim (hp (dvd_iff_isRoot.mp H))
  have hPow : X^j ∣ G-p*F := (pow_dvd_pow X hj.le).trans h
  have hProd : X^j ∣ p*F := by
    have H := dvd_sub hG hPow
    simpa using H
  have hF := hX.pow_left.dvd_of_dvd_mul_left hProd
  refine ⟨hF,?_⟩
  have H := (X_pow_dvd_iff.mp h) j hj
  rw [coeff_sub,sub_eq_zero] at H
  rw [H]
  obtain ⟨Q,hQ⟩ := hF
  rw [hQ,show p*(X^j*Q)=X^j*(p*Q) by ring,coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_mul]

variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem matrixPolyTaylor_zero_of_X_pow_dvd {F : Matrix I I ℂ[X]} (n j : ℕ)
    (h : ∀ i i', X^n ∣ F i i') (hj : j<n) : matrixPolyTaylor F j=0 := by
  ext i i'
  exact (Polynomial.X_pow_dvd_iff.mp (h i i')) j hj

omit [Fintype I] in
theorem matrixPolyTaylor_poly_smul (p : ℂ[X]) (F : Matrix I I ℂ[X]) (j : ℕ) (i i' : I) :
    matrixPolyTaylor (p • F) j i i' = (p * F i i').coeff j := rfl

/-- Dividing by a positive scalar germ and changing only coefficients of
higher order preserves the exact adapted endpoint flag. -/
theorem bernsteinEndpointFlag_normalize {F G : Matrix I I ℂ[X]} {D D' n : ℕ}
    {U V : Matrix I I ℂ} {d : I → ℕ} {p : ℂ[X]} [DecidableEq I]
    (h : bernsteinEndpointFlag (matrixPolyTaylor G) D U V d)
    (hn : ∀ i, d i<n) (hD' : ∀ i, d i≤D') (hp : 0<p.eval 0)
    (hJet : ∀ i i', X^n ∣ G i i' - p*F i i') :
    bernsteinEndpointFlag (matrixPolyTaylor F) D' U V d := by
  classical
  obtain ⟨hinv,_,hvan,hLead⟩ := h
  let lift (F : Matrix I I ℂ[X]) : Matrix I I ℂ[X] := Uᴴ.map C * F * U.map C
  have HE (F : Matrix I I ℂ[X]) (j : ℕ) :
      matrixPolyTaylor (lift F) j = Uᴴ*matrixPolyTaylor F j*U := by
    ext i i'
    simp [lift,matrixPolyTaylor,Matrix.mul_apply,finsetSum_coeff,coeff_mul_C,coeff_C_mul]
  have HJet (i i' : I) : X^n ∣ lift G i i' - p*lift F i i' := by
    simp only [lift,Matrix.mul_apply,Matrix.map_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro y _
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro z _
    have H : C (Uᴴ i z)*G z y*C (U y i') -
        p*(C (Uᴴ i z)*F z y*C (U y i')) =
        (G z y-p*F z y)*(C (Uᴴ i z)*C (U y i')) := by ring
    rw [H]
    exact (hJet z y).mul_right _
  have HS (i i' : I) : X^(max (d i) (d i')) ∣ lift G i i' := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    exact (congrFun (congrFun (HE G j) i) i').trans (hvan j i i' hj)
  have HN (i i' : I) := polynomial_normalized_jet n (max (d i) (d i'))
    (max_lt (hn i) (hn i')) hp.ne' (HJet i i') (HS i i')
  refine ⟨hinv,hD',?_,?_⟩
  · intro j i i' hj
    rw [← HE F]
    exact X_pow_dvd_iff.mp (HN i i').1 j hj
  · have hpre := (Complex.pos_iff.mp hp).1
    have hCoeff : (((p.eval 0).re : ℝ):ℂ)=p.eval 0 := by
      apply Complex.ext
      · simp
      · simpa using (Complex.pos_iff.mp hp).2
    have HEq : (Matrix.of (endpointLeadingEntry (fun j=>Uᴴ*matrixPolyTaylor G j*U) d)) =
        (p.eval 0).re • (Matrix.of (endpointLeadingEntry (fun j=>Uᴴ*matrixPolyTaylor F j*U) d)) := by
      ext i i'
      by_cases h : d i=d i'
      · simp only [Matrix.of_apply,endpointLeadingEntry,ite_eq_left h,Matrix.smul_apply,Complex.real_smul,← HE,hCoeff]
        simpa only [matrixPolyTaylor,Matrix.of_apply,h,max_self] using (HN i i').2
      · simp [endpointLeadingEntry,h]
    rw [HEq] at hLead
    have HH := hLead.smul (inv_pos.mpr hpre)
    simpa only [inv_smul_smul₀ hpre.ne'] using HH

#print axioms Vienna46.bernsteinEndpointFlag_normalize
end Vienna46

