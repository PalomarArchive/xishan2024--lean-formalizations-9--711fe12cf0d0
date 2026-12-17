module
public import Vienna46.BernsteinMonomial

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

theorem bernRatio_monomial_complex (N j : ℕ) (hj : j≤N) :
    (∑ k ∈ Finset.range (N+1),
      C (bernRatio N k j : ℂ)*bernsteinPolynomial ℂ N k) = X^j := by
  have H := congrArg (Polynomial.map Complex.ofRealHom) (bernRatio_monomial N j hj)
  simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    bernsteinPolynomial.map] at H
  exact H

noncomputable def complexBernCoeff (P : ℂ[X]) (D N k : ℕ) : ℂ :=
    ∑ j ∈ Finset.range (D+1), (bernRatio N k j : ℂ)*P.coeff j

theorem complexBernCoeff_expand (P : ℂ[X]) (D N : ℕ) (hD : P.natDegree≤D) (hN : D≤N) :
    (∑ k ∈ Finset.range (N+1), C (complexBernCoeff P D N k) * bernsteinPolynomial ℂ N k)=P := by
  simp only [complexBernCoeff,map_sum,Finset.sum_mul,C_mul,mul_assoc]
  rw [Finset.sum_comm]
  have H (j : ℕ) (hj : j∈Finset.range (D+1)) :
      ∑ k ∈ Finset.range (N+1), C (bernRatio N k j : ℂ) * C (P.coeff j) *
          bernsteinPolynomial ℂ N k = C (P.coeff j) * X^j := by
    simp_rw [mul_comm (C (bernRatio N _ j : ℂ)),mul_assoc,← Finset.mul_sum]
    rw [bernRatio_monomial_complex N j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hN)]
  trans ∑ j ∈ Finset.range (D+1), C (P.coeff j) * X^j
  · apply Finset.sum_congr rfl
    intro j hj
    simpa [mul_assoc] using H j hj
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD))]
    · exact P.as_sum_range_C_mul_X_pow.symm
    · intro j _ hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree<j from by simpa using hj),C_0,zero_mul]

theorem bernsteinComplex_coeff_of_le (N i j : ℕ) (_hij : j ≤ i) :
    (bernsteinPolynomial ℂ N i).coeff j = if j=i then (N.choose i : ℂ) else 0 := by
  rw [bernsteinPolynomial,mul_assoc, ← map_natCast (Polynomial.C : ℂ →+* ℂ[X]), coeff_C_mul, coeff_X_pow_mul']
  by_cases h : j=i
  · subst j
    simp [coeff_zero_eq_eval_zero]
  · have h' : ¬ i≤j := by omega
    simp [h',h]

theorem bernsteinComplex_expansion_unique (N : ℕ) (b c : Fin (N+1) → ℂ)
    (H : (∑ k, C (b k)*bernsteinPolynomial ℂ N k.val) =
      ∑ k, C (c k)*bernsteinPolynomial ℂ N k.val) : b=c := by
  classical
  have step (j : ℕ) : ∀ q : Fin (N+1), q.val=j → b q=c q := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro q hq
      have he := congrArg (fun P : ℂ[X] => P.coeff q.val) H
      simp only [finsetSum_coeff,coeff_C_mul] at he
      have HS (k : Fin (N+1)) (hk : k≠q) :
          b k*(bernsteinPolynomial ℂ N k.val).coeff q.val =
            c k*(bernsteinPolynomial ℂ N k.val).coeff q.val := by
        by_cases ht : k.val<q.val
        · rw [ih k.val (hq ▸ ht) k rfl]
        · have h' : q.val≠k.val := fun H => hk (Fin.ext H.symm)
          rw [bernsteinComplex_coeff_of_le N k.val q.val (le_of_not_gt ht),ite_eq_right h',mul_zero,mul_zero]
      have HS' (z : Fin (N+1) → ℂ) :
          ∑ k, z k*(bernsteinPolynomial ℂ N k.val).coeff q.val =
            (∑ k ∈ Finset.univ.erase q, z k*(bernsteinPolynomial ℂ N k.val).coeff q.val) +
              z q*(N.choose q.val : ℂ) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q),bernsteinComplex_coeff_of_le N q.val q.val le_rfl]
        simp
      rw [HS' b,HS' c,Finset.sum_congr rfl (fun k hk => HS k (Finset.mem_erase.mp hk).1)] at he
      exact mul_right_cancel₀ (show (N.choose q.val:ℂ)≠0 from by exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp q.isLt)).ne') (add_left_cancel he)
  exact funext fun q => step q.val q rfl

theorem complexBernCoeff_flip (P : ℂ[X]) (D N : ℕ) (hD : P.natDegree≤D) (hN : D≤N)
    (q : Fin (N+1)) :
    complexBernCoeff (P.comp (1-X)) D N q.val = complexBernCoeff P D N q.rev.val := by
  classical
  have hd' : (P.comp (1-X)).natDegree≤D := Polynomial.natDegree_comp_le.trans
    (by have H : (1-X:ℂ[X]).natDegree≤1 := by simpa using (Polynomial.natDegree_sub_le (1:ℂ[X]) X)
        exact (Nat.mul_le_mul_left _ H).trans (by simpa using hD))
  have h1 := complexBernCoeff_expand P D N hD hN
  have h2 := complexBernCoeff_expand (P.comp (1-X)) D N hd' hN
  rw [Finset.sum_range] at h1 h2
  have H := congrArg (fun f : ℂ[X] => f.comp (1-X)) h1
  simp only [Polynomial.sum_comp,mul_comp,C_comp] at H
  have HE (k : Fin (N+1)) :
      (bernsteinPolynomial ℂ N k.val).comp (1-X) = bernsteinPolynomial ℂ N k.rev.val := by
    rw [bernsteinPolynomial.flip ℂ N k.val (Nat.lt_succ_iff.mp k.isLt),Fin.val_rev]
    congr 1
    omega
  simp_rw [HE] at H
  have HV :
      (∑ k : Fin (N+1), C (complexBernCoeff P D N k.val)*bernsteinPolynomial ℂ N k.rev.val) =
      ∑ k : Fin (N+1), C (complexBernCoeff P D N k.rev.val)*bernsteinPolynomial ℂ N k.val := by
    rw [← Equiv.sum_comp Fin.revPerm (fun k => C (complexBernCoeff P D N k.rev.val)*bernsteinPolynomial ℂ N k.val)]
    simp
  rw [HV] at H
  exact congrFun (bernsteinComplex_expansion_unique N _ _ (h2.trans H.symm)) q

#print axioms Vienna46.complexBernCoeff_flip
end Vienna46

