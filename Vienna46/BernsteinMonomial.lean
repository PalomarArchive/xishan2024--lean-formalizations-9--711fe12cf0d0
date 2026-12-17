module
public import Vienna46.BernsteinRatio

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

theorem bernRatio_factorial (N k j : ℕ) :
    bernRatio N k j = (k.descFactorial j : ℝ)/(N.descFactorial j : ℝ) := by
  simp only [bernRatio,bernRatioStep,Finset.prod_div_distrib,Nat.descFactorial_eq_prod_range,Nat.cast_prod]

theorem bernRatio_choose (N k j : ℕ) (_hj : j≤N) :
    bernRatio N k j = (k.choose j : ℝ)/(N.choose j : ℝ) := by
  rw [bernRatio_factorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left]
  positivity

theorem bernRatio_monomial (N j : ℕ) (hj : j ≤ N) :
    (∑ k ∈ Finset.range (N+1), C (bernRatio N k j) * bernsteinPolynomial ℝ N k) = X^j := by
  classical
  symm
  rw [← Finset.sum_subset (show Finset.Ico j (N+1) ⊆ Finset.range (N+1) from
    fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)]
  · rw [Finset.sum_Ico_eq_sum_range]
    have hlen : N+1-j = (N-j)+1 := by omega
    rw [hlen]
    calc
      X^j = X^j * (X+(1-X))^(N-j) := by simp
      _ = ∑ s ∈ Finset.range (N-j+1), X^j*(X^s*(1-X)^(N-j-s)*((N-j).choose s:ℝ[X])) := by
        rw [add_pow,Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        have hk : j+s ≤ N := by simpa using (show j+s≤N by have := Finset.mem_range.mp hs; omega)
        have H0 : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
        have H : (N.choose (j+s) : ℝ) * ((j+s).choose j : ℝ) =
            (N.choose j : ℝ) * ((N-j).choose s : ℝ) := by
          have HN := Nat.choose_mul (n:=N) (k:=j+s) (s:=j) (by omega)
          rw [show j+s-j=s by omega] at HN
          exact_mod_cast HN
        have HE : (((j+s).choose j : ℝ) / (N.choose j : ℝ)) * (N.choose (j+s) : ℝ) =
            ((N-j).choose s : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_iff H0]
          simpa only [mul_comm] using H
        rw [bernRatio_choose N (j+s) j hj]
        simp only [bernsteinPolynomial]
        have hn : N-(j+s)=N-j-s := by omega
        rw [hn, pow_add]
        have HE' := congrArg C HE
        simp only [C_mul,map_natCast] at HE'
        linear_combination -HE' * (X^j*X^s*(1-X)^(N-j-s) : ℝ[X])
  · intro k hk hk'
    have hkj : k<j := by
      have H := Finset.mem_range.mp hk
      by_contra! hn
      exact hk' (Finset.mem_Ico.mpr ⟨hn,H⟩)
    simp [bernRatio_choose N k j hj, Nat.choose_eq_zero_of_lt hkj]

#print axioms Vienna46.bernRatio_monomial
end Vienna46

