module
public import Vienna46.BernsteinMonomial
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

noncomputable def scalarBernCoeff (P : ℝ[X]) (N k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * bernRatio N k j

theorem scalarBernCoeff_expand (P : ℝ[X]) (N : ℕ) (hN : P.natDegree≤N) :
    (∑ k ∈ Finset.range (N+1), C (scalarBernCoeff P N k) * bernsteinPolynomial ℝ N k) = P := by
  simp only [scalarBernCoeff,map_sum,Finset.sum_mul,C_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have H (j : ℕ) (hj : j ∈ Finset.range (P.natDegree+1)) :
      (∑ k ∈ Finset.range (N+1), C (bernRatio N k j) * bernsteinPolynomial ℝ N k) = X^j :=
    bernRatio_monomial N j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hN)
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  exact Finset.sum_congr rfl (fun j hj => by rw [H j hj])

theorem scalarBernCoeff_error (P : ℝ[X]) (N k : ℕ) (hN : P.natDegree<N) (hk : k≤N) :
    |scalarBernCoeff P N k - P.eval ((k:ℝ)/N)| ≤
    (∑ j ∈ Finset.range (P.natDegree+1), |P.coeff j| * (j:ℝ)) *
      ((P.natDegree:ℝ)/(N-P.natDegree:ℝ)) := by
  have hEval : P.eval ((k:ℝ)/N) =
      ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * ((k:ℝ)/N)^j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [scalarBernCoeff,hEval,← Finset.sum_sub_distrib,Finset.sum_mul]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact bernRatio_error hk hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

theorem scalarBernCoeff_eventually_positive (P : ℝ[X])
    (hP : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < P.eval t) :
    ∃ N₀ : ℕ, P.natDegree<N₀ ∧ ∀ N ≥ N₀, ∀ k ≤ N, 0 < scalarBernCoeff P N k := by
  have H0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,H0⟩ P.continuous.continuousOn
  let δ := P.eval x
  have hδ : 0 < δ := hP _ hx
  let A := (∑ j ∈ Finset.range (P.natDegree+1), |P.coeff j| * (j:ℝ))*(P.natDegree:ℝ)
  obtain ⟨M,hM⟩ := exists_nat_gt (A/δ)
  let N₀ := P.natDegree + M + 1
  have hN₀ : P.natDegree<N₀ := by dsimp [N₀]; omega
  refine ⟨N₀,hN₀,?_⟩
  intro N hN k hk
  have HN := hN₀.trans_le hN
  have hd : (P.natDegree:ℝ) < N := by exact_mod_cast HN
  have hN' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt HN)
  have hx' : (k:ℝ)/N ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity,(div_le_one hN0).2 (by exact_mod_cast hk)⟩
  have Hmin : δ ≤ P.eval ((k:ℝ)/N) := hmin hx'
  have He := scalarBernCoeff_error P N k HN hk
  rw [← mul_div_assoc] at He
  change |scalarBernCoeff P N k - P.eval ((k:ℝ)/N)| ≤ A/((N:ℝ)-P.natDegree) at He
  have Hlt : A/((N:ℝ)-P.natDegree) < δ := by
    rw [div_lt_iff₀ (sub_pos.mpr hd)]
    have HM := (div_lt_iff₀ hδ).1 hM
    have HL : (M:ℝ) ≤ (N:ℝ)-P.natDegree := by
      simp only [N₀,Nat.cast_add,Nat.cast_one] at hN'
      linarith
    exact HM.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_right HL hδ.le)
  linarith [(abs_lt.mp (He.trans_lt Hlt)).1]

#print axioms Vienna46.scalarBernCoeff_expand
#print axioms Vienna46.scalarBernCoeff_eventually_positive
end Vienna46

