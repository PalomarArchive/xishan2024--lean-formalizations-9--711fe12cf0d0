module
public import Vienna46.BernsteinPositive
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

noncomputable def residueBernWeight (P : ℝ[X]) (N d s : ℕ) : ℝ :=
  scalarBernCoeff P (N-d) s * ((N-d).choose s : ℝ) / 2^N

theorem residueBernWeight_eval (P : ℝ[X]) (N d : ℕ) (_hd : d≤N) (hP : P.natDegree≤N-d)
    (y : ℂ) (hy : 1+y≠0) :
    (∑ s : Fin (N+1), (residueBernWeight P N d s.val : ℂ)*y^s.val) =
      (1+y)^(N-d) / 2^N * ((P.map Complex.ofRealHom).eval (y/(1+y))) := by
  classical
  rw [← Finset.sum_range (f := fun s : ℕ => (residueBernWeight P N d s : ℂ)*y^s)]
  have Hsub : Finset.range (N-d+1) ⊆ Finset.range (N+1) := Finset.range_mono (Nat.succ_le_succ (Nat.sub_le N d))
  rw [← Finset.sum_subset Hsub]
  · have HP := congrArg (fun p : ℝ[X] => (p.map Complex.ofRealHom).eval (y/(1+y))) (scalarBernCoeff_expand P (N-d) hP)
    rw [← HP]
    simp only [Polynomial.map_sum,eval_finsetSum,Polynomial.map_mul,map_C,eval_mul,eval_C,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hk : s≤N-d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1 : 1-y/(1+y) = (1+y)⁻¹ := by field_simp; ring
    have H : (1+y)^(N-d)=(1+y)^s * (1+y)^(N-d-s) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    simp [residueBernWeight,bernsteinPolynomial,Polynomial.map_pow]
    rw [h1]
    conv_rhs => rw [H, div_pow,inv_pow]
    field_simp
  · intro s _ hs
    have hh : N-d<s := by simpa using hs
    simp [residueBernWeight,Nat.choose_eq_zero_of_lt hh]

theorem residueBernWeight_nonneg (P : ℝ[X]) (N d : ℕ)
    (h : ∀ s ≤ N-d, 0 < scalarBernCoeff P (N-d) s) (s : ℕ) :
    0 ≤ residueBernWeight P N d s := by
  by_cases hs : s≤N-d
  · unfold residueBernWeight
    have H := h s hs
    positivity
  · simp [residueBernWeight,Nat.choose_eq_zero_of_lt (lt_of_not_ge hs)]

theorem residueBernWeight_mass (P : ℝ[X]) (N d : ℕ) (hd : d≤N) (hP : P.natDegree≤N-d)
    (hm : P.eval (1/2) = 2^d) : (∑ s : Fin (N+1), residueBernWeight P N d s.val)=1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have H := residueBernWeight_eval P N d hd hP 1 (by norm_num)
  have HP : (eval (1/2:ℂ) (P.map Complex.ofRealHom)) = ((P.eval (1/2:ℝ) : ℝ):ℂ) := by
    rw [eval_map]
    have H := eval₂_at_apply (p := P) Complex.ofRealHom (1/2:ℝ)
    simpa using H
  norm_num only [one_pow,mul_one,show (1+1:ℂ)=2 by norm_num] at H
  rw [H,HP,hm,Complex.ofReal_pow,Complex.ofReal_ofNat,div_mul_eq_mul_div,← pow_add,Nat.sub_add_cancel hd,
    div_self (pow_ne_zero _ (by norm_num))]

#print axioms Vienna46.residueBernWeight_eval
#print axioms Vienna46.residueBernWeight_mass
end Vienna46

