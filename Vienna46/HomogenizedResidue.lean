module
public import Vienna46.ResiduePolynomials
public import Vienna46.PolynomialBezout

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

noncomputable def homogenizedResidue (m k c : ℕ) : ℝ[X] := by
  classical
  exact ∑ a : Fin (m+1), if a.val % k = c then
    C ((m.choose a.val : ℝ) / 2^m) * X^(a.val/k) * (1-X)^((m-c)/k-a.val/k) else 0

theorem residue_exponent_le {m k c : ℕ} {a : Fin (m+1)} (hk : 0 < k) (ha : a.val % k = c) :
    a.val/k ≤ (m-c)/k := by
  apply (Nat.le_div_iff_mul_le hk).2
  have H := Nat.div_add_mod a.val k
  rw [ha] at H
  rw [Nat.mul_comm]
  have h := a.isLt
  omega

theorem homogenizedResidue_eval (m k c : ℕ) (hk : 0 < k) (t : ℂ) (ht : t ≠ 1) :
    ((homogenizedResidue m k c).map Complex.ofRealHom).eval t =
      (1-t)^((m-c)/k) * residuePopPolyEval m k c (t/(1-t)) := by
  classical
  unfold homogenizedResidue residuePopPolyEval
  simp only [Polynomial.map_sum, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  · rename_i ha
    simp [Polynomial.map_pow]
    have he := residue_exponent_le hk ha
    have hn : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    rw [div_pow]
    have HE : (1-t)^((m-c)/k) = (1-t)^((m-c)/k-a.val/k) * (1-t)^(a.val/k) := by
      rw [←pow_add]
      congr 1
      omega
    rw [HE]
    field_simp
  · simp_all

theorem homogenizedResidue_one_pos (m k c : ℕ) (hk : 0 < k) (hc : c < k) (hm : c ≤ m) :
    0 < (homogenizedResidue m k c).eval 1 := by
  classical
  unfold homogenizedResidue
  rw [eval_finsetSum]
  let n := (m-c)/k
  have hbound : k*n+c ≤ m := by
    have hn := Nat.mul_div_le (m-c) k
    dsimp [n]
    omega
  let a : Fin (m+1) := ⟨k*n+c,by omega⟩
  have ha : a.val % k = c := by simp [a,Nat.add_mod,Nat.mod_eq_of_lt hc]
  have hb : a.val / k = n := by
    change (k*n+c)/k = n
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hc,add_zero]
  have H (b : Fin (m+1)) :
      0 ≤ eval 1 (if b.val % k = c then C ((m.choose b.val : ℝ) / 2^m) * X^(b.val/k) *
        ((1:ℝ[X])-X)^((m-c)/k-b.val/k) else 0 : ℝ[X]) := by
    split <;> simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,eval_zero] <;> positivity
  apply Finset.sum_pos' (fun b _ => H b)
  refine ⟨a, Finset.mem_univ _,?_⟩
  simp only [ha,ite_true,eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,hb]
  change 0 < (↑(m.choose a.val) / 2^m : ℝ)*1^n*(1-1)^(n-n)
  simp only [one_pow,mul_one,Nat.sub_self,pow_zero]
  exact div_pos (by exact_mod_cast Nat.choose_pos hbound) (by positivity)

theorem homogenizedResidue_bezout (m k : ℕ) (hk : 1 < k) (_hm : k ≤ m) :
    ∃ v : Fin k → ℝ[X], (∑ c, v c * homogenizedResidue m k c.val)=1 := by
  apply real_polynomial_bezout_of_no_complex_root
  intro t
  by_cases ht : t = 1
  · subst t
    have hk0 : 0 < k := by omega
    refine ⟨⟨0,hk0⟩,?_⟩
    have h := homogenizedResidue_one_pos m k 0 hk0 hk0 (Nat.zero_le _)
    change (eval (1:ℂ) ((homogenizedResidue m k 0).map Complex.ofRealHom)) ≠ 0
    rw [eval_map]
    change eval₂ Complex.ofRealHom (Complex.ofRealHom (1:ℝ)) _ ≠ 0
    rw [Polynomial.eval₂_at_apply]
    exact fun H => h.ne' (Complex.ofReal_injective H)
  · obtain ⟨c,hc⟩ := residuePopPoly_no_common_root m k hk (t/(1-t))
    refine ⟨c,?_⟩
    rw [homogenizedResidue_eval m k c.val (by omega) t ht]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ht))) hc

#print axioms Vienna46.homogenizedResidue_bezout
end Vienna46

