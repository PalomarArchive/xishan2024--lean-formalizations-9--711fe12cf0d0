module
public import Vienna46.HomogenizedResidue
public import Vienna46.PositiveBezout

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

theorem homogenizedResidue_pos (m k c : ℕ) (hk : 0 < k) (hc : c < k) (hm : c ≤ m)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < (homogenizedResidue m k c).eval t := by
  classical
  by_cases h : t = 1
  · subst t
    exact homogenizedResidue_one_pos m k c hk hc hm
  have h1 : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht.2 h)
  unfold homogenizedResidue
  rw [eval_finsetSum]
  have H (b : Fin (m+1)) :
      0 ≤ eval t (if b.val % k = c then C ((m.choose b.val : ℝ) / 2^m) * X^(b.val/k) *
        ((1:ℝ[X])-X)^((m-c)/k-b.val/k) else 0 : ℝ[X]) := by
    split <;> simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,eval_zero]
    · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _)) (pow_nonneg h1.le _)
    · exact le_rfl
  apply Finset.sum_pos' (fun b _ => H b)
  refine ⟨⟨c,by omega⟩,Finset.mem_univ _,?_⟩
  simp only [Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc,ite_true,eval_mul,eval_C,
    eval_pow,eval_X,eval_sub,eval_one,pow_zero,mul_one,Nat.sub_zero]
  exact mul_pos (div_pos (by exact_mod_cast Nat.choose_pos hm) (by positivity)) (pow_pos h1 _)

noncomputable def residueMass (m k c : ℕ) : ℝ :=
  2^((m-c)/k) * (homogenizedResidue m k c).eval (1/2)

theorem residueMass_as_eval (m k c : ℕ) (hk : 0 < k) :
    (residueMass m k c : ℂ) = residuePopPolyEval m k c 1 := by
  have h := homogenizedResidue_eval m k c hk (1/2) (by norm_num)
  have hP : (eval (1/2:ℂ) ((homogenizedResidue m k c).map Complex.ofRealHom)) =
      (((homogenizedResidue m k c).eval (1/2) : ℝ) : ℂ) := by
    rw [eval_map]
    have H := eval₂_at_apply (p := homogenizedResidue m k c) Complex.ofRealHom (1/2:ℝ)
    simpa using H
  rw [hP,show (1-(1/2:ℂ))=1/2 by norm_num,div_self (by norm_num : (1/2:ℂ) ≠ 0)] at h
  rw [residueMass, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,h, ← mul_assoc,← mul_pow]
  norm_num

theorem residueMass_sum (m k : ℕ) (hk : 0 < k) :
    (∑ c : Fin k, residueMass m k c.val)=1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp only [residueMass_as_eval m k _ hk]
  have h := residuePopPoly_decomposition m k hk (1:ℂ)
  have hp : (2:ℂ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  norm_num [hp] at h
  exact h

theorem residue_positive_bezout (m k : ℕ) (hk : 1 < k) (hm : k ≤ m) :
    ∃ r : Fin k → ℝ[X], (∑ c, homogenizedResidue m k c.val * r c)=1 ∧
      (∀ c, (r c).eval (1/2) = 2^((m-c.val)/k)) ∧
      (∀ c t, t ∈ Set.Icc (0:ℝ) 1 → 0 < (r c).eval t) := by
  have hk0 : 0 < k := by omega
  have hs : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have hp (c : Fin k) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      0 < (homogenizedResidue m k c.val).eval t :=
    homogenizedResidue_pos m k c hk0 c.isLt (c.isLt.le.trans hm) t ht
  obtain ⟨v,hv⟩ := homogenizedResidue_bezout m k hk hm
  obtain ⟨r,hr,hs',hp'⟩ := positive_bezout_fixed_value (fun c : Fin k => homogenizedResidue m k c.val)
    v (fun c : Fin k => residueMass m k c.val) hp
    (fun c => mul_pos (by positivity) (hp c (1/2) hs)) (residueMass_sum m k hk0) (by simpa only [mul_comm] using hv) (1/2) hs
  refine ⟨r,hr,?_,hp'⟩
  intro c
  rw [hs',residueMass,mul_div_cancel_right₀ _ (hp c _ hs).ne']

#print axioms Vienna46.residue_positive_bezout
end Vienna46

