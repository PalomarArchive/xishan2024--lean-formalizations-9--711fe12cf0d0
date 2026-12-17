module
public import Vienna46.PlusPopulation
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
namespace Vienna46
open scoped BigOperators

noncomputable def residuePopPolyEval (m k c : ℕ) (y : ℂ) : ℂ := by
  classical
  exact ∑ a : Fin (m+1), if a.val % k = c then
    ((m.choose a.val : ℕ) : ℂ) / 2^m * y^(a.val/k) else 0

theorem residuePopPoly_decomposition (m k : ℕ) (hk : 0 < k) (w : ℂ) :
    (∑ c : Fin k, w^c.val * residuePopPolyEval m k c.val (w^k)) = (1+w)^m/2^m := by
  classical
  simp only [residuePopPolyEval, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a : Fin (m+1), ((m.choose a.val : ℕ) : ℂ) / 2^m * w^a.val := by
      apply Finset.sum_congr rfl
      intro a _
      let c : Fin k := ⟨a.val % k, Nat.mod_lt _ hk⟩
      rw [Finset.sum_eq_single c]
      · have he : k * (a.val/k) + a.val%k = a.val := Nat.div_add_mod _ _
        simp only [c, ite_true]
        rw [← pow_mul, mul_left_comm, ← pow_add, add_comm (a.val%k), he]
      · intro l _ hl
        have h : a.val%k ≠ l.val := fun h => hl (Fin.ext h.symm)
        simp [h]
      · simp
    _ = _ := by
      rw [add_comm (1:ℂ), add_pow, Finset.sum_range, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [one_pow, mul_one]
      ring

theorem residuePopPoly_constant (m k : ℕ) :
    residuePopPolyEval m k 0 0 = (1:ℂ)/2^m := by
  classical
  unfold residuePopPolyEval
  rw [Finset.sum_eq_single (0 : Fin (m+1))]
  · simp
  · intro a _ ha
    split
    · rename_i h
      have H : a.val / k ≠ 0 := by
        intro hh
        have he := Nat.div_add_mod a.val k
        rw [h,hh,mul_zero,zero_add] at he
        exact ha (Fin.ext he.symm)
      simp [zero_pow H]
    · rfl
  · simp

theorem residuePopPoly_no_common_root (m k : ℕ) (hk : 1 < k) (y : ℂ) :
    ∃ c : Fin k, residuePopPolyEval m k c.val y ≠ 0 := by
  classical
  have hk0 : 0 < k := by omega
  by_contra! h
  have hy : y ≠ 0 := by
    intro H
    subst y
    have H0 := h ⟨0,hk0⟩
    rw [residuePopPoly_constant m k] at H0
    exact (div_ne_zero one_ne_zero (pow_ne_zero _ (by norm_num))) H0
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq y hk0
  have hroot (v : ℂ) (hv : v^k=y) : v = -1 := by
    have he := residuePopPoly_decomposition m k hk0 v
    rw [hv] at he
    simp only [h,mul_zero,Finset.sum_const_zero] at he
    have H : (1+v)^m=0 := (div_eq_zero_iff.mp he.symm).elim id (fun hh => False.elim (pow_ne_zero m (by norm_num) hh))
    by_contra hn
    exact (pow_ne_zero m (fun hh => hn (eq_neg_of_add_eq_zero_right hh))) H
  let ζ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk0.ne'
  have hpow : (ζ*w)^k=y := by rw [mul_pow,hζ.pow_eq_one,one_mul,hw]
  have hv := hroot _ hpow
  rw [hroot w hw,mul_neg,mul_one,neg_inj] at hv
  have Hdvd := hζ.dvd_of_pow_eq_one 1 (by simpa only [pow_one] using hv)
  exact (not_le_of_gt hk) (Nat.le_of_dvd (by decide) Hdvd)

#print axioms Vienna46.residuePopPoly_decomposition
#print axioms Vienna46.residuePopPoly_no_common_root
end Vienna46

