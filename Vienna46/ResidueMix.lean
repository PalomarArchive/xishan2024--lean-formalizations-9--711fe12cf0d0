module
public import Vienna46.ClockResidueConvolution
public import Vienna46.ResidueBernsteinWeight
public import Vienna46.ResidueFactors

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

noncomputable def residueMixPoly (m k N : ℕ) (w : Fin k → Fin (N+1) → ℝ) : ℂ[X] := by
  classical
  exact ∑ a : Fin k × Fin (N+1), ∑ i : Fin (m+1),
    if i.val%k = a.1.val then
      C ((w a.1 a.2 * binomialClockWeight m i.val : ℝ):ℂ)*X^(i.val/k+a.2.val) else 0

noncomputable def binomialWeightPoly (N : ℕ) : ℂ[X] :=
  ∑ n : Fin (N+1), C (binomialClockWeight N n.val : ℂ)*X^n.val

theorem residueMixPoly_eval (m k N : ℕ) (w : Fin k → Fin (N+1) → ℝ) (y : ℂ) :
    (residueMixPoly m k N w).eval y =
      ∑ c : Fin k, (∑ s : Fin (N+1), (w c s : ℂ)*y^s.val) * residuePopPolyEval m k c.val y := by
  classical
  simp only [residueMixPoly,eval_finsetSum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  unfold residuePopPolyEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val%k=c.val
  · simp only [h,ite_true,eval_mul,eval_C,eval_pow,eval_X,binomialClockWeight,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat,pow_add]
    ring
  · simp [h]

theorem binomialWeightPoly_eval (N : ℕ) (y : ℂ) :
    (binomialWeightPoly N).eval y = (1+y)^N/2^N := by
  simp only [binomialWeightPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [add_comm (1:ℂ),add_pow,Finset.sum_range,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp [binomialClockWeight]
  ring

theorem residueMixPoly_convolution (m k N : ℕ) (w : Fin k → Fin (N+1) → ℝ)
    (he : residueMixPoly m k N w = binomialWeightPoly N) :
    ClockResidueConvolution m k N N w := by
  classical
  intro n
  have H := congrArg (fun p : ℂ[X] => p.coeff n) he
  simp only [residueMixPoly,binomialWeightPoly,finsetSum_coeff] at H
  have HA (a : Fin k × Fin (N+1)) (i : Fin (m+1)) :
    (if i.val%k = a.1.val then C ((w a.1 a.2 * binomialClockWeight m i.val : ℝ):ℂ)*X^(i.val/k+a.2.val)
      else 0 : ℂ[X]).coeff n =
    ((if i.val % k = a.1.val ∧ i.val/k+a.2.val=n then
        w a.1 a.2 * binomialClockWeight m i.val else 0 : ℝ):ℂ) := by
    by_cases h : i.val%k = a.1.val
    · by_cases hg : i.val/k+a.2.val=n
      · simp only [h,hg,ite_true,true_and,coeff_C_mul_X_pow]
      · simp only [h,hg,Ne.symm hg,ite_true,ite_false,true_and,coeff_C_mul_X_pow,Complex.ofReal_zero]
    · simp [h]
  have HB (i : Fin (N+1)) :
      (C (binomialClockWeight N i.val : ℂ)*X^i.val).coeff n =
        ((if i.val=n then binomialClockWeight N i.val else 0 : ℝ):ℂ) := by
    by_cases h : i.val=n
    · simp [h]
    · simp [h,Ne.symm h]
  simp_rw [HA,HB,← Complex.ofReal_sum] at H
  rw [Complex.ofReal_injective H]
  by_cases hn : n≤N
  · let u : Fin (N+1) := ⟨n,by omega⟩
    rw [Finset.sum_eq_single u]
    · simp [u]
    · intro i _ hi
      exact ite_eq_right (fun hj => hi (Fin.ext hj))
    · simp
  · have hzero : binomialClockWeight N n = 0 := by simp [binomialClockWeight,Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)]
    rw [hzero]
    exact Finset.sum_eq_zero (fun i _ => ite_eq_right (show ¬ i.val=n by intro h; have := i.isLt; omega))

#print axioms Vienna46.residueMixPoly_convolution
theorem residue_convolution_exists (m k : ℕ) (hk : 1<k) (hm : k≤m) :
    ∃ N : ℕ, ∃ w : Fin k → Fin (N+1) → ℝ,
      (∀ c s, 0 ≤ w c s) ∧ (∀ c, (∑ s, w c s)=1) ∧ ClockResidueConvolution m k N N w := by
  classical
  obtain ⟨r,hR,hmid,hpos⟩ := residue_positive_bezout m k hk hm
  choose M hM hmp using fun c => scalarBernCoeff_eventually_positive (r c) (hpos c)
  let d (c : Fin k) := (m-c.val)/k
  let N := ∑ c, (d c + M c)
  have HD (c : Fin k) : d c + M c ≤ N :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (d j+M j)) (Finset.mem_univ c)
  have Hnd (c : Fin k) : d c ≤ N := by have := HD c; omega
  have HnM (c : Fin k) : M c ≤ N-d c := by have := HD c; omega
  have Hdeg (c : Fin k) : (r c).natDegree ≤ N-d c := (hM c).le.trans (HnM c)
  let w (c : Fin k) (s : Fin (N+1)) := residueBernWeight (r c) N (d c) s.val
  refine ⟨N,w,fun c s => residueBernWeight_nonneg _ _ _ (hmp c _ (HnM c)) _, ?_,?_⟩
  · intro c
    exact residueBernWeight_mass _ _ _ (Hnd c) (Hdeg c) (hmid c)
  · apply residueMixPoly_convolution
    apply Polynomial.eq_of_infinite_eval_eq
    have HE : ({(-1:ℂ)}ᶜ : Set ℂ).Infinite := (Set.finite_singleton _).infinite_compl
    apply HE.mono
    intro y hy
    have hy' : 1+y ≠ 0 := fun hy' => hy (eq_neg_of_add_eq_zero_right hy')
    let t := y/(1+y)
    have h1 : 1-t = (1+y)⁻¹ := by dsimp [t]; field_simp; ring
    have ht : t ≠ 1 := by
      intro h
      rw [h,sub_self] at h1
      exact (inv_ne_zero hy') h1.symm
    have h2 : t/(1-t)=y := by dsimp only [t] at h1 ⊢; rw [h1,div_inv_eq_mul]; field_simp
    rw [Set.mem_ofPred_eq,residueMixPoly_eval,binomialWeightPoly_eval]
    have H (c : Fin k) : residuePopPolyEval m k c.val y =
        (1+y)^d c * ((homogenizedResidue m k c.val).map Complex.ofRealHom).eval t := by
      have H' := homogenizedResidue_eval m k c.val (by omega) t ht
      rw [h2,h1,inv_pow] at H'
      rw [H']
      dsimp [d]
      field_simp
    have Hsum : (∑ c : Fin k, ((homogenizedResidue m k c.val).map Complex.ofRealHom).eval t *
      ((r c).map Complex.ofRealHom).eval t) = 1 := by
      have he := congrArg (fun P : ℝ[X] => (P.map Complex.ofRealHom).eval t) hR
      simpa only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_one,eval_finsetSum,eval_mul,eval_one] using he
    simp_rw [show ∀ c : Fin k, (∑ s, (w c s:ℂ)*y^s.val) =
        (1+y)^(N-d c)/2^N * ((r c).map Complex.ofRealHom).eval t from
      fun c => residueBernWeight_eval _ _ _ (Hnd c) (Hdeg c) y hy']
    symm
    calc
      _ = (∑ c : Fin k, ((homogenizedResidue m k c.val).map Complex.ofRealHom).eval t *
              ((r c).map Complex.ofRealHom).eval t) * ((1+y)^N/2^N) := by rw [Hsum, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        have hPow : (1+y)^N = (1+y)^(N-d c) * (1+y)^d c := by
          rw [← pow_add,Nat.sub_add_cancel (Hnd c)]
        rw [H c,hPow]
        ring

#print axioms Vienna46.residue_convolution_exists
end Vienna46

