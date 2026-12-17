module
public import Vienna46.EndpointWeightRatios
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {I : Type} [Fintype I]

noncomputable def endpointBernMatrix (H : ℕ → Matrix I I ℂ) (D N k : ℕ) : Matrix I I ℂ :=
  ∑ j ∈ Finset.range (D+1), (bernRatio N k j) • H j

noncomputable def endpointNormalizedEntry (H : ℕ → Matrix I I ℂ) (d : I → ℕ)
    (D N k : ℕ) (i i' : I) : ℂ :=
  (endpointBernMatrix H D N k) i i' /
    ((Real.sqrt (bernRatio N k (d i))*Real.sqrt (bernRatio N k (d i')) : ℝ):ℂ)

noncomputable def endpointLeadingEntry (H : ℕ → Matrix I I ℂ) (d : I → ℕ) (i i' : I) : ℂ :=
  if d i=d i' then H (d i) i i' else 0

omit [Fintype I] in
theorem endpointBernMatrix_row_vanish (H : ℕ → Matrix I I ℂ) (d : I → ℕ)
    (hv : ∀ j i i', j < max (d i) (d i') → H j i i'=0)
    (D N k : ℕ) (i i' : I) (hi : k<max (d i) (d i')) :
    endpointBernMatrix H D N k i i'=0 := by
  classical
  simp only [endpointBernMatrix,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j≤k
  · simp [hv j i i' (hj.trans_lt hi)]
  · simp [bernRatio_eq_zero_of_gt (lt_of_not_ge hj)]

omit [Fintype I] in
theorem endpointNormalizedEntry_error (H : ℕ → Matrix I I ℂ) (d : I → ℕ)
    (hv : ∀ j i i', j < max (d i) (d i') → H j i i'=0)
    (D N k : ℕ) (hN : 0<N) (hk : k≤N) (i i' : I) (hi : d i≤k) (hi' : d i'≤k)
    (hD : d i≤D) :
    ‖endpointNormalizedEntry H d D N k i i' - endpointLeadingEntry H d i i'‖ ≤
      Real.sqrt ((k:ℝ)/N) * (∑ j ∈ Finset.range (D+1), ‖H j i i'‖) := by
  classical
  let s : ℝ := Real.sqrt (bernRatio N k (d i))*Real.sqrt (bernRatio N k (d i'))
  have hs : 0 < s := mul_pos (Real.sqrt_pos.2 (bernRatio_pos hk hi)) (Real.sqrt_pos.2 (bernRatio_pos hk hi'))
  let E (j : ℕ) : ℂ :=
    if d i=d i' ∧ j=d i then 0 else ((bernRatio N k j/s : ℝ):ℂ)*H j i i'
  have hE : endpointNormalizedEntry H d D N k i i' - endpointLeadingEntry H d i i' =
      ∑ j ∈ Finset.range (D+1), E j := by
    simp only [endpointNormalizedEntry,endpointLeadingEntry,endpointBernMatrix,Matrix.sum_apply,
      Matrix.smul_apply,Complex.real_smul,Finset.sum_div]
    have HE (j : ℕ) : (bernRatio N k j : ℂ) * H j i i' /
          ((Real.sqrt (bernRatio N k (d i))*Real.sqrt (bernRatio N k (d i')) : ℝ):ℂ) =
        ((bernRatio N k j/s : ℝ):ℂ)*H j i i' := by
      simp only [Complex.ofReal_div,s]
      ring
    simp_rw [HE]
    by_cases h : d i=d i'
    · have HM : d i ∈ Finset.range (D+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hD)
      have hsame : bernRatio N k (d i)/s = 1 := by
        dsimp [s]; rw [← h,Real.mul_self_sqrt (bernRatio_nonneg _ _ _),div_self (bernRatio_pos hk hi).ne']
      rw [ite_eq_left h,← Finset.sum_erase_add _ _ HM,hsame,Complex.ofReal_one,one_mul,add_sub_cancel_right]
      rw [← Finset.sum_erase_add _ _ HM]
      simp only [E,h,true_and,ite_true,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    · simp [E,h]
  rw [hE,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  by_cases hj : j<max (d i) (d i')
  · simp [E,hv j i i' hj]
  · have HA := le_of_not_gt hj
    by_cases h : d i=d i' ∧ j=d i
    · simp [E,h]
      positivity
    · simp only [E,ite_eq_right h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (bernRatio_nonneg _ _ _) hs.le)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact bernRatio_normalized_cross_le_sqrt_grid hk hN hi hi'
        ((le_max_left _ _).trans HA) ((le_max_right _ _).trans HA) (by omega)

#print axioms Vienna46.endpointBernMatrix_row_vanish
#print axioms Vienna46.endpointNormalizedEntry_error
end Vienna46

