module
public import Vienna46.BernsteinEndpointPolynomial

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem matrixPolyBernstein_error (F : Matrix I I ℂ[X]) (D N k : ℕ)
    (hD : ∀ i i', (F i i').natDegree≤D) (hN : D<N) (hk : k≤N) (i i' : I) :
    ‖endpointBernMatrix (matrixPolyTaylor F) D N k i i' - matrixPolyEval F ((k:ℝ)/N) i i'‖ ≤
      (∑ j ∈ Finset.range (D+1), ‖(F i i').coeff j‖*(j:ℝ))*((D:ℝ)/(N-D:ℝ)) := by
  classical
  rw [endpointBernMatrix_poly_apply]
  have HE : (matrixPolyEval F ((k:ℝ)/N) i i') =
      ∑ j ∈ Finset.range (D+1), ((k:ℝ)/N : ℝ)^j * (F i i').coeff j := by
    change (F i i').eval (((k:ℝ)/N : ℝ):ℂ) = _
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hD i i')))]
    · conv_lhs => rw [(F i i').as_sum_range_C_mul_X_pow]
      simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    · intro j _ hj
      have h' : (F i i').natDegree<j := by simpa using hj
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt h']
  rw [HE,complexBernCoeff,← Finset.sum_sub_distrib,Finset.sum_mul]
  simp_rw [← Complex.ofReal_pow,← sub_mul,← Complex.ofReal_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,mul_comm ‖(F i i').coeff j‖]
  exact mul_le_mul_of_nonneg_right (bernRatio_error hk hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (norm_nonneg _)

theorem matrixPolyBernstein_eventually_psd (F : Matrix I I ℂ[X]) (D : ℕ)
    (hD : ∀ i i', (F i i').natDegree≤D)
    (hH : ∀ j, (matrixPolyTaylor F j).IsHermitian)
    (hHR : ∀ j, (matrixPolyTaylor (matrixPolyFlip F) j).IsHermitian)
    (hInterior : ∀ t : ℝ, 0<t → t<1 → (matrixPolyEval F t).PosDef)
    (U₀ V₀ U₁ V₁ : Matrix I I ℂ) (d₀ d₁ : I → ℕ)
    (hLeft : bernsteinEndpointFlag (matrixPolyTaylor F) D U₀ V₀ d₀)
    (hRight : bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip F)) D U₁ V₁ d₁) :
    ∃ N₀ : ℕ, D<N₀ ∧ ∀ N≥N₀, ∀ k≤N, (endpointBernMatrix (matrixPolyTaylor F) D N k).PosSemidef := by
  classical
  obtain ⟨δ₀,hδ₀,hnear₀⟩ := hLeft.near hH
  obtain ⟨δ₁,hδ₁,hnear₁⟩ := hRight.near hHR
  let δ := min (1/4:ℝ) (min δ₀ δ₁)
  have hδ : 0<δ := lt_min (by norm_num) (lt_min hδ₀ hδ₁)
  have hδ₄ : δ≤1/4 := min_le_left _ _
  have hδLeft : δ≤δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδRight : δ≤δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  let K := Set.Icc δ (1-δ)
  have hKNE : K.Nonempty := ⟨1/2, ⟨by linarith,by linarith⟩⟩
  have hc (i i' : I) : Continuous (fun t => matrixPolyEval F t i i') := by
    exact (F i i').continuous.comp Complex.continuous_ofReal
  obtain ⟨ε,hε,hmargin⟩ := matrixPosDef_compact_family_margin (matrixPolyEval F) K isCompact_Icc hKNE hc
    (fun t ht => hInterior t (hδ.trans_le ht.1) (by have := ht.2; linarith))
  let A := ∑ i : I, ∑ i' : I, ∑ j ∈ Finset.range (D+1), ‖(F i i').coeff j‖*(j:ℝ)
  have hA : 0≤A := by dsimp [A]; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (A*(D:ℝ)/ε)
  let N₀ := D+M+1
  have hN₀ : D<N₀ := by dsimp [N₀]; omega
  refine ⟨N₀,hN₀,?_⟩
  intro N hN k hk
  have hDN := hN₀.trans_le hN
  have hNpos : 0<N := by omega
  have hNreal : (0:ℝ)<N := by exact_mod_cast hNpos
  by_cases h0 : (k:ℝ)/N≤δ
  · exact hnear₀ N k hNpos hk (h0.trans hδLeft)
  by_cases h1 : (N-k:ℕ)/((N:ℕ):ℝ)≤δ
  · let q : Fin (N+1) := ⟨N-k,by omega⟩
    have hq : q.rev.val=k := by rw [Fin.val_rev]; dsimp [q]; omega
    rw [← hq,← endpointBernMatrix_flip F D N q hD hDN.le]
    exact hnear₁ N (N-k) hNpos (Nat.sub_le _ _) (h1.trans hδRight)
  · have ht : (k:ℝ)/N∈K := by
      have HH : ((N-k:ℕ):ℝ)/N = 1-(k:ℝ)/N := by rw [Nat.cast_sub hk]; field_simp
      refine ⟨le_of_lt (lt_of_not_ge h0),?_⟩
      rw [HH] at h1
      linarith [lt_of_not_ge h1]
    apply Matrix.PosDef.posSemidef
    apply hmargin _ ht _ (endpointBernMatrix_hermitian _ _ _ _ hH)
    intro i i'
    have HA : (∑ j ∈ Finset.range (D+1), ‖(F i i').coeff j‖*(j:ℝ))≤A :=
      (Finset.single_le_sum (f := fun b : I => ∑ j ∈ Finset.range (D+1), ‖(F i b).coeff j‖*(j:ℝ))
        (fun b _ => by positivity) (Finset.mem_univ i')).trans
      (Finset.single_le_sum (f := fun a : I => ∑ b : I, ∑ j ∈ Finset.range (D+1), ‖(F a b).coeff j‖*(j:ℝ))
        (fun a _ => by positivity) (Finset.mem_univ i))
    apply (matrixPolyBernstein_error F D N k hD hDN hk i i').trans
    have hDN' : 0<(N:ℝ)-D := sub_pos.mpr (by exact_mod_cast hDN)
    apply (mul_le_mul_of_nonneg_right HA (div_nonneg (by positivity) hDN'.le)).trans
    rw [← mul_div_assoc,div_le_iff₀ hDN']
    have HN : (N₀:ℝ)≤N := by exact_mod_cast hN
    have HND : (M:ℝ)≤ (N:ℝ)-D := by
      simp only [N₀,Nat.cast_add,Nat.cast_one] at HN
      linarith
    exact ((div_lt_iff₀ hε).1 hM).le.trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right HND hε.le)

#print axioms Vienna46.matrixPolyBernstein_eventually_psd
end Vienna46

