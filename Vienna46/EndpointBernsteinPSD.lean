module
public import Vienna46.EndpointMatrixError
public import Vienna46.MatrixPosDefMargin

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {I : Type} [Fintype I]

/-- The actual left endpoint degeneracy lemma: absent layers have zero rows,
and surviving layers are rescaled by their leading Bernstein weights. -/
theorem endpointBernMatrix_posSemidef_near (H : ℕ → Matrix I I ℂ) (d : I → ℕ) (D : ℕ)
    (hH : ∀ j, (H j).IsHermitian)
    (hv : ∀ j i i', j < max (d i) (d i') → H j i i'=0)
    (hD : ∀ i, d i≤D) (hLead : (Matrix.of (endpointLeadingEntry H d)).PosDef) :
    ∃ δ>0, ∀ N k : ℕ, 0<N → k≤N → (k:ℝ)/N≤δ → (endpointBernMatrix H D N k).PosSemidef := by
  classical
  let L := Matrix.of (endpointLeadingEntry H d)
  obtain ⟨ε,hε,hmargin⟩ := matrixPosDef_entry_margin L hLead
  let S := ∑ i : I, ∑ i' : I, ∑ j ∈ Finset.range (D+1), ‖H j i i'‖
  have hS : 0≤S := by dsimp [S]; positivity
  let δ := (ε/(S+1))^2
  have hδ : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro N k hN hk hgrid
  have hSmall : Real.sqrt ((k:ℝ)/N)≤ε/(S+1) := (Real.sqrt_le_iff).2 ⟨by positivity,hgrid⟩
  let C : Matrix I I ℂ := Matrix.of fun i i' =>
    if d i≤k ∧ d i'≤k then endpointNormalizedEntry H d D N k i i' else L i i'
  have hBase : (endpointBernMatrix H D N k).IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i i'
    simp only [endpointBernMatrix,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,star_sum,
      star_mul,Complex.star_def,Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.star_def,(hH j).apply i i',mul_comm]
  have hC : C.IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i i'
    by_cases h : d i≤k ∧ d i'≤k
    · have h' : d i'≤k ∧ d i≤k := h.symm
      simp only [C,Matrix.of_apply,ite_eq_left h,ite_eq_left h',endpointNormalizedEntry]
      simp only [Complex.star_def,map_div₀,Complex.conj_ofReal]
      rw [← Complex.star_def,hBase.apply i i',mul_comm (Real.sqrt (bernRatio N k (d i'))) ]
    · have h' : ¬ (d i'≤k ∧ d i≤k) := fun h' => h h'.symm
      simp only [C,Matrix.of_apply,ite_eq_right h,ite_eq_right h']
      exact hLead.isHermitian.apply i i'
  have hclose (i i' : I) : ‖C i i'-L i i'‖≤ε := by
    by_cases h : d i≤k ∧ d i'≤k
    · have HB : (∑ j ∈ Finset.range (D+1), ‖H j i i'‖)≤S := by
        apply le_trans (Finset.single_le_sum (f := fun a => ∑ j ∈ Finset.range (D+1), ‖H j i a‖)
          (fun a _ => by positivity) (Finset.mem_univ i'))
        exact Finset.single_le_sum (f := fun a : I => ∑ b : I, ∑ j ∈ Finset.range (D+1), ‖H j a b‖)
          (fun a _ => by positivity) (Finset.mem_univ i)
      rw [show C i i' = endpointNormalizedEntry H d D N k i i' by simp [C,h]]
      change ‖endpointNormalizedEntry H d D N k i i'-endpointLeadingEntry H d i i'‖≤ε
      apply (endpointNormalizedEntry_error H d hv D N k hN hk i i' h.1 h.2 (hD i)).trans
      apply (mul_le_mul hSmall HB (by positivity) (by positivity)).trans
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith
    · simp [C,h,hε.le]
  have hCpos := (hmargin C hC hclose).posSemidef
  let a (i : I) : ℂ := if d i≤k then (Real.sqrt (bernRatio N k (d i)) : ℂ) else 0
  let B := Matrix.diagonal a
  have hB : Bᴴ = B := by
    dsimp only [B]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : d i≤k <;> simp [a,h]
  have hEq : endpointBernMatrix H D N k = Bᴴ * C * B := by
    ext i i'
    rw [hB]
    dsimp only [B]
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : d i≤k ∧ d i'≤k
    · have ha : (Real.sqrt (bernRatio N k (d i)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (bernRatio_pos hk h.1)).ne'
      have ha' : (Real.sqrt (bernRatio N k (d i')) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (bernRatio_pos hk h.2)).ne'
      simp only [a,ite_eq_left h.1,ite_eq_left h.2,C,Matrix.of_apply,ite_eq_left h,endpointNormalizedEntry,
        Complex.ofReal_mul]
      field_simp
    · have Hzero := endpointBernMatrix_row_vanish H d hv D N k i i' (by omega : k<max (d i) (d i'))
      rw [Hzero]
      by_cases hi : d i≤k
      · have hi' : ¬ d i'≤k := fun hi' => h ⟨hi,hi'⟩
        simp [a,hi']
      · simp [a,hi]
  rw [hEq]
  exact hCpos.conjTranspose_mul_mul_same B

#print axioms Vienna46.endpointBernMatrix_posSemidef_near
end Vienna46

