module
public import Vienna46.SchurGameRoundPvm
public import Vienna46.SchurGameUnitaryProjection
public import Vienna46.SchurGameProjectionOverlap
public import Vienna46.SchurGameTraceContinuity
public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D : Type} [Fintype D]
theorem schurGame_overlap_norm_bound [DecidableEq D] {A : Type} [Fintype A] [DecidableEq A]
    (P : A → Matrix D D ℂ) (hP : ∀ i, (P i)ᴴ=P i) (hp : ∀ i, P i*P i=P i)
    (η : ℝ) (hη : ‖(∑ i,P i)-1‖ ≤ η) (i j : A) (hij : i ≠ j) :
    ‖P i*P j‖ ≤ Real.sqrt (η^2 + ‖(1:Matrix D D ℂ)‖*η) := by
  have hn : 0 ≤ η := (norm_nonneg _).trans hη
  let E : Matrix D D ℂ := (∑ i,P i)-1
  have hE : Eᴴ=E := by
    simp only [E,Matrix.conjTranspose_sub,Matrix.conjTranspose_sum,Matrix.conjTranspose_one,hP]
  have h := schurGame_single_overlap_bound P hP hp i j hij
  change (P i*P j).trace.re ≤ (E*E+E).trace.re at h
  rw [schurGame_projection_overlap (P i) (P j) (hP i) (hP j) (hp i) (hp j),
    ← schurGame_frobenius_sq_trace, Matrix.trace_add, Complex.add_re,
    show E*E=Eᴴ*E by rw [hE], ← schurGame_frobenius_sq_trace] at h
  have htr : E.trace.re ≤ ‖(1:Matrix D D ℂ)‖*‖E‖ := by
    have h' := schurGame_norm_trace_products (1:Matrix D D ℂ) E
    rw [Matrix.conjTranspose_one,one_mul] at h'
    exact (Complex.re_le_norm _).trans h'
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  exact (h.trans (add_le_add le_rfl htr)).trans
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hη 2)
      (mul_le_mul_of_nonneg_left hη (norm_nonneg _)))

theorem schurGame_round_unitary_manuscript [DecidableEq D] {A : Type} [Fintype A] [DecidableEq A]
    (a : A) (U V : A → Matrix D D ℂ)
    (hu : ∀ i, (U i)ᴴ*U i=1) (hv : ∀ i, (V i)ᴴ*V i=1)
    (ε σ : ℝ)
    (he : ∀ i, ‖(((Real.sqrt 2 : ℝ):ℂ)⁻¹) • (1+Complex.I • U i)-V i‖ ≤ ε)
    (hs : ‖(∑ i, (2:ℂ)⁻¹ • (1-U i))-1‖ ≤ σ) :
    let η := (Fintype.card A : ℝ)*(6*ε)+σ
    let δ := 6*ε+η+(Fintype.card A : ℝ) * schurGamePvmConstant (Finset.univ.erase a).card *
      Real.sqrt (η^2+‖(1:Matrix D D ℂ)‖*η)
    ∃ Q : A → Matrix D D ℂ,
      (∀ i, (Q i)ᴴ=Q i ∧ Q i*Q i=Q i) ∧
      (∀ i j, i ≠ j → Q i*Q j=0) ∧ (∑ i,Q i)=1 ∧
      ∀ i, ‖(2:ℂ)⁻¹ • (1-U i)-Q i‖ ≤ δ := by
  classical
  dsimp only
  let S : A → Matrix D D ℂ := fun i => (2:ℂ)⁻¹ • (1-U i)
  let η := (Fintype.card A : ℝ)*(6*ε)+σ
  choose P hP using fun i => schurGame_unitary_to_projection (U i) (hu i)
  have hp i : P i*P i=P i := (hP i).2.1
  have hph i : (P i)ᴴ=P i := (hP i).1
  have hnear (i : A) : ‖S i-P i‖ ≤ 6*ε := by
    exact ((hP i).2.2.trans (schurGame_phase_defect_frobenius (U i) (V i) (hu i)
      (mul_eq_one_comm.mp (hv i)) (hv i))).trans (mul_le_mul_of_nonneg_left (he i) (by norm_num))
  have hsum : ‖(∑ i, P i)-1‖ ≤ η := by
    rw [show (∑ i, P i)-1 = (∑ i, (P i-S i))+((∑ i,S i)-1) by
      rw [Finset.sum_sub_distrib]; abel]
    apply (norm_add_le _ _).trans
    apply add_le_add _ hs
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => by rw [norm_sub_rev]; exact hnear i
  let q := Real.sqrt (η^2+‖(1:Matrix D D ℂ)‖*η)
  obtain ⟨Q,hQ,horth,hunit,herr⟩ := schurGame_round_pvm a P q (Real.sqrt_nonneg _) hph hp
    (fun i j hij => schurGame_overlap_norm_bound P hph hp η hsum i j hij)
  refine ⟨Q,hQ,horth,hunit,?_⟩
  intro i
  change ‖S i-Q i‖ ≤ 6*ε+η+_
  have hrev := herr i
  rw [norm_sub_rev (Q i) (P i)] at hrev
  have hh := (norm_sub_le_norm_sub_add_norm_sub (S i) (P i) (Q i)).trans
    (add_le_add (hnear i) (hrev.trans (add_le_add hsum le_rfl)))
  simpa only [add_assoc] using hh
end Vienna46
