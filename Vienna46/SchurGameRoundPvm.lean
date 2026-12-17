module
public import Vienna46.SchurGameRoundCompression
@[expose] public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D : Type} [Fintype D]
/-- Uniform rounding constants for one finite question. -/
def schurGamePvmConstant : ℕ → ℝ
  | 0 => 0
  | n+1 => schurGamePvmConstant n + 4 * n * (schurGamePvmConstant n + 1)

theorem schurGamePvmConstant_nonneg (n : ℕ) : 0 ≤ schurGamePvmConstant n := by
  induction n with
  | zero => simp [schurGamePvmConstant]
  | succ n h => simp only [schurGamePvmConstant]; positivity

theorem schurGame_round_partial [DecidableEq D] {A : Type} [DecidableEq A]
    (F : Finset A) (P : A → Matrix D D ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i)ᴴ=P i) (hp : ∀ i, P i * P i=P i)
    (hov : ∀ i j, i ≠ j → ‖P i*P j‖ ≤ ε) :
    ∃ Q : A → Matrix D D ℂ,
      (∀ i ∈ F, (Q i)ᴴ=Q i ∧ Q i*Q i=Q i ∧
        ‖Q i-P i‖ ≤ schurGamePvmConstant F.card*ε) ∧
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Q i*Q j=0) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨P, by simp, by simp⟩
  | @insert a F ha IH =>
    obtain ⟨Q,hQ,horth⟩ := IH
    let S := ∑ i ∈ F, Q i
    have hS : Sᴴ=S := by
      dsimp [S]
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i hi => (hQ i hi).1
    have hright (i : A) (hi : i∈F) : Q i*S=Q i := by
      dsimp [S]
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (hQ i hi).2.1
      · intro j hj hji
        exact horth i hi j hj hji.symm
      · simp [hi]
    have hleft (i : A) (hi : i∈F) : S*Q i=Q i := by
      have h := congrArg Matrix.conjTranspose (hright i hi)
      simpa only [Matrix.conjTranspose_mul,hS,(hQ i hi).1] using h
    have hs : S*S=S := by
      conv_lhs => rw [show S = ∑ i ∈ F,Q i by rfl,Finset.sum_mul]
      change (∑ i ∈ F,Q i*S) = _
      exact Finset.sum_congr rfl hright
    have hbound : ‖S*P a‖ ≤ F.card * ((schurGamePvmConstant F.card+1)*ε) := by
      dsimp [S]
      rw [Finset.sum_mul]
      apply (norm_sum_le _ _).trans
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro i hi
      rw [show Q i*P a = (Q i-P i)*P a+P i*P a by rw [sub_mul]; abel]
      have hh := (norm_add_le ((Q i-P i)*P a) (P i*P a)).trans
        (add_le_add (((schurGame_frobenius_projection_right (P a) (Q i-P i) (hP a) (hp a))).trans
        (hQ i hi).2.2) (hov i a (by rintro rfl; exact ha hi)))
      linarith
    obtain ⟨R,hR,hr,hSR,hRS,herr⟩ := schurGame_round_compression (P a) S (hP a) hS (hp a) hs
    let Q' := Function.update Q a R
    have hnew : Q' a = R := Function.update_self ..
    have hold (i : A) (hi : i∈F) : Q' i=Q i := Function.update_of_ne (by rintro rfl; exact ha hi) ..
    have hexp : schurGamePvmConstant (insert a F).card =
        schurGamePvmConstant F.card + 4 * F.card * (schurGamePvmConstant F.card+1) := by
      rw [Finset.card_insert_of_notMem ha, schurGamePvmConstant]
    have hmon : schurGamePvmConstant F.card ≤ schurGamePvmConstant (insert a F).card := by
      rw [hexp]
      have := schurGamePvmConstant_nonneg F.card
      linarith [show 0 ≤ 4 * (F.card : ℝ) * (schurGamePvmConstant F.card+1) by positivity]
    refine ⟨Q',?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [hnew]
        refine ⟨hR,hr,?_⟩
        rw [hexp]
        have h' := mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ)≤4)
        nlinarith [mul_nonneg (schurGamePvmConstant_nonneg F.card) hε]
      · rw [hold i hi]
        exact ⟨(hQ i hi).1,(hQ i hi).2.1,(hQ i hi).2.2.trans
          (mul_le_mul_of_nonneg_right hmon hε)⟩
    · intro i hi j hj hij
      have hi' := Finset.mem_insert.mp hi
      have hj' := Finset.mem_insert.mp hj
      clear hi hj
      rcases hi' with rfl|hi
      · rcases hj' with rfl|hj
        · exact (hij rfl).elim
        · rw [hnew,hold j hj,← hleft j hj,← Matrix.mul_assoc,hRS,zero_mul]
      · rcases hj' with rfl|hj
        · rw [hold i hi,hnew,← hright i hi,Matrix.mul_assoc,hSR,mul_zero]
        · rw [hold i hi,hold j hj]
          exact horth i hi j hj hij
theorem schurGame_round_pvm [DecidableEq D] {A : Type} [Fintype A] [DecidableEq A]
    (a : A) (P : A → Matrix D D ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i)ᴴ=P i) (hp : ∀ i, P i * P i=P i)
    (hov : ∀ i j, i ≠ j → ‖P i*P j‖ ≤ ε) :
    ∃ Q : A → Matrix D D ℂ,
      (∀ i, (Q i)ᴴ=Q i ∧ Q i*Q i=Q i) ∧
      (∀ i j, i ≠ j → Q i*Q j=0) ∧
      (∑ i, Q i)=1 ∧
      ∀ i, ‖Q i-P i‖ ≤ ‖(∑ j, P j)-1‖ +
        (Fintype.card A : ℝ) * schurGamePvmConstant (Finset.univ.erase a).card * ε := by
  classical
  let F := Finset.univ.erase a
  obtain ⟨Q,hQ,horth⟩ := schurGame_round_partial F P ε hε hP hp hov
  let S := ∑ i ∈ F, Q i
  have hS : Sᴴ=S := by
    dsimp [S]
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hQ i hi).1
  have hright (i : A) (hi : i∈F) : Q i*S=Q i := by
    dsimp [S]
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hQ i hi).2.1
    · intro j hj hji
      exact horth i hi j hj hji.symm
    · simp [hi]
  have hleft (i : A) (hi : i∈F) : S*Q i=Q i := by
    have h := congrArg Matrix.conjTranspose (hright i hi)
    simpa only [Matrix.conjTranspose_mul,hS,(hQ i hi).1] using h
  have hs : S*S=S := by
    conv_lhs => rw [show S = ∑ i ∈ F,Q i by rfl,Finset.sum_mul]
    change (∑ i ∈ F,Q i*S)=_
    exact Finset.sum_congr rfl hright
  let Q' := Function.update Q a (1-S)
  have hnew : Q' a=1-S := Function.update_self ..
  have hf (i : A) (hi : i≠a) : i∈F := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  have hold (i : A) (hi : i≠a) : Q' i=Q i := Function.update_of_ne hi ..
  have hcard (i : ℝ) (hi : 0 ≤ i) : (F.card : ℝ)*i ≤ (Fintype.card A : ℝ)*i := by
    apply mul_le_mul_of_nonneg_right _ hi
    exact_mod_cast Finset.card_le_univ F
  refine ⟨Q',?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i=a
    · subst i
      rw [hnew, Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hS]
      exact ⟨rfl,by rw [sub_mul,mul_sub,mul_sub,one_mul,mul_one,hs,sub_self,sub_zero,one_mul]⟩
    · rw [hold i hi]
      exact ⟨(hQ i (hf i hi)).1,(hQ i (hf i hi)).2.1⟩
  · intro i j hij
    by_cases hi : i=a
    · subst i
      rw [hnew,hold j hij.symm,sub_mul,one_mul,hleft j (hf j hij.symm),sub_self]
    · by_cases hj : j=a
      · subst j
        rw [hold i hi,hnew,mul_sub,mul_one,hright i (hf i hi),sub_self]
      · rw [hold i hi,hold j hj]
        exact horth i (hf i hi) j (hf j hj) hij
  · rw [← Finset.sum_erase_add (f := Q') Finset.univ (Finset.mem_univ a), hnew]
    rw [show ∑ i ∈ Finset.univ.erase a,Q' i = S by
      exact Finset.sum_congr rfl (fun i hi => hold i (Finset.mem_erase.mp hi).1)]
    abel
  · intro i
    let K := schurGamePvmConstant F.card*ε
    have hk : 0 ≤ K := mul_nonneg (schurGamePvmConstant_nonneg _) hε
    change _ ≤ _ + (Fintype.card A : ℝ) * schurGamePvmConstant F.card*ε
    rw [mul_assoc]
    change _ ≤ _ + (Fintype.card A : ℝ)*K
    by_cases hi : i=a
    · subst i
      rw [hnew]
      have hrewrite : 1-S-P a = (∑ j ∈ F,(P j-Q j)) - ((∑ j,P j)-1) := by
        rw [← Finset.sum_erase_add (f := P) Finset.univ (Finset.mem_univ a)]
        change _ = (∑ j ∈ F,(P j-Q j)) - ((∑ j ∈ F,P j)+P a-1)
        rw [Finset.sum_sub_distrib]
        change 1-S-P a = _ - S - (_+P a-1)
        abel
      rw [hrewrite]
      have hsum : ‖∑ j ∈ F,(P j-Q j)‖ ≤ (F.card : ℝ)*K := by
        apply (norm_sum_le _ _).trans
        rw [← nsmul_eq_mul,← Finset.sum_const]
        exact Finset.sum_le_sum fun j hj => by rw [norm_sub_rev]; exact (hQ j hj).2.2
      have h := (norm_sub_le (∑ j ∈ F,(P j-Q j)) ((∑ j,P j)-1)).trans (add_le_add (hsum.trans (hcard K hk)) le_rfl)
      simpa only [add_comm] using h
    · rw [hold i hi]
      have hd : (1:ℝ) ≤ Fintype.card A := by
        exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩)
      have h := (hQ i (hf i hi)).2.2.trans (le_mul_of_one_le_left hk hd)
      linarith [norm_nonneg ((∑ j,P j)-1)]
end Vienna46
