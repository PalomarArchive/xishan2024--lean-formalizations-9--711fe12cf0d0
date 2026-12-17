module
public import Vienna46.SchurGameRoundUnitary
public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D : Type} [Fintype D]
theorem schurGame_frobenius_one_sq [DecidableEq D] :
    ‖(1 : Matrix D D ℂ)‖^2 = (Fintype.card D : ℝ) := by
  rw [schurGame_frobenius_sq_trace,Matrix.conjTranspose_one,one_mul,Matrix.trace_one]
  simp

theorem schurGame_encoded_frobenius_bound [DecidableEq D] (U : Matrix D D ℂ)
    (hU : Uᴴ*U=1) :
    ‖(2:ℂ)⁻¹ • (1-U)‖ ≤ ‖(1:Matrix D D ℂ)‖ := by
  rw [norm_smul, norm_inv, show ‖(2:ℂ)‖=2 by simp]
  have hu : ‖U‖=‖(1:Matrix D D ℂ)‖ := by
    simpa only [mul_one] using schurGame_frobenius_unitary_left U 1 hU
  have hh := norm_sub_le (1:Matrix D D ℂ) U
  rw [hu] at hh
  linarith

@[expose] noncomputable def schurGameNormalizedRoundingError (A : Type) [Fintype A] [DecidableEq A]
    (a : A) (ε σ : ℝ) : ℝ :=
  let η := (Fintype.card A : ℝ)*(6*ε)+σ
  6*ε + η + (Fintype.card A : ℝ)*schurGamePvmConstant (Finset.univ.erase a).card *
    Real.sqrt (η^2+η)

theorem schurGame_round_normalized [DecidableEq D] {A : Type} [Fintype A] [DecidableEq A]
    (a : A) (U V : A → Matrix D D ℂ)
    (hu : ∀ i, (U i)ᴴ*U i=1) (hv : ∀ i, (V i)ᴴ*V i=1)
    (ε σ : ℝ)
    (he : ∀ i, ‖(((Real.sqrt 2 : ℝ):ℂ)⁻¹) • (1+Complex.I • U i)-V i‖ ≤
      ‖(1:Matrix D D ℂ)‖*ε)
    (hs : ‖(∑ i, (2:ℂ)⁻¹ • (1-U i))-1‖ ≤ ‖(1:Matrix D D ℂ)‖*σ) :
    ∃ Q : A → Matrix D D ℂ,
      (∀ i, (Q i)ᴴ=Q i ∧ Q i*Q i=Q i) ∧
      (∀ i j, i ≠ j → Q i*Q j=0) ∧ (∑ i,Q i)=1 ∧
      ∀ i, ‖(2:ℂ)⁻¹ • (1-U i)-Q i‖ ≤
        ‖(1:Matrix D D ℂ)‖ * schurGameNormalizedRoundingError A a ε σ := by
  let ρ := ‖(1:Matrix D D ℂ)‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  let K := (Fintype.card A : ℝ)*schurGamePvmConstant (Finset.univ.erase a).card
  let η := (Fintype.card A : ℝ)*(6*ε)+σ
  obtain ⟨Q,hQ,horth,hunit,herr⟩ := schurGame_round_unitary_manuscript a U V hu hv
    (ρ*ε) (ρ*σ) he hs
  refine ⟨Q,hQ,horth,hunit,?_⟩
  intro i
  change _ ≤ ρ*(6*ε+η+K*Real.sqrt (η^2+η))
  have heq : (Fintype.card A : ℝ)*(6*(ρ*ε))+ρ*σ=ρ*η := by dsimp [η]; ring
  rw [heq] at herr
  have hrad : (ρ*η)^2+ρ*(ρ*η) = ρ^2*(η^2+η) := by ring
  have h' := herr i
  change _ ≤ 6*(ρ*ε)+(ρ*η)+K*Real.sqrt ((ρ*η)^2+ρ*(ρ*η)) at h'
  rw [hrad,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hρ] at h'
  convert h' using 1; ring
@[expose] noncomputable def schurGameTraceScore [DecidableEq D] {L : Type}
    [Fintype L] (w : L×L → ℝ) (P : L → Matrix D D ℂ) : ℝ :=
  ∑ e, w e * ((P e.1)ᴴ*P e.2).trace.re / (Fintype.card D : ℝ)

theorem schurGame_normalized_score_error [DecidableEq D] [Nonempty D] {L : Type} [Fintype L]
    (w : L×L → ℝ) (P Q : L → Matrix D D ℂ) (δ : ℝ)
    (hp : ∀ i, ‖P i‖ ≤ ‖(1:Matrix D D ℂ)‖) (hq : ∀ i, ‖Q i‖ ≤ ‖(1:Matrix D D ℂ)‖)
    (he : ∀ i, ‖P i-Q i‖ ≤ ‖(1:Matrix D D ℂ)‖*δ) :
    |schurGameTraceScore w P - schurGameTraceScore w Q| ≤ 2*δ * (∑ e, |w e|) := by
  have hD : (0:ℝ) < Fintype.card D := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card D)
  let ρ := ‖(1:Matrix D D ℂ)‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hId : ρ^2 = (Fintype.card D : ℝ) := schurGame_frobenius_one_sq
  have hpair (i j : L) :
      |(((P i)ᴴ*P j).trace-((Q i)ᴴ*Q j).trace).re| ≤ (Fintype.card D : ℝ)*(2*δ) := by
    apply (Complex.abs_re_le_norm _).trans
    have h := (schurGame_trace_pair_error (P i) (Q i) (P j) (Q j) (hq i) (hp j)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (he i) (he j)) hρ)
    change _ ≤ ρ*(ρ*δ+ρ*δ) at h
    rwa [show ρ*(ρ*δ+ρ*δ)=ρ^2*(2*δ) by ring, hId] at h
  unfold schurGameTraceScore
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e _
  rw [← sub_div, ← mul_sub, ← Complex.sub_re, abs_div, abs_mul, abs_of_pos hD]
  apply (div_le_iff₀ hD).mpr
  calc
    _ ≤ |w e| * ((Fintype.card D : ℝ)*(2*δ)) :=
      mul_le_mul_of_nonneg_left (hpair e.1 e.2) (abs_nonneg _)
    _ = _ := by ring

theorem schurGame_reverse_round_score [DecidableEq D] [Nonempty D]
    {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (a : A) (U V : X → A → Matrix D D ℂ)
    (hu : ∀ x i, (U x i)ᴴ*U x i=1) (hv : ∀ x i, (V x i)ᴴ*V x i=1)
    (ε σ : ℝ)
    (he : ∀ x i, ‖(((Real.sqrt 2 : ℝ):ℂ)⁻¹) • (1+Complex.I • U x i)-V x i‖ ≤
      ‖(1:Matrix D D ℂ)‖*ε)
    (hs : ∀ x, ‖(∑ i, (2:ℂ)⁻¹ • (1-U x i))-1‖ ≤ ‖(1:Matrix D D ℂ)‖*σ)
    (w : (X×A)×(X×A) → ℝ) :
    ∃ Q : X → A → Matrix D D ℂ,
      (∀ x i, (Q x i)ᴴ=Q x i ∧ Q x i*Q x i=Q x i) ∧
      (∀ x i j, i ≠ j → Q x i*Q x j=0) ∧
      (∀ x, (∑ i,Q x i)=1) ∧
      |schurGameTraceScore w (fun e => (2:ℂ)⁻¹ • (1-U e.1 e.2)) -
       schurGameTraceScore w (fun e => Q e.1 e.2)| ≤
        2 * schurGameNormalizedRoundingError A a ε σ * (∑ e, |w e|) := by
  choose Q hQ horth hsum hδ using fun x => schurGame_round_normalized a (U x) (V x)
    (hu x) (hv x) ε σ (he x) (hs x)
  refine ⟨Q,hQ,horth,hsum,?_⟩
  exact schurGame_normalized_score_error _ _ _ _
    (fun e => schurGame_encoded_frobenius_bound (U e.1 e.2) (hu e.1 e.2))
    (fun e => schurGame_projection_frobenius_bound (Q e.1 e.2) (hQ e.1 e.2).1 (hQ e.1 e.2).2)
    (fun e => hδ e.1 e.2)
end Vienna46
