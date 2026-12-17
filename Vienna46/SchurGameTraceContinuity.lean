module
public import Vienna46.SchurGameFrobenius
public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D : Type} [Fintype D]
theorem schurGame_norm_trace_products (A B : Matrix D D ℂ) :
    ‖(Aᴴ*B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have h₁ : ‖(Aᴴ*B).trace‖ ≤ ∑ i : D×D, ‖A i.2 i.1‖*‖B i.2 i.1‖ := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul,norm_star])
  have hs (C : Matrix D D ℂ) : ∑ i : D×D, ‖C i.2 i.1‖^2 = ‖C‖^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp only [Real.rpow_two]
  apply h₁.trans
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : D×D => ‖A i.2 i.1‖) (fun i : D×D => ‖B i.2 i.1‖)
  rw [hs, hs, ← mul_pow] at hc
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) hc

theorem schurGame_projection_frobenius_bound [DecidableEq D] (P : Matrix D D ℂ)
    (h : Pᴴ=P) (hp : P*P=P) : ‖P‖ ≤ ‖(1:Matrix D D ℂ)‖ := by
  simpa only [mul_one] using schurGame_frobenius_projection_left P 1 h hp

theorem schurGame_trace_pair_error [DecidableEq D] (P P' Q Q' : Matrix D D ℂ)
    (hp : ‖P'‖ ≤ ‖(1:Matrix D D ℂ)‖) (hq : ‖Q‖ ≤ ‖(1:Matrix D D ℂ)‖) :
    ‖(Pᴴ*Q).trace - (P'ᴴ*Q').trace‖ ≤
      ‖(1:Matrix D D ℂ)‖ * (‖P-P'‖+‖Q-Q'‖) := by
  have he : (Pᴴ*Q).trace - (P'ᴴ*Q').trace =
      ((P-P')ᴴ*Q).trace + (P'ᴴ*(Q-Q')).trace := by
    rw [Matrix.conjTranspose_sub,sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub]
    abel
  rw [he]
  have h := (norm_add_le _ _).trans (add_le_add
    (schurGame_norm_trace_products (P-P') Q) (schurGame_norm_trace_products P' (Q-Q')))
  calc
    _ ≤ ‖P-P'‖*‖Q‖ + ‖P'‖*‖Q-Q'‖ := h
    _ ≤ ‖P-P'‖*‖(1:Matrix D D ℂ)‖ + ‖(1:Matrix D D ℂ)‖*‖Q-Q'‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    _ = _ := by ring
end Vienna46
