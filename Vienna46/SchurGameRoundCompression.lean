module
public import Vienna46.SchurGameThresholdMatrix
public import Vienna46.SchurGameOrthogonalStep
public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D : Type} [Fintype D]
theorem schurGame_round_compression [DecidableEq D] (P S : Matrix D D ℂ)
    (hP : Pᴴ=P) (hS : Sᴴ=S) (hp : P*P=P) (hs : S*S=S) :
    ∃ Q : Matrix D D ℂ, Qᴴ=Q ∧ Q*Q=Q ∧ S*Q=0 ∧ Q*S=0 ∧
      ‖Q-P‖ ≤ 4*‖S*P‖ := by
  let C : Matrix D D ℂ := 1-S
  let A := C*P*C
  have hC : Cᴴ=C := by simp [C, Matrix.conjTranspose_sub, hS]
  have hc : C*C=C := by
    dsimp [C]
    rw [sub_mul,mul_sub,mul_sub,one_mul,mul_one,hs,sub_self,sub_zero,one_mul]
  have hA : A.IsHermitian := by
    change Aᴴ=A
    simp [A, Matrix.conjTranspose_mul, hC, hP, Matrix.mul_assoc]
  obtain ⟨Q,hQ,hq,he,B,hB,hB'⟩ := schurGame_threshold_matrix A hA
  have hsc : S*C=0 := by simp [C,mul_sub,hs]
  have hcs : C*S=0 := by simp [C,sub_mul,hs]
  have hsA : S*A=0 := by
    rw [show S*A = (S*C)*P*C by dsimp [A]; noncomm_ring, hsc, zero_mul,zero_mul]
  have hAs : A*S=0 := by
    rw [show A*S = C*P*(C*S) by dsimp [A]; noncomm_ring,hcs,mul_zero]
  have h1 : ‖A-P‖ ≤ 2*‖S*P‖ := by
    rw [show A-P=-(S*P+C*(P*S)) by exact schurGame_compression_error P S, norm_neg]
    have hcomm : ‖P*S‖=‖S*P‖ := by
      rw [← Matrix.frobenius_norm_conjTranspose (P*S), Matrix.conjTranspose_mul, hP,hS]
    calc
      _ ≤ ‖S*P‖ + ‖C*(P*S)‖ := norm_add_le _ _
      _ ≤ ‖S*P‖ + ‖P*S‖ := add_le_add le_rfl (schurGame_frobenius_projection_left C (P*S) hC hc)
      _ = _ := by rw [hcomm, two_mul]
  have h2 : ‖A-A*A‖ ≤ ‖S*P‖ := by
    rw [show A-A*A = C*P*(S*P)*C by
      have h := schurGame_compression_idempotent_defect P C hp hc
      have h' : 1-C=S := by simp [C]
      rw [h'] at h
      exact h.trans (by noncomm_ring)]
    exact (schurGame_frobenius_projection_right C _ hC hc).trans <|
      (show ‖C*P*(S*P)‖ ≤ ‖P*(S*P)‖ by
        rw [Matrix.mul_assoc]
        exact schurGame_frobenius_projection_left C _ hC hc).trans
      (schurGame_frobenius_projection_left P _ hP hp)
  refine ⟨Q,hQ,hq, by rw [hB, ← Matrix.mul_assoc,hsA,zero_mul],
    by rw [hB',Matrix.mul_assoc,hAs,mul_zero],?_⟩
  have h' := norm_sub_le_norm_sub_add_norm_sub Q A P
  rw [norm_sub_rev Q A] at h'
  linarith
end Vienna46
