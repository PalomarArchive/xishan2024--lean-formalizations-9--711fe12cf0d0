module
public import Vienna46.SchurGameThresholdMatrix
public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D : Type} [Fintype D]
theorem schurGame_unitary_to_projection [DecidableEq D] (U : Matrix D D ℂ)
    (hu : Uᴴ*U=1) :
    ∃ Q : Matrix D D ℂ, Qᴴ=Q ∧ Q*Q=Q ∧
      ‖((2:ℂ)⁻¹ • (1-U))-Q‖ ≤ ‖U-Uᴴ‖ := by
  let H : Matrix D D ℂ := (2:ℂ)⁻¹ • (U+Uᴴ)
  let A : Matrix D D ℂ := (2:ℂ)⁻¹ • (1-H)
  have hu' : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have hn2 : ‖((2:ℂ)⁻¹)‖ = (2:ℝ)⁻¹ := by rw [norm_inv,show ‖(2:ℂ)‖=2 by simp]
  have hn4 : ‖((4:ℂ)⁻¹)‖ = (4:ℝ)⁻¹ := by rw [norm_inv,show ‖(4:ℂ)‖=4 by norm_num]
  have hH : Hᴴ=H := by
    rw [show Hᴴ = star H by rfl]
    simp only [H,star_smul,star_inv₀,star_add]
    rw [show star (U : Matrix D D ℂ) = Uᴴ by rfl]
    rw [show star Uᴴ = U by exact star_star U]
    simp [add_comm]
  have hA : A.IsHermitian := by
    change star A=A
    simp only [A,star_smul,star_inv₀,star_sub,star_one,show star H=H from hH]
    simp
  obtain ⟨Q,hQ,hq,herr,_⟩ := schurGame_threshold_matrix A hA
  have hHright (X : Matrix D D ℂ) : ‖X*H‖ ≤ ‖X‖ := by
    simp only [H, Matrix.mul_smul,mul_add,norm_smul,hn2]
    have hb := norm_add_le (X*U) (X*Uᴴ)
    rw [schurGame_frobenius_unitary_right _ _ hu',
      schurGame_frobenius_unitary_right _ _ (by simpa using hu)] at hb
    linarith
  have hd₁ : H-Uᴴ = (2:ℂ)⁻¹ • (U-Uᴴ) := by dsimp [H]; module
  have hd₂ : H-U = -(2:ℂ)⁻¹ • (U-Uᴴ) := by dsimp [H]; module
  have hd : ‖1-H*H‖ ≤ ‖U-Uᴴ‖ := by
    have hident : H*H-1 = (H-Uᴴ)*H+Uᴴ*(H-U) := by
      rw [← hu]
      noncomm_ring
    rw [norm_sub_rev, hident]
    have hh := (norm_add_le ((H-Uᴴ)*H) (Uᴴ*(H-U))).trans
      (add_le_add (hHright _) (le_of_eq (schurGame_frobenius_unitary_left Uᴴ _
        (by simpa using hu'))))
    rw [hd₁,hd₂,norm_smul,norm_smul,norm_neg,hn2] at hh
    rw [hd₁,hd₂]
    linarith
  have hAeq : A-A*A = (4:ℂ)⁻¹ • (1-H*H) := by
    dsimp [A]
    simp only [Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,
      one_mul,mul_one]
    module
  have haerr : ‖A-A*A‖ ≤ (4:ℝ)⁻¹ * ‖U-Uᴴ‖ := by
    rw [hAeq,norm_smul,hn4]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have hclose : (2:ℂ)⁻¹ • (1-U)-A = -(4:ℂ)⁻¹ • (U-Uᴴ) := by dsimp [A,H]; module
  refine ⟨Q,hQ,hq,?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub ((2:ℂ)⁻¹ • (1-U)) A Q
  rw [hclose,norm_smul,norm_neg,hn4] at htri
  linarith [norm_nonneg (U-Uᴴ)]
end Vienna46
