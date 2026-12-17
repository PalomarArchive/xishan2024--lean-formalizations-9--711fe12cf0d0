module
public import Vienna46.SchurGameFrobenius
public import Vienna46.SchurGameSpectralBounds
public import Mathlib.Analysis.Matrix.Spectrum
public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D : Type} [Fintype D]
theorem schurGame_threshold_matrix [DecidableEq D] (A : Matrix D D ℂ) (hA : A.IsHermitian) :
    ∃ Q : Matrix D D ℂ, Qᴴ=Q ∧ Q*Q=Q ∧ ‖A-Q‖ ≤ 2*‖A-A*A‖ ∧
      ∃ B : Matrix D D ℂ, Q=A*B ∧ Q=B*A := by
  classical
  let U := hA.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℂ (Matrix D D ℂ) U
  let x := hA.eigenvalues
  let d (u : D → ℝ) : Matrix D D ℂ := Matrix.diagonal (fun k => (u k : ℂ))
  let q := fun k : D => if (1:ℝ)/2 ≤ x k then (1:ℝ) else 0
  let b := fun k : D => if (1:ℝ)/2 ≤ x k then (x k)⁻¹ else 0
  have he : A = f (d x) := hA.spectral_theorem
  have hd (u v : D → ℝ) : d u * d v = d (fun k => u k * v k) := by
    simp [d, Matrix.diagonal_mul_diagonal]
  have hm (u v : D → ℝ) : d u - d v = d (fun k => u k-v k) := by
    simp [d, ← Matrix.diagonal_sub]
  have hstar (u : D → ℝ) : (d u)ᴴ = d u := by
    simp [d, Matrix.diagonal_conjTranspose]
  have hf (B : Matrix D D ℂ) : ‖f B‖=‖B‖ := by
    change ‖Unitary.conjStarAlgAut ℂ (Matrix D D ℂ) U B‖=‖B‖
    rw [Unitary.conjStarAlgAut_apply]
    exact (schurGame_frobenius_unitary_right _ _ (by
      rw [show (star (U : Matrix D D ℂ))ᴴ = (U : Matrix D D ℂ) by exact star_star _]
      exact Unitary.coe_star_mul_self U)).trans
      (schurGame_frobenius_unitary_left _ _ (Unitary.coe_star_mul_self U))
  refine ⟨f (d q),?_,?_,?_,f (d b),?_,?_⟩
  · change star (f (d q)) = _
    rw [← map_star, show star (d q) = (d q)ᴴ by rfl,hstar]
  · rw [← map_mul, hd]
    congr 2
    funext k
    dsimp [q]
    split_ifs <;> norm_num
  · rw [he, ← map_sub, ← map_mul, ← map_sub, hf, hf, hd, hm, hm]
    have hdNorm (u : D → ℝ) : ‖d u‖^2 = ∑ j, (u j)^2 := by
      rw [schurGame_frobenius_sq_trace, hstar, hd]
      simp [d, Matrix.trace_diagonal, Complex.re_sum, pow_two]
    have hle : ‖d (fun k => x k - q k)‖^2 ≤
        (2*‖d (fun k => x k - x k*x k)‖)^2 := by
      rw [mul_pow, hdNorm, hdNorm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      norm_num [q, pow_two] at *
      simpa [q, pow_two] using projection_threshold_all_sq (x k)
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) hle
  · rw [he, ← map_mul, hd]
    congr 2
    funext k
    dsimp [q,b]
    split_ifs with h
    · exact (mul_inv_cancel₀ (by linarith : x k ≠ 0)).symm
    · simp
  · rw [he, ← map_mul, hd]
    congr 2
    funext k
    dsimp [q,b]
    split_ifs with h
    · exact (inv_mul_cancel₀ (by linarith : x k ≠ 0)).symm
    · simp
end Vienna46
