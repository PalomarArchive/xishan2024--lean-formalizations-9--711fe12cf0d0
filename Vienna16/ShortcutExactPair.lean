module
public import Vienna16.ExactCubicCost
@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix

noncomputable def normalizedPair {m : ℕ} (P Q : PauliWord m) (a b r : ℝ) : MatrixState m :=
  (a/r) • pauliGenerator P + (b/r) • pauliGenerator Q

theorem normalizedPair_sq {m : ℕ} (P Q : PauliWord m) (a b r : ℝ)
    (hAnti : pauliGenerator P * pauliGenerator Q + pauliGenerator Q * pauliGenerator P = 0)
    (hr : r ≠ 0) (hsq : r^2=a^2+b^2) :
    normalizedPair P Q a b r * normalizedPair P Q a b r = -1 := by
  unfold normalizedPair
  simp only [add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,smul_smul]
  rw [pauliGenerator_sq,pauliGenerator_sq, mul_comm (b/r) (a/r)]
  have h := congrArg (fun M : MatrixState m => ((a/r)*(b/r)) • M) hAnti
  rw [smul_add,smul_zero] at h
  have hnorm : (a/r)*(a/r)+(b/r)*(b/r)=1 := by
    field_simp
    nlinarith
  calc
    _ = ((a/r)*(a/r)+(b/r)*(b/r)) • (-1 : MatrixState m) +
        (((a/r)*(b/r)) • (pauliGenerator P*pauliGenerator Q) +
         ((a/r)*(b/r)) • (pauliGenerator Q*pauliGenerator P)) := by
      rw [add_smul]
      abel
    _ = _ := by rw [h,hnorm,one_smul,add_zero]

theorem normalizedPair_star {m : ℕ} (P Q : PauliWord m) (a b r : ℝ) :
    star (normalizedPair P Q a b r) = - normalizedPair P Q a b r := by
  simp [normalizedPair,star_add,star_smul,pauliGenerator_star,smul_neg,add_comm]

noncomputable def pairAxes {m : ℕ} (P Q : PauliWord m) (a b r : ℝ) : PauliCoords m :=
  fun T => (if T=P then a/r else 0) + (if T=Q then b/r else 0)

theorem pairAxes_repr {m : ℕ} (P Q : PauliWord m) (a b r : ℝ) :
    ∑ T, pairAxes P Q a b r T • pauliGenerator T = normalizedPair P Q a b r := by
  classical
  simp [pairAxes,normalizedPair,add_smul,Finset.sum_add_distrib,ite_smul]

theorem pairAxes_l1_le {m : ℕ} (P Q : PauliWord m) (a b r : ℝ) :
    ∑ T, |pairAxes P Q a b r T| ≤ |a/r|+|b/r| := by
  classical
  calc
    _ ≤ ∑ T : PauliWord m, (|if T=P then a/r else 0| + |if T=Q then b/r else 0|) :=
      Finset.sum_le_sum fun _ _ => abs_add_le _ _
    _ = _ := by simp [Finset.sum_add_distrib,apply_ite (abs : ℝ → ℝ)]

theorem exactPair_circuit {m : ℕ} (P Q : PauliWord m) (a b r : ℝ)
    (hAnti : pauliGenerator P * pauliGenerator Q + pauliGenerator Q * pauliGenerator P = 0)
    (hr : 0 < r) (hsq : r^2=a^2+b^2) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : Circuit m, circuitCost c < |a|+|b|+ε ∧
      ∀ v, run c v = cubicRotation (normalizedPair P Q a b r) r *ᵥ v := by
  have hnorm := normalizedPair_sq P Q a b r hAnti hr.ne' hsq
  have hcube : normalizedPair P Q a b r * normalizedPair P Q a b r * normalizedPair P Q a b r =
      - normalizedPair P Q a b r := by rw [hnorm,neg_mul,one_mul]
  obtain ⟨c,hc,runC⟩ := exists_exact_cubicRotation_circuit (pairAxes P Q a b r)
    _ (pairAxes_repr P Q a b r) hcube (normalizedPair_star P Q a b r) r ε hε
  refine ⟨c,hc.trans_le ?_,runC⟩
  apply add_le_add_left _ ε
  calc
    _ ≤ |r| * (|a/r|+|b/r|) := mul_le_mul_of_nonneg_left (pairAxes_l1_le P Q a b r) (abs_nonneg _)
    _ = _ := by rw [abs_div,abs_div,mul_add,mul_div_cancel₀ _ (abs_pos.mpr hr.ne').ne',
        mul_div_cancel₀ _ (abs_pos.mpr hr.ne').ne']

end Vienna16

