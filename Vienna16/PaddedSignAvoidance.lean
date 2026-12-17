module
public import Vienna16.ComplexSignAvoidance
@[expose] public section
namespace Vienna16
open scoped BigOperators

noncomputable def complexOverlap {m : ℕ} (v w : State m) : ℂ :=
  ∑ b, star (v b) * w b

noncomputable def signNormalized {h : ℕ} (s : Bits h → Bool) : State h :=
  fun b => ((signBit (s b) / Real.sqrt (2^h) : ℝ) : ℂ)

theorem normSq_signNormalized {h : ℕ} (s : Bits h → Bool) (b : Bits h) :
    Complex.normSq (signNormalized s b) = (1:ℝ) / 2^h := by
  rw [signNormalized, Complex.normSq_ofReal, ← sq, div_pow, Real.sq_sqrt (by positivity)]
  cases s b <;> simp [signBit]

theorem energy_signNormalized {h : ℕ} (s : Bits h → Bool) :
    energy (signNormalized s) = 1 := by
  simp_rw [energy, normSq_signNormalized]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow]
  push_cast
  field_simp

noncomputable def signOverlapCoefficient {h k : ℕ} (v : State (h+k))
    (tail : State k) (x : Bits h) : ℂ :=
  (∑ y : Bits k, star (v ((splitBits h k).symm (x,y))) * tail y) / (Real.sqrt (2^h) : ℂ)

theorem complexOverlap_signNormalized {h k : ℕ} (v : State (h+k)) (tail : State k)
    (s : Bits h → Bool) :
    complexOverlap v (tensor (signNormalized s) tail) =
      signedComplex (signOverlapCoefficient v tail) s := by
  classical
  simp only [complexOverlap, tensor]
  rw [← (splitBits h k).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  unfold signedComplex signOverlapCoefficient signNormalized
  push_cast
  simp only [Complex.real_smul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem signOverlapCoefficient_sq_sum_le {h k : ℕ} (v : State (h+k)) (tail : State k)
    (hv : energy v = 1) (ht : energy tail = 1) :
    ∑ x, ‖signOverlapCoefficient v tail x‖^2 ≤ (1:ℝ)/2^h := by
  let w (x : Bits h) (y : Bits k) := v ((splitBits h k).symm (x,y))
  have hb (x : Bits h) :
      ‖∑ y, star (w x y) * tail y‖^2 ≤ ∑ y, ‖w x y‖^2 := by
    have hnorm : ‖∑ y, star (w x y) * tail y‖ ≤ ∑ y, ‖w x y‖ * ‖tail y‖ := by
      simpa only [norm_mul, norm_star] using
        (norm_sum_le (Finset.univ : Finset (Bits k)) (fun y => star (w x y) * tail y))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bits k))
      (fun y => ‖w x y‖) (fun y => ‖tail y‖)
    have htail : ∑ y, ‖tail y‖^2 = 1 := by simpa only [Complex.sq_norm, energy] using ht
    rw [htail, mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
  have hb' (x : Bits h) :
      ‖signOverlapCoefficient v tail x‖^2 ≤ (∑ y, ‖w x y‖^2)/2^h := by
    unfold signOverlapCoefficient
    change (‖_ / ((Real.sqrt ((2:ℝ)^h) : ℝ) : ℂ)‖)^2 ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right (hb x) (by positivity)
  calc
    _ ≤ ∑ x, (∑ y, ‖w x y‖^2)/2^h := Finset.sum_le_sum fun x _ => hb' x
    _ = (1:ℝ)/2^h := by
      rw [← Finset.sum_div]
      congr 1
      rw [← Fintype.sum_prod_type (fun q : Bits h × Bits k => ‖w q.1 q.2‖^2)]
      simp_rw [Complex.sq_norm]
      exact ((splitBits h k).symm.sum_comp (fun b => Complex.normSq (v b))).trans hv

theorem exists_normalized_sign_tensor_avoiding {J : Type*} [Fintype J] {h k : ℕ}
    (v : J → State (h+k)) (tail : J → State k)
    (hv : ∀ j, energy (v j) = 1) (ht : ∀ j, energy (tail j) = 1)
    (hsmall : 4*(Fintype.card J : ℝ)* Real.exp (-(2^h)/16) < 1) :
    ∃ b : Bits h → Bool, ∀ j,
      ‖complexOverlap (v j) (tensor (signNormalized b) (tail j))‖ < 1/2 := by
  let z := 1 / (2 * Real.sqrt 2)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hh : Real.sqrt 2 * z = 1/2 := by dsimp [z]; field_simp
  have he : -(z^2) / (2 * (1/(2^h))) = -(2^h)/16 := by
    dsimp [z]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    have hp : (2:ℝ)^h ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨b, hb⟩ := exists_sign_avoiding_tests
    (fun j => signOverlapCoefficient (v j) (tail j)) hz
    (show 0 < (1:ℝ)/2^h by positivity)
    (fun j => signOverlapCoefficient_sq_sum_le _ _ (hv j) (ht j)) (by rwa [he])
  refine ⟨b, fun j => ?_⟩
  rw [complexOverlap_signNormalized, ← hh]
  exact hb j

end Vienna16

#print axioms Vienna16.exists_normalized_sign_tensor_avoiding

