module

public import Vienna16.PauliParseval
public import Vienna16.Lower

@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable def singleAmp {m : ℕ} (a : Bits m) (z : ℂ) : State m := z • basis a

theorem star_singleAmp {m : ℕ} (a : Bits m) (z : ℂ) :
    star (singleAmp a z) = singleAmp a (star z) := by
  have hb : star (basis a) = basis a := by
    classical
    ext b
    simp [basis, Pi.star_apply, apply_ite]
  rw [singleAmp, star_smul, hb, ← singleAmp]

theorem singleAmp_dot_right {m : ℕ} (a : Bits m) (z : ℂ) (v : State m) :
    v ⬝ᵥ singleAmp a z = z * v a := by
  classical
  rw [singleAmp, dotProduct_smul]
  have h : v ⬝ᵥ basis a = v a := by
    unfold dotProduct
    rw [Finset.sum_eq_single a]
    · simp [basis]
    · intro b _ hb
      simp [basis, Ne.symm hb]
    · simp
  rw [h, smul_eq_mul]

theorem singleAmp_dot_left {m : ℕ} (a : Bits m) (z : ℂ) (v : State m) :
    singleAmp a z ⬝ᵥ v = z * v a := by
  rw [dotProduct_comm, singleAmp_dot_right]

theorem pauliMatrix_mulVec_singleAmp {m : ℕ} (a : Bits m) (z : ℂ) (P : PauliWord m)
    (b : Bits m) :
    (pauliMatrix P *ᵥ singleAmp a z) b = z * pauliMatrix P b a := by
  change (∑ x, pauliMatrix P b x * singleAmp a z x) = _
  exact singleAmp_dot_right a z (pauliMatrix P b)

theorem trace_mul_wedge_singleAmp {m : ℕ} (j x : Bits m) (z : ℂ) (P : PauliWord m) :
    Matrix.trace (pauliMatrix P * wedgeGenerator (basis j) (singleAmp x z)) =
      z * pauliMatrix P j x - star z * pauliMatrix P x j := by
  have hj : basis j = singleAmp j 1 := by simp [singleAmp]
  rw [hj, wedgeGenerator, mul_sub, Matrix.trace_sub, Matrix.mul_vecMulVec,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, star_singleAmp,
    star_singleAmp, singleAmp_dot_right, singleAmp_dot_right, pauliMatrix_mulVec_singleAmp,
    pauliMatrix_mulVec_singleAmp]
  simp

theorem decode_wedge_singleAmp_zero {m : ℕ} (j x : Bits m) (z : ℂ) (P : PauliWord m)
    (h : flipWord P j ≠ x) :
    pauliDecode m (wedgeGenerator (basis j) (singleAmp x z)) P = 0 := by
  classical
  let A := wedgeGenerator (basis j) (singleAmp x z)
  have he : skewHermLinear m A = -Complex.I • A := by
    change (-Complex.I / 2) • (A - star A) = _
    rw [show star A = -A from wedgeGenerator_star _ _, sub_neg_eq_add,
      ← two_smul ℂ, smul_smul, div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  have hf : flipWord P x ≠ j := fun e => h (by rw [← e, flipWord_twice])
  rw [pauliDecode_apply, he, map_smul]
  have htr := trace_mul_wedge_singleAmp j x z P
  rw [pauliMatrix_apply, pauliMatrix_apply, ite_eq_right (Ne.symm hf), ite_eq_right (Ne.symm h)] at htr
  simp only [mul_zero, sub_zero] at htr
  change (-Complex.I • pauliTraceCoeff P A).re = _
  simp [pauliTraceCoeff, A, htr]

theorem trace_star_wedge_singleAmp {m : ℕ} (j x : Bits m) (z : ℂ) (hx : x ≠ j) :
    Matrix.trace (star (wedgeGenerator (basis j) (singleAmp x z)) *
      wedgeGenerator (basis j) (singleAmp x z)) = (2 * Complex.normSq z : ℂ) := by
  classical
  have hj : basis j = singleAmp j 1 := by simp [singleAmp]
  have hjj : star (basis j) ⬝ᵥ basis j = 1 := by
    rw [hj, star_singleAmp, singleAmp_dot_right]
    simp [singleAmp, basis]
  have hjx : star (basis j) ⬝ᵥ singleAmp x z = 0 := by
    rw [hj, star_singleAmp, singleAmp_dot_right]
    simp [singleAmp, basis, Ne.symm hx]
  have hxj : star (singleAmp x z) ⬝ᵥ basis j = 0 := by
    rw [star_singleAmp, singleAmp_dot_left]
    simp [basis, Ne.symm hx]
  rw [wedgeGenerator_trace_star_mul _ _ hjj hjx hxj, star_singleAmp, singleAmp_dot_right]
  simp [singleAmp, basis, smul_eq_mul, Complex.mul_conj]

theorem decode_wedge_singleAmp_l1 {m : ℕ} (j x : Bits m) (z : ℂ) (hx : x ≠ j) :
    ∑ P : PauliWord m, |pauliDecode m (wedgeGenerator (basis j) (singleAmp x z)) P| ≤
      Real.sqrt 2 * ‖z‖ := by
  classical
  let A := wedgeGenerator (basis j) (singleAmp x z)
  let inst (P : PauliWord m) := pauliDecode m A P
  let S := Finset.univ.filter (fun P : PauliWord m => flipWord P j = x)
  have hfull : ∑ P ∈ S, |inst P| = ∑ P, |inst P| := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro P _ hP
    have hneq : flipWord P j ≠ x := fun he => hP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    simp [inst, A, decode_wedge_singleAmp_zero _ _ _ _ hneq]
  have hc : ((S.card : ℕ) : ℝ) ≤ (2 : ℝ)^m := by
    exact_mod_cast pauliEntry_support_card_le j x
  have hsq : (∑ P ∈ S, |inst P|)^2 ≤ ((S.card : ℕ) : ℝ) * (∑ P ∈ S, (inst P)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun P => |inst P|)
  have hsum : ∑ P ∈ S, (inst P)^2 ≤ ∑ P, (inst P)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hn := pauliDecode_parseval A (wedgeGenerator_star _ _)
  rw [show Matrix.trace (star A * A) = (2 * Complex.normSq z : ℂ) from trace_star_wedge_singleAmp j x z hx] at hn
  have hn' : (2 : ℝ)^m * (∑ P, (inst P)^2) = 2 * ‖z‖^2 := by
    rw [Complex.sq_norm]
    simpa [Complex.mul_re] using hn.symm
  have hnonneg : 0 ≤ ∑ P ∈ S, |inst P| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hss : (∑ P ∈ S, |inst P|)^2 ≤ (Real.sqrt 2 * ‖z‖)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hn']
    exact hsq.trans (mul_le_mul hc hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [← hfull]
  nlinarith [Real.sqrt_nonneg 2, norm_nonneg z,
    mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg z)]

theorem sum_singleAmp {m : ℕ} (v : State m) : ∑ x, singleAmp x (v x) = v := by
  classical
  ext b
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · simp [singleAmp, basis]
  · intro x _ hx
    simp [singleAmp, basis, hx]
  · simp

theorem wedgeGenerator_add {n : Type*} (j v w : n → ℂ) :
    wedgeGenerator j (v + w) = wedgeGenerator j v + wedgeGenerator j w := by
  simp only [wedgeGenerator, star_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add]
  abel

theorem wedgeGenerator_zero {n : Type*} (j : n → ℂ) : wedgeGenerator j 0 = 0 := by
  simp [wedgeGenerator]

theorem wedgeGenerator_sum {m : ℕ} (j : State m) {ι : Type*} (s : Finset ι)
    (f : ι → State m) :
    wedgeGenerator j (∑ i ∈ s, f i) = ∑ i ∈ s, wedgeGenerator j (f i) := by
  let L : State m →+ MatrixState m :=
    { toFun := wedgeGenerator j, map_zero' := wedgeGenerator_zero j, map_add' := wedgeGenerator_add j }
  exact map_sum L f s

theorem decode_wedge_l1 {m : ℕ} (j : Bits m) (v : State m) (hv : v j = 0) :
    ∑ P : PauliWord m, |pauliDecode m (wedgeGenerator (basis j) v) P| ≤
      Real.sqrt 2 * amplitudeOne v := by
  classical
  have hw : wedgeGenerator (basis j) v = ∑ x, wedgeGenerator (basis j) (singleAmp x (v x)) :=
    (congrArg (wedgeGenerator (basis j)) (sum_singleAmp v)).symm.trans
      (wedgeGenerator_sum _ _ _)
  rw [hw, map_sum]
  simp only [Finset.sum_apply]
  calc
    _ ≤ ∑ P : PauliWord m, ∑ x : Bits m,
        |pauliDecode m (wedgeGenerator (basis j) (singleAmp x (v x))) P| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Bits m, ∑ P : PauliWord m,
        |pauliDecode m (wedgeGenerator (basis j) (singleAmp x (v x))) P| := Finset.sum_comm
    _ ≤ _ := by
      rw [amplitudeOne, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x = j
      · subst x
        simp [hv, singleAmp, wedgeGenerator_zero]
      · exact decode_wedge_singleAmp_l1 j x (v x) hx

end Vienna16

#print axioms Vienna16.decode_wedge_singleAmp_l1
#print axioms Vienna16.decode_wedge_l1

