module

public import Vienna16.Pulse
public import Vienna16.Basis
public import Vienna16.Tensor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Vienna16

open scoped BigOperators

noncomputable def energy {m : ℕ} (v : State m) : ℝ :=
  ∑ b, Complex.normSq (v b)

theorem energy_basis {m : ℕ} (a : Bits m) : energy (basis a) = 1 := by
  classical
  unfold energy basis
  simp_rw [apply_ite Complex.normSq, map_one, map_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem normSq_wordPhase {m : ℕ} (P : PauliWord m) (b : Bits m) :
    Complex.normSq (wordPhase P b) = 1 := by
  rw [Complex.normSq_eq_norm_sq, wordPhase_norm, one_pow]

/-- The two entries of a Pauli orbit preserve their combined squared norm. -/
theorem pulse_energy_pair {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) (b : Bits m) :
    Complex.normSq (pulse P θ v b) +
      Complex.normSq (pulse P θ v (flipWord P b)) =
    Complex.normSq (v b) + Complex.normSq (v (flipWord P b)) := by
  let q := wordPhase P (flipWord P b)
  let x := v b
  let y := q * v (flipWord P b)
  have hq : Complex.normSq q = 1 := normSq_wordPhase P _
  have hprod : q * wordPhase P b = 1 := wordPhase_pair P b
  have hy : Complex.normSq y = Complex.normSq (v (flipWord P b)) := by
    dsimp [y]
    rw [Complex.normSq_mul, hq, one_mul]
  have hsecond : q * pulse P θ v (flipWord P b) =
      (Real.cos θ : ℂ) * y + Complex.I * (Real.sin θ : ℂ) * x := by
    simp only [pulse, pauli, flipWord_twice, mul_add, x, y]
    have h : q * (Complex.I * (Real.sin θ : ℂ) * (wordPhase P b * v b)) =
        Complex.I * (Real.sin θ : ℂ) * v b := by
      calc
        _ = (Complex.I * (Real.sin θ : ℂ) * v b) * (q * wordPhase P b) := by ring
        _ = _ := by rw [hprod, mul_one]
    rw [h]
    ring
  have hsecond' := congrArg Complex.normSq hsecond
  rw [Complex.normSq_mul, hq, one_mul] at hsecond'
  rw [hsecond', ← hy]
  change Complex.normSq ((Real.cos θ : ℂ) * x + Complex.I * (Real.sin θ : ℂ) * y) +
    Complex.normSq ((Real.cos θ : ℂ) * y + Complex.I * (Real.sin θ : ℂ) * x) =
    Complex.normSq x + Complex.normSq y
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, sub_zero, zero_sub, zero_add, add_zero]
  linear_combination
    (x.re * x.re + x.im * x.im + y.re * y.re + y.im * y.im) *
    Real.cos_sq_add_sin_sq θ

theorem energy_pulse {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) :
    energy (pulse P θ v) = energy v := by
  classical
  have H := Finset.sum_congr (s₁ := (Finset.univ : Finset (Bits m))) rfl
    (fun b _ => pulse_energy_pair P θ v b)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp (flipWord P) (fun b => Complex.normSq (pulse P θ v b)),
    Equiv.sum_comp (flipWord P) (fun b => Complex.normSq (v b))] at H
  unfold energy
  linarith

theorem energy_run {m : ℕ} (c : Circuit m) (v : State m) : energy (run c v) = energy v := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih => rw [run, ih, energy_pulse]



theorem amplitude_le_one_of_energy_one {m : ℕ} {v : State m}
    (hv : energy v = 1) (b : Bits m) : ‖v b‖ ≤ 1 := by
  have h : Complex.normSq (v b) ≤ energy v :=
    Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (v a)) (Finset.mem_univ b)
  rw [hv, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (v b)]

theorem paired_amplitude_le {m : ℕ} {v : State m} (hv : energy v = 1)
    {b c : Bits m} (hbc : b ≠ c) : ‖v c‖ ≤ Real.sqrt (1 - ‖v b‖ ^ 2) := by
  classical
  have h : Complex.normSq (v b) + Complex.normSq (v c) ≤ energy v := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Bits m => Complex.normSq (v i))
      (show ({b, c} : Finset (Bits m)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun i _ _ => Complex.normSq_nonneg (v i))
    simpa [energy, Finset.sum_pair hbc] using hs
  rw [hv, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have h1 : ‖v c‖ ^ 2 ≤ 1 - ‖v b‖ ^ 2 := by linarith
  have hs := Real.sqrt_le_sqrt h1
  simpa [Real.sqrt_sq (norm_nonneg _)] using hs

noncomputable def angleFromBasis {m : ℕ} (b : Bits m) (v : State m) : ℝ :=
  Real.arccos ‖v b‖

theorem angleFromBasis_pulse_le {m : ℕ} (P : PauliWord m) (θ : ℝ)
    (v : State m) (hv : energy v = 1) (b : Bits m) :
    angleFromBasis b (pulse P θ v) ≤ angleFromBasis b v + |θ| := by
  unfold angleFromBasis
  by_cases hlarge : Real.pi / 2 ≤ Real.arccos ‖v b‖ + |θ|
  · exact (Real.arccos_le_pi_div_two.mpr (norm_nonneg _)).trans hlarge
  have ha : 0 ≤ |θ| := abs_nonneg _
  have ht : |θ| ≤ Real.pi / 2 := by linarith [Real.arccos_nonneg ‖v b‖]
  by_cases hfixed : flipWord P b = b
  · have h := pulse_energy_pair P θ v b
    rw [hfixed, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    have hn : ‖pulse P θ v b‖ = ‖v b‖ := by
      nlinarith [norm_nonneg (pulse P θ v b), norm_nonneg (v b)]
    rw [hn]
    linarith
  let t := Real.arccos ‖v b‖
  have hc : Real.cos t = ‖v b‖ :=
    Real.cos_arccos (by linarith [norm_nonneg (v b)]) (amplitude_le_one_of_energy_one hv b)
  have hs : Real.sin t = Real.sqrt (1 - ‖v b‖ ^ 2) := Real.sin_arccos _
  have hcos : 0 ≤ Real.cos |θ| := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht⟩
  have hsin : 0 ≤ Real.sin |θ| :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
  have hca : |Real.cos θ| = Real.cos |θ| := by
    rw [Real.cos_abs, abs_of_nonneg (by simpa [Real.cos_abs] using hcos)]
  have hsa : |Real.sin θ| = Real.sin |θ| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by simpa [abs_of_nonneg h] using hsin)]
    · rw [abs_of_nonpos h, Real.sin_neg,
        abs_of_nonpos (by simpa [abs_of_nonpos h, Real.sin_neg] using hsin)]
  have hp : ‖pauli P v b‖ ≤ Real.sin t := by
    rw [pauli, Complex.norm_mul, wordPhase_norm, one_mul, hs]
    exact paired_amplitude_le hv (Ne.symm hfixed)
  have hb : Real.cos (t + |θ|) ≤ ‖pulse P θ v b‖ := by
    let u := (Real.cos θ : ℂ) * v b
    let w := Complex.I * (Real.sin θ : ℂ) * pauli P v b
    have htri : ‖u‖ ≤ ‖u + w‖ + ‖w‖ := by
      simpa using (norm_add_le (u + w) (-w))
    have hu : ‖u‖ = Real.cos |θ| * ‖v b‖ := by
      simp only [u, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, hca]
    have hw : ‖w‖ = Real.sin |θ| * ‖pauli P v b‖ := by
      simp only [w, Complex.norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        hsa, one_mul]
    rw [hu, hw] at htri
    change Real.cos |θ| * ‖v b‖ ≤
      ‖pulse P θ v b‖ + Real.sin |θ| * ‖pauli P v b‖ at htri
    rw [Real.cos_add, hc]
    have hmul := mul_le_mul_of_nonneg_left hp hsin
    linarith
  have hb' := Real.antitone_arccos hb
  rw [Real.arccos_cos (by exact add_nonneg (Real.arccos_nonneg _) ha)
    (by dsimp [t]; linarith [Real.pi_pos])] at hb'
  exact hb'

theorem angleFromBasis_run_le {m : ℕ} (c : Circuit m) (v : State m) (hv : energy v = 1)
    (b : Bits m) : angleFromBasis b (run c v) ≤ angleFromBasis b v + circuitCost c := by
  induction c generalizing v with
  | nil => simp [run, circuitCost]
  | cons g gs ih =>
    have h := ih (pulse g.1 g.2 v) (by rw [energy_pulse, hv])
    have h' := angleFromBasis_pulse_le g.1 g.2 v hv b
    change angleFromBasis b (run gs (pulse g.1 g.2 v)) ≤
      angleFromBasis b v + (|g.2| + circuitCost gs)
    linarith

theorem nonzero_basis_prepCost {m : ℕ} (a : Bits m) (ha : a ≠ (fun _ => false)) :
    prepCost (basis a) = Real.pi / 2 := by
  have hne : (attainableCosts (basis a)).Nonempty :=
    ⟨_, [(xWord a, Real.pi / 2)], basis_exactCircuit a, rfl⟩
  apply le_antisymm (basis_prepCost_le a)
  apply le_csInf hne
  rintro _ ⟨c, ⟨z, hz, hr⟩, rfl⟩
  have hb : (run c (zeroKet m)) (fun _ => false) = 0 := by
    rw [hr]
    simp [basis, ha]
  have h := angleFromBasis_run_le c (zeroKet m) (energy_basis _) (fun _ => false)
  unfold angleFromBasis at h
  rw [hb] at h
  simpa [zeroKet, basis, complex_norm_one] using h


def castBits {m n : ℕ} (h : m = n) (a : Bits m) : Bits n := h ▸ a

theorem castState_basis {m n : ℕ} (h : m = n) (a : Bits m) :
    castState h (basis a) = basis (castBits h a) := by cases h; rfl

theorem castBits_nonzero {m n : ℕ} (h : m = n) (a : Bits m)
    (ha : a ≠ fun _ => false) : castBits h a ≠ fun _ => false := by cases h; exact ha

theorem tensor_basis {m n : ℕ} (a : Bits m) (b : Bits n) :
    tensor (basis a) (basis b) = basis ((splitBits m n).symm (a, b)) := by
  classical
  funext x
  have hx : (splitBits m n).symm (a, b) = x ↔
      a = (splitBits m n x).1 ∧ b = (splitBits m n x).2 := by
    rw [Equiv.symm_apply_eq]
    exact Prod.ext_iff
  simp only [tensor, basis, hx]
  split <;> split <;> simp_all

def repeatedBits {m : ℕ} (a : Bits m) : (n : ℕ) → Bits (n * m)
  | 0 => castBits (Nat.zero_mul m).symm (fun _ => false)
  | n+1 => castBits (Nat.succ_mul n m).symm
      ((splitBits (n*m) m).symm (repeatedBits a n, a))

theorem copies_basis {m : ℕ} (a : Bits m) (n : ℕ) :
    copies (basis a) n = basis (repeatedBits a n) := by
  induction n with
  | zero => exact castState_basis _ _
  | succ n ih => simp only [copies, repeatedBits, ih, tensor_basis, castState_basis]

theorem repeatedBits_succ_nonzero {m : ℕ} (a : Bits m) (n : ℕ)
    (ha : a ≠ fun _ => false) : repeatedBits a (n+1) ≠ fun _ => false := by
  unfold repeatedBits
  apply castBits_nonzero
  intro h
  have hh := congrArg (fun x : Bits (n*m+m) => (splitBits (n*m) m x).2) h
  apply ha
  change ((splitBits (n*m) m) ((splitBits (n*m) m).symm (repeatedBits a n, a))).2 = _ at hh
  rw [Equiv.apply_symm_apply] at hh
  exact hh

theorem nonzero_basis_copies_prepCost {m : ℕ} (a : Bits m)
    (ha : a ≠ fun _ => false) {n : ℕ} (hn : 0 < n) :
    prepCost (copies (basis a) n) = Real.pi / 2 := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    rw [copies_basis]
    exact nonzero_basis_prepCost _ (repeatedBits_succ_nonzero a n ha)

end Vienna16

#print axioms Vienna16.energy_run
#print axioms Vienna16.angleFromBasis_run_le
#print axioms Vienna16.nonzero_basis_copies_prepCost

