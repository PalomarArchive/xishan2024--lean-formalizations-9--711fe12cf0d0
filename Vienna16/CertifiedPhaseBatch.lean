module
public import Vienna16.ExactCostPhaseHead
public import Vienna16.CleanBatchRate
public import Vienna16.ReversiblePhaseProgram
@[expose] public section
namespace Vienna16

def coordinateCount {m : ℕ} (test : Bits m → Bool) : (n : ℕ) → Bits (n*m) → ℕ
  | 0, _ => 0
  | n+1, b =>
    let s := splitBits (n*m) m (fun i => b (Fin.cast (Nat.succ_mul n m).symm i))
    coordinateCount test n s.1 + if test s.2 then 1 else 0

theorem copies_controlled_exp_phase {m : ℕ} (v w : State m) (predicate : Bits m → Bool)
    (α : ℝ)
    (h : ∀ b, w b = Complex.exp (Complex.ofReal (if predicate b then α else 0)*Complex.I) * v b) :
    ∀ n b, copies w n b =
      Complex.exp ((↑(coordinateCount predicate n b : ℕ):ℂ)*(α:ℂ)*Complex.I) * copies v n b := by
  intro n
  induction n with
  | zero => intro b; simp [copies,coordinateCount]
  | succ n ih =>
    intro b
    rw [copies,copies,castState_apply,castState_apply]
    unfold tensor coordinateCount
    rw [ih, h, Nat.cast_add]
    split
    · simp only [Nat.cast_one,add_mul,one_mul,Complex.exp_add]
      ring
    · simp [mul_assoc]

theorem phaseHead_exp_formula {h : ℕ} (s : Bits h → Bool) (α : ℝ) (b : Bits h) :
    phaseHead s α b = Complex.exp (Complex.ofReal (if s b then α else 0)*Complex.I) *
      phaseHead s 0 b := by
  cases hb : s b
  · simp [phaseHead,hb]
  · simp only [phaseHead,hb,ite_true,Real.cos_zero,Real.sin_zero,Complex.ofReal_zero,
      Complex.ofReal_one,mul_zero,add_zero,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
    ring

theorem padded_phase_exp_formula {h k : ℕ} (s : Bits h → Bool) (α : ℝ) (b : Bits (h+k)) :
    tensor (phaseHead s α) (zeroKet k) b =
      Complex.exp (Complex.ofReal (if s (splitBits h k b).1 then α else 0)*Complex.I) *
        tensor (phaseHead s 0) (zeroKet k) b := by
  simp only [tensor]
  rw [phaseHead_exp_formula s α _,mul_assoc]

noncomputable def phaseCountOnCopies {h k R : ℕ} (s : Bits h → Bool) (D : ℕ)
    (b : Bits (D*(h+k)+R)) : ℕ :=
  coordinateCount (fun q => s (splitBits h k q).1) D (splitBits (D*(h+k)) R b).1

theorem phaseCountOnCopies_exact {h k R : ℕ} (s : Bits h → Bool) (D : ℕ) (α : ℝ)
    (b : Bits (D*(h+k)+R)) :
    tensor (copies (tensor (phaseHead s α) (zeroKet k)) D) (zeroKet R) b =
      Complex.exp (((phaseCountOnCopies s D b : ℕ) : ℂ)*(α:ℂ)*Complex.I) *
        tensor (copies (tensor (phaseHead s 0) (zeroKet k)) D) (zeroKet R) b := by
  have hh := copies_controlled_exp_phase (tensor (phaseHead s 0) (zeroKet k))
    (tensor (phaseHead s α) (zeroKet k)) (fun q => s (splitBits h k q).1) α (padded_phase_exp_formula s α)
  simp only [tensor,phaseCountOnCopies]
  rw [hh, mul_assoc]

theorem exists_padded_phase_zero_circuit {h k : ℕ} (s : Bits h → Bool) :
    ∃ c : Circuit (h+k), run c (zeroKet (h+k)) = tensor (phaseHead s 0) (zeroKet k) ∧
      circuitCost c = h*(Real.pi/4) := by
  obtain ⟨c,hc,hcost⟩ := exists_productFamily_transport h 0 (Real.pi/4)
  rw [angleProduct_zero] at hc
  refine ⟨leftCircuit c,?_ ,?_⟩
  · rw [← tensor_zeroKet,run_left_tensor,hc,phaseHead_at_zero]
  · rw [circuitCost_left,hcost,sub_zero,abs_of_nonneg (by positivity)]

theorem copies_zeroKet_exact (m D : ℕ) : copies (zeroKet m) D = zeroKet (D*m) := by
  induction D with
  | zero => simp [copies,castState_zeroKet]
  | succ D ih => rw [copies,ih,tensor_zeroKet,castState_zeroKet]

/-- Connect a reversible lookup certificate to the exact prepared copies.
The certificate may refer only to inputs on the initial state's support. -/
theorem certified_phase_batch {h k R D : ℕ} (s : Bits h → Bool) (α : ℝ) :
    let m := D*(h+k)+R
    ∀ (p : List (FlipInstr m)) (l : List (Controls m × ℝ)),
      (∀ i ∈ p, (i.1.map Prod.fst).Nodup ∧ i.2 ∉ i.1.map Prod.fst) →
      (∀ i ∈ l, (i.1.map Prod.fst).Nodup) →
      (∀ b, tensor (copies (tensor (phaseHead s 0) (zeroKet k)) D) (zeroKet R) b ≠ 0 →
        accumulateConditionalPhases l (evalFlipProgram p.reverse b) = (phaseCountOnCopies s D b : ℝ)*α) →
      ∃ c : Circuit m,
        run c (zeroKet m) = tensor (copies (tensor (phaseHead s α) (zeroKet k)) D) (zeroKet R) ∧
        circuitCost c = D*(h*(Real.pi/4))+2*p.length*Real.pi+(l.map (fun i => |i.2|)).sum := by
  intro m p l hp hl hcert
  obtain ⟨shift,hShift,hShiftCost⟩ := exists_padded_phase_zero_circuit (k := k) s
  obtain ⟨uniform,hUniform,hUniformCost⟩ := exists_circuit_on_each_copy shift (zeroKet (h+k)) D
  rw [copies_zeroKet_exact,hShift] at hUniform
  let U : Circuit m := leftCircuit uniform
  have hU : run U (zeroKet m) = tensor (copies (tensor (phaseHead s 0) (zeroKet k)) D) (zeroKet R) := by
    change run (leftCircuit uniform) (zeroKet (D*(h+k)+R)) = _
    rw [← tensor_zeroKet,run_left_tensor,hUniform]
  let batch := U ++ (flipProgramCircuit p ++ runConditionalPhases l ++ flipProgramCircuit p.reverse)
  refine ⟨batch,?_ ,?_⟩
  · ext b : 1
    dsimp only [batch]
    rw [run_append,hU,compute_phase_uncompute _ _ hp hl,phaseCountOnCopies_exact s D α b]
    by_cases hb : tensor (copies (tensor (phaseHead s 0) (zeroKet k)) D) (zeroKet R) b = 0
    · rw [hb,mul_zero,mul_zero]
    · rw [hcert b hb,Complex.ofReal_mul,Complex.ofReal_natCast]
  · dsimp only [batch]
    rw [circuitCost_append,compute_phase_uncompute_cost]
    simp only [U,circuitCost_left,hUniformCost,hShiftCost]
    ring

theorem certified_phase_rate_bound {h k R D : ℕ} (s : Bits h → Bool) (α : ℝ)
    (hm : 0 < h+k) (hn : 0 < D)
    (p : List (FlipInstr (D*(h+k)+R))) (l : List (Controls (D*(h+k)+R) × ℝ))
    (hp : ∀ i ∈ p, (i.1.map Prod.fst).Nodup ∧ i.2 ∉ i.1.map Prod.fst)
    (hl : ∀ i ∈ l, (i.1.map Prod.fst).Nodup)
    (hcert : ∀ b, tensor (copies (tensor (phaseHead s 0) (zeroKet k)) D) (zeroKet R) b ≠ 0 →
      accumulateConditionalPhases l (evalFlipProgram p.reverse b) = (phaseCountOnCopies s D b : ℝ)*α)
    {A : ℝ} (hsize : (p.length : ℝ) ≤ A*D*h^2)
    (hph : (l.map (fun i => |i.2|)).sum ≤ D*Real.pi) :
    stateCopyRate (tensor (phaseHead s α) (zeroKet k)) ≤
      h*(Real.pi/4)+2*A*(h:ℝ)^2*Real.pi+Real.pi := by
  obtain ⟨c,hc,hcst⟩ := certified_phase_batch s α p l hp hl hcert
  have hv : energy (tensor (phaseHead s α) (zeroKet k)) = 1 := by
    simp [energy_tensor,energy_phaseHead,zeroKet,energy_basis]
  refine (arbitrary_clean_workspace_copy_rate hv hm hn c hc).trans ?_
  rw [hcst,div_le_iff₀ (by exact_mod_cast hn : 0 < (D:ℝ))]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize
    (by norm_num : 0 ≤ (2:ℝ))) Real.pi_pos.le
  nlinarith

end Vienna16


