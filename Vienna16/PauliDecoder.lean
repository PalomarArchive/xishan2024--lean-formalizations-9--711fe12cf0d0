module

public import Vienna16.PauliMatrix
public import Vienna16.PulseChart
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace Vienna16

open scoped BigOperators Matrix Matrix.Norms.L2Operator

abbrev MatrixState (m : ℕ) := Matrix (Bits m) (Bits m) ℂ
abbrev PauliCoords (m : ℕ) := PauliWord m → ℝ

noncomputable def pauliTraceCoeff {m : ℕ} (P : PauliWord m) : MatrixState m →ₗ[ℂ] ℂ where
  toFun U := ((2 : ℂ) ^ m)⁻¹ * Matrix.trace (pauliMatrix P * U)
  map_add' U V := by simp [mul_add]
  map_smul' z U := by simp [smul_eq_mul, mul_left_comm]

theorem pauliTraceCoeff_pauli {m : ℕ} (P Q : PauliWord m) :
    pauliTraceCoeff P (pauliMatrix Q) = if P = Q then 1 else 0 := by
  simp [pauliTraceCoeff, pauliMatrix_trace_pair, mul_ite, pow_ne_zero m (two_ne_zero : (2 : ℂ) ≠ 0)]

theorem pauliTraceCoeff_repr {m : ℕ} (P : PauliWord m) (U : MatrixState m) :
    pauliTraceCoeff P U = (pauliMatrixBasis m).repr U P := by
  conv_lhs => rw [← (pauliMatrixBasis m).sum_repr U]
  simp only [map_sum, map_smul, smul_eq_mul, pauliMatrixBasis_apply, pauliTraceCoeff_pauli, mul_ite,
    mul_one, mul_zero]
  simp

theorem skewTrace_coeff_real {m : ℕ} (P : PauliWord m) (U : MatrixState m)
    (hU : star U = U) :
    star (pauliTraceCoeff P U) = pauliTraceCoeff P U := by
  change star (((2 : ℂ) ^ m)⁻¹ * Matrix.trace (pauliMatrix P * U)) = _
  have ht (V : MatrixState m) : star (Matrix.trace V) = Matrix.trace (star V) :=
    (Matrix.trace_conjTranspose V).symm
  rw [star_mul, ht, star_mul, hU, pauliMatrix_star, Matrix.trace_mul_comm]
  simp [pauliTraceCoeff, mul_comm]

/-- Map an arbitrary matrix to the Hermitian representative of its skew part. -/
noncomputable def skewHermLinear (m : ℕ) : MatrixState m →ₗ[ℝ] MatrixState m where
  toFun U := (-Complex.I / 2) • (U - star U)
  map_add' U V := by
    simp only [star_add, ← smul_add]
    congr 1
    abel
  map_smul' z U := by
    simp only [star_smul, star_trivial, ← smul_sub]
    exact smul_comm _ _ _

theorem skewHermLinear_star {m : ℕ} (U : MatrixState m) :
    star (skewHermLinear m U) = skewHermLinear m U := by
  change star ((-Complex.I / 2) • (U - star U)) = _
  rw [star_smul, star_sub, star_star]
  change star (-Complex.I / 2) • (star U - U) = (-Complex.I / 2) • (U - star U)
  rw [← neg_sub, smul_neg, ← neg_smul]
  congr 1
  simp [neg_div]

noncomputable def pauliDecode (m : ℕ) : MatrixState m →L[ℝ] PauliCoords m :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun P =>
    Complex.reCLM.toLinearMap.comp (((pauliTraceCoeff P).restrictScalars ℝ).comp
      (skewHermLinear m)))

theorem pauliDecode_apply {m : ℕ} (U : MatrixState m) (P : PauliWord m) :
    pauliDecode m U P = (pauliTraceCoeff P (skewHermLinear m U)).re := rfl

theorem pauliDecode_faithful {m : ℕ} (U V : MatrixState m)
    (h : pauliDecode m U = pauliDecode m V) : U - star U = V - star V := by
  have hcoeff (P : PauliWord m) :
      pauliTraceCoeff P (skewHermLinear m U) = pauliTraceCoeff P (skewHermLinear m V) := by
    apply Complex.ext
    · exact congrFun h P
    · rw [Complex.conj_eq_iff_im.mp (skewTrace_coeff_real P _ (skewHermLinear_star U)),
          Complex.conj_eq_iff_im.mp (skewTrace_coeff_real P _ (skewHermLinear_star V))]
  have hs : skewHermLinear m U = skewHermLinear m V := by
    apply (pauliMatrixBasis m).repr.injective
    ext P
    simpa only [pauliTraceCoeff_repr] using hcoeff P
  change (-Complex.I / 2) • (U - star U) = (-Complex.I / 2) • (V - star V) at hs
  have hne : -Complex.I / 2 ≠ 0 := by simp
  have hh := congrArg (fun W : MatrixState m => (-Complex.I / 2)⁻¹ • W) hs
  simpa [smul_smul, hne] using hh

noncomputable def pauliGenerator {m : ℕ} (P : PauliWord m) : MatrixState m :=
  Complex.I • pauliMatrix P

theorem pauliGenerator_star {m : ℕ} (P : PauliWord m) :
    star (pauliGenerator P) = -pauliGenerator P := by
  simp [pauliGenerator, star_smul, pauliMatrix_star]

theorem pauliGenerator_sq {m : ℕ} (P : PauliWord m) :
    pauliGenerator P * pauliGenerator P = -1 := by
  simp [pauliGenerator, smul_smul, pauliMatrix_sq, Complex.I_mul_I]

theorem pauliGenerator_cube {m : ℕ} (P : PauliWord m) :
    pauliGenerator P * pauliGenerator P * pauliGenerator P = -pauliGenerator P := by
  simp [pauliGenerator_sq]

theorem skewHermLinear_pauliGenerator {m : ℕ} (P : PauliWord m) :
    skewHermLinear m (pauliGenerator P) = pauliMatrix P := by
  change (-Complex.I / 2) • (pauliGenerator P - star (pauliGenerator P)) = _
  rw [pauliGenerator_star, sub_neg_eq_add, pauliGenerator, ← smul_add, ← two_smul ℂ, smul_smul, smul_smul]
  have h : -Complex.I / 2 * (Complex.I * 2) = 1 := by
    linear_combination -(Complex.I_mul_I)
  rw [mul_assoc, h, one_smul]

theorem pauliDecode_generator {m : ℕ} (P Q : PauliWord m) :
    pauliDecode m (pauliGenerator P) Q = if Q = P then 1 else 0 := by
  rw [pauliDecode_apply, skewHermLinear_pauliGenerator, pauliTraceCoeff_pauli]
  split <;> simp_all

theorem pauliDecode_one (m : ℕ) : pauliDecode m 1 = 0 := by
  ext P
  rw [pauliDecode_apply]
  simp [skewHermLinear]

noncomputable def pauliWords (m : ℕ) : List (PauliWord m) := Finset.univ.toList

theorem pauliDecode_frame (m : ℕ) :
    (pauliDecode m).comp ((pauliWords m).map
        (fun i => (ContinuousLinearMap.proj (R := ℝ) i).smulRight (pauliGenerator i))).sum =
      (ContinuousLinearEquiv.refl ℝ (PauliCoords m)).toContinuousLinearMap := by
  classical
  have hn : (pauliWords m).Nodup := Finset.nodup_toList _
  rw [← List.sum_toFinset _ hn]
  have hu : (pauliWords m).toFinset = Finset.univ := Finset.toList_toFinset _
  rw [hu]
  ext x q
  simp [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, pauliDecode_generator]

/-- Concrete Pauli words exactly implement all sufficiently near-identity
unitaries, with all angle coordinates tending to zero. -/
theorem pauliChart_realize_unitary (m : ℕ) :
    ∃ angles : MatrixState m → PauliCoords m,
      Filter.Tendsto angles (nhds 1) (nhds 0) ∧
      ∀ᶠ U : MatrixState m in nhds 1, star U * U = 1 → U * star U = 1 →
        orderedPulseChart pauliGenerator (ContinuousLinearMap.proj (R := ℝ)) (pauliWords m)
          (angles U) = U := by
  exact orderedPulseChart_realize_unitary pauliGenerator (ContinuousLinearMap.proj (R := ℝ))
    (pauliWords m) (pauliDecode m) (pauliDecode_one m) (pauliDecode_frame m)
    pauliDecode_faithful pauliGenerator_cube pauliGenerator_star

theorem pauliGenerator_cubicRotation_mulVec {m : ℕ} (P : PauliWord m) (θ : ℝ)
    (v : State m) :
    cubicRotation (pauliGenerator P) θ *ᵥ v = pulse P θ v := by
  rw [cubicRotation, pauliGenerator_sq]
  simp only [pauliGenerator, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.neg_mulVec, pauliMatrix_mulVec]
  funext j
  simp [pulse, smul_eq_mul, mul_assoc, mul_left_comm, sub_smul]

/-- Matrix multiplication composes right to left, so the circuit list reverses
the order used in the product of matrices. -/
theorem orderedPauliChart_mulVec {m : ℕ} (l : List (PauliWord m)) (x : PauliCoords m)
    (v : State m) :
    orderedPulseChart pauliGenerator (ContinuousLinearMap.proj (R := ℝ)) l x *ᵥ v =
      run (l.reverse.map (fun i => (i, x i))) v := by
  induction l generalizing v with
  | nil => simp [orderedPulseChart, run]
  | cons i l ih =>
    change (cubicRotation (pauliGenerator i) (x i) *
      orderedPulseChart pauliGenerator (ContinuousLinearMap.proj (R := ℝ)) l x) *ᵥ v = _
    rw [← Matrix.mulVec_mulVec, pauliGenerator_cubicRotation_mulVec, ih]
    simp [List.reverse_cons, List.map_append, run_append, run]

open Filter Topology in
/-- The model's actual finite circuits implement nearby unitaries exactly,
with arbitrarily small sum of absolute angles. -/
theorem eventually_exists_small_exact_pauliCircuit (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U : MatrixState m in 𝓝 1, star U * U = 1 → U * star U = 1 →
      ∃ c : Circuit m, circuitCost c < ε ∧ ∀ v, run c v = U *ᵥ v := by
  obtain ⟨angles, ha, hexact⟩ := pauliChart_realize_unitary m
  let circuit (x : PauliCoords m) : Circuit m := (pauliWords m).reverse.map (fun i => (i, x i))
  have hc (l : List (PauliWord m)) :
      Continuous (fun x : PauliCoords m => circuitCost (l.map (fun i => (i, x i)))) := by
    induction l with
    | nil => simpa [circuitCost] using (continuous_const : Continuous (fun _ : PauliCoords m => (0 : ℝ)))
    | cons i l ih =>
      have h := ((continuous_apply i : Continuous (fun x : PauliCoords m => x i)).abs).add ih
      change Continuous ((fun x : PauliCoords m => |x i|) +
        (fun x => circuitCost (l.map (fun i => (i, x i)))))
      exact h
  have hcost : Tendsto (fun x => circuitCost (circuit x)) (𝓝 0) (𝓝 0) := by
    have h := (hc (pauliWords m).reverse).continuousAt (x := (0 : PauliCoords m))
    have h0 : circuitCost (circuit 0) = 0 := by
      simp [circuit, circuitCost, Function.comp_def]
    change Tendsto (fun x => circuitCost (circuit x)) (𝓝 0) (𝓝 (circuitCost (circuit 0))) at h
    rwa [h0] at h
  filter_upwards [hexact, (hcost.comp ha).eventually (gt_mem_nhds hε)] with U hU hC hl hr
  refine ⟨circuit (angles U), hC, fun v => ?_⟩
  rw [← orderedPauliChart_mulVec, hU hl hr]

end Vienna16

#print axioms Vienna16.pauliDecode_faithful
#print axioms Vienna16.pauliDecode_generator

#print axioms Vienna16.pauliChart_realize_unitary

#print axioms Vienna16.orderedPauliChart_mulVec

#print axioms Vienna16.eventually_exists_small_exact_pauliCircuit

