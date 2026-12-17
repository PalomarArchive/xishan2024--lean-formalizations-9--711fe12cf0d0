module
public import Vienna16.ContractionProducts
public import Vienna16.PauliRotationRemainder
public import Vienna16.CircuitSlices
@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable def gateMatrix {m : ℕ} (g : Gate m) : MatrixState m :=
  cubicRotation (pauliGenerator g.1) g.2

noncomputable def circuitMatrix {m : ℕ} (c : Circuit m) : MatrixState m :=
  (c.reverse.map gateMatrix).prod

theorem circuitMatrix_mulVec {m : ℕ} (c : Circuit m) (v : State m) :
    circuitMatrix c *ᵥ v = run c v := by
  induction c generalizing v with
  | nil => simp [circuitMatrix, run]
  | cons g gs ih =>
    simp only [circuitMatrix,List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    rw [← Matrix.mulVec_mulVec, gateMatrix, pauliGenerator_cubicRotation_mulVec]
    exact ih _

theorem gateMatrix_norm_one {m : ℕ} (g : Gate m) : ‖gateMatrix g‖ = 1 :=
  norm_of_unitary_matrix _ ((cubicRotation_unitary _ (pauliGenerator_cube _) (pauliGenerator_star _) _).1)

theorem pauliGenerator_norm_one {m : ℕ} (P : PauliWord m) : ‖pauliGenerator P‖ = 1 := by
  apply norm_of_unitary_matrix
  rw [pauliGenerator_star, neg_mul, pauliGenerator_sq, neg_neg]

noncomputable def gateTangent {m : ℕ} (g : Gate m) : MatrixState m := g.2 • pauliGenerator g.1

theorem circuit_first_order {m : ℕ} (c : Circuit m) :
    ‖circuitMatrix c-1-(c.map gateTangent).sum‖ ≤ (circuitCost c)^2/2 := by
  have h := list_prod_first_order_control c.reverse gateMatrix gateTangent (fun g => |g.2|)
    (fun g _ => (gateMatrix_norm_one g).le)
    (fun g _ => (pauli_rotation_bounds g.1 g.2).1)
    (fun g _ => by simp [gateTangent, norm_smul, pauliGenerator_norm_one, Real.norm_eq_abs])
    (fun g _ => (pauli_rotation_bounds g.1 g.2).2)
  simpa [circuitMatrix,circuitCost,List.map_reverse,List.sum_reverse] using h

noncomputable def resetAngle (δ θ : ℝ) : ℝ := if 0 ≤ θ then δ else -δ

theorem abs_resetAngle {δ : ℝ} (hd : 0 ≤ δ) (θ : ℝ) : |resetAngle δ θ| = δ := by
  unfold resetAngle
  split <;> simp [abs_of_nonneg hd]

theorem normalized_weight_times_angle {δ : ℝ} (hd : 0 < δ) (θ : ℝ) :
    (|θ|/δ) * resetAngle δ θ = θ := by
  by_cases hh : 0 ≤ θ
  · rw [resetAngle, ite_eq_left hh, div_mul_cancel₀ _ hd.ne', abs_of_nonneg hh]
  · rw [resetAngle, ite_eq_right hh, mul_neg, div_mul_cancel₀ _ hd.ne', abs_of_nonpos (not_le.mp hh).le, neg_neg]

noncomputable def meanRounded {m : ℕ} (δ : ℝ) (c : Circuit m) : MatrixState m :=
  (1-circuitCost c/δ) • (1 : MatrixState m) +
    (c.map (fun g => (|g.2|/δ) • gateMatrix (g.1, resetAngle δ g.2))).sum

theorem meanRounded_norm_le {m : ℕ} (δ : ℝ) (c : Circuit m)
    (hd : 0 < δ) (hc : circuitCost c ≤ δ) : ‖meanRounded δ c‖ ≤ 1 := by
  let w (g : Gate m) := |g.2| / δ
  have hW : (c.map w).sum = circuitCost c / δ := by
    clear hc
    simp only [circuitCost]
    induction c with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, w] at ih ⊢
      rw [add_div, ih]
  have hz : 0 ≤ 1-circuitCost c/δ := sub_nonneg.mpr ((div_le_one hd).2 hc)
  have hh := list_sum_norm_control c
    (fun g => w g • gateMatrix (g.1,resetAngle δ g.2)) w
    (fun g _ => by simp [norm_smul,Real.norm_eq_abs,gateMatrix_norm_one,w,
      abs_of_pos hd])
  unfold meanRounded
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz, norm_one, mul_one]
  calc
    _ ≤ (1 - circuitCost c/δ) + circuitCost c/δ := add_le_add le_rfl (hh.trans_eq hW)
    _ = 1 := by ring

theorem meanRounded_first_order {m : ℕ} (δ : ℝ) (c : Circuit m)
    (hd : 0 < δ) (hc : circuitCost c ≤ δ) :
    ‖meanRounded δ c-1-(c.map gateTangent).sum‖ ≤ δ^2/2 := by
  let w (g : Gate m) := |g.2|/δ
  let V (g : Gate m) := gateMatrix (g.1,resetAngle δ g.2)
  let E (g : Gate m) := w g • (V g-1-(resetAngle δ g.2) • pauliGenerator g.1)
  have hstep (g : Gate m) :
      E g = w g • V g - w g • (1 : MatrixState m) - gateTangent g := by
    simp only [E, smul_sub, smul_smul]
    rw [show w g * resetAngle δ g.2 = g.2 from normalized_weight_times_angle hd g.2]
    rfl
  have hid : (c.map E).sum = meanRounded δ c-1-(c.map gateTangent).sum := by
    clear hc
    induction c with
    | nil => simp [meanRounded,circuitCost]
    | cons g gs ih =>
        rw [List.map_cons,List.sum_cons,hstep,ih]
        simp only [meanRounded,List.map_cons,List.sum_cons,circuitCost] at *
        change _ = ((1-(|g.2|+(gs.map fun g => |g.2|).sum)/δ) • 1 +
          (w g • V g + _)) - 1 - _
        rw [add_div, show 1 - (|g.2|/δ + (gs.map fun g => |g.2|).sum/δ) =
          (1-(gs.map fun g => |g.2|).sum/δ) - w g by dsimp [w]; ring]
        simp only [sub_smul]
        abel
  have hle (g : Gate m) : ‖E g‖ ≤ w g * (δ^2/2) := by
    dsimp only [E]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ w g from div_nonneg (abs_nonneg _) hd.le)]
    have hr := (pauli_rotation_bounds g.1 (resetAngle δ g.2)).2
    rw [abs_resetAngle hd.le] at hr
    exact mul_le_mul_of_nonneg_left hr (div_nonneg (abs_nonneg _) hd.le)
  rw [← hid]
  apply (list_sum_norm_control c E (fun g => w g * (δ^2/2)) (fun g _ => hle g)).trans
  rw [List.sum_map_mul_right]
  have hw : (c.map w).sum = circuitCost c/δ := by
    unfold circuitCost w
    simp only [div_eq_mul_inv, List.sum_map_mul_right]
  rw [hw]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hd).2 hc) (by positivity)).trans_eq (one_mul _)

theorem circuitMatrix_sub_meanRounded_le {m : ℕ} (δ : ℝ) (c : Circuit m)
    (hd : 0 < δ) (hc : circuitCost c ≤ δ) :
    ‖circuitMatrix c-meanRounded δ c‖ ≤ δ^2 := by
  let A := (c.map gateTangent).sum
  have h := norm_sub_le (circuitMatrix c-1-A) (meanRounded δ c-1-A)
  have he : circuitMatrix c - 1 - A - (meanRounded δ c - 1 - A) =
      circuitMatrix c-meanRounded δ c := by abel
  rw [he] at h
  have hu := circuit_first_order c
  have hm := meanRounded_first_order δ c hd hc
  have hpow := pow_le_pow_left₀ (circuitCost_nonneg c) hc 2
  dsimp [A] at h
  linarith

end Vienna16
#print axioms Vienna16.circuitMatrix_sub_meanRounded_le

