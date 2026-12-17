module
public import Vienna16.CircuitSliceMean
@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix Matrix.Norms.L2Operator

abbrev RoundedLetter (m : ℕ) := Option (PauliWord m × Bool)

noncomputable def roundedMatrix {m : ℕ} (δ : ℝ) : RoundedLetter m → MatrixState m
  | none => 1
  | some (P,b) => gateMatrix (P, if b then δ else -δ)

theorem roundedMatrix_of_gate {m : ℕ} (δ : ℝ) (g : Gate m) :
    roundedMatrix δ (some (g.1, decide (0 ≤ g.2))) =
      gateMatrix (g.1,resetAngle δ g.2) := by
  simp [roundedMatrix, resetAngle]

theorem lmap_meanRounded_le_max {m : ℕ} (δ : ℝ) (c : Circuit m)
    (hd : 0 < δ) (hc : circuitCost c ≤ δ) (L : MatrixState m →ₗ[ℝ] ℝ) (M : ℝ)
    (hm : ∀ l, L (roundedMatrix δ l) ≤ M) : L (meanRounded δ c) ≤ M := by
  let w (g : Gate m) := |g.2|/δ
  have hW : (c.map w).sum = circuitCost c / δ := by
    unfold circuitCost w
    simp only [div_eq_mul_inv, List.sum_map_mul_right]
  have hh : (c.map (fun g => w g * L (gateMatrix (g.1,resetAngle δ g.2)))).sum ≤
      (c.map w).sum * M := by
    rw [← List.sum_map_mul_right]
    clear hW hc
    induction c with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons,List.sum_cons]
      apply add_le_add _ ih
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ w g from div_nonneg (abs_nonneg _) hd.le)
      rw [← roundedMatrix_of_gate]
      exact hm _
  have h0 : 0 ≤ 1-circuitCost c/δ := sub_nonneg.mpr ((div_le_one hd).2 hc)
  unfold meanRounded
  rw [map_add,map_smul, ← List.sum_map_hom c _ L]
  change (1 - circuitCost c/δ) * L 1 + (c.map (fun g =>
    L ((|g.2|/δ) • gateMatrix (g.1,resetAngle δ g.2)))).sum ≤ M
  simp only [map_smul, smul_eq_mul]
  change (1-circuitCost c/δ)*L 1 + (c.map (fun g => w g * L (gateMatrix (g.1,resetAngle δ g.2)))).sum ≤ M
  have he : (1-circuitCost c/δ)*L 1 ≤ (1-circuitCost c/δ)*M :=
    mul_le_mul_of_nonneg_left (hm none) h0
  rw [hW] at hh
  linarith

theorem exists_rounded_product_ge_mean {m : ℕ} (δ : ℝ) (hd : 0 < δ)
    (cs : List (Circuit m)) (hc : ∀ c ∈ cs, circuitCost c ≤ δ) (L : MatrixState m →ₗ[ℝ] ℝ) :
    ∃ ls : List (RoundedLetter m), ls.length = cs.length ∧
      L ((cs.map (meanRounded δ)).prod) ≤ L ((ls.map (roundedMatrix δ)).prod) := by
  classical
  induction cs generalizing L with
  | nil => exact ⟨[], rfl, le_rfl⟩
  | cons c cs ih =>
    let T := (cs.map (meanRounded δ)).prod
    let H : MatrixState m →ₗ[ℝ] ℝ := L.comp (LinearMap.mulRight ℝ T)
    obtain ⟨letter,_,hm⟩ := Finset.exists_max_image Finset.univ
      (fun l : RoundedLetter m => H (roundedMatrix δ l)) ⟨none,Finset.mem_univ _⟩
    have h1 := lmap_meanRounded_le_max δ c hd (hc c (by simp)) H _
      (fun l => hm l (Finset.mem_univ _))
    let L' : MatrixState m →ₗ[ℝ] ℝ := L.comp (LinearMap.mulLeft ℝ (roundedMatrix δ letter))
    obtain ⟨ls,hlen,h2⟩ := ih (fun d hd' => hc d (by simp [hd'])) L'
    exact ⟨letter::ls,by simp [hlen],h1.trans h2⟩

theorem circuitMatrix_append {m : ℕ} (a b : Circuit m) :
    circuitMatrix (a++b) = circuitMatrix b*circuitMatrix a := by
  simp [circuitMatrix,List.reverse_append,List.prod_append]

theorem circuitMatrix_flatten {m : ℕ} (l : List (Circuit m)) :
    circuitMatrix l.flatten = (l.reverse.map circuitMatrix).prod := by
  induction l with
  | nil => simp [circuitMatrix]
  | cons a l ih => simp [circuitMatrix_append,ih,List.reverse_cons,List.prod_append]

theorem circuit_slices_mean_matrix_error {m : ℕ} (δ : ℝ) (hd : 0 < δ)
    (cs : List (Circuit m)) (hc : ∀ c ∈ cs, circuitCost c ≤ δ) :
    ‖circuitMatrix cs.flatten - (cs.reverse.map (meanRounded δ)).prod‖ ≤ cs.length * δ^2 := by
  rw [circuitMatrix_flatten,← List.length_reverse (as := cs)]
  exact list_prod_contracting_uniform_error cs.reverse circuitMatrix (meanRounded δ)
    (fun c _ => list_prod_norm_le_one _ (fun a ha => by
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp ha
      exact (gateMatrix_norm_one g).le))
    (fun c hh => meanRounded_norm_le _ _ hd (hc _ (List.mem_reverse.mp hh))) _
    (fun c hh => circuitMatrix_sub_meanRounded_le _ _ hd (hc _ (List.mem_reverse.mp hh)))

end Vienna16



