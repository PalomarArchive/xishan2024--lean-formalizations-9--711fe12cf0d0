module
public import Vienna16.RoundedProductSelection
public import Vienna16.Ray
@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable def stateAsL2 {m : ℕ} (v : State m) : EuclideanSpace ℂ (Bits m) :=
  WithLp.toLp 2 v

theorem stateAsL2_norm {m : ℕ} (v : State m) : ‖stateAsL2 v‖ = Real.sqrt (energy v) := by
  rw [EuclideanSpace.norm_eq, energy]
  simp only [Complex.sq_norm, stateAsL2, WithLp.ofLp_toLp]

theorem stateAsL2_mulVec_norm {m : ℕ} (M : MatrixState m) (v : State m) :
    ‖stateAsL2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖stateAsL2 v‖ := by
  exact Matrix.l2_opNorm_mulVec M (stateAsL2 v)

noncomputable def overlapLinear {m : ℕ} (w v : State m) : MatrixState m →ₗ[ℝ] ℝ :=
  let f : MatrixState m →ₗ[ℝ] EuclideanSpace ℂ (Bits m) :=
    { toFun := fun M => stateAsL2 (M *ᵥ v)
      map_add' := fun A B => by
        apply WithLp.ofLp_injective
        change (A+B)*ᵥ v = A*ᵥv+B*ᵥv
        exact Matrix.add_mulVec _ _ _
      map_smul' := fun a A => by
        apply WithLp.ofLp_injective
        change (a • A)*ᵥv = a • (A*ᵥv)
        exact Matrix.smul_mulVec _ _ _ }
  Complex.reLm.comp (((innerSL ℂ (stateAsL2 w)).toLinearMap.restrictScalars ℝ).comp f)

theorem overlapLinear_apply {m : ℕ} (w v : State m) (M : MatrixState m) :
    overlapLinear w v M = (inner ℂ (stateAsL2 w) (stateAsL2 (M *ᵥ v))).re := rfl

theorem roundedMatrix_norm_one {m : ℕ} (δ : ℝ) (r : RoundedLetter m) :
    ‖roundedMatrix δ r‖ = 1 := by
  rcases r with _ | ⟨P,b⟩
  · simp [roundedMatrix]
  · exact gateMatrix_norm_one _

noncomputable def roundedOutput {m K : ℕ} (δ : ℝ) (l : Fin K → RoundedLetter m) : State m :=
  ((List.ofFn l).map (roundedMatrix δ)).prod *ᵥ zeroKet m

theorem card_roundedWords (m K : ℕ) :
    Fintype.card (Fin K → RoundedLetter m) = (1+2*4^m)^K := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
  have h : Fintype.card Axis = 4 := (Fintype.card_congr axisEquiv).trans (Fintype.card_fin _)
  rw [h]
  simp [Nat.mul_comm, Nat.add_comm]

theorem roundedOutput_net {m : ℕ} (c : Circuit m) (K : ℕ) {δ : ℝ} (hd : 0 < δ)
    (hc : circuitCost c ≤ K*δ) :
    ∃ l : Fin K → RoundedLetter m,
      ‖stateAsL2 (run c (zeroKet m)) - stateAsL2 (roundedOutput δ l)‖^2 ≤ 2*K*δ^2 := by
  obtain ⟨cs,hlen,hδ,hR⟩ := exists_equal_budget_slices c K δ hd.le hc
  let Z := zeroKet m
  let w := run c Z
  let A := circuitMatrix cs.flatten
  let B := (cs.reverse.map (meanRounded δ)).prod
  let L := overlapLinear w Z
  have hA : A *ᵥ Z = w := (circuitMatrix_mulVec _ _).trans (hR _)
  have hE : ‖A-B‖ ≤ K*δ^2 := by simpa [A,B,hlen] using circuit_slices_mean_matrix_error δ hd cs hδ
  have hZ : ‖stateAsL2 Z‖ = 1 := by simp [stateAsL2_norm, Z, zeroKet, energy_basis]
  have hw : ‖stateAsL2 w‖ = 1 := by simp [stateAsL2_norm,w, Z, energy_run, zeroKet,energy_basis]
  have hLA : L A = 1 := by
    change overlapLinear w Z A = _
    rw [overlapLinear_apply,hA,inner_self_eq_norm_sq_to_K,hw]
    norm_num
  have herror : L A - L B ≤ K*δ^2 := by
    change overlapLinear w Z A - overlapLinear w Z B ≤ _
    rw [← map_sub, overlapLinear_apply]
    apply (re_inner_le_norm (𝕜 := ℂ) _ _).trans
    rw [hw,one_mul]
    exact (stateAsL2_mulVec_norm (A-B) Z).trans (by simpa [hZ] using hE)
  obtain ⟨xs,hlen',hX⟩ := exists_rounded_product_ge_mean δ hd cs.reverse
    (fun x hx => hδ x (List.mem_reverse.mp hx)) L
  have hlenK : xs.length = K := hlen'.trans ((List.length_reverse (as := cs)).trans hlen)
  let l : Fin K → RoundedLetter m := fun j => xs.get (Fin.cast hlenK.symm j)
  have hxs : List.ofFn l = xs := by
    apply List.ext_getElem (List.length_ofFn.trans hlenK.symm)
    intro i hi hj
    rw [List.getElem_ofFn]
    rfl
  have hV : ‖stateAsL2 (roundedOutput δ l)‖ ≤ 1 := by
    unfold roundedOutput
    apply (stateAsL2_mulVec_norm _ Z).trans
    rw [hZ,mul_one]
    exact list_prod_norm_le_one _ (fun a ha => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      exact (roundedMatrix_norm_one _ _).le)
  have hi : 1-K*δ^2 ≤ (inner ℂ (stateAsL2 w) (stateAsL2 (roundedOutput δ l))).re := by
    have hh : 1-K*δ^2 ≤ L B := by linarith
    have hbound := hh.trans hX
    simpa only [L,overlapLinear_apply,roundedOutput,hxs] using hbound
  refine ⟨l,?_⟩
  change ‖stateAsL2 w-stateAsL2 (roundedOutput δ l)‖^2 ≤ _
  rw [norm_sub_sq (𝕜 := ℂ),hw]
  have hp := pow_le_pow_left₀ (norm_nonneg (stateAsL2 (roundedOutput δ l))) hV 2
  change 1^2 - 2*(inner ℂ (stateAsL2 w) (stateAsL2 (roundedOutput δ l))).re + _ ≤ _
  linarith

theorem roundedOutput_quarter_net {m : ℕ} (c : Circuit m) {T : ℝ}
    (hT : 0 < T) (hc : circuitCost c ≤ T) :
    let K := Nat.ceil (32*T^2)
    let δ := T/K
    ∃ l : Fin K → RoundedLetter m,
      ‖stateAsL2 (run c (zeroKet m))-stateAsL2 (roundedOutput δ l)‖ ≤ 1/4 := by
  dsimp only
  let K := Nat.ceil (32*T^2)
  let δ := T/K
  have hK : 32*T^2 ≤ (K:ℝ) := Nat.le_ceil _
  have hK0 : 0 < (K:ℝ) := (show 0 < 32*T^2 by positivity).trans_le hK
  have hd : 0 < δ := div_pos hT hK0
  have hkd : (K:ℝ)*δ = T := by dsimp [δ]; field_simp
  obtain ⟨l,hl⟩ := roundedOutput_net c K hd (by rwa [hkd])
  have herr : 2*(K:ℝ)*δ^2 ≤ (1/4:ℝ)^2 := by
    have he : 2*(K:ℝ)*δ^2=(2*T^2)/K := by dsimp [δ]; field_simp
    rw [he]
    exact (div_le_iff₀ hK0).2 (by linarith)
  refine ⟨l, ?_⟩
  have hh := hl.trans herr
  nlinarith [norm_nonneg (stateAsL2 (run c (zeroKet m))-stateAsL2 (roundedOutput δ l))]

end Vienna16


