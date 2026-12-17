module
public import Vienna16.ShortCircuitNet
public import Vienna16.PaddedSignAvoidance
public import Vienna16.RateIntervalHigh
@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix Matrix.Norms.L2Operator

theorem norm_circuitMatrix_sub_one_le {m : ℕ} (c : Circuit m) :
    ‖circuitMatrix c - 1‖ ≤ circuitCost c := by
  have hh := list_prod_two_contracting_errors c.reverse gateMatrix
    (fun _ => (1 : MatrixState m)) (fun a _ => (gateMatrix_norm_one a).le) (by simp)
  have h1 : (c.reverse.map (fun _ => (1 : MatrixState m))).prod = 1 := by simp
  rw [h1] at hh
  apply hh.trans
  simp only [circuitCost, List.map_reverse, List.sum_reverse]
  clear hh h1
  induction c with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (pauli_rotation_bounds g.1 g.2).1 ih

theorem productFamily_L2_lipschitz {k : ℕ} (s t : ℝ) :
    ‖stateAsL2 (angleProduct (fun _ : Fin k => t) - angleProduct (fun _ : Fin k => s))‖ ≤
      (k : ℝ)*|t-s| := by
  let v := angleProduct (fun _ : Fin k => s)
  obtain ⟨c,hc,hcst⟩ := exists_productFamily_transport k s t
  rw [← hc, ← circuitMatrix_mulVec]
  have he : circuitMatrix c *ᵥ v - v = (circuitMatrix c-1) *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  change ‖stateAsL2 (circuitMatrix c *ᵥ v - v)‖ ≤ _
  rw [he]
  have hv : ‖stateAsL2 v‖ = 1 := by simp [stateAsL2_norm,v,energy_productFamily]
  exact (stateAsL2_mulVec_norm _ _).trans (by rw [hv,mul_one,← hcst]; exact norm_circuitMatrix_sub_one_le _)

theorem roundedProduct_preserves_energy {m : ℕ} (δ : ℝ) (l : List (RoundedLetter m)) (v : State m) :
    energy (((l.map (roundedMatrix δ)).prod) *ᵥ v) = energy v := by
  induction l generalizing v with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons,List.prod_cons, ← Matrix.mulVec_mulVec]
    rcases r with _ | ⟨P,b⟩
    · simpa [roundedMatrix] using ih v
    · simp only [roundedMatrix, gateMatrix, pauliGenerator_cubicRotation_mulVec,energy_pulse]
      exact ih v

theorem roundedOutput_energy {m K : ℕ} (δ : ℝ) (l : Fin K → RoundedLetter m) :
    energy (roundedOutput δ l) = 1 := by
  rw [roundedOutput, roundedProduct_preserves_energy, zeroKet, energy_basis]

theorem stateAsL2_sub {m : ℕ} (v w : State m) :
    stateAsL2 (v-w) = stateAsL2 v-stateAsL2 w := rfl

theorem complexOverlap_eq_inner {m : ℕ} (v w : State m) :
    complexOverlap v w = inner ℂ (stateAsL2 v) (stateAsL2 w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [complexOverlap, dotProduct, stateAsL2, mul_comm]

theorem sign_tail_overlap_lipschitz {h k : ℕ} (s : Bits h → Bool) (v : State (h+k))
    (hv : energy v = 1) (a b : State k) :
    ‖complexOverlap v (tensor (signNormalized s) a) -
      complexOverlap v (tensor (signNormalized s) b)‖ ≤ ‖stateAsL2 (a-b)‖ := by
  rw [complexOverlap_eq_inner,complexOverlap_eq_inner,← inner_sub_right,← stateAsL2_sub]
  have he : tensor (signNormalized s) a - tensor (signNormalized s) b =
      tensor (signNormalized s) (a-b) := by ext x; simp [tensor,mul_sub]
  rw [he]
  apply (norm_inner_le_norm _ _).trans
  simp [stateAsL2_norm, hv, energy_tensor, energy_signNormalized]

theorem real_mesh_eighth (c u : ℝ) (hu : 0 ≤ u) (hc : u ≤ 2*c) :
    ∃ j : Fin (Nat.ceil (16*c)+1), |u-(j:ℕ)/8| ≤ 1/8 := by
  let j := Nat.floor (8*u)
  have hJ : j ≤ Nat.ceil (16*c) := by
    have h := (Nat.floor_le (show 0 ≤ 8*u by positivity)).trans
      ((show 8*u ≤ 16*c by linarith).trans (Nat.le_ceil _))
    exact_mod_cast h
  refine ⟨⟨j,Nat.lt_succ_of_le hJ⟩,?_⟩
  change |u-(j:ℝ)/8| ≤ _
  have h1 : (j:ℝ) ≤ 8*u := Nat.floor_le (by positivity)
  have h2 : 8*u < j+1 := Nat.lt_floor_add_one _
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem overlap_large_when_L2_close {m : ℕ} (v w : State m)
    (hv : energy v = 1) (hw : energy w = 1)
    (hd : ‖stateAsL2 v-stateAsL2 w‖ ≤ 1/4) :
    31/32 ≤ ‖complexOverlap v w‖ := by
  have hh := norm_sub_sq (𝕜 := ℂ) (stateAsL2 v) (stateAsL2 w)
  rw [stateAsL2_norm, hv, Real.sqrt_one, stateAsL2_norm, hw, Real.sqrt_one] at hh
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hr : (inner ℂ (stateAsL2 v) (stateAsL2 w)).re ≤ ‖complexOverlap v w‖ := by
    rw [complexOverlap_eq_inner]
    exact Complex.re_le_norm _
  change _ = 1^2 - 2*(inner ℂ (stateAsL2 v) (stateAsL2 w)).re + 1^2 at hh
  linarith

theorem complexOverlap_norm_eq_of_sameRay {m : ℕ} (v : State m) {w x : State m}
    (h : sameRay w x) : ‖complexOverlap v w‖ = ‖complexOverlap v x‖ := by
  obtain ⟨z,hz,hp⟩ := h
  have hw : w = z • x := by ext i; exact hp i
  rw [hw,complexOverlap_eq_inner,complexOverlap_eq_inner]
  have hs : stateAsL2 (z • x) = z • stateAsL2 x := rfl
  rw [hs,inner_smul_right,norm_mul,hz,one_mul]

/-- Hard sign perturbation with the exact entropy budget condition from
the union bound. The same sign head works for all tail parameters u ∈ [0,2c]. -/
theorem exists_hard_sign_family {h k : ℕ} {c : ℝ} (hc : 0 ≤ c) (hk : 0 < (k:ℝ))
    (hsmall : 4*((1+2*4^(h+k))^Nat.ceil (32*(c+1)^2):ℝ) *
      (Nat.ceil (16*c)+1) * Real.exp (-(2^h)/16) < 1) :
    ∃ b : Bits h → Bool, ∀ u ∈ Set.Icc 0 (2*c),
      c+1 ≤ prepCost (tensor (signNormalized b) (angleProduct (fun _ : Fin k => u/k))) := by
  let T := c+1
  let K := Nat.ceil (32*T^2)
  let δ := T/K
  let J := (Fin K → RoundedLetter (h+k)) × Fin (Nat.ceil (16*c)+1)
  let v (j : J) := roundedOutput δ j.1
  let tail (j : J) := angleProduct (fun _ : Fin k => ((j.2:ℕ):ℝ)/8/k)
  have hCard : (Fintype.card J : ℝ) = ((1+2*4^(h+k))^K : ℝ)*(Nat.ceil (16*c)+1) := by
    dsimp [J]
    rw [Fintype.card_prod,card_roundedWords,Fintype.card_fin]
    push_cast
    rfl
  obtain ⟨b,hb⟩ := exists_normalized_sign_tensor_avoiding v tail
    (fun _ => roundedOutput_energy _ _) (fun _ => energy_productFamily _ _)
    (by rw [hCard]; unfold K T; nlinarith only [hsmall])
  refine ⟨b,fun u hu => ?_⟩
  let target := tensor (signNormalized b) (angleProduct (fun _ : Fin k => u/k))
  change T ≤ prepCost target
  by_contra! hlt
  have htarE : energy target = 1 := by simp [target,energy_tensor,energy_productFamily,energy_signNormalized]
  obtain ⟨p,hp,hpLT⟩ := exists_lt_of_csInf_lt (reachable_cost_nonempty target htarE) hlt
  obtain ⟨cir,hR,rfl⟩ := hp
  have hTp : 0 < T := by dsimp [T]; linarith
  obtain ⟨word,hword⟩ := roundedOutput_quarter_net cir hTp hpLT.le
  let test := roundedOutput δ word
  have he : energy (run cir (zeroKet (h+k))) = 1 := by simp [energy_run,zeroKet,energy_basis]
  have hnorm : 31/32 ≤ ‖complexOverlap test target‖ := by
    rw [← complexOverlap_norm_eq_of_sameRay test hR]
    exact overlap_large_when_L2_close _ _ (roundedOutput_energy _ _) he (by
      rw [norm_sub_rev]; exact hword)
  obtain ⟨j,hj⟩ := real_mesh_eighth c u hu.1 hu.2
  let p : J := (word,j)
  have hpert := sign_tail_overlap_lipschitz b test (roundedOutput_energy _ _)
    (angleProduct (fun _ : Fin k => u/k)) (tail p)
  have htail : ‖stateAsL2 ((angleProduct (fun _ : Fin k => u/k))-tail p)‖ ≤ 1/8 := by
    apply (productFamily_L2_lipschitz _ _).trans
    change (k:ℝ)*|u/k-((j:ℕ):ℝ)/8/k| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hk, mul_comm (k:ℝ), div_mul_cancel₀ _ hk.ne']
    exact hj
  have hClose := hpert.trans htail
  have hmesh : ‖complexOverlap test (tensor (signNormalized b) (tail p))‖ < 1/2 := hb p
  have hsum := norm_sub_norm_le (complexOverlap test target)
    (complexOverlap test (tensor (signNormalized b) (tail p)))
  change ‖complexOverlap test target-complexOverlap test (tensor (signNormalized b) (tail p))‖ ≤ _ at hClose
  linarith

end Vienna16


