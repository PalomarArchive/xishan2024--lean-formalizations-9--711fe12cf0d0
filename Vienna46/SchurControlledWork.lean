module
public import Vienna46.SchurCorrelationHull
@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace Matrix

theorem schur_unitary_column_correlation_norm_le {D : Type*} [Fintype D] [DecidableEq D]
    (U V : Matrix D D ℂ) (hU : star U * U = 1) (hV : star V * V = 1) (a : D) :
    ‖∑ b, star (U b a) * V b a‖ ≤ 1 := by
  let u : EuclideanSpace ℂ D := WithLp.toLp 2 (fun b => U b a)
  let v : EuclideanSpace ℂ D := WithLp.toLp 2 (fun b => V b a)
  have hnorm (M : Matrix D D ℂ) (hM : star M * M = 1) :
      ‖(WithLp.toLp 2 (fun b => M b a) : EuclideanSpace ℂ D)‖ = 1 := by
    have h := congrFun (congrFun hM a) a
    have hj : ⟪(WithLp.toLp 2 (fun b => M b a) : EuclideanSpace ℂ D),
        (WithLp.toLp 2 (fun b => M b a) : EuclideanSpace ℂ D)⟫_ℂ = 1 := by
      rw [PiLp.inner_apply]
      simpa only [RCLike.inner_apply, Complex.star_def, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.one_apply_eq, mul_comm] using h
    have hsq := congrArg (RCLike.re (K := ℂ)) hj
    rw [inner_self_eq_norm_sq] at hsq
    norm_num at hsq
    rcases hsq with h | h
    · exact h
    · linarith [norm_nonneg (WithLp.toLp 2 (fun b => M b a) : EuclideanSpace ℂ D)]
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [hnorm U hU, hnorm V hV, one_mul] at h
  simpa [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, mul_comm, u,v] using h

/-- Explicit finite block data of a controlled stationary implementation.
`p` allows empty levels; the Gibbs weight per eigenvector is `q`.
The latter is constant in each labelled energy block. -/
structure SchurControlledImplementation (I : Type*) (F : I × I → ℂ) (work : ℝ) where
  blocks : ℕ
  dimension : Fin blocks → ℕ
  dimension_pos : ∀ j, 0 < dimension j
  U : ∀ j, I → Matrix (Fin (dimension j)) (Fin (dimension j)) ℂ
  unitary : ∀ j i, star (U j i) * U j i = 1
  p : (Σ j, Fin (dimension j)) → ℝ
  p_nonneg : ∀ a, 0 ≤ p a
  p_sum : ∑ a, p a = 1
  q : Fin blocks → ℝ
  q_nonneg : ∀ j, 0 ≤ q j
  q_sum : ∑ a : (Σ j, Fin (dimension j)), q a.1 = 1
  work_nonneg : 0 ≤ work
  dominance : ∀ a, Real.exp (-work) * p a ≤ q a.1
  correlation : ∀ ik, F ik = ∑ a : (Σ j, Fin (dimension j)), (p a : ℂ) *
    ∑ b, star (U a.1 ik.1 b a.2) * U a.1 ik.2 b a.2

theorem schur_controlled_replacement_exists {I : Type*} [Fintype I]
    (F : I × I → ℂ) (w : ℝ) (M : SchurControlledImplementation I F w) :
    ∃ G ∈ schurCorrelationHull I, dist F G ≤ 2 * (1 - Real.exp (-w)) := by
  classical
  let G (ik : I × I) := ∑ a : (Σ j, Fin (M.dimension j)), (M.q a.1 : ℂ) *
    ∑ b, star (M.U a.1 ik.1 b a.2) * M.U a.1 ik.2 b a.2
  let π (j : Fin M.blocks) := M.q j * M.dimension j
  have hπ : ∑ j, π j = 1 := by
    simpa [Fintype.sum_sigma, π, mul_comm] using M.q_sum
  have hg : G = ∑ j, π j • fun ik : I × I => schurBlockCorrelation (M.U j ik.1) (M.U j ik.2) := by
    funext ik
    simp only [G, Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    simp only [schurBlockCorrelation, π, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast,
      Fintype.card_fin]
    have hj : (M.dimension j : ℂ) ≠ 0 := by exact_mod_cast (M.dimension_pos j).ne'
    field_simp
  refine ⟨G, ?_, ?_⟩
  · rw [hg]
    exact schur_replacement_correlation_mem_hull M.dimension M.dimension_pos π
      (fun j => mul_nonneg (M.q_nonneg j) (Nat.cast_nonneg _)) hπ M.U M.unitary
  · have he : Real.exp (-w) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr M.work_nonneg)
    rw [dist_pi_le_iff (by linarith : 0 ≤ 2 * (1 - Real.exp (-w)))]
    intro ik
    rw [dist_eq_norm, M.correlation]
    apply (schur_expectation_l1_bound M.p (fun a => M.q a.1) _ ?_).trans
    · exact schur_gibbs_population_l1_bound M.p (fun a => M.q a.1) w M.work_nonneg
        M.p_nonneg M.p_sum M.q_sum M.dominance
    · intro a
      exact schur_unitary_column_correlation_norm_le _ _ (M.unitary a.1 ik.1) (M.unitary a.1 ik.2) a.2

theorem schur_controlled_work_infimum {I : Type*} [Fintype I] (F : I × I → ℂ)
    (hW : ( {w | Nonempty (SchurControlledImplementation I F w)} : Set ℝ).Nonempty) :
    Metric.infDist F (schurCorrelationHull I) ≤
      2 * (1 - Real.exp (-sInf {w | Nonempty (SchurControlledImplementation I F w)})) := by
  exact schur_distance_work_infimum F (schurCorrelationHull I) _ hW
    (fun _ ⟨M⟩ => M.work_nonneg)
    (fun _ ⟨M⟩ => schur_controlled_replacement_exists F _ M)

#print axioms Vienna46.schur_controlled_work_infimum
end Vienna46

