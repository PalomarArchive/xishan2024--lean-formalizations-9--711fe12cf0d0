module
public import Vienna46.SchurThermalCorrelation
public import Vienna46.SectorUnitary

@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace

/-- Energy-by-energy extension of the occupied columns. In a no-clock
Schur implementation the input and output environmental columns have the
same Gram matrix for each fixed system basis input. -/
theorem schur_extend_occupied_energy_columns
    {I J : Type*} {H : J → Type*}
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
    [∀ j, FiniteDimensional ℂ (H j)]
    {D : J → Type*} [∀ j, Fintype (D j)]
    (input : ∀ j, D j → H j) (output : ∀ _ : I, ∀ j, D j → H j)
    (h : ∀ i j a b, ⟪input j a, input j b⟫_ℂ = ⟪output i j a, output i j b⟫_ℂ) :
    ∃ U : ∀ _ : I, ∀ j, H j ≃ₗᵢ[ℂ] H j,
      (∀ i j a, U i j (input j a) = output i j a) ∧
      (∀ i (E : J → ℝ) (v : ∀ j, H j),
        sectorDirectSum (U i) (fun j => (E j : ℂ) • v j) =
          fun j => (E j : ℂ) • sectorDirectSum (U i) v j) := by
  choose U hU using fun (i : I) (j : J) =>
    exists_unitary_of_gram_eq (input j) (output i j) (h i j)
  exact ⟨U,hU,fun i E v => sectorDirectSum_commutes_energy (U i) E v⟩

/-- Evaluate a controlled tuple against either occupied populations or
the Gibbs populations in the same eigenbasis. -/
noncomputable def schurControlledCorrelation {I D H : Type*} [Fintype D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : I → H ≃ₗᵢ[ℂ] H) (e : D → H) (p : D → ℝ) (ik : I × I) : ℂ :=
  ∑ a, (p a : ℂ) * ⟪U ik.1 (e a), U ik.2 (e a)⟫_ℂ

theorem schur_controlled_population_bound {I D H : Type*} [Fintype I] [Fintype D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : I → H ≃ₗᵢ[ℂ] H) (e : D → H) (he : ∀ a, ‖e a‖ = 1)
    (p q : D → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (ht : ∑ a, q a = 1)
    (hdom : ∀ a, Real.exp (-w) * p a ≤ q a) :
    dist (schurControlledCorrelation U e p) (schurControlledCorrelation U e q) ≤
      2 * (1 - Real.exp (-w)) := by
  have hE : ∀ ik : I × I, ∀ a,
      ‖⟪U ik.1 (e a), U ik.2 (e a)⟫_ℂ‖ ≤ 1 := by
    intro ik a
    simpa only [LinearIsometryEquiv.norm_map, he, one_mul] using
      norm_inner_le_norm (U ik.1 (e a)) (U ik.2 (e a))
  have hnn : 0 ≤ 2 * (1 - Real.exp (-w)) := by
    have : Real.exp (-w) ≤ 1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hw)
    linarith
  rw [dist_pi_le_iff hnn]
  intro ik
  rw [dist_eq_norm]
  exact (schur_expectation_l1_bound p q _ (hE ik)).trans
    (schur_gibbs_population_l1_bound p q w hw hp hs ht hdom)

/-- Pass the reverse bound from each finite realization to its real work
infimum, regardless of whether an optimal realization exists. -/
theorem schur_distance_work_infimum {X : Type*} [MetricSpace X]
    (F : X) (C : Set X) (W : Set ℝ)
    (hW : W.Nonempty) (hW₀ : ∀ w ∈ W, 0 ≤ w)
    (hr : ∀ w ∈ W, ∃ G ∈ C, dist F G ≤ 2 * (1 - Real.exp (-w))) :
    Metric.infDist F C ≤ 2 * (1 - Real.exp (-sInf W)) := by
  have hcl : sInf W ∈ closure W := csInf_mem_closure hW ⟨0,hW₀⟩
  have hcont : Continuous (fun w : ℝ => 2 * (1 - Real.exp (-w))) :=
    continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
  apply ContinuousWithinAt.closure_le hcl (f := fun _ => Metric.infDist F C)
    continuous_const.continuousWithinAt hcont.continuousWithinAt
  intro w hw
  obtain ⟨G,hG,hd⟩ := hr w hw
  exact (Metric.infDist_le_dist_of_mem hG).trans hd

#print axioms Vienna46.schur_extend_occupied_energy_columns
#print axioms Vienna46.schur_controlled_population_bound
#print axioms Vienna46.schur_distance_work_infimum
end Vienna46

