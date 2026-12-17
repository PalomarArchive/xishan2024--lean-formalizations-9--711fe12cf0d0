module
public import Vienna46.ExtraAncilla

@[expose] public section
namespace Vienna46
open scoped BigOperators

variable {D η A : Type} [Fintype D]

theorem partition_eigenbasisTable (β : ℝ) (b : D → ℝ) :
    partition β (eigenbasisTable b) = ∑ j, Real.exp (-β * b j) := by
  simp [eigenbasisTable,map_sum]

noncomputable def gibbsPopulation (β : ℝ) (b : D → ℝ) (j : D) : ℝ :=
  Real.exp (-β * b j) / partition β (eigenbasisTable b)

theorem gibbsPopulation_pos [Nonempty D] (β : ℝ) (b : D → ℝ) (j : D) :
    0 < gibbsPopulation β b j := by
  unfold gibbsPopulation
  rw [partition_eigenbasisTable]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

theorem gibbsPopulation_normalized [Nonempty D] (β : ℝ) (b : D → ℝ) :
    (∑ j, gibbsPopulation β b j) = 1 := by
  simp only [gibbsPopulation]
  rw [← Finset.sum_div, partition_eigenbasisTable, div_self]
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

noncomputable def occupiedPopulation (occ : η ↪ D) (p : η → ℝ) : D → ℝ :=
  Function.extend occ p 0

omit [Fintype D] in
theorem occupiedPopulation_apply (occ : η ↪ D) (p : η → ℝ) (h : η) :
    occupiedPopulation occ p (occ h) = p h := occ.injective.extend_apply _ _ _

omit [Fintype D] in
theorem occupiedPopulation_zero (occ : η ↪ D) (p : η → ℝ) (j : D)
    (h : j ∉ Set.range occ) : occupiedPopulation occ p j = 0 :=
  Function.extend_apply' _ _ _ h

theorem occupiedPopulation_normalized [Fintype η] (occ : η ↪ D) (p : η → ℝ) :
    (∑ j, occupiedPopulation occ p j) = ∑ h, p h := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.map occ, occupiedPopulation occ p j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      exact occupiedPopulation_zero occ p j (by simpa using hj)
    _ = _ := by simp [Finset.sum_map, occupiedPopulation_apply]

/-- Exact stationary population-ratio bound, including the zero populations
at all unused auxiliary slots. -/
theorem charge_bound_iff_occupied [Nonempty D] (β C : ℝ) (hC : 0 ≤ C)
    (b : D → ℝ) (occ : η ↪ D) (p : η → ℝ) :
    (∀ j, occupiedPopulation occ p j ≤ C * gibbsPopulation β b j) ↔
    ∀ h, p h * Real.exp (β * b (occ h)) * partition β (eigenbasisTable b) ≤ C := by
  have hz : 0 < partition β (eigenbasisTable b) := by
    rw [partition_eigenbasisTable]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have ratio (h : η) :
      p h ≤ C * gibbsPopulation β b (occ h) ↔
        p h * Real.exp (β * b (occ h)) * partition β (eigenbasisTable b) ≤ C := by
    have H : (-β * b (occ h)) = -(β * b (occ h)) := by ring
    rw [gibbsPopulation, H, Real.exp_neg, ← mul_div_assoc, le_div_iff₀ hz,
      ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_right_comm]
  constructor
  · intro H h
    apply (ratio h).1
    simpa only [occupiedPopulation_apply] using H (occ h)
  · intro H j
    by_cases hj : j ∈ Set.range occ
    · obtain ⟨h,rfl⟩ := hj
      simpa only [occupiedPopulation_apply] using (ratio h).2 (H h)
    · rw [occupiedPopulation_zero occ p j hj]
      exact mul_nonneg hC (gibbsPopulation_pos β b j).le

/-- Product Gibbs populations factor exactly over a jointly diagonal basis. -/
theorem gibbsPopulation_prod [Fintype A] [Nonempty A] [Nonempty D] (β : ℝ)
    (b : D → ℝ) (c : A → ℝ) (j : D) (l : A) :
    gibbsPopulation β (fun x : D × A => b x.1 + c x.2) (j,l) =
      gibbsPopulation β b j * gibbsPopulation β c l := by
  simp only [gibbsPopulation, eigenbasisTable_prod, partition_convolution, mul_add, Real.exp_add,
    div_mul_div_comm]

/-- Tensoring an exact Gibbs spectator preserves the budget, in both directions. -/
theorem gibbsSpectator_preserves_charge [Fintype A] [Nonempty A] [Nonempty D]
    (β C : ℝ) (b : D → ℝ) (c : A → ℝ) (p : D → ℝ) :
    (∀ j : D, p j ≤ C * gibbsPopulation β b j) ↔
    (∀ x : D × A, p x.1 * gibbsPopulation β c x.2 ≤
      C * gibbsPopulation β (fun x : D × A => b x.1 + c x.2) x) := by
  have H (j : D) (l : A) :
      p j ≤ C * gibbsPopulation β b j ↔
      p j * gibbsPopulation β c l ≤
        C * gibbsPopulation β (fun x : D × A => b x.1 + c x.2) (j,l) := by
    rw [gibbsPopulation_prod, ← mul_assoc]
    exact (mul_le_mul_iff_left₀ (gibbsPopulation_pos β c l)).symm
  exact ⟨fun h x => (H x.1 x.2).1 (h x.1),
    fun h j => let l : A := Classical.choice inferInstance; (H j l).2 (h (j,l))⟩


noncomputable def stationaryTheta [Fintype η] [Nonempty η]
    (β : ℝ) (ξ p : η → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun h => p h * Real.exp (β * ξ h))

theorem budget_iff_stationaryTheta [Fintype η] [Nonempty η] [Nonempty D]
    (β C : ℝ) (hC : 0 ≤ C) (b : D → ℝ) (occ : η ↪ D) (ξ p : η → ℝ)
    (hocc : ∀ h, b (occ h) = ξ h) :
    (∀ j, occupiedPopulation occ p j ≤ C * gibbsPopulation β b j) ↔
    stationaryTheta β ξ p * partition β (eigenbasisTable b) ≤ C := by
  have hz : 0 ≤ partition β (eigenbasisTable b) := by
    rw [partition_eigenbasisTable]
    exact Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  rw [charge_bound_iff_occupied β C hC b occ p, stationaryTheta,
    Finset.sup'_mul₀ hz]
  simp only [hocc]
  constructor
  · intro h
    exact Finset.sup'_le _ _ fun h' _ => h h'
  · intro h t
    exact (Finset.le_sup' _ (Finset.mem_univ t)).trans h

#print axioms Vienna46.budget_iff_stationaryTheta
#print axioms Vienna46.charge_bound_iff_occupied
#print axioms Vienna46.gibbsSpectator_preserves_charge
end Vienna46

