module
public import Vienna46.LayeredRank
public import Vienna46.Charge

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix

variable {ι κ η ε D : Type}
  [Fintype ι] [Fintype κ] [Fintype η] [Fintype ε] [Fintype D]

/-- At zero additional work the whole stationary input is Gibbs, and
there can be no empty physical level. -/
theorem zero_charge_forces_full_thermal [Nonempty D]
    (β : ℝ) (b : D → ℝ) (occ : η ↪ D) (p : η → ℝ)
    (hp : (∑ h, p h) = 1)
    (h : ∀ j, occupiedPopulation occ p j ≤ gibbsPopulation β b j) :
    occupiedPopulation occ p = gibbsPopulation β b ∧ Function.Surjective occ := by
  have he : occupiedPopulation occ p = gibbsPopulation β b :=
    probability_eq_of_le _ _ ((occupiedPopulation_normalized occ p).trans hp)
      (gibbsPopulation_normalized β b) h
  refine ⟨he, fun j => ?_⟩
  by_contra hj
  have HH := congrFun he j
  rw [occupiedPopulation_zero occ p j hj] at HH
  exact (gibbsPopulation_pos β b j).ne' HH.symm

/-- Equality of the thermal rank and capacity sums implies every finite
environment-energy slot is saturated. -/
theorem physical_capacity_saturation [DecidableEq η]
    (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ) (β : ℝ)
    (G : GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b))
    (h : gramRankPartition β G.family (physicalEnvSupport a b) =
      partition β (eigenbasisTable a) * partition β (eigenbasisTable b)) :
    ∀ z, (G.family z).rank = jointEnvDim a b z := by
  classical
  intro z
  by_cases hz : z ∈ physicalEnvSupport a b
  · have HH : (∑ x ∈ physicalEnvSupport a b,
        ((jointEnvDim a b x : ℝ) - (G.family x).rank) * Real.exp (-β * x)) = 0 := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, physicalEnvDim_partition, ← gramRankPartition, h, sub_self]
    have Hnonneg (x : ℝ) :
        0 ≤ ((jointEnvDim a b x : ℝ) - (G.family x).rank) * Real.exp (-β * x) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast G.rank_le x)) (Real.exp_nonneg _)
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Hnonneg x)).mp HH z hz
    have h' : (jointEnvDim a b z : ℝ) = ((G.family z).rank : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (Real.exp_ne_zero _))
    exact_mod_cast h'.symm
  · have he : IsEmpty {p : ε × D // a p.1 + b p.2 = z} := by
      constructor
      intro x
      exact hz (Finset.mem_image.mpr ⟨x.val, Finset.mem_univ _, x.property⟩)
    have := he
    have H : jointEnvDim a b z = 0 := Fintype.card_of_isEmpty
    rw [H]
    exact Nat.eq_zero_of_le_zero (H ▸ G.rank_le z)

#print axioms Vienna46.zero_charge_forces_full_thermal
#print axioms Vienna46.physical_capacity_saturation
end Vienna46

