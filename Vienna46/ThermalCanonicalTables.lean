module
public import Vienna46.ThermalStrict
public import Vienna46.LayeredRank

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η ε : Type} [Fintype ι] [Fintype κ] [Fintype η]
 

noncomputable def rationalBasisTable {I : Type} [Fintype I] (x : I → ℝ) :
    RationalEnergyTable := ∑ i, AddMonoidAlgebra.single (x i) 1

@[simp] theorem rationalBasisTable_cast {I : Type} [Fintype I] (x : I → ℝ) :
    rationalCastTable (rationalBasisTable x) = eigenbasisTable x := by
  simp [rationalBasisTable,eigenbasisTable,map_sum]

noncomputable def rationalRankTable (G : GramFamily ι κ η) (S : Finset ℝ) :
    RationalEnergyTable :=
  ∑ z ∈ S, AddMonoidAlgebra.single z (↑(G z).rank : ℚ)

theorem rationalRankTable_coeff (G : GramFamily ι κ η) (S : Finset ℝ)
    (hS : ∀ z ∉ S, G z = 0) (z : ℝ) :
    (rationalCastTable (rationalRankTable G S)).coeff z = ((G z).rank : ℝ) := by
  classical
  rw [rationalRankTable,map_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  simp only [single_rationalCastTable, Rat.cast_natCast, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hz : z ∈ S
  · rw [Finset.sum_eq_single_of_mem z hz]
    · simp
    · intro x _ h; simp [h]
  · rw [hS z hz,Matrix.rank_zero,Nat.cast_zero]
    exact Finset.sum_eq_zero fun x hx => by simp [show x ≠ z from fun he => hz (he ▸ hx)]

theorem rank_partition_eq_rational (β : ℝ) (G : GramFamily ι κ η) (S : Finset ℝ) :
    partition β (rationalCastTable (rationalRankTable G S)) =
      gramRankPartition β G S := by
  simp [rationalRankTable, map_sum, gramRankPartition]

#print axioms Vienna46.rationalRankTable_coeff
#print axioms Vienna46.rank_partition_eq_rational
end Vienna46
