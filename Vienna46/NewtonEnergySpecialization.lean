module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Vienna46.ThermalRational

@[expose] public section
namespace Vienna46
open scoped BigOperators

noncomputable def endpointEnergySubst {I : Type*} (a : I → ℝ) :
    MvPolynomial I ℝ →+* EnergyTable :=
  MvPolynomial.eval₂Hom (algebraMap ℝ EnergyTable) (fun i => AddMonoidAlgebra.single (a i) 1)

theorem endpointEnergySubst_nonneg {I : Type*} (a : I → ℝ)
    (P : MvPolynomial I ℝ) (hP : ∀ d, 0 ≤ P.coeff d) :
    Nonneg (endpointEnergySubst a P) := by
  classical
  change Nonneg (MvPolynomial.eval₂ _ _ P)
  rw [MvPolynomial.eval₂_eq]
  have H (z r : ℝ) (hr : 0 ≤ r) : Nonneg (AddMonoidAlgebra.single z r) := by
    intro e
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split <;> simp [hr]
  have K (s : Finset I) (d : I →₀ ℕ) :
      Nonneg (∏ i ∈ s, (AddMonoidAlgebra.single (a i) (1 : ℝ)) ^ d i) := by
    induction s using Finset.induction_on with
    | empty => simpa using nonneg_one_table
    | insert i s hi IH =>
      rw [Finset.prod_insert hi]
      exact nonneg_mul_table (nonneg_pow_table (H _ _ zero_le_one) _) IH
  intro e
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_nonneg
  intro d hd
  apply nonneg_mul_table _ (K d.support d)
  change Nonneg (AddMonoidAlgebra.single 0 (P.coeff d))
  exact H _ _ (hP d)

theorem endpointEnergySubst_linear {I : Type*} [Fintype I] (a c : I → ℝ) :
    endpointEnergySubst a (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) =
      ∑ i, AddMonoidAlgebra.single (a i) (c i) := by
  classical
  simp only [endpointEnergySubst,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  apply Finset.sum_congr rfl
  intro i hi
  change AddMonoidAlgebra.single 0 (c i) * AddMonoidAlgebra.single (a i) 1 = _
  rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]

/-- After a homogeneous lift attains nonnegative coefficients, killing the
binomial penalties in the energy algebra yields a nonnegative product with a
power of the unsigned support table. -/
theorem endpoint_energy_specialization {I : Type*} [Fintype I] (a c : I → ℝ)
    (Q : MvPolynomial I ℝ) (hQ : endpointEnergySubst a Q = 0)
    (k N : ℕ) (S : MvPolynomial I ℝ)
    (hS : S = ∑ i, MvPolynomial.X i)
    (hP : ∀ d, 0 ≤ (S^N * ((∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) * S^k + Q)).coeff d) :
    Nonneg ((∑ i, AddMonoidAlgebra.single (a i) (c i)) *
      (∑ i, AddMonoidAlgebra.single (a i) (1 : ℝ))^(N+k)) := by
  classical
  have H := endpointEnergySubst_nonneg a _ hP
  have HS : endpointEnergySubst a S = ∑ i, AddMonoidAlgebra.single (a i) (1 : ℝ) := by
    rw [hS]
    simp [endpointEnergySubst]
  rw [map_mul,map_pow,map_add,map_mul,map_pow,hQ,add_zero,HS,endpointEnergySubst_linear] at H
  rwa [← mul_assoc, mul_comm (_^N), mul_assoc, ← pow_add] at H

#print axioms endpoint_energy_specialization
/-- The unsigned support power has nonnegative integral coefficients and
is nonzero, including at exponent zero. -/
theorem endpoint_unsigned_support_multiplier {I : Type*} [Fintype I] [Nonempty I]
    (a : I → ℝ) (m : ℕ) :
    ∃ A : RationalEnergyTable, A ≠ 0 ∧
      (∀ z, ∃ b : ℕ, A.coeff z = b) ∧
      rationalCastTable A = (∑ i, AddMonoidAlgebra.single (a i) (1 : ℝ))^m := by
  classical
  let B : AddMonoidAlgebra ℕ ℝ := ∑ i, AddMonoidAlgebra.single (a i) 1
  let natRat : AddMonoidAlgebra ℕ ℝ →+* RationalEnergyTable :=
    AddMonoidAlgebra.mapRingHom ℝ (Nat.castRingHom ℚ)
  let A := natRat (B^m)
  have Hcast : rationalCastTable A =
      (∑ i, AddMonoidAlgebra.single (a i) (1 : ℝ))^m := by
    simp [A,B,natRat,map_sum,AddMonoidAlgebra.mapRingHom_single]
  refine ⟨A,fun e => ?_,fun z => ⟨(B^m).coeff z,?_⟩,Hcast⟩
  · have H : (0 : ℝ) < partition 0 (rationalCastTable A) := by
      rw [Hcast,map_pow,map_sum]
      have H' : ∀ i : I, partition 0 (AddMonoidAlgebra.single (a i) 1) = 1 := by simp
      simp only [H',Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      exact pow_pos (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card I)) _
    simp [e] at H
  · exact AddMonoidAlgebra.coeff_mapRingHom _ _ _

theorem endpoint_energy_specialization_integral {I : Type*} [Fintype I] [Nonempty I]
    (a c : I → ℝ) (Q : MvPolynomial I ℝ) (hQ : endpointEnergySubst a Q = 0)
    (k N : ℕ) (S : MvPolynomial I ℝ) (hS : S = ∑ i, MvPolynomial.X i)
    (hP : ∀ d, 0 ≤ (S^N * ((∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) * S^k + Q)).coeff d) :
    ∃ A : RationalEnergyTable, A ≠ 0 ∧ (∀ z, ∃ b : ℕ, A.coeff z = b) ∧
      Nonneg ((∑ i, AddMonoidAlgebra.single (a i) (c i)) * rationalCastTable A) := by
  obtain ⟨A,hne,hint,H⟩ := endpoint_unsigned_support_multiplier a (N+k)
  exact ⟨A,hne,hint,H.symm ▸ endpoint_energy_specialization a c Q hQ k N S hS hP⟩

#print axioms endpoint_energy_specialization_integral
end Vienna46
