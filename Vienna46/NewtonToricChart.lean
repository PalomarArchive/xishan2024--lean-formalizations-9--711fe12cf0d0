module
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Vienna46
open scoped BigOperators

theorem endpoint_clear_rational_denominators {I : Type*} [Fintype I] (v : I → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ z : I → ℤ, (fun i => (z i : ℚ)) = d • v := by
  classical
  let q (i : I) : ℚ := (v i).den
  let d := ∏ i, q i
  have hq (i : I) : q i ≠ 0 := by
    change ((v i).den : ℚ) ≠ 0
    exact_mod_cast (v i).den_ne_zero
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun i _ => hq i), ?_⟩
  refine ⟨fun i => (∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ)) * (v i).num, ?_⟩
  funext i
  change _ = d * v i
  push_cast
  have H : (∏ j ∈ Finset.univ.erase i, q j) * q i = d :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  change (∏ j ∈ Finset.univ.erase i, q j) * (v i).num = _
  rw [← H, mul_assoc]
  -- Clear the denominator in the defining fraction for v i.
  congr 1
  nth_rw 2 [← (v i).num_div_den]
  exact (mul_div_cancel₀ _ (hq i)).symm

/-- Annihilating integral relations is enough for factoring real-valued log data
through a rational realization of the toric relations. -/
theorem endpoint_factor_through_integer_relations {I W : Type*} [Fintype I]
    [AddCommGroup W] [Module ℚ W] (F : (I → ℚ) →ₗ[ℚ] W) (L : (I → ℚ) →ₗ[ℚ] ℝ)
    (h : ∀ z : I → ℤ, F (fun i => z i)=0 → L (fun i => z i)=0) :
    ∃ T : W →ₗ[ℚ] ℝ, ∀ v, T (F v) = L v := by
  have hk : F.ker ≤ L.ker := by
    intro v hv
    change F v=0 at hv
    change L v=0
    obtain ⟨d,hd,z,hz⟩ := endpoint_clear_rational_denominators v
    have H₁ : F (fun i => (z i : ℚ))=0 := by rw [hz,map_smul,hv,smul_zero]
    have H₂ := h z H₁
    rw [hz,map_smul] at H₂
    exact (smul_eq_zero.mp H₂).resolve_left hd
  obtain ⟨C,hC⟩ := F.range.exists_isCompl
  let P := F.range.projectionOnto C hC
  let B := F.quotKerEquivRange
  refine ⟨(F.ker.liftQ L hk).comp (B.symm.toLinearMap.comp P), fun v => ?_⟩
  have H : P (F v) = B (F.ker.mkQ v) :=
    Submodule.projectionOnto_apply_left hC (B (F.ker.mkQ v))
  change (F.ker.liftQ L hk) (B.symm (P (F v))) = L v
  rw [H,B.symm_apply_apply]
  rfl

#print axioms endpoint_factor_through_integer_relations
/-- On positive coordinates the integer relations determine a multiplicative
parameterization, with one parameter for each homogenized lattice coordinate. -/
theorem endpoint_positive_toric_chart {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) (y : I → ℝ) (hy : ∀ i, 0 < y i)
    (h : ∀ z : I → ℤ, (∀ j, ∑ i, z i * a i j = 0) → ∑ i, (z i : ℝ)*Real.log (y i)=0) :
    ∃ x : Fin n → ℝ, (∀ j, 0 < x j) ∧ ∀ i, y i = ∏ j, x j ^ (a i j) := by
  classical
  let A (i : I) : Fin n → ℚ := fun j => a i j
  let F := Fintype.linearCombination ℚ A
  let L := Fintype.linearCombination ℚ (fun i => Real.log (y i))
  obtain ⟨T,hT⟩ := endpoint_factor_through_integer_relations F L (fun z hz => by
    change ∑ i, ((z i : ℤ) : ℚ) • Real.log (y i) = 0
    simp only [Rat.smul_def,Rat.cast_intCast]
    refine h z fun j => ?_
    have H := congrFun hz j
    change (∑ i, ((z i : ℤ) : ℚ) • A i) j = _ at H
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A] at H
    exact_mod_cast H)
  let u (j : Fin n) := T (Pi.single j 1)
  refine ⟨fun j => Real.exp (u j), fun j => Real.exp_pos _, fun i => ?_⟩
  have HT : T (A i) = Real.log (y i) := by
    have H := hT (Pi.single i 1)
    simpa [F,L,Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using H
  have HA : (∑ j, (A i j) • Pi.single j (1 : ℚ)) = A i := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have Hlog : Real.log (y i) = ∑ j, ((a i j : ℤ) : ℝ) * u j := by
    rw [← HT]
    calc
      T (A i) = T (∑ j, (A i j) • Pi.single j (1 : ℚ)) := congrArg T HA.symm
      _ = _ := by simp [map_sum,map_smul,Rat.smul_def,A,u]
  calc
    y i = Real.exp (Real.log (y i)) := (Real.exp_log (hy i)).symm
    _ = _ := by
      rw [Hlog,Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j hj
      rw [mul_comm, ← Real.log_exp (u j), ← Real.rpow_def_of_pos (Real.exp_pos _),
        Real.rpow_intCast]
#print axioms endpoint_positive_toric_chart
/-- The positive-coordinate chart for actual binomial equations.
A homogeneous coordinate equal to one gives the common positive scale. -/
theorem endpoint_binomial_positive_toric_chart {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin (n+1) → ℤ) (ha : ∀ i, a i 0 = 1)
    (y : I → ℝ) (hy : ∀ i, 0 < y i)
    (h : ∀ p q : I → ℕ, (∀ j, ∑ i, (p i : ℤ) * a i j = ∑ i, (q i : ℤ) * a i j) →
      ∏ i, (y i)^(p i) = ∏ i, (y i)^(q i)) :
    ∃ c : ℝ, 0 < c ∧ ∃ x : Fin n → ℝ, (∀ j, 0 < x j) ∧
      ∀ i, y i = c * ∏ j, x j ^ (a i j.succ) := by
  have Hlog (z : I → ℤ) (hz : ∀ j, ∑ i, z i * a i j = 0) :
      ∑ i, (z i : ℝ)*Real.log (y i)=0 := by
    let p (i : I) := (z i).toNat
    let q (i : I) := (-z i).toNat
    have Hp (i : I) : (p i : ℤ) - (q i : ℤ) = z i := Int.toNat_sub_toNat_neg _
    have he (j : Fin (n+1)) :
        ∑ i, (p i : ℤ) * a i j = ∑ i, (q i : ℤ) * a i j := by
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      simpa only [← sub_mul,Hp] using hz j
    have H := congrArg Real.log (h p q he)
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (hy i).ne'),
        Real.log_prod (fun i _ => pow_ne_zero _ (hy i).ne')] at H
    simp only [Real.log_pow] at H
    have HpR (i : I) : (p i : ℝ) - (q i : ℝ) = z i := by exact_mod_cast Hp i
    simp only [← HpR, sub_mul, Finset.sum_sub_distrib, H, sub_self]
  obtain ⟨x,hx,Hex⟩ := endpoint_positive_toric_chart a y hy Hlog
  refine ⟨x 0,hx 0,fun j => x j.succ,fun _ => hx _,fun i => ?_⟩
  rw [Hex, Fin.prod_univ_succ, ha, zpow_one]

#print axioms endpoint_binomial_positive_toric_chart
end Vienna46
