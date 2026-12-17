module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Vienna46.NewtonLatticeNecessity
public import Vienna46.NewtonPolyaReduction
public import Vienna46.PolyaPositivity

@[expose] public section
namespace Vienna46
open scoped BigOperators

abbrev EndpointEnergySupport (f : EnergyTable) := {z // z ∈ f.coeff.support}

theorem endpoint_has_lattice_presentation (f : EnergyTable) :
    ∃ n : ℕ, ∃ E : (Fin n → ℚ) →ₗ[ℚ] ℝ, Function.Injective E ∧
      ∃ a : EndpointEnergySupport f → Fin n → ℤ,
        ∀ i, E (fun j => a i j) = i.val := by
  classical
  let W := Submodule.span ℚ (f.coeff.support : Set ℝ)
  let : FiniteDimensional ℚ W := FiniteDimensional.span_finset ℚ f.coeff.support
  let n := Module.finrank ℚ W
  let B := (Module.finBasis ℚ W).equivFun
  let x (i : EndpointEnergySupport f) : W := ⟨i, Submodule.subset_span i.property⟩
  let v (p : EndpointEnergySupport f × Fin n) : ℚ := B (x p.1) p.2
  obtain ⟨k,hk,z,hz⟩ := endpoint_clear_rational_denominators v
  let E₀ : (Fin n → ℚ) →ₗ[ℚ] ℝ := W.subtype.comp B.symm.toLinearMap
  let E : (Fin n → ℚ) →ₗ[ℚ] ℝ := k⁻¹ • E₀
  have hE₀ : Function.Injective E₀ := W.subtype_injective.comp B.symm.injective
  have hE : Function.Injective E := by
    intro u v h
    refine hE₀ ?_
    change k⁻¹ • E₀ u = k⁻¹ • E₀ v at h
    have H := congrArg (fun x : ℝ => k • x) h
    simpa only [smul_smul,mul_inv_cancel₀ hk,one_smul] using H
  refine ⟨n,E,hE,fun i j => z (i,j),fun i => ?_⟩
  have H : (fun j => (z (i,j) : ℚ)) = k • B (x i) := funext (fun j => congrFun hz (i,j))
  rw [H]
  change k⁻¹ • E₀ (k • B (x i)) = _
  rw [map_smul,smul_smul,inv_mul_cancel₀ hk,one_smul]
  change (↑(B.symm (B (x i))) : ℝ)=_
  rw [B.symm_apply_apply]

theorem endpointNewton_iff_multiplier_presentation (f : EnergyTable) (hf : f ≠ 0)
    {n : ℕ} (E : (Fin n → ℚ) →ₗ[ℚ] ℝ) (hE : Function.Injective E)
    (a : EndpointEnergySupport f → Fin n → ℤ)
    (ha : ∀ i, E (fun j => a i j) = i.val) :
    EndpointFacePositive a (fun i => f.coeff i.val) ↔
      ∃ A : RationalEnergyTable, A ≠ 0 ∧ (∀ z, ∃ b : ℕ, A.coeff z = b) ∧
        Nonneg (f * rationalCastTable A) := by
  classical
  constructor
  · intro H
    have hS : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun e => hf (AddMonoidAlgebra.ext e))
    let : Nonempty (EndpointEnergySupport f) := ⟨⟨hS.choose,hS.choose_spec⟩⟩
    obtain ⟨A,hA,hI,hF⟩ := endpoint_face_positive_implies_multiplier_of_polya a
      (fun i => f.coeff i.val) E H (polya_nonnegative_coefficients (I := EndpointEnergySupport f))
    have hsum : ∑ i : EndpointEnergySupport f, AddMonoidAlgebra.single (E (fun j => a i j))
        (f.coeff i.val) = f := by
      simp only [ha]
      rw [← Finset.sum_subtype f.coeff.support (fun i => Iff.rfl)
        (fun i => AddMonoidAlgebra.single i (f.coeff i))]
      exact AddMonoidAlgebra.sum_coeff_single _
    rw [hsum] at hF
    exact ⟨A,hA,hI,hF⟩
  · rintro ⟨A,hA,hI,hF⟩ L hL hL₀ x hx
    let c := L (Pi.single 0 1)
    let u (j : Fin n) := - L (Pi.single j.succ 1)
    have H (i : EndpointEnergySupport f) :
        L (fun d => endpointHomog (a i) d) = c - ∑ j, (a i j : ℝ)*u j := by
      let v (d : Fin (n+1)) : ℝ := endpointHomog (a i) d
      have hv : (∑ d, v d • Pi.single d (1 : ℝ)) = v := by
        ext d
        simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
      change L v = _
      conv_lhs => rw [← hv]
      rw [map_sum,Fin.sum_univ_succ]
      simp [v,endpointHomog,map_smul,c,u,Finset.sum_neg_distrib,mul_neg]
    let A₀ (z : ℝ) : Fin n → ℤ := if hz : z ∈ f.coeff.support then a ⟨z,hz⟩ else 0
    have HA₀ (z : ℝ) (hz : z ∈ f.coeff.support) : A₀ z = a ⟨z,hz⟩ := by dsimp only [A₀]; rw [dite_eq_left hz]
    have hG : rationalCastTable A ≠ 0 := by
      intro h
      apply hA
      apply AddMonoidAlgebra.ext
      ext z
      have H' := congrArg (fun t : EnergyTable => t.coeff z) h
      have Hq : (A.coeff z : ℝ)=0 := by simpa using H'
      exact_mod_cast Hq
    have hG' : Nonneg (rationalCastTable A) := fun z => by
      obtain ⟨b,hb⟩ := hI z
      simp [hb]
    have Lb (z : ℝ) (hz : z ∈ f.coeff.support) :
        ∑ j, (A₀ z j : ℝ) * u j ≤ c := by
      rw [HA₀ z hz]
      exact sub_nonneg.mp ((H ⟨z,hz⟩) ▸ hL ⟨z,hz⟩)
    have L₀ : ∃ z ∈ f.coeff.support, ∑ j, (A₀ z j : ℝ) * u j = c := by
      obtain ⟨⟨z,hz⟩,h⟩ := hL₀
      refine ⟨z,hz,?_⟩
      rw [HA₀ z hz]
      exact (sub_eq_zero.mp ((H ⟨z,hz⟩) ▸ h)).symm
    have K := endpoint_lattice_face_pos_of_multiplier E hE A₀ f (rationalCastTable A)
      (fun z hz => by rw [HA₀ z hz]; exact ha ⟨z,hz⟩) hG hG' hF u c Lb L₀ x hx
    rw [Finset.sum_filter] at K ⊢
    rw [Finset.sum_subtype f.coeff.support (fun i => Iff.rfl)] at K
    convert K using 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi₀ : A₀ i.val = a i := HA₀ i.val i.property
    rw [hi₀,H]
    simp only [sub_eq_zero,eq_comm (a := c)]

/-- Exact Newton-face test for a signed real energy table. A lattice
presentation always exists; the equivalence above also holds for each choice. -/
theorem endpointNewton_iff_integral_multiplier (f : EnergyTable) :
    (f=0 ∨ ∃ n : ℕ, ∃ E : (Fin n → ℚ) →ₗ[ℚ] ℝ, Function.Injective E ∧
      ∃ a : EndpointEnergySupport f → Fin n → ℤ,
        (∀ i, E (fun j => a i j) = i.val) ∧ EndpointFacePositive a (fun i => f.coeff i.val)) ↔
    ∃ A : RationalEnergyTable, A ≠ 0 ∧ (∀ z, ∃ b : ℕ, A.coeff z = b) ∧
      Nonneg (f * rationalCastTable A) := by
  classical
  by_cases hf : f=0
  · subst f
    refine iff_of_true (Or.inl rfl) ⟨1,one_ne_zero,fun z => ?_,?_⟩
    · change ∃ b : ℕ, (Finsupp.single (0:ℝ) (1:ℚ)) z = b
      by_cases hz : z=0
      · exact ⟨1,by simp [hz]⟩
      · exact ⟨0,by simp [Ne.symm hz]⟩
    · intro z
      simp
  · rw [or_iff_right hf]
    refine ⟨?_,?_⟩
    · rintro ⟨n,E,hE,a,ha,h⟩
      exact (endpointNewton_iff_multiplier_presentation f hf E hE a ha).mp h
    · intro h
      obtain ⟨n,E,hE,a,ha⟩ := endpoint_has_lattice_presentation f
      exact ⟨n,E,hE,a,ha,(endpointNewton_iff_multiplier_presentation f hf E hE a ha).mpr h⟩

#print axioms endpointNewton_iff_integral_multiplier
end Vienna46
