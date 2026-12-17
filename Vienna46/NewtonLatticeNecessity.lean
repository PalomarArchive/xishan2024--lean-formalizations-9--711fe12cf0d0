module
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Vienna46.NewtonLeadingForms

@[expose] public section
namespace Vienna46
open scoped BigOperators
/-- Every real log-coordinate functional on the rational span of an
integer energy basis extends to all real energies. -/
theorem endpoint_lattice_form_extend {n : ℕ}
    (E : (Fin n → ℚ) →ₗ[ℚ] ℝ) (hE : Function.Injective E) (u : Fin n → ℝ) :
    ∃ w : ℝ →ₗ[ℚ] ℝ, ∀ a, w (E a) = ∑ j, a j • u j := by
  let D : (Fin n → ℚ) →ₗ[ℚ] ℝ :=
    { toFun := fun a => ∑ j, a j • u j
      map_add' := by intro a b; simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  obtain ⟨C,hC⟩ := E.range.exists_isCompl
  let B := LinearEquiv.ofInjective E hE
  let P := E.range.projectionOnto C hC
  refine ⟨D.comp (B.symm.toLinearMap.comp P), fun a => ?_⟩
  have H : P (E a) = B a := Submodule.projectionOnto_apply_left hC (B a)
  change D (B.symm (P (E a))) = D a
  rw [H, B.symm_apply_apply]

/-- Exponentiate an additive log-functional to a strictly positive character. -/
noncomputable def endpointExpCharacter (w : ℝ →+ ℝ) : Multiplicative ℝ →* ℝ where
  toFun z := Real.exp (w (Multiplicative.toAdd z))
  map_one' := by simp
  map_mul' := by intro a b; change Real.exp (w (_+_)) = _; rw [map_add, Real.exp_add]

theorem endpoint_lattice_character_extend {n : ℕ}
    (E : (Fin n → ℚ) →ₗ[ℚ] ℝ) (hE : Function.Injective E)
    (x : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    ∃ χ : Multiplicative ℝ →* ℝ, (∀ z, 0 < χ z) ∧
      ∀ a : Fin n → ℤ, χ (Multiplicative.ofAdd (E (fun j => a j))) = ∏ j, (x j) ^ (a j) := by
  obtain ⟨w, hw⟩ := endpoint_lattice_form_extend E hE (fun j => Real.log (x j))
  refine ⟨endpointExpCharacter w.toAddMonoidHom, fun z => Real.exp_pos _, fun a => ?_⟩
  change Real.exp (w (E (fun j => a j))) = _
  rw [hw, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Rat.smul_def, Rat.cast_intCast, mul_comm, ← Real.rpow_def_of_pos (hx j), Real.rpow_intCast]
/-- Necessity for every nonempty exposed face in integer lattice coordinates
and every positive Laurent argument. The multiplier is allowed arbitrary real energies. -/
theorem endpoint_lattice_face_pos_of_multiplier {n : ℕ}
    (E : (Fin n → ℚ) →ₗ[ℚ] ℝ) (hE : Function.Injective E)
    (a : ℝ → Fin n → ℤ) (f g : EnergyTable)
    (ha : ∀ z ∈ f.coeff.support, E (fun j => a z j) = z)
    (hg : g ≠ 0) (hgpos : ∀ z, 0≤g.coeff z) (hfg : ∀ z, 0≤(f*g).coeff z)
    (u : Fin n → ℝ) (b : ℝ)
    (hf : ∀ z ∈ f.coeff.support, ∑ j, (a z j : ℝ) * u j ≤ b)
    (hfb : ∃ z ∈ f.coeff.support, ∑ j, (a z j : ℝ) * u j = b)
    (x : Fin n → ℝ) (hx : ∀ j, 0 < x j) :
    0 < ∑ z ∈ f.coeff.support.filter (fun z => ∑ j, (a z j : ℝ) * u j = b),
      f.coeff z * ∏ j, (x j) ^ (a z j) := by
  classical
  obtain ⟨w,hw⟩ := endpoint_lattice_form_extend E hE u
  obtain ⟨χ,hχ,hχa⟩ := endpoint_lattice_character_extend E hE x hx
  have Hw (z : ℝ) (hz : z ∈ f.coeff.support) :
      w z = ∑ j, (a z j : ℝ) * u j := by
    calc
      w z = w (E (fun j => a z j)) := congrArg w (ha z hz).symm
      _ = _ := by rw [hw]; simp [Rat.smul_def]
  have p := endpointFace_strict_pos_of_multiplier w.toAddMonoidHom b f g hg
    (fun z hz => (Hw z hz).symm ▸ hf z hz)
    (by obtain ⟨z,hz,h⟩ := hfb; exact ⟨z,hz,(Hw z hz).trans h⟩)
    hgpos hfg χ hχ
  rw [endpointCharEval, AddMonoidAlgebra.lift_apply] at p
  convert p using 1
  simp only [endpointFacePart, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.sum,
    Finsupp.support_filter, Finset.sum_filter, Finsupp.filter_apply]
  apply Finset.sum_congr rfl
  intro z hz
  change (if (∑ j, (a z j : ℝ) * u j) = b then _ else _) =
    (if w z=b then (if w z=b then f.coeff z else 0) * χ (Multiplicative.ofAdd z) else 0)
  rw [Hw z hz]
  split_ifs with h
  · congr 1
    exact (congrArg (fun q : ℝ => χ (Multiplicative.ofAdd q)) (ha z hz)).symm.trans
      (hχa (a z)) |>.symm
  · rfl

#print axioms endpoint_lattice_face_pos_of_multiplier
end Vienna46