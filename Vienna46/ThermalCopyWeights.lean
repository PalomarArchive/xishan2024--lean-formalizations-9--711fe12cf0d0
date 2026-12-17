module
public import Vienna46.LayeredChannel

@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {η L : Type} [Fintype η] [DecidableEq η] [Fintype L] [Nonempty L]

noncomputable def thermalCloneLayers (β Bβ : ℝ) (e : L → ℝ)
    (hB : 0 < Bβ) : ThermalLayers (L := L) (fun _ : η => Bβ⁻¹) Bβ⁻¹ := by
  classical
  let Z := ∑ l, Real.exp (-β * e l)
  have hZ : 0 < Z :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let p (l : L) := (Bβ * Z)⁻¹ * Real.exp (-β * e l)
  have hp : (∑ l, p l) = Bβ⁻¹ := by
    simp only [p, ← Finset.mul_sum]
    change (Bβ * Z)⁻¹ * Z = Bβ⁻¹
    field_simp [hB.ne', hZ.ne']
  exact ⟨fun _ => Finset.univ, p, fun l =>
    mul_pos (inv_pos.mpr (mul_pos hB hZ)) (Real.exp_pos _),
    hp, fun _ => by simpa only [Finset.mem_univ, ite_true] using hp⟩

theorem thermalCloneLayers_shift (β Bβ : ℝ) (e : L → ℝ)
    (hβ : β ≠ 0) (hB : 0 < Bβ) (l : L) :
    thermalLayerShift β (thermalCloneLayers (η := η) β Bβ e hB) l =
      e l + β⁻¹ * Real.log (Bβ * ∑ k, Real.exp (-β * e k)) := by
  classical
  let Z := ∑ k, Real.exp (-β * e k)
  have hZ : 0 < Z :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  change -(β⁻¹ * Real.log ((Bβ * Z)⁻¹ * Real.exp (-β * e l))) =
    e l + β⁻¹ * Real.log (Bβ * Z)
  rw [Real.log_mul (inv_ne_zero (mul_pos hB hZ).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  field_simp; ring

omit [Fintype η] [Fintype L] [Nonempty L] [DecidableEq η] in
theorem thermalWeight_boltzmann_cancel (β Bβ : ℝ) (hB : 0 < Bβ) (ξ : η → ℝ) (i : η) :
    (Real.exp (-β * ξ i) / Bβ) * Real.exp (β * ξ i) = Bβ⁻¹ := by
  rw [show -β * ξ i = -(β * ξ i) by ring, Real.exp_neg]
  field_simp [hB.ne', Real.exp_ne_zero (β * ξ i)]

#print axioms Vienna46.thermalCloneLayers_shift
end Vienna46
