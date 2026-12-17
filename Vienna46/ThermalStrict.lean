module
public import Vienna46.ThermalHost

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder InnerProductSpace
variable {ι κ η ε : Type} [Fintype ι] [Fintype κ] [Fintype η]
  [DecidableEq η] [Fintype ε]

/-- Physically realize the convolution padding, with exact Choi output
and partition charge below the prescribed dimensionless budget. -/
theorem strict_thermal_implementation (d : GramData ι κ η) (G : GramFamily ι κ η)
    (β c : ℝ) (hβ : β ≠ 0)
    (S : Finset ℝ) (hS : ∀ z ∉ S, G z = 0)
    (hG : ∀ z, (G z).PosSemidef) (hiso : IsometryEquation d G)
    (hJ : outputChoi d S G = d.choi)
    (a : ε → ℝ) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (R B H : RationalEnergyTable)
    (hR : rationalCastTable R = eigenbasisTable a)
    (hB : rationalCastTable B = eigenbasisTable d.auxiliaryEnergy)
    (hH : ∀ z, ((G z).rank : ℝ) = (rationalCastTable H).coeff z)
    (hRp : 0 < partition β (rationalCastTable R))
    (hBp : 0 < partition β (rationalCastTable B))
    (hweight : d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy)
    (hc : max 1 (partition β (rationalCastTable H) /
      (partition β (rationalCastTable R) * partition β (rationalCastTable B))) < c) :
    ∃ (η' D : Type) (_ : Fintype η') (_ : Fintype D)
      (d' : GramData ι κ η') (b : D → ℝ) (occ : η' ↪ D),
      (∀ h, b (occ h) = d'.auxiliaryEnergy h) ∧
      d'.choi = d.choi ∧ d'.systemEnergy = d.systemEnergy ∧
      d'.clockOverlap = d.clockOverlap ∧ d'.clockWeight = d.clockWeight ∧
      partition β (eigenbasisTable d'.auxiliaryEnergy) = 1 ∧
      d'.auxiliaryWeight = gibbsPopulation β d'.auxiliaryEnergy ∧
      partition β (eigenbasisTable b) < c ∧
      ∃ U : PhysicalJoint d' a b ≃ₗ[ℂ] PhysicalJoint d' a b,
        (∀ x, U (fun g : (physicalTotalSupport d' a b : Set ℝ) => (g.val : ℂ) • x g) =
          fun g : (physicalTotalSupport d' a b : Set ℝ) => (g.val : ℂ) • U x g) ∧
        (∀ x y : PhysicalJoint d' a b,
          (∑ g : (physicalTotalSupport d' a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
          ∑ g : (physicalTotalSupport d' a b : Set ℝ), ⟪x g, y g⟫_ℂ) ∧
        physicalReducedChoi d' a b (readGlobalOutput d' a b occ u U.toLinearMap) =
          d.choi := by
  classical
  let b0 := partition β (rationalCastTable B)
  let r0 := partition β (rationalCastTable R)
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hc
  have hsmall := (div_lt_iff₀ (mul_pos hRp hBp)).mp
    ((le_max_right (1:ℝ) _).trans_lt hs)
  obtain ⟨Q,D,hQ,hD,hBQp,hBQ,hHD,hcost⟩ :=
    strict_budget_integer_tables β c s R B H
      (fun z => by rw [hR,eigenbasisTable_apply]; positivity)
      (fun z => by rw [hB,eigenbasisTable_apply]; positivity)
      (fun z => by rw [← hH]; positivity)
      hRp hBp ((le_max_left (1:ℝ) _).trans_lt hs) hs' hsmall
  have hqp : 0 < partition β (rationalCastTable Q) := by
    rw [map_mul, map_mul] at hBQp
    exact pos_of_mul_pos_right hBQp hBp.le
  let lE := integralLabelEnergy (D := Q)
  have hLT : eigenbasisTable lE = rationalCastTable Q := eigenbasisTable_integralLabels Q hQ
  have : Nonempty (IntegralEigenlabels Q) := by
    by_contra hn
    have : IsEmpty (IntegralEigenlabels Q) := not_nonempty_iff.mp hn
    have hz := partition_eigenbasisTable β lE
    rw [hLT, Fintype.sum_empty] at hz
    exact hqp.ne' hz
  let w : η → ℝ := fun h => d.auxiliaryWeight h * Real.exp (β*d.auxiliaryEnergy h)
  have hw : w = fun _ => b0⁻¹ := by
    funext h
    dsimp [w,b0]
    rw [hweight,gibbsPopulation, hB]
    exact thermalWeight_boltzmann_cancel β _ (by simpa only [hB] using hBp) d.auxiliaryEnergy h
  let C : ThermalLayers (L := IntegralEigenlabels Q) w b0⁻¹ :=
    (hw.symm ▸ thermalCloneLayers (η := η) β b0 lE hBp)
  let δ := β⁻¹ * Real.log (b0 * ∑ l, Real.exp (-β*lE l))
  have hshift : thermalLayerShift β C = fun l => lE l + δ := by
    funext l
    dsimp [C]
    rw [show (hw.symm ▸ thermalCloneLayers (η := η) β b0 lE hBp :
        ThermalLayers (L := IntegralEigenlabels Q) w b0⁻¹) = C from rfl]
    have H' (w' : η → ℝ) (he : (fun _ : η => b0⁻¹) = w') :
        thermalLayerShift β (he ▸ thermalCloneLayers (η := η) β b0 lE hBp :
          ThermalLayers (L := IntegralEigenlabels Q) w' b0⁻¹) l =
          lE l + δ := by
      cases he
      exact thermalCloneLayers_shift β b0 lE hβ hBp l
    exact H' w hw.symm
  let Dt := D * AddMonoidAlgebra.single δ (1 : ℚ)
  have hDt (z : ℝ) : ∃ k : ℕ, Dt.coeff z = k := by
    dsimp [Dt]
    rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
    exact hD (z + -δ)
  let Eδ : EnergyTable := AddMonoidAlgebra.single δ 1
  have hDtCast : rationalCastTable Dt = rationalCastTable D * Eδ := by simp [Dt,Eδ]
  have hShiftTable : eigenbasisTable (thermalLayerShift β C) =
      rationalCastTable Q * Eδ := by
    rw [hshift, eigenbasisTable_translate, hLT]
  have hOccTable : eigenbasisTable (refinedEnergy β d.auxiliaryEnergy C) =
      rationalCastTable (B*Q) * Eδ := by
    have HH (w' : η → ℝ) (he : (fun _ : η => b0⁻¹) = w') :
        let C' : ThermalLayers (L := IntegralEigenlabels Q) w' b0⁻¹ :=
          he ▸ thermalCloneLayers (η := η) β b0 lE hBp
        eigenbasisTable (refinedEnergy β d.auxiliaryEnergy C') =
          eigenbasisTable d.auxiliaryEnergy * eigenbasisTable (thermalLayerShift β C') := by
      cases he
      exact clonedOccupied_table β b0 lE hBp d.auxiliaryEnergy
    rw [HH w hw.symm, hShiftTable, ← hB, map_mul, mul_assoc]
  have hOcc (z : ℝ) : (eigenbasisTable (refinedEnergy β d.auxiliaryEnergy C)).coeff z ≤
      (rationalCastTable Dt).coeff z := by
    rw [hOccTable, hDtCast]
    simpa [Eδ] using hBQ (z + -δ)
  have hRank (z : ℝ) : ((layeredGram G β C z).rank : ℝ) ≤
      (eigenbasisTable a * rationalCastTable Dt).coeff z := by
    apply (layeredGram_rank_le_table G β C hG (rationalCastTable H) hH z).trans
    rw [hShiftTable, hDtCast, ← hR, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    simpa [Eδ] using hHD (z + -δ)
  obtain ⟨occ,ho,GP⟩ := layeredPhysical_host d G β hβ b0⁻¹ C S hS hG hiso hJ a Dt hDt hOcc hRank
  have : Nonempty η := by
    by_contra hn
    have : IsEmpty η := not_nonempty_iff.mp hn
    have hz := partition_eigenbasisTable β d.auxiliaryEnergy
    rw [← hB, Fintype.sum_empty] at hz
    exact hBp.ne' hz
  have hnorm := refined_partition_is_one β hβ d.auxiliaryEnergy d.auxiliaryWeight b0⁻¹ C
    (by rw [hweight]; exact gibbsPopulation_normalized _ _)
  have hcharge : partition β (rationalCastTable Dt) < c := by
    have hcost' := (div_lt_iff₀ hBQp).mp hcost
    rw [hOccTable,map_mul] at hnorm
    rw [hDtCast,map_mul]
    have he : 0 < partition β Eδ := by simp only [Eδ,partition_single,one_mul]; exact Real.exp_pos _
    calc
      _ < (c * partition β (rationalCastTable (B*Q))) * partition β Eδ :=
        mul_lt_mul_of_pos_right hcost' he
      _ = c := by rw [mul_assoc,hnorm,mul_one]
  let d' := layeredData d β C
  let b := integralLabelEnergy (D := Dt)
  refine ⟨RefinedOccupied C, IntegralEigenlabels Dt, inferInstance,inferInstance,d',b,occ,ho,rfl,rfl,rfl,rfl,hnorm,?_,?_,?_⟩
  · funext h
    simp [d',layeredData,gibbsPopulation,hnorm]
  · rw [eigenbasisTable_integralLabels Dt hDt]
    exact hcharge
  · exact (global_dynamics_iff_gram d' a b occ u hclock ho).mpr GP

#print axioms Vienna46.strict_thermal_implementation
end Vienna46
