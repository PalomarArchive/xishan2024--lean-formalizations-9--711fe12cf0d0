module
public import Vienna46.SectorAssembly

@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace

/-- A table that counts an energy eigenbasis, including multiplicities. -/
noncomputable def eigenbasisTable {I : Type*} [Fintype I] (e : I → ℝ) :
    EnergyTable := ∑ i, AddMonoidAlgebra.single (e i) 1

theorem eigenbasisTable_apply {I : Type*} [Fintype I] (e : I → ℝ) (z : ℝ) :
    (eigenbasisTable e).coeff z = (by classical exact (Fintype.card {i // e i = z} : ℝ)) := by
  classical
  rw [eigenbasisTable, AddMonoidAlgebra.coeff_sum]
  rw [← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun i => e i = z) (F := inferInstance) _ (fun i => by simp)]
  simp

theorem eigenbasisTable_prod {I J : Type*} [Fintype I] [Fintype J]
    (e : I → ℝ) (a : J → ℝ) :
    eigenbasisTable (fun x : I × J => e x.1 + a x.2) =
      eigenbasisTable e * eigenbasisTable a := by
  classical
  unfold eigenbasisTable
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  simp only [AddMonoidAlgebra.single_mul_single, one_mul]

variable {ι κ η ε D : Type} [Fintype ι] [Fintype ε] [Fintype D]

noncomputable def jointEnvDim (a : ε → ℝ) (b : D → ℝ) (z : ℝ) : ℕ := by
  classical
  exact Fintype.card {x : ε × D // a x.1 + b x.2 = z}

theorem jointEnvDim_eq_convolution (a : ε → ℝ) (b : D → ℝ) (z : ℝ) :
    (jointEnvDim a b z : ℝ) = (eigenbasisTable a * eigenbasisTable b).coeff z := by
  classical
  rw [← eigenbasisTable_prod, eigenbasisTable_apply]
  rfl

/-- A physical total-energy sector, before reindexing to the manuscript's
output coordinates indexed by system label and environment multiplicity. -/
abbrev PhysicalIndex (e : ι → ℝ) (a : ε → ℝ) (b : D → ℝ) (g : ℝ) :=
  {x : ι × ε × D // e x.1 + a x.2.1 + b x.2.2 = g}

noncomputable def physicalIndexEquiv (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (g : ℝ) :
    PhysicalIndex d.systemEnergy a b g ≃ SectorIndex d (jointEnvDim a b) g := by
  classical
  let e₁ : PhysicalIndex d.systemEnergy a b g ≃
      Σ j : ι, {x : ε × D // a x.1 + b x.2 = g - d.systemEnergy j} :=
    { toFun := fun x => ⟨x.val.1, x.val.2, by
        rw [eq_sub_iff_add_eq]
        calc
          a x.val.2.1 + b x.val.2.2 + d.systemEnergy x.val.1 =
              d.systemEnergy x.val.1 + a x.val.2.1 + b x.val.2.2 := by ring
          _ = g := x.property⟩
      invFun := fun x => ⟨(x.1, x.2.val), by
        change d.systemEnergy x.1 + a x.2.val.1 + b x.2.val.2 = g
        have hx := x.2.property
        linarith⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e₁.trans (Equiv.sigmaCongrRight fun j => Fintype.equivFin _)


/-- Project the occupied input eigenvector onto the physical total-energy
basis and then express it in output sector coordinates. -/
noncomputable def physicalProjectedInput (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (g : ℝ) (r : Branch ι κ η) : SectorSpace d (jointEnvDim a b) g := by
  classical
  exact WithLp.toLp 2 fun k =>
    let x := (physicalIndexEquiv d a b g).symm k
    if x.val.1 = r.1 ∧ x.val.2.2 = occ r.2.2 then u r.2.1 x.val.2.1 else 0

theorem physicalProjectedInput_inner (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (g : ℝ) (r r' : Branch ι κ η) :
    ⟪physicalProjectedInput d a b occ u g r', physicalProjectedInput d a b occ u g r⟫_ℂ =
      projectedInputGram d g r r' := by
  classical
  let f : ι × ε × D → ℂ := fun x =>
    (if x.1 = r.1 ∧ x.2.2 = occ r.2.2 then u r.2.1 x.2.1 else 0) *
      star (if x.1 = r'.1 ∧ x.2.2 = occ r'.2.2 then u r'.2.1 x.2.1 else 0)
  have hf :
      ⟪physicalProjectedInput d a b occ u g r', physicalProjectedInput d a b occ u g r⟫_ℂ =
      ∑ k : PhysicalIndex d.systemEnergy a b g, f k.val := by
    rw [PiLp.inner_apply]
    change (∑ k, f ((physicalIndexEquiv d a b g).symm k).val) = _
    exact Equiv.sum_comp (physicalIndexEquiv d a b g).symm (fun k => f k.val)
  rw [hf, ← Finset.sum_subtype (p := fun x : ι × ε × D =>
    d.systemEnergy x.1 + a x.2.1 + b x.2.2 = g) (F := inferInstance) (Finset.univ.filter (fun x : ι × ε × D =>
        d.systemEnergy x.1 + a x.2.1 + b x.2.2 = g)) (by simp) f,
    Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ i, ∑ q, ∑ j, if d.systemEnergy i + a q + b j = g then f (i,q,j) else 0) = _
  rw [projectedInputGram, hclock]
  have hsum0 (hzero : ∀ (i : ι) (q : ε) (j : D), f (i,q,j) = 0) :
      (∑ i, ∑ q, ∑ j, if d.systemEnergy i + a q + b j = g then f (i,q,j) else 0) = 0 :=
    by simp [hzero]
  by_cases hi : r.1 = r'.1
  · by_cases hh : r.2.2 = r'.2.2
    · have hval (i : ι) (q : ε) (j : D) :
          (if d.systemEnergy i + a q + b j = g then f (i,q,j) else 0) =
          if i = r'.1 then
            if j = occ r'.2.2 then
              if d.systemEnergy r'.1 + a q + b (occ r'.2.2) = g then
                u r.2.1 q * star (u r'.2.1 q) else 0
            else 0
          else 0 := by
        by_cases h₁ : i = r'.1 <;> by_cases h₂ : j = occ r'.2.2 <;>
          simp [f, hi, hh, h₁, h₂]
      simp_rw [hval]
      simp [hi, hh, spectralOverlap, hocc, Finset.sum_ite]
      have hz (q : ε) : d.systemEnergy r'.1 + a q + d.auxiliaryEnergy r'.2.2 = g ↔
          a q = g - d.systemEnergy r'.1 - d.auxiliaryEnergy r'.2.2 := by
        constructor <;> intro h <;> linarith
      simp_rw [hz]
    · have he : occ r'.2.2 ≠ occ r.2.2 := fun h => hh (occ.injective h.symm)
      rw [ite_eq_right (fun h => hh h.2)]
      apply hsum0
      intro i q j
      by_cases h : j = occ r'.2.2
      · have hn : j ≠ occ r.2.2 := h ▸ he
        simp [f, hn]
      · simp [f, h]
  · rw [ite_eq_right (fun h => hi h.1)]
    apply hsum0
    intro i q j
    by_cases h : i = r'.1
    · have hn : i ≠ r.1 := h ▸ Ne.symm hi
      simp [f, hn]
    · simp [f, h]

theorem exists_physical_sector_dynamics [Fintype η] [Fintype κ]
    (d : GramData ι κ η) (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D)
    (u : κ → ε → ℂ) (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (A : Amplitudes ι κ η (jointEnvDim a b))
    (hA : IsometryEquation d (amplitudeGram A)) :
    ∃ U : ∀ g, SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ]
          SectorSpace d (jointEnvDim a b) g,
      ∀ g r, U g (physicalProjectedInput d a b occ u g r) =
        assembleOutput d (jointEnvDim a b) A g r := by
  choose U hU using fun g => assembleOutput_unitary d (jointEnvDim a b) A g
    (physicalProjectedInput d a b occ u g)
    (physicalProjectedInput_inner d a b occ u hclock hocc g) hA
  exact ⟨U, hU⟩

#print axioms Vienna46.physicalProjectedInput_inner
#print axioms Vienna46.exists_physical_sector_dynamics
#print axioms Vienna46.jointEnvDim_eq_convolution
#print axioms Vienna46.physicalIndexEquiv
end Vienna46

