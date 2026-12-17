module
public import Vienna46.EnergyTables

@[expose] public section
namespace Vienna46
open scoped BigOperators
noncomputable def endpointFacePart (w : ℝ →+ ℝ) (b : ℝ) (f : EnergyTable) : EnergyTable :=
  AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun z => w z=b))

@[simp] theorem endpointFacePart_coeff (w : ℝ →+ ℝ) (b : ℝ) (f : EnergyTable) (z : ℝ) :
    (endpointFacePart w b f).coeff z = if w z=b then f.coeff z else 0 := by
  classical
  simp [endpointFacePart, Finsupp.filter_apply]

theorem endpointFacePart_mul (w : ℝ →+ ℝ) (b c : ℝ) (f g : EnergyTable)
    (hf : ∀ z ∈ f.coeff.support, w z ≤ b) (hg : ∀ z ∈ g.coeff.support, w z ≤ c) :
    endpointFacePart w (b+c) (f*g) = endpointFacePart w b f * endpointFacePart w c g := by
  classical
  apply AddMonoidAlgebra.ext
  ext z
  rw [endpointFacePart_coeff, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, endpointFacePart, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.support_filter, Finset.sum_filter, Finsupp.filter_apply]
  by_cases hz : w z = b+c
  · rw [ite_eq_left hz]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hb : w i=b
    · rw [ite_eq_left hb]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : i+j=z
      · have hh := congrArg w h
        rw [map_add, hz, hb] at hh
        have hc : w j=c := by linarith
        simp [h,hc,hb]
      · simp [h]
    · rw [ite_eq_right hb]
      apply Finset.sum_eq_zero
      intro j hj
      apply ite_eq_right
      intro h
      have hh := congrArg w h
      rw [map_add,hz] at hh
      have H₁ := hf i hi
      have H₂ := hg j hj
      exact hb (by linarith)
  · rw [ite_eq_right hz]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    split_ifs with hb
    · apply Finset.sum_eq_zero
      intro j hj
      by_cases hc : w j=c
      · have h : i+j≠z := fun H => hz (by rw [← H,map_add,hb,hc])
        simp [hc,h]
      · simp [hc]
    · rfl

theorem endpointFacePart_nonzero (w : ℝ →+ ℝ) (b : ℝ) (f : EnergyTable)
    (hex : ∃ z ∈ f.coeff.support, w z=b) : endpointFacePart w b f ≠ 0 := by
  rintro h
  obtain ⟨z,hz,hb⟩ := hex
  have H := congrArg (fun t : EnergyTable => t.coeff z) h
  have H' : f.coeff z=0 := by simpa [hb] using H
  exact (Finsupp.mem_support_iff.mp hz) H'

theorem endpointFacePart_exists (w : ℝ →+ ℝ) (f : EnergyTable) (h : f≠0) :
    ∃ b : ℝ, (∃ z ∈ f.coeff.support, w z=b) ∧
      (∀ z ∈ f.coeff.support, w z ≤ b) := by
  classical
  have H : (f.coeff.support.image w).Nonempty :=
    (Finsupp.support_nonempty_iff.mpr (fun hz => h (AddMonoidAlgebra.ext hz))).image _
  exact ⟨_, Finset.mem_image.mp (Finset.max'_mem _ H),
    fun z hz => Finset.le_max' _ _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)⟩

noncomputable def endpointCharEval (χ : Multiplicative ℝ →* ℝ) : EnergyTable →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℝ χ

theorem endpointCharEval_pos (χ : Multiplicative ℝ →* ℝ)
    (hχ : ∀ x, 0 < χ x) (f : EnergyTable) (hne : f ≠ 0)
    (hf : ∀ z, 0≤f.coeff z) : 0 < endpointCharEval χ f := by
  rw [endpointCharEval, AddMonoidAlgebra.lift_apply]
  apply Finset.sum_pos'
  · intro z hz
    exact mul_nonneg (hf z) (hχ _).le
  · obtain ⟨z,hz⟩ := Finsupp.support_nonempty_iff.mpr
        (fun H => hne (AddMonoidAlgebra.ext H))
    exact ⟨z,hz,mul_pos (lt_of_le_of_ne (hf z) (Finsupp.mem_support_iff.mp hz).symm)
      (hχ _)⟩

theorem endpointFace_strict_pos_of_multiplier
    (w : ℝ →+ ℝ) (b : ℝ) (f g : EnergyTable) (hg : g ≠ 0)
    (hf : ∀ z ∈ f.coeff.support, w z ≤ b) (hfb : ∃ z ∈ f.coeff.support, w z=b)
    (hgpos : ∀ z, 0≤g.coeff z) (hfg : ∀ z, 0≤(f*g).coeff z)
    (χ : Multiplicative ℝ →* ℝ) (hχ : ∀ x, 0 < χ x) :
    0 < endpointCharEval χ (endpointFacePart w b f) := by
  obtain ⟨c,hgc,hgc'⟩ := endpointFacePart_exists w g hg
  have hm := endpointFacePart_mul w b c f g hf hgc'
  have H : endpointFacePart w (b+c) (f*g) ≠ 0 := by
    rw [hm]
    exact mul_ne_zero (endpointFacePart_nonzero w b f hfb)
      (endpointFacePart_nonzero w c g hgc)
  have Hpos := endpointCharEval_pos χ hχ _ H (fun z => by
    rw [endpointFacePart_coeff]
    split_ifs <;> simp [hfg])
  rw [hm, map_mul] at Hpos
  have Gpos := endpointCharEval_pos χ hχ _ (endpointFacePart_nonzero w c g hgc) (fun z => by
    rw [endpointFacePart_coeff]
    split_ifs <;> simp [hgpos])
  exact pos_of_mul_pos_left Hpos Gpos.le

#print axioms endpointFace_strict_pos_of_multiplier
end Vienna46