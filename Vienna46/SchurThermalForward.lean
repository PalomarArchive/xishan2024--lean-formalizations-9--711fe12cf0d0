module
public import Vienna46.SchurPhysicalWorkInfimum
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
variable {I D : Type} [Fintype I] [Fintype D] [Nonempty D]
local notation "a₀" => (fun _ : Unit => (0 : ℝ))
local notation "E" => physicalEnvEquiv a₀
local notation "Z" => physicalEnvSupport a₀
local notation "dim" => jointEnvDim a₀

noncomputable def schurPhysicalChoi (F : I × I → ℂ) : Matrix (I × I) (I × I) ℂ := by
  classical
  exact fun x y => if x.1 = x.2 ∧ y.1 = y.2 then F (x.1,y.1) else 0

noncomputable def schurThermalData (b : D → ℝ) (F : I × I → ℂ) : GramData I Unit D :=
  { systemEnergy := fun _ => 0
    auxiliaryEnergy := b
    auxiliaryWeight := gibbsPopulation 1 b
    clockWeight := fun _ => 1
    clockOverlap := spectralOverlap a₀ (fun _ _ => 1)
    choi := schurPhysicalChoi F }

noncomputable def schurThermalAmplitude (b : D → ℝ) (V : I → Matrix D D ℂ) :
    Amplitudes I Unit D (dim b) := by
  classical
  exact fun z r k => if hz : z ∈ Z b then
      if r.1.1 = r.2 then star (V r.1.1 ((E b).symm ⟨⟨z,hz⟩,k⟩).2 r.1.2.2) else 0
    else 0

omit [Fintype I] [Nonempty D] in
theorem schurThermalAmplitude_off (b : D → ℝ) (V : I → Matrix D D ℂ) {z : ℝ}
    (hz : z ∉ Z b) : schurThermalAmplitude b V z = 0 := by
  ext r k
  simp [schurThermalAmplitude,hz]

omit [Fintype I] [Nonempty D] in
theorem schurThermalAmplitude_physical (b : D → ℝ) (V : I → Matrix D D ℂ)
    (r : Branch I Unit D) (j : I) (x : Unit × D) :
    physicalAmplitude a₀ b (schurThermalAmplitude b V) r j x =
      (by classical exact if r.1 = j then star (V r.1 x.2 r.2.2) else 0) := by
  classical
  unfold physicalAmplitude schurThermalAmplitude
  change (if hz : ((E b x).1 : ℝ) ∈ Z b then
    if r.1 = j then star (V r.1 ((E b).symm ⟨⟨(E b x).1.val,hz⟩,(E b x).2⟩).2 r.2.2) else 0
    else 0) = _
  have hx : ((E b x).1 : ℝ) ∈ Z b := (E b x).1.property
  rw [dite_eq_left hx]
  have h : (⟨⟨(E b x).1.val,(E b x).1.property⟩,(E b x).2⟩ :
      Σ z : (Z b : Set ℝ),Fin (dim b z.val)) = E b x := rfl
  simp only [h,Equiv.symm_apply_apply]

omit [Fintype I] [Nonempty D] in
theorem schurThermalAmplitude_channel (b : D → ℝ) (V : I → Matrix D D ℂ)
    (F : I × I → ℂ)
    (hF : ∀ i j, F (i,j) = ∑ h, (gibbsPopulation 1 b h : ℂ) *
      ∑ k, star (V i k h) * V j k h) :
    physicalReducedChoi (schurThermalData b F) a₀ b (schurThermalAmplitude b V) = schurPhysicalChoi F := by
  classical
  ext x y
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [physicalReducedChoi, schurThermalData, traceOutputMatrixUnit,
      schurThermalAmplitude_physical, schurPhysicalChoi, hij,hkl,Fintype.sum_prod_type,hF]

omit [Fintype I] [Nonempty D] in
theorem schur_thermal_sector_sum (b : D → ℝ) (V : I → Matrix D D ℂ)
    (g : ℝ) (i k : I) (h h' : D) :
    (∑ m, schurThermalAmplitude b V g ((i,(),h),i) m *
      star (schurThermalAmplitude b V g ((k,(),h'),k) m)) =
    ∑ x, if b x = g then star (V i x h) * V k x h' else 0 := by
  classical
  by_cases hg : g ∈ Z b
  · let v (x : Σ z : (Z b : Set ℝ), Fin (dim b z.val)) : ℂ :=
      if x.1.val = g then star (V i ((E b).symm x).2 h) * V k ((E b).symm x).2 h' else 0
    have hv := Equiv.sum_comp (E b) v
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_sigma] at hv
    simp only [v, schur_no_clock_env_energy, Equiv.symm_apply_apply] at hv
    rw [hv,Finset.sum_eq_single (⟨g,hg⟩ : (Z b : Set ℝ))]
    · simp [schurThermalAmplitude,hg]
    · intro z _ hz
      have he : z.val ≠ g := fun h => hz (Subtype.ext h)
      simp [he]
    · simp
  · rw [schurThermalAmplitude_off b V hg]
    simp only [Matrix.zero_apply, star_zero, mul_zero, Finset.sum_const_zero]
    symm
    apply Finset.sum_eq_zero
    intro x _
    have hx : b x ≠ g := by
      intro hh
      exact hg (Finset.mem_image.mpr ⟨((),x),Finset.mem_univ _,by simpa using hh⟩)
    simp [hx]

variable [DecidableEq D]

omit [Nonempty D] in
theorem schur_thermal_sector_isometry (b : D → ℝ) (V : I → Matrix D D ℂ)
    (F : I × I → ℂ)
    (hV : ∀ i, star (V i) * V i = 1)
    (henergy : ∀ i x y, b x ≠ b y → V i x y = 0) :
    IsometryEquation (schurThermalData b F) (amplitudeGram (schurThermalAmplitude b V)) := by
  classical
  intro g r r'
  rcases r with ⟨i,⟨⟨⟩,h⟩⟩
  rcases r' with ⟨k,⟨⟨⟩,h'⟩⟩
  change (∑ j, amplitudeGram (schurThermalAmplitude b V) (g - 0) ((i,(),h),j) ((k,(),h'),j)) =
    projectedInputGram (schurThermalData b F) g (i,(),h) (k,(),h')
  simp only [sub_zero]
  rw [Finset.sum_eq_single i]
  · by_cases hik : i = k
    · subst k
      rw [amplitudeGram_apply,schur_thermal_sector_sum]
      by_cases hgh : b h = g
      · have hr : (∑ x, if b x = g then star (V i x h) * V i x h' else 0) =
            ∑ x, star (V i x h) * V i x h' := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : b x = g
          · simp [hx]
          · simp [hx,henergy i x h (by rwa [hgh])]
        rw [hr]
        have hu := congrFun (congrFun (hV i) h) h'
        rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply,Matrix.one_apply] at hu
        simp only [Matrix.conjTranspose_apply] at hu
        simpa [projectedInputGram,schurThermalData,spectralOverlap,hgh,Complex.star_def] using hu
      · have hr : (∑ x, if b x = g then star (V i x h) * V i x h' else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          by_cases hx : b x = g
          · simp [hx,henergy i x h (by rw [hx]; exact Ne.symm hgh)]
          · simp [hx]
        rw [hr]
        have hh : ¬ 0 = g - b h := fun he => hgh (sub_eq_zero.mp he.symm).symm
        simp [projectedInputGram,schurThermalData,spectralOverlap,hh]
    · simp [amplitudeGram_apply,schurThermalAmplitude,Ne.symm hik,projectedInputGram,hik]
  · intro j _ hji
    simp [amplitudeGram_apply,schurThermalAmplitude,Ne.symm hji]
  · simp

theorem schur_thermal_zero_work (b : D → ℝ) (V : I → Matrix D D ℂ) (F : I × I → ℂ)
    (hV : ∀ i, star (V i) * V i = 1)
    (henergy : ∀ i x y, b x ≠ b y → V i x y = 0)
    (hF : ∀ i j, F (i,j) = ∑ h, (gibbsPopulation 1 b h : ℂ) *
      ∑ k, star (V i k h) * V j k h) :
    Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) 0) := by
  classical
  let d := schurThermalData b F
  let A := schurThermalAmplitude b V
  have hc := schurThermalAmplitude_channel b V F hF
  rw [physicalReducedChoi_eq_outputChoi] at hc
  refine ⟨{ Occupied := D
            Physical := D
            data := d
            system_zero := fun _ => rfl
            clock_zero := rfl
            clock_weight := rfl
            target := rfl
            energy := b
            occ := Function.Embedding.refl D
            occupied_energy := fun _ => rfl
            occupied_pos := gibbsPopulation_pos 1 b
            occupied_sum := gibbsPopulation_normalized 1 b
            work_nonneg := le_rfl
            dominance := ?_
            certificate := {
              family := amplitudeGram A
              offSupport := ?_
              positive := amplitudeGram_posSemidef A
              rank_le := amplitudeGram_rank_le A
              isometry := schur_thermal_sector_isometry b V F hV henergy
              channel := hc } }⟩
  · intro h
    rw [show occupiedPopulation (Function.Embedding.refl D) d.auxiliaryWeight h = d.auxiliaryWeight h from
      occupiedPopulation_apply (Function.Embedding.refl D) _ h]
    simp [d,schurThermalData]
  · intro z hz
    have he := schurThermalAmplitude_off b V hz
    ext r r'
    simp [amplitudeGram_apply,A,he]

#print axioms Vienna46.schur_thermal_zero_work
#print axioms Vienna46.schur_thermal_sector_sum
#print axioms Vienna46.schurThermalAmplitude_channel
end Vienna46

