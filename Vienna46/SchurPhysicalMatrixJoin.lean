module
public import Vienna46.SchurNoClockGram
public import Vienna46.SchurControlledWork
@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace Matrix

/-- Column completion preserving the manuscript Choi convention:
the matrix columns are conjugates of the environmental amplitudes. -/
theorem schur_extend_conjugate_columns {H D : Type*} [Fintype H] [Fintype D]
    [DecidableEq D] (e : H ↪ D) (A : H → D → ℂ)
    (hA : ∀ x y, (∑ k, A x k * star (A y k)) = if e x = e y then 1 else 0) :
    ∃ U : Matrix D D ℂ, star U * U = 1 ∧ ∀ h k, U k (e h) = star (A h k) := by
  let b := EuclideanSpace.basisFun D ℂ
  let v (h : H) : EuclideanSpace ℂ D := WithLp.toLp 2 (fun k => star (A h k))
  have hv (x y : H) : ⟪b (e x),b (e y)⟫_ℂ = ⟪v x,v y⟫_ℂ := by
    rw [b.inner_eq_ite, PiLp.inner_apply]
    simpa only [v, RCLike.inner_apply, WithLp.ofLp_toLp, ← Complex.star_def, star_star, mul_comm] using (hA x y).symm
  obtain ⟨V,hV⟩ := exists_unitary_of_gram_eq _ _ hv
  let U : Matrix D D ℂ := fun k h => (V (b h)).ofLp k
  refine ⟨U,?_,?_⟩
  · ext x y
    have h := V.inner_map_map (b x) (b y)
    rw [b.inner_eq_ite, PiLp.inner_apply] at h
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    change (∑ k, star ((V (b x)).ofLp k) * (V (b y)).ofLp k) = _
    simpa only [RCLike.inner_apply, ← Complex.star_def, mul_comm] using h
  · intro h k
    exact congrArg (fun w : EuclideanSpace ℂ D => w.ofLp k) (hV h)

variable {I D H : Type} [Fintype I] [Fintype D] [Fintype H]
local notation "Dim" => jointEnvDim (fun _ : Unit => 0)

/-- The physical product eigenbasis enumerates the no-clock environment
slots by their actual energy, not an arbitrary block partition. -/
theorem schur_no_clock_env_energy (b : D → ℝ) (x : Unit × D) :
    ((physicalEnvEquiv (fun _ : Unit => 0) b x).1 : ℝ) = b x.2 := by
  change 0 + b x.2 = b x.2
  exact zero_add _

omit [Fintype H] in
theorem schur_no_clock_slot_injective (b : D → ℝ) (occ : H ↪ D) (z : ℝ) :
    Function.Injective (fun h : {h : H // b (occ h) = z} =>
      let v := physicalEnvEquiv (fun _ : Unit => 0) b ((),occ h.val)
      Fin.cast (congrArg (Dim b) ((schur_no_clock_env_energy b ((),occ h.val)).trans h.property)) v.2) := by
  classical
  intro x y
  let v := physicalEnvEquiv (fun _ : Unit => 0) b ((),occ x.val)
  let w := physicalEnvEquiv (fun _ : Unit => 0) b ((),occ y.val)
  have hv : ↑v.1 = z := (schur_no_clock_env_energy b _).trans x.property
  have hw : ↑w.1 = z := (schur_no_clock_env_energy b _).trans y.property
  change Fin.cast (congrArg (Dim b) hv) v.2 = Fin.cast (congrArg (Dim b) hw) w.2 → _
  intro h
  have hm : v.1 = w.1 := Subtype.ext (hv.trans hw.symm)
  have he : v = w := by
    obtain ⟨v₁,v₂⟩ := v
    obtain ⟨w₁,w₂⟩ := w
    dsimp at hv hw h hm
    subst w₁
    exact congrArg (fun k => (⟨v₁,k⟩ : Σ t : (physicalEnvSupport (fun _ : Unit => 0) b : Set ℝ),
      Fin (Dim b t.val))) ((Fin.cast_inj _).mp h)
  have hb := (physicalEnvEquiv (fun _ : Unit => 0) b).injective he
  exact Subtype.ext (occ.injective (congrArg Prod.snd hb))

omit [Fintype I] in
/-- Off-diagonal no-clock Choi entries rewritten as an exact sum of
the occupied environmental amplitudes in their corresponding energy slots. -/
theorem schur_no_clock_choi_slot_sum
    (d : GramData I Unit H) (b : D → ℝ) (occ : H ↪ D)
    (ho : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (A : Amplitudes I Unit H (Dim b))
    (hs : ∀ z i j h k, z ≠ d.auxiliaryEnergy h → A z ((i,(),h),j) k = 0)
    (hc : physicalReducedChoi d (fun _ : Unit => 0) b A = d.choi)
    (hw : d.clockWeight () = 1) (i j : I) :
    d.choi (i,i) (j,j) =
      ∑ h, (d.auxiliaryWeight h : ℂ) * ∑ k : Fin (Dim b (b (occ h))),
        A (b (occ h)) ((i,(),h),i) k * star (A (b (occ h)) ((j,(),h),j) k) := by
  classical
  rw [← hc, physicalReducedChoi_eq_outputChoi]
  change (∑ z ∈ physicalEnvSupport (fun _ : Unit => 0) b, ∑ l : Unit, ∑ h,
    ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
      amplitudeGram A z ((i,l,h),i) ((j,l,h),j)) = _
  simp only [Fintype.sum_unique, hw, one_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single (b (occ h))]
  · rw [amplitudeGram_apply]
  · intro z _ hz
    simp [amplitudeGram_apply, hs z i i h _ (by simpa [← ho] using hz)]
  · intro hn
    exfalso
    apply hn
    simp only [physicalEnvSupport, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨((),occ h), by simp⟩

omit [Fintype H] in
theorem schur_no_clock_amplitude_energy
    (d : GramData I Unit H) (b : D → ℝ) (occ : H ↪ D)
    (hclock : d.clockOverlap = spectralOverlap (fun _ : Unit => 0) (fun _ _ => 1))
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (A : Amplitudes I Unit H (Dim b))
    (hoff : ∀ (z : ℝ) (i j : I) (h : H) (k : Fin (Dim b z)),
      j ≠ i → A z ((i,(),h),j) k = 0)
    (U : ∀ g, SectorSpace d (Dim b) g ≃ₗᵢ[ℂ] SectorSpace d (Dim b) g)
    (hU : ∀ g r, U g (physicalProjectedInput d (fun _ : Unit => 0) b occ (fun _ _ => 1) g r) =
      assembleOutput d (Dim b) A g r)
    (z : ℝ) (i j : I) (h : H) (k : Fin (Dim b z)) (hz : z ≠ d.auxiliaryEnergy h) :
    A z ((i,(),h),j) k = 0 := by
  classical
  by_cases hij : j = i
  · subst j
    have hg := schur_sector_environment_gram d (fun _ : Unit => 0) b occ (fun _ _ => 1)
      hclock hocc A hoff U hU i (d.systemEnergy i + z) h h
    rw [add_sub_cancel_left] at hg
    have hne : ¬ 0 = z - d.auxiliaryEnergy h := fun H => hz (sub_eq_zero.mp H.symm)
    simp [projectedInputGram, hclock,spectralOverlap,hne] at hg
    have hg' : (∑ k, Complex.normSq (A z ((i,(),h),i) k)) = 0 := by
      have h := congrArg Complex.re hg
      simpa [amplitudeGram_apply, Complex.mul_conj, ← Complex.ofReal_sum] using h
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Complex.normSq_nonneg (A z ((i,(),h),i) k))).mp hg' k (Finset.mem_univ _))
  · exact hoff z i j h k hij

omit [Fintype I] in
theorem schur_no_clock_matrices
    (b : D → ℝ) (occ : H ↪ D)
    (A : Amplitudes I Unit H (Dim b))
    (hG : ∀ z i h h', b (occ h) = z →
      amplitudeGram A z ((i,(),h),i) ((i,(),h'),i) =
        (by classical exact if h = h' then 1 else 0)) :
    ∃ V : ∀ z, I → Matrix (Fin (Dim b z)) (Fin (Dim b z)) ℂ,
      (∀ z i, star (V z i) * V z i = 1) ∧
      ∀ h i k, V (b (occ h)) i k
        ((physicalEnvEquiv (fun _ : Unit => 0) b ((),occ h)).2.cast
          (congrArg (Dim b) (schur_no_clock_env_energy b ((),occ h)))) =
        star (A (b (occ h)) ((i,(),h),i) k) := by
  classical
  let e (z : ℝ) : {h : H // b (occ h) = z} ↪ Fin (Dim b z) :=
    ⟨fun h => let v := physicalEnvEquiv (fun _ : Unit => 0) b ((),occ h.val)
              Fin.cast (congrArg (Dim b) ((schur_no_clock_env_energy b _).trans h.property)) v.2,
      schur_no_clock_slot_injective b occ z⟩
  have hv (z : ℝ) (i : I) := schur_extend_conjugate_columns (e z)
    (fun h k => A z ((i,(),h.val),i) k) (fun x y => by
      have he : (e z x = e z y) ↔ x.val = y.val := (e z).injective.eq_iff.trans Subtype.ext_iff
      simpa only [amplitudeGram_apply, he] using hG z i x.val y.val x.property)
  choose V hV using hv
  refine ⟨V,fun z i => (hV z i).1,fun h i k => ?_⟩
  exact (hV (b (occ h)) i).2 ⟨h,rfl⟩ k

#print axioms Vienna46.schur_no_clock_matrices
#print axioms Vienna46.schur_no_clock_amplitude_energy
#print axioms Vienna46.schur_no_clock_choi_slot_sum
#print axioms Vienna46.schur_extend_conjugate_columns
#print axioms Vienna46.schur_no_clock_slot_injective
end Vienna46

