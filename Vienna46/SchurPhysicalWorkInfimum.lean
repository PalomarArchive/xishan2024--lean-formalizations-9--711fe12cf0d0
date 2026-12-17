module
public import Vienna46.SchurPhysicalMatrixJoin
@[expose] public section
namespace Vienna46
open scoped BigOperators
theorem schur_controlled_implementation_reindex {I J : Type*} [Fintype J]
    (F : I × I → ℂ) (w : ℝ)
    (d : J → ℕ) (hd : ∀ j, 0 < d j)
    (U : ∀ j, I → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (hU : ∀ j i, star (U j i) * U j i = 1)
    (p : (Σ j, Fin (d j)) → ℝ) (hp : ∀ a, 0 ≤ p a) (hps : ∑ a, p a = 1)
    (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqs : ∑ a : (Σ j, Fin (d j)), q a.1 = 1) (hw : 0 ≤ w)
    (hdom : ∀ a, Real.exp (-w) * p a ≤ q a.1)
    (hF : ∀ ik, F ik = ∑ a : (Σ j, Fin (d j)), (p a : ℂ) *
      ∑ b, star (U a.1 ik.1 b a.2) * U a.1 ik.2 b a.2) :
    Nonempty (SchurControlledImplementation I F w) := by
  classical
  let e := (Fintype.equivFin J).symm
  have heq {n m : ℕ} (h : n = m) (x : Fin n) : x.cast h ≍ x := by subst m; rfl
  let s : (Σ j, Fin (d (e j))) ≃ (Σ j, Fin (d j)) :=
    { toFun := fun x => ⟨e x.1,x.2⟩
      invFun := fun x => ⟨e.symm x.1, x.2.cast (congrArg d (e.apply_symm_apply x.1).symm)⟩
      left_inv := fun x => Sigma.ext (e.symm_apply_apply _) (heq (congrArg d (e.apply_symm_apply _).symm) x.2)
      right_inv := fun x => Sigma.ext (e.apply_symm_apply _) (heq (congrArg d (e.apply_symm_apply _).symm) x.2) }
  refine ⟨⟨Fintype.card J, d ∘ e, fun j => hd _,fun j => U (e j),fun j i => hU _ _,p ∘ s,
    fun a => hp _,?_,q ∘ e,fun j => hq _,?_,hw,fun a => hdom (s a),?_⟩⟩
  · exact (Equiv.sum_comp s p).trans hps
  · exact (Equiv.sum_comp s (fun a => q a.1)).trans hqs
  · intro ik
    exact (hF ik).trans (Equiv.sum_comp s _).symm

theorem schur_no_clock_physical_implementation
    {I D H : Type} [Fintype I] [Fintype D] [Fintype H] [Nonempty D]
    (d : GramData I Unit H) (b : D → ℝ) (occ : H ↪ D)
    (hclock : d.clockOverlap = spectralOverlap (fun _ : Unit => 0) (fun _ _ => 1))
    (hweight : d.clockWeight () = 1) (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (hpos : ∀ h, 0 < d.auxiliaryWeight h) (hps : ∑ h, d.auxiliaryWeight h = 1)
    (w : ℝ) (hw : 0 ≤ w)
    (hdom : ∀ x, Real.exp (-w) * occupiedPopulation occ d.auxiliaryWeight x ≤ gibbsPopulation 1 b x)
    (A : Amplitudes I Unit H (jointEnvDim (fun _ : Unit => 0) b))
    (hc : physicalReducedChoi d (fun _ : Unit => 0) b A = d.choi)
    (hfix : ∀ i j : I, j ≠ i → d.choi (i,j) (i,j) = 0)
    (U : ∀ g, SectorSpace d (jointEnvDim (fun _ : Unit => 0) b) g ≃ₗᵢ[ℂ]
      SectorSpace d (jointEnvDim (fun _ : Unit => 0) b) g)
    (hU : ∀ g r, U g (physicalProjectedInput d (fun _ : Unit => 0) b occ (fun _ _ => 1) g r) =
      assembleOutput d (jointEnvDim (fun _ : Unit => 0) b) A g r) :
    Nonempty (SchurControlledImplementation I (fun ik => d.choi (ik.1,ik.1) (ik.2,ik.2)) w) := by
  classical
  let J := (physicalEnvSupport (fun _ : Unit => 0) b : Set ℝ)
  let dim (z : J) := jointEnvDim (fun _ : Unit => 0) b z.val
  let s := physicalEnvEquiv (fun _ : Unit => 0) b
  let p (x : Σ j,Fin (dim j)) := occupiedPopulation occ d.auxiliaryWeight (s.symm x).2
  let q (j : J) := Real.exp (- (j.val : ℝ)) / partition 1 (eigenbasisTable b)
  have hq (x : Unit × D) : q (s x).1 = gibbsPopulation 1 b x.2 := by
    dsimp only [q,s,gibbsPopulation]
    rw [schur_no_clock_env_energy, neg_one_mul]
  have hd (z : J) : 0 < dim z := by
    have hz : z.val ∈ physicalEnvSupport (fun _ : Unit => 0) b := z.property
    simp only [physicalEnvSupport, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨x,hx⟩ := hz
    exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  have hp0 (x : D) : 0 ≤ occupiedPopulation occ d.auxiliaryWeight x := by
    by_cases hh : x ∈ Set.range occ
    · obtain ⟨h,rfl⟩ := hh
      rw [occupiedPopulation_apply]
      exact (hpos h).le
    · rw [occupiedPopulation_zero occ d.auxiliaryWeight x hh]
  have hpsum : ∑ x, p x = 1 := by
    rw [← Equiv.sum_comp s]
    simpa [p, Fintype.sum_prod_type] using (occupiedPopulation_normalized occ d.auxiliaryWeight).trans hps
  have hqsum : ∑ x : (Σ j,Fin (dim j)), q x.1 = 1 := by
    rw [← Equiv.sum_comp s]
    simpa [hq, Fintype.sum_prod_type] using gibbsPopulation_normalized 1 b
  have hg := schur_no_clock_environment_gram d b occ hclock hweight hocc hpos A hc hfix U hU
  obtain ⟨V,hV,hmatch⟩ := schur_no_clock_matrices b occ A
    (fun z i h h' hh => hg i z h h' ((hocc h).symm.trans hh))
  have hdom' (x : Σ j, Fin (dim j)) : Real.exp (-w) * p x ≤ q x.1 := by
    obtain ⟨x,rfl⟩ := s.surjective x
    simpa [p,hq] using hdom x.2
  refine schur_controlled_implementation_reindex _ w dim hd (fun j => V j.val)
    (fun j i => hV _ _) p (fun x => hp0 _) hpsum q ?_ hqsum hw hdom' ?_
  · intro z
    obtain ⟨x,hx⟩ := s.surjective ⟨z,⟨0,hd z⟩⟩
    have hz : (s x).1 = z := congrArg Sigma.fst hx
    rw [← hz,hq]
    exact (gibbsPopulation_pos 1 b x.2).le
  · intro ik
    rw [← Equiv.sum_comp s]
    have he := schur_no_clock_choi_slot_sum d b occ hocc A
      (schur_no_clock_amplitude_energy d b occ hclock hocc A
        (fun z i j h k hj => schur_sector_amplitude_supported d _ b A hweight hpos hc hfix z i j h k hj)
        U hU) hc hweight ik.1 ik.2
    rw [he]
    let f (x : D) : ℂ := (occupiedPopulation occ d.auxiliaryWeight x : ℂ) *
      ∑ k, star (V ((s ((),x)).1.val) ik.1 k (s ((),x)).2) *
        V ((s ((),x)).1.val) ik.2 k (s ((),x)).2
    have hf (h : H) : f (occ h) =
        (d.auxiliaryWeight h : ℂ) * ∑ k : Fin (jointEnvDim (fun _ : Unit => 0) b (b (occ h))),
          A (b (occ h)) ((ik.1,(),h),ik.1) k *
            star (A (b (occ h)) ((ik.2,(),h),ik.2) k) := by
      dsimp only [f]
      rw [occupiedPopulation_apply]
      congr 1
      let r := s ((),occ h)
      have hr : r.1.val = b (occ h) := schur_no_clock_env_energy b _
      let e := finCongr (congrArg (jointEnvDim (fun _ : Unit => 0) b) hr)
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro k _
      have hl (i : I) : V r.1.val i k r.2 =
          star (A (b (occ h)) ((i,(),h),i) (e k)) := by
        have hgeneral (z : ℝ) (hr : z = b (occ h))
            (x y : Fin (jointEnvDim (fun _ : Unit => 0) b z)) :
          V z i x y = V (b (occ h)) i
            (Fin.cast (congrArg (jointEnvDim (fun _ : Unit => 0) b) hr) x)
            (Fin.cast (congrArg (jointEnvDim (fun _ : Unit => 0) b) hr) y) := by subst z; rfl
        exact (hgeneral _ hr k r.2).trans (hmatch h i (e k))
      rw [hl ik.1,hl ik.2,star_star]
    simp only [p, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_unique]
    change (∑ h, _) = ∑ x, f x
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map occ))
      (fun x _ hx => ?_)]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun h _ => (hf h).symm)
    · have hx' : x ∉ Set.range occ := by simpa using hx
      simp [f, occupiedPopulation_zero occ d.auxiliaryWeight x hx']

/-- Finite no-clock physical Schur realization at work budget w, represented
by the exact physical Gram certificate and stationary Gibbs dominance. -/
structure SchurPhysicalBudget (I : Type) [Fintype I]
    (J : Matrix (I × I) (I × I) ℂ) (w : ℝ) where
  Occupied : Type
  Physical : Type
  [occupied_finite : Fintype Occupied]
  [physical_finite : Fintype Physical]
  [physical_nonempty : Nonempty Physical]
  data : GramData I Unit Occupied
  system_zero : ∀ i, data.systemEnergy i = 0
  clock_zero : data.clockOverlap = spectralOverlap (fun _ : Unit => 0) (fun _ _ => 1)
  clock_weight : data.clockWeight () = 1
  target : data.choi = J
  energy : Physical → ℝ
  occ : Occupied ↪ Physical
  occupied_energy : ∀ h, energy (occ h) = data.auxiliaryEnergy h
  occupied_pos : ∀ h, 0 < data.auxiliaryWeight h
  occupied_sum : ∑ h, data.auxiliaryWeight h = 1
  work_nonneg : 0 ≤ w
  dominance : ∀ x, Real.exp (-w) * occupiedPopulation occ data.auxiliaryWeight x ≤ gibbsPopulation 1 energy x
  certificate : GramCertificate data (physicalEnvSupport (fun _ : Unit => 0) energy)
    (jointEnvDim (fun _ : Unit => 0) energy)

attribute [instance] SchurPhysicalBudget.occupied_finite SchurPhysicalBudget.physical_finite
  SchurPhysicalBudget.physical_nonempty

/-- The manuscript's distance inequality for the infimum over all
finite zero-Hamiltonian no-clock physical realizations of the target. -/
theorem schur_physical_work_infimum_distance
    {I : Type} [Fintype I] (J : Matrix (I × I) (I × I) ℂ)
    (hfix : ∀ i j : I, j ≠ i → J (i,j) (i,j) = 0)
    (hne : ({w | Nonempty (SchurPhysicalBudget I J w)} : Set ℝ).Nonempty) :
    Metric.infDist (fun ik : I × I => J (ik.1,ik.1) (ik.2,ik.2)) (schurCorrelationHull I) ≤
      2 * (1 - Real.exp (-sInf {w | Nonempty (SchurPhysicalBudget I J w)})) := by
  apply schur_distance_work_infimum _ _ _ hne
  · rintro w ⟨M⟩
    exact M.work_nonneg
  · rintro w ⟨M⟩
    obtain ⟨A,_⟩ := M.certificate.exists_amplitudes
    obtain ⟨⟨U,hU⟩,hC⟩ := physical_dynamics_and_channel_of_amplitudes M.data
      (fun _ : Unit => 0) M.energy M.occ (fun _ _ => 1) M.clock_zero M.occupied_energy A
    obtain ⟨R⟩ := schur_no_clock_physical_implementation M.data M.energy M.occ M.clock_zero
      M.clock_weight M.occupied_energy M.occupied_pos M.occupied_sum w M.work_nonneg
      M.dominance A.amplitude hC (by simpa [M.target] using hfix) U hU
    simpa only [M.target] using schur_controlled_replacement_exists _ w R

#print axioms Vienna46.schur_physical_work_infimum_distance
#print axioms Vienna46.schur_no_clock_physical_implementation
#print axioms Vienna46.schur_controlled_implementation_reindex
end Vienna46

