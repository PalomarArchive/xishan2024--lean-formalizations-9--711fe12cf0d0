module
public import Vienna46.ClockPhysical
public import Vienna46.PureClock

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι]

noncomputable def clockEnvSupport (e : ι → ℝ) (A : Finset ℝ) : Finset ℝ := by
  classical
  exact Finset.image₂ (· + ·) A (bohrGaps e)

noncomputable def clockIsoSupport (e : ι → ℝ) (A : Finset ℝ) : Finset ℝ := by
  classical
  exact Finset.image₂ (· + ·) (A ∪ clockEnvSupport e A) (Finset.univ.image e)

theorem clockGram_off_env (e : ι → ℝ) (A : Finset ℝ) (p : ℝ → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hpop : ∀ a ∉ A, p a = 0) {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e p J) S dim) :
    ∀ z ∉ clockEnvSupport e A, G.family z = 0 := by
  classical
  intro z hz
  ext ⟨⟨i,u,v⟩,j⟩ r'
  cases u; cases v
  have ha : z - (e i - e j) ∉ A := by
    intro h
    apply hz
    apply Finset.mem_image₂.mpr
    refine ⟨_,h, e i-e j, Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _,rfl⟩,?_⟩
    ring
  exact (forbiddenClockRow e p J G.family G.positive G.isometry z i j r' (hpop _ ha)).1

theorem clockIso_outside (e : ι → ℝ) (A : Finset ℝ) (p : ℝ → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hpop : ∀ a ∉ A, p a = 0) (G : GramFamily ι Unit Unit)
    (hG : ∀ z ∉ clockEnvSupport e A, G z = 0) (g : ℝ) (hg : g ∉ clockIsoSupport e A)
    (b b' : Branch ι Unit Unit) :
    (∑ j, G (g-e j) (b,j) (b',j)) = projectedInputGram (oneLevelClock e p J) g b b' := by
  classical
  have hz (j : ι) : g - e j ∉ A ∪ clockEnvSupport e A := by
    intro hj
    apply hg
    exact Finset.mem_image₂.mpr ⟨_,hj,_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,sub_add_cancel _ _⟩
  have ha : g - e b.1 ∉ A := fun h => hz _ (Finset.mem_union_left _ h)
  have he (j : ι) : g - e j ∉ clockEnvSupport e A := fun h => hz _ (Finset.mem_union_right _ h)
  simp [projectedInputGram,oneLevelClock,hpop _ ha,hG _ (he _)]

theorem clockGram_channel_finite (e : ι → ℝ) (A : Finset ℝ) (p : ℝ → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hpop : ∀ a ∉ A, p a = 0) {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e p J) S dim) :
    outputChoi (oneLevelClock e p J) (clockEnvSupport e A) G.family = J := by
  classical
  change _ = (oneLevelClock e p J).choi
  rw [← G.channel]
  ext x y
  simp only [outputChoi,oneLevelClock]
  trans ∑ z ∈ clockEnvSupport e A ∪ S, ∑ l, ∑ h,
      ((1*1:ℝ) : ℂ) * G.family z (row x.1 l h x.2) (row y.1 l h y.2)
  · apply Finset.sum_subset (Finset.subset_union_left)
    intro z hz hz'
    simp [clockGram_off_env e A p J hpop G z hz']
  · symm
    apply Finset.sum_subset (Finset.subset_union_right)
    intro z hz hz'
    simp [G.offSupport z hz']

/-- For a fixed clock-support candidate, the PSD variables and all equality
indices belong to explicit finite sets. Zero-extension is only notation. -/
structure FixedClockSDP (e : ι → ℝ) (A : Finset ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) where
  p : ℝ → ℝ
  family : GramFamily ι Unit Unit
  pop_support : ∀ a ∉ A, p a = 0
  pop_nonneg : ∀ a ∈ A, 0 ≤ p a
  pop_norm : (∑ a ∈ A, p a) = 1
  gram_support : ∀ z ∉ clockEnvSupport e A, family z = 0
  positive : ∀ z ∈ clockEnvSupport e A, (family z).PosSemidef
  isometry : ∀ g ∈ clockIsoSupport e A, ∀ b b' : Branch ι Unit Unit,
    (∑ j, family (g-e j) (b,j) (b',j)) = projectedInputGram (oneLevelClock e p J) g b b'
  channel : outputChoi (oneLevelClock e p J) (clockEnvSupport e A) family = J

noncomputable def FixedClockSDP.toGram {e : ι → ℝ} {A : Finset ℝ} {J : Matrix (ι × ι) (ι × ι) ℂ}
    (F : FixedClockSDP e A J) :
    GramCertificate (oneLevelClock e F.p J) (clockEnvSupport e A) (fun z => (F.family z).rank) where
  family := F.family
  offSupport := F.gram_support
  positive z := by
    classical
    by_cases h : z ∈ clockEnvSupport e A
    · exact F.positive z h
    · rw [F.gram_support z h]; exact Matrix.PosSemidef.zero
  rank_le _ := le_rfl
  isometry := by
    classical
    intro g b b'
    by_cases h : g ∈ clockIsoSupport e A
    · exact F.isometry g h b b'
    · exact clockIso_outside e A F.p J F.pop_support F.family F.gram_support g h b b'
  channel := F.channel

noncomputable def FixedClockSDP.ofGram (e : ι → ℝ) (A : Finset ℝ) (p : ℝ → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (hpop : ∀ a ∉ A, p a = 0) (hp : ∀ a ∈ A, 0 ≤ p a)
    (hn : (∑ a ∈ A, p a)=1) {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e p J) S dim) : FixedClockSDP e A J where
  p := p
  family := G.family
  pop_support := hpop
  pop_nonneg := hp
  pop_norm := hn
  gram_support := clockGram_off_env e A p J hpop G
  positive z _ := G.positive z
  isometry g _ := G.isometry g
  channel := clockGram_channel_finite e A p J hpop G

#print axioms Vienna46.FixedClockSDP.toGram
#print axioms Vienna46.FixedClockSDP.ofGram
noncomputable def sdpClockVector (A : Finset ℝ) (p : ℝ → ℝ) :
    Unit → {a // a ∈ A} → ℂ := fun _ a => (Real.sqrt (p a.val) : ℝ)

theorem sdpClock_overlap (A : Finset ℝ) (p : ℝ → ℝ) (hpos : ∀ a ∈ A, 0 ≤ p a)
    (hpop : ∀ a ∉ A, p a = 0) (z : ℝ) :
    spectralOverlap (fun a : {a // a ∈ A} => a.val) (sdpClockVector A p) z () () = (p z : ℂ) := by
  classical
  rw [spectralOverlap_diag]
  simp only [sdpClockVector, Complex.normSq_ofReal]
  have H (a : {a // a ∈ A}) :
      Real.sqrt (p a.val) * Real.sqrt (p a.val) = p a.val :=
    Real.mul_self_sqrt (hpos _ a.property)
  simp only [H]
  congr 1
  by_cases hz : z ∈ A
  · rw [Finset.sum_eq_single ⟨z,hz⟩]
    · simp
    · intro x _ hx
      rw [ite_eq_right (fun h => hx (Subtype.ext h))]
    · simp
  · rw [hpop z hz]
    apply Finset.sum_eq_zero
    intro x _
    have H : x.val ≠ z := fun h => hz (h ▸ x.property)
    simp [H]

set_option maxHeartbeats 1000000 in
theorem FixedClockSDP.physical {e : ι → ℝ} {A : Finset ℝ} {J : Matrix (ι × ι) (ι × ι) ℂ}
    (F : FixedClockSDP e A J) :
    let d := oneLevelClock e F.p J
    let a : {z // z ∈ A} → ℝ := fun x => x.val
    ∃ q : {z // z ∈ A}, ∃ S dim,
      let b := extraAncillaEnergy (a q) S dim
      ∃ U : PhysicalJoint d a b ≃ₗ[ℂ] PhysicalJoint d a b,
        (∀ x, U (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
          fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • U x g) ∧
        (∀ x y : PhysicalJoint d a b,
          (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
          ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ) ∧
        physicalReducedChoi d a b (readGlobalOutput d a b (extraAncillaOccupied S dim)
          (sdpClockVector A F.p) U.toLinearMap) = J := by
  classical
  have hA : A.Nonempty := by
    by_contra! h
    have H := F.pop_norm
    have E := congrArg (fun B : Finset ℝ => ∑ a ∈ B, F.p a) h
    rw [H, Finset.sum_empty] at E
    exact one_ne_zero E
  obtain ⟨q,hq⟩ := hA
  refine ⟨⟨q,hq⟩,clockEnvSupport e A, (fun z => (F.family z).rank),
    finitePhysical_of_oneLevelGram (oneLevelClock e F.p J) (fun x : {z // z ∈ A} => x.val) ⟨q,hq⟩
     (sdpClockVector A F.p) ?_ rfl F.toGram⟩
  funext z u v
  cases u; cases v
  exact (sdpClock_overlap A F.p F.pop_nonneg F.pop_support z).symm

#print axioms Vienna46.FixedClockSDP.physical
theorem FixedClockSDP.clock_normalized {e : ι → ℝ} {A : Finset ℝ} {J : Matrix (ι × ι) (ι × ι) ℂ}
    (F : FixedClockSDP e A J) :
    (∑ a : {a // a ∈ A}, Complex.normSq (sdpClockVector A F.p () a)) = 1 := by
  classical
  simp only [sdpClockVector, Complex.normSq_ofReal]
  have H (a : {a // a ∈ A}) :
      Real.sqrt (F.p a.val) * Real.sqrt (F.p a.val) = F.p a.val :=
    Real.mul_self_sqrt (F.pop_nonneg _ a.property)
  simp only [H, Finset.sum_coe_sort]
  exact F.pop_norm

#print axioms Vienna46.FixedClockSDP.clock_normalized
end Vienna46

