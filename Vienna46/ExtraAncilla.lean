module
public import Vienna46.PhysicalRestriction
public import Vienna46.OccupiedReduction

@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace Matrix

variable {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε]

abbrev ExtraAncilla (S : Finset ℝ) (dim : ℝ → ℕ) :=
  Unit ⊕ (Σ z : (S : Set ℝ), Fin (dim z.val + 1))

noncomputable def extraAncillaEnergy (a₀ : ℝ) (S : Finset ℝ) (dim : ℝ → ℕ) :
    ExtraAncilla S dim → ℝ :=
  Sum.elim (fun _ => 0) (fun x => x.1.val - a₀)

def extraAncillaOccupied (S : Finset ℝ) (dim : ℝ → ℕ) : Unit ↪ ExtraAncilla S dim :=
  ⟨Sum.inl, Sum.inl_injective⟩

theorem extraAncilla_envDim (a : ε → ℝ) (q : ε) (S : Finset ℝ)
    (dim : ℝ → ℕ) (z : ℝ) (hz : z ∈ S) :
    dim z ≤ jointEnvDim a (extraAncillaEnergy (a q) S dim) z := by
  classical
  let f : Fin (dim z) ↪ {p : ε × ExtraAncilla S dim //
      a p.1 + extraAncillaEnergy (a q) S dim p.2 = z} :=
    ⟨fun k => ⟨(q, Sum.inr ⟨⟨z,hz⟩, k.castSucc⟩), by
        change a q + (z-a q) = z
        ring⟩, by
      intro k l h
      have he : (Sum.inr ⟨⟨z,hz⟩, k.castSucc⟩ : ExtraAncilla S dim) =
          Sum.inr ⟨⟨z,hz⟩, l.castSucc⟩ := congrArg (fun p => p.val.2) h
      have h' := Sum.inr_injective he
      have hv := congrArg (fun x : Σ z : (S : Set ℝ), Fin (dim z.val + 1) => x.2.val) h'
      exact Fin.ext hv⟩
  simpa only [jointEnvDim, Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

theorem extraAncilla_support (a : ε → ℝ) (q : ε) (S : Finset ℝ) (dim : ℝ → ℕ) :
    S ⊆ physicalEnvSupport a (extraAncillaEnergy (a q) S dim) := by
  classical
  intro z hz
  refine Finset.mem_image.mpr ⟨(q, Sum.inr ⟨⟨z,hz⟩,0⟩),Finset.mem_univ _,?_⟩
  change a q + (z-a q) = z
  ring

/-- Add just enough unoccupied eigenlabels at shifted energies to host
any finite rank table, without changing the occupied input. -/
noncomputable def enlargeAuxCertificate (d : GramData ι κ Unit)
    (a : ε → ℝ) (q : ε) {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate d S dim) :
    GramCertificate d (physicalEnvSupport a (extraAncillaEnergy (a q) S dim))
      (jointEnvDim a (extraAncillaEnergy (a q) S dim)) where
  family := G.family
  offSupport z hz := G.offSupport z (fun hh => hz (extraAncilla_support a q S dim hh))
  positive := G.positive
  rank_le z := by
    classical
    by_cases hz : z ∈ S
    · exact (G.rank_le z).trans (extraAncilla_envDim a q S dim z hz)
    · rw [G.offSupport z hz, Matrix.rank_zero]
      exact Nat.zero_le _
  isometry := G.isometry
  channel := by
    rw [← G.channel]
    ext x y
    unfold outputChoi
    symm
    apply Finset.sum_subset (extraAncilla_support a q S dim)
    intro z _ hz
    simp [G.offSupport z hz]


/-- One occupied level is enough whenever a finite-rank clock certificate
exists, with only finitely many additional empty levels. -/
theorem finitePhysical_of_oneLevelGram (d : GramData ι κ Unit)
    (a : ε → ℝ) (q : ε) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (haux : d.auxiliaryEnergy () = 0)
    {S : Finset ℝ} {dim : ℝ → ℕ} (G : GramCertificate d S dim) :
    let b := extraAncillaEnergy (a q) S dim
    ∃ U : PhysicalJoint d a b ≃ₗ[ℂ] PhysicalJoint d a b,
      (∀ x, U (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
        fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • U x g) ∧
      (∀ x y : PhysicalJoint d a b,
        (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
        ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ) ∧
      physicalReducedChoi d a b (readGlobalOutput d a b (extraAncillaOccupied S dim) u U.toLinearMap) =
        d.choi := by
  dsimp only
  have ha (h : Unit) :
      extraAncillaEnergy (a q) S dim (extraAncillaOccupied S dim h) = d.auxiliaryEnergy h := by
    cases h
    exact haux.symm
  exact (global_dynamics_iff_gram d a _ _ u hclock ha).2
    ⟨enlargeAuxCertificate d a q G⟩

/-- Work-unrestricted finite implementation preserves the desired channel
after replacing any occupied stationary input by one zero-energy level. -/
theorem finitePhysical_collapseAux {η : Type} [Fintype η] (d : GramData ι κ η)
    (a : ε → ℝ) (q : ε) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hprob : (∑ h, d.auxiliaryWeight h) = 1) (hp : ∀ h, 0 ≤ d.auxiliaryWeight h)
    {S : Finset ℝ} {dim : ℝ → ℕ} (G : GramCertificate d S dim) :
    let S' := collapseAuxSupport d S
    let dim' := fun z => (collapseAuxGram d G.family z).rank
    let d' := collapseAuxData d
    let b := extraAncillaEnergy (a q) S' dim'
    ∃ U : PhysicalJoint d' a b ≃ₗ[ℂ] PhysicalJoint d' a b,
      (∀ x, U (fun g : (physicalTotalSupport d' a b : Set ℝ) => (g.val : ℂ) • x g) =
        fun g : (physicalTotalSupport d' a b : Set ℝ) => (g.val : ℂ) • U x g) ∧
      (∀ x y : PhysicalJoint d' a b,
        (∑ g : (physicalTotalSupport d' a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
        ∑ g : (physicalTotalSupport d' a b : Set ℝ), ⟪x g, y g⟫_ℂ) ∧
      physicalReducedChoi d' a b (readGlobalOutput d' a b (extraAncillaOccupied S' dim') u U.toLinearMap) =
        d.choi := by
  exact finitePhysical_of_oneLevelGram (collapseAuxData d) a q u hclock rfl
    (collapseAuxCertificate d G hprob hp)

#print axioms Vienna46.finitePhysical_collapseAux
#print axioms Vienna46.enlargeAuxCertificate
#print axioms Vienna46.extraAncilla_envDim
end Vienna46

