module
public import Vienna46.ExtremeRank
public import Vienna46.OccupiedReduction
public import Vienna46.ThermalCopyRanks

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]

def auxBlockRow : Row ι κ η ≃ Σ _ : η, Row ι κ Unit where
  toFun r := ⟨r.1.2.2,((r.1.1,r.1.2.1,()),r.2)⟩
  invFun r := ((r.2.1.1,r.2.1.2.1,r.1),r.2.2)
  left_inv := by rintro ⟨⟨i,l,h⟩,j⟩; rfl
  right_inv := by rintro ⟨h,⟨⟨i,l,⟨⟩⟩,j⟩⟩; rfl

noncomputable def auxiliaryCloneGram (d : GramData ι κ η)
    (G₀ : GramFamily ι κ Unit) : GramFamily ι κ η := by
  classical
  exact fun z =>
    (Matrix.blockDiagonal' (fun h => G₀ (z-d.auxiliaryEnergy h))).submatrix auxBlockRow auxBlockRow

omit [Fintype ι] [Fintype κ] [Fintype η] in
theorem auxiliaryCloneGram_apply (d : GramData ι κ η)
    (G₀ : GramFamily ι κ Unit) (z : ℝ) (i i' j j' : ι) (l l' : κ) (h h' : η) :
    auxiliaryCloneGram d G₀ z ((i,l,h),j) ((i',l',h'),j') =
      (by classical exact if h = h' then (G₀ (z-d.auxiliaryEnergy h) ((i,l,()),j) ((i',l',()),j')) else 0) := by
  classical
  by_cases hh : h = h'
  · subst h'
    simp [auxiliaryCloneGram,Matrix.blockDiagonal'_apply,auxBlockRow]
  · simp [auxiliaryCloneGram,Matrix.blockDiagonal'_apply,auxBlockRow,hh]

noncomputable def auxiliaryCloneSupport (d : GramData ι κ η) (S : Finset ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion (fun h => S.image (fun z => z+d.auxiliaryEnergy h))

omit [Fintype ι] [Fintype κ] in
theorem auxiliaryCloneGram_offSupport (d : GramData ι κ η) (G₀ : GramFamily ι κ Unit)
    (S : Finset ℝ) (hS : ∀ z ∉ S, G₀ z = 0)
    (z : ℝ) (hz : z ∉ auxiliaryCloneSupport d S) :
    auxiliaryCloneGram d G₀ z = 0 := by
  classical
  ext ⟨⟨i,l,h⟩,j⟩ ⟨⟨i',l',h'⟩,j'⟩
  have hh : z-d.auxiliaryEnergy h ∉ S := fun he =>
    hz (Finset.mem_biUnion.mpr ⟨h,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨_,he,sub_add_cancel _ _⟩⟩)
  rw [auxiliaryCloneGram_apply,hS _ hh]
  split <;> rfl

theorem auxiliaryCloneGram_positive (d : GramData ι κ η) (G₀ : GramFamily ι κ Unit)
    (hG : ∀ z, (G₀ z).PosSemidef) (z : ℝ) :
    (auxiliaryCloneGram d G₀ z).PosSemidef := by
  classical
  choose B hB using fun h : η =>
    exists_gram_factor_width (G₀ (z-d.auxiliaryEnergy h)) (hG _) _ (le_refl _)
  have h : Matrix.blockDiagonal' B * (Matrix.blockDiagonal' B)ᴴ =
      Matrix.blockDiagonal' (fun h => G₀ (z-d.auxiliaryEnergy h)) := by
    rw [Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
    congr 1
    funext h
    exact hB h
  rw [auxiliaryCloneGram,← h]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).submatrix _

theorem auxiliaryCloneGram_rank (d : GramData ι κ η) (G₀ : GramFamily ι κ Unit)
    (hG : ∀ z, (G₀ z).PosSemidef) (z : ℝ) :
    (auxiliaryCloneGram d G₀ z).rank = ∑ h, (G₀ (z-d.auxiliaryEnergy h)).rank := by
  classical
  rw [auxiliaryCloneGram,Matrix.rank_submatrix]
  exact psd_blockDiagonal'_rank _ fun _ => hG _

omit [Fintype κ] [Fintype η] in
theorem auxiliaryCloneGram_isometry (d : GramData ι κ η) (G₀ : GramFamily ι κ Unit)
    (hiso : IsometryEquation (collapseAuxData d) G₀) :
    IsometryEquation d (auxiliaryCloneGram d G₀) := by
  classical
  rintro g ⟨i,l,h⟩ ⟨i',l',h'⟩
  simp_rw [auxiliaryCloneGram_apply]
  by_cases hh : h = h'
  · subst h'
    simp only [ite_true]
    have he (j : ι) : g-d.systemEnergy j-d.auxiliaryEnergy h =
      g-d.auxiliaryEnergy h-d.systemEnergy j := by ring
    simp_rw [he]
    have hi := hiso (g-d.auxiliaryEnergy h) (i,l,()) (i',l',())
    simp only [projectedInputGram,collapseAuxData,and_true,sub_zero] at hi
    simpa [projectedInputGram,he] using hi
  · simp [hh,projectedInputGram]

#print axioms Vienna46.auxiliaryCloneGram_isometry
#print axioms Vienna46.auxiliaryCloneGram_rank

omit [Fintype ι] in
theorem auxiliaryCloneGram_channel (d : GramData ι κ η) (G₀ : GramFamily ι κ Unit)
    (S : Finset ℝ) (hS : ∀ z ∉ S, G₀ z = 0)
    (hp : (∑ h, d.auxiliaryWeight h) = 1)
    (hJ : outputChoi (collapseAuxData d) S G₀ = d.choi) :
    outputChoi d (auxiliaryCloneSupport d S) (auxiliaryCloneGram d G₀) = d.choi := by
  classical
  rw [← hJ]
  ext x y
  unfold outputChoi
  simp only [row,auxiliaryCloneGram_apply,ite_true,Fintype.sum_unique,
    collapseAuxData,mul_one]
  let f (l : κ) (z : ℝ) := (d.clockWeight l : ℂ) *
    G₀ z ((x.1,l,()),x.2) ((y.1,l,()),y.2)
  have hh (h : η) (l : κ) :
      (∑ z ∈ auxiliaryCloneSupport d S, (d.auxiliaryWeight h : ℂ) *
         f l (z-d.auxiliaryEnergy h)) =
      (d.auxiliaryWeight h : ℂ) * ∑ z ∈ S, f l z := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ z ∈ S.image (fun z => z+d.auxiliaryEnergy h),
          (d.auxiliaryWeight h : ℂ)*f l (z-d.auxiliaryEnergy h) := by
        symm
        apply Finset.sum_subset
        · intro z hz
          exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_univ _,hz⟩
        · intro z _ hz
          have hn : z-d.auxiliaryEnergy h ∉ S := fun he =>
            hz (Finset.mem_image.mpr ⟨_,he,sub_add_cancel _ _⟩)
          simp [f,hS _ hn]
      _ = _ := by
        rw [Finset.sum_image (fun r _ s _ he => by linarith)]
        simp
  have hg (l : κ) (h : η) (z : ℝ) :
      ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
        G₀ (z-d.auxiliaryEnergy h) ((x.1,l,()),x.2) ((y.1,l,()),y.2) =
      (d.auxiliaryWeight h : ℂ)*f l (z-d.auxiliaryEnergy h) := by
    rw [Complex.ofReal_mul]
    simp only [f]
    ring
  simp_rw [hg]
  rw [Finset.sum_comm (s := auxiliaryCloneSupport d S), Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  simp_rw [hh, ← Finset.sum_mul, ← Complex.ofReal_sum,hp, Complex.ofReal_one,one_mul]
  rfl

noncomputable def auxiliaryCloneCertificate (d : GramData ι κ η)
    {S : Finset ℝ} {dim : ℝ → ℕ} (G₀ : GramCertificate (collapseAuxData d) S dim)
    (hp : (∑ h, d.auxiliaryWeight h) = 1) :
    GramCertificate d (auxiliaryCloneSupport d S) (fun z =>
      ∑ h, (G₀.family (z-d.auxiliaryEnergy h)).rank) where
  family := auxiliaryCloneGram d G₀.family
  offSupport := auxiliaryCloneGram_offSupport d G₀.family S G₀.offSupport
  positive := auxiliaryCloneGram_positive d G₀.family G₀.positive
  rank_le z := (auxiliaryCloneGram_rank d G₀.family G₀.positive z).le
  isometry := auxiliaryCloneGram_isometry d G₀.family G₀.isometry
  channel := auxiliaryCloneGram_channel d G₀.family S G₀.offSupport hp G₀.channel

#print axioms Vienna46.auxiliaryCloneCertificate
end Vienna46
