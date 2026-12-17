module
public import Vienna46.Factorization

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]

noncomputable def collapseAuxData (d : GramData ι κ η) : GramData ι κ Unit where
  systemEnergy := d.systemEnergy
  auxiliaryEnergy := fun _ => 0
  clockOverlap := d.clockOverlap
  clockWeight := d.clockWeight
  auxiliaryWeight := fun _ => 1
  choi := d.choi

def selectAuxRow (h : η) (r : Row ι κ Unit) : Row ι κ η := ((r.1.1,r.1.2.1,h),r.2)

noncomputable def collapseAuxGram (d : GramData ι κ η) (G : GramFamily ι κ η) :
    GramFamily ι κ Unit :=
  fun z => ∑ h, (d.auxiliaryWeight h) •
    (G (z + d.auxiliaryEnergy h)).submatrix (selectAuxRow h) (selectAuxRow h)

omit [Fintype ι] [Fintype κ] in
theorem collapseAuxGram_positive (d : GramData ι κ η) (G : GramFamily ι κ η)
    (hp : ∀ h, 0 ≤ d.auxiliaryWeight h) (hG : ∀ z, (G z).PosSemidef) (z : ℝ) :
    (collapseAuxGram d G z).PosSemidef := by
  classical
  unfold collapseAuxGram
  have step (h : η) : ((d.auxiliaryWeight h) •
      (G (z + d.auxiliaryEnergy h)).submatrix (selectAuxRow h) (selectAuxRow h)).PosSemidef :=
    ((hG _).submatrix _).smul (hp h)
  generalize (Finset.univ : Finset η) = s
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert h s hs ih =>
    rw [Finset.sum_insert hs]
    exact (step h).add ih

omit [Fintype κ] in
theorem collapseAuxGram_isometry (d : GramData ι κ η) (G : GramFamily ι κ η)
    (hp : (∑ h, d.auxiliaryWeight h) = 1) (hiso : IsometryEquation d G) :
    IsometryEquation (collapseAuxData d) (collapseAuxGram d G) := by
  classical
  intro g r r'
  unfold collapseAuxGram
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, h]
    rw [← Finset.smul_sum]
  have hh (h : η) :
      (∑ j, G (g - (collapseAuxData d).systemEnergy j + d.auxiliaryEnergy h)
        (selectAuxRow h (r,j)) (selectAuxRow h (r',j))) =
        projectedInputGram (collapseAuxData d) g r r' := by
    have H := hiso (g+d.auxiliaryEnergy h) (r.1,r.2.1,h) (r'.1,r'.2.1,h)
    have E (j : ι) : g - d.systemEnergy j + d.auxiliaryEnergy h =
        g + d.auxiliaryEnergy h - d.systemEnergy j := by ring
    have Ea : g + d.auxiliaryEnergy h - d.systemEnergy r.1 - d.auxiliaryEnergy h =
        g - d.systemEnergy r.1 := by ring
    simpa only [collapseAuxData, selectAuxRow, E, projectedInputGram, and_true, true_and,
      sub_zero, Ea] using H
  simp_rw [hh]
  rw [← Finset.sum_smul, hp, one_smul]


noncomputable def collapseAuxSupport (d : GramData ι κ η) (S : Finset ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion (fun h => S.image (fun z => z - d.auxiliaryEnergy h))

omit [Fintype ι] [Fintype κ] in
theorem collapseAuxGram_offSupport (d : GramData ι κ η) (G : GramFamily ι κ η)
    (S : Finset ℝ) (hS : ∀ z ∉ S, G z = 0) (z : ℝ) (hz : z ∉ collapseAuxSupport d S) :
    collapseAuxGram d G z = 0 := by
  classical
  unfold collapseAuxGram
  apply Finset.sum_eq_zero
  intro h _
  have H : z + d.auxiliaryEnergy h ∉ S := by
    intro hh
    apply hz
    exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨_,hh,add_sub_cancel_right _ _⟩⟩
  rw [hS _ H, Matrix.submatrix_zero]
  simp

omit [Fintype ι] in
theorem collapseAux_channel (d : GramData ι κ η) (G : GramFamily ι κ η)
    (S : Finset ℝ) (hS : ∀ z ∉ S, G z = 0) :
    outputChoi (collapseAuxData d) (collapseAuxSupport d S) (collapseAuxGram d G) =
      outputChoi d S G := by
  classical
  ext x y
  simp only [outputChoi, collapseAuxData, Fintype.sum_unique, mul_one, collapseAuxGram,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  simp_rw [Finset.mul_sum]
  let f (z : ℝ) (l : κ) (h : η) :=
    ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
      G z (row x.1 l h x.2) (row y.1 l h y.2)
  have he : (∑ z ∈ collapseAuxSupport d S, ∑ l, ∑ h,
      (d.clockWeight l : ℂ) * (d.auxiliaryWeight h) •
          G (z + d.auxiliaryEnergy h) (selectAuxRow h (row x.1 l () x.2))
            (selectAuxRow h (row y.1 l () y.2))) =
      ∑ z ∈ collapseAuxSupport d S, ∑ l, ∑ h, f (z + d.auxiliaryEnergy h) l h := by
    congr 1
    funext z
    congr 1
    funext l
    congr 1
    funext h
    simp [f, selectAuxRow, row, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [he]
  change (∑ z ∈ collapseAuxSupport d S, ∑ l, ∑ h, f (z + d.auxiliaryEnergy h) l h) =
    ∑ z ∈ S, ∑ l, ∑ h, f z l h
  rw [Finset.sum_comm (s := collapseAuxSupport d S), Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm (s := collapseAuxSupport d S), Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro h _
  calc
    _ = ∑ z ∈ S.image (fun z => z - d.auxiliaryEnergy h), f (z + d.auxiliaryEnergy h) l h := by
      symm
      apply Finset.sum_subset
      · intro z hz
        exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, hz⟩
      · intro z _ hz
        have H : z + d.auxiliaryEnergy h ∉ S := by
          intro hh
          apply hz
          exact Finset.mem_image.mpr ⟨_,hh,add_sub_cancel_right _ _⟩
        simp [f, hS _ H]
    _ = _ := by
      rw [Finset.sum_image (by intro x _ y _ hh; linarith)]
      simp


/-- Reducing to one occupied stationary eigenlevel preserves finite-support
Gram feasibility; the new dimension can be chosen as the actual rank. -/
noncomputable def collapseAuxCertificate (d : GramData ι κ η)
    {S : Finset ℝ} {dim : ℝ → ℕ} (G : GramCertificate d S dim)
    (hprob : (∑ h, d.auxiliaryWeight h) = 1)
    (hp : ∀ h, 0 ≤ d.auxiliaryWeight h) :
    GramCertificate (collapseAuxData d) (collapseAuxSupport d S)
      (fun z => (collapseAuxGram d G.family z).rank) where
  family := collapseAuxGram d G.family
  offSupport := collapseAuxGram_offSupport d G.family S G.offSupport
  positive := collapseAuxGram_positive d G.family hp G.positive
  rank_le := fun _ => le_rfl
  isometry := collapseAuxGram_isometry d G.family hprob G.isometry
  channel := (collapseAux_channel d G.family S G.offSupport).trans G.channel

#print axioms Vienna46.collapseAuxCertificate
#print axioms Vienna46.collapseAux_channel
#print axioms Vienna46.collapseAuxGram_positive
#print axioms Vienna46.collapseAuxGram_isometry
end Vienna46

