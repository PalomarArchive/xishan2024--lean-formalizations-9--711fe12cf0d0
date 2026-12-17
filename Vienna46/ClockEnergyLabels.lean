module
public import Vienna46.ClockSDP
public import Vienna46.EnergyLabelPushforward

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι L : Type} [Fintype ι] [Fintype L]

abbrev ClockEnvLabel (ι L : Type*) := L × (ι × ι)
abbrev ClockTimeLabel (ι L : Type*) := (L × ι) ⊕ (ClockEnvLabel ι L × ι)

def clockEnvLabelEnergy (e : ι → ℝ) (a : L → ℝ) (l : ClockEnvLabel ι L) : ℝ :=
  a l.1 + (e l.2.1 - e l.2.2)

def clockTimeLabelEnergy (e : ι → ℝ) (a : L → ℝ) : ClockTimeLabel ι L → ℝ
  | .inl (l,i) => a l + e i
  | .inr (l,i) => clockEnvLabelEnergy e a l + e i

theorem labelImage_clockEnv (e : ι → ℝ) (a : L → ℝ) :
    labelImage (clockEnvLabelEnergy e a) = clockEnvSupport e (labelImage a) := by
  classical
  ext z
  rw [mem_labelImage, clockEnvSupport, Finset.mem_image₂]
  simp only [mem_labelImage,bohrGaps,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨l,i,j⟩,rfl⟩
    exact ⟨a l,⟨l,rfl⟩,e i-e j,⟨(i,j),rfl⟩,rfl⟩
  · rintro ⟨_,⟨l,rfl⟩,_,⟨⟨i,j⟩,rfl⟩,rfl⟩
    exact ⟨(l,i,j),rfl⟩

theorem labelImage_clockTime (e : ι → ℝ) (a : L → ℝ) :
    labelImage (clockTimeLabelEnergy e a) = clockIsoSupport e (labelImage a) := by
  classical
  ext g
  rw [mem_labelImage, clockIsoSupport, ← labelImage_clockEnv, Finset.mem_image₂]
  simp only [Finset.mem_union,mem_labelImage,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨s,rfl⟩
    rcases s with ⟨l,i⟩ | ⟨l,i⟩
    · exact ⟨a l, Or.inl ⟨l,rfl⟩,e i,⟨i,rfl⟩,rfl⟩
    · exact ⟨clockEnvLabelEnergy e a l, Or.inr ⟨l,rfl⟩,e i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,h,_,⟨i,rfl⟩,rfl⟩
    rcases h with ⟨l,rfl⟩ | ⟨l,rfl⟩
    · exact ⟨.inl (l,i),rfl⟩
    · exact ⟨.inr (l,i),rfl⟩

theorem labelPush_posSemidef {I : Type*} [Fintype I]
    (a : L → ℝ) (G : L → Matrix I I ℂ) (hG : ∀ l, (G l).PosSemidef)
    (z : ℝ) : (labelPush a G z).PosSemidef := by
  classical
  unfold labelPush
  generalize (Finset.univ.filter (fun l => a l = z) : Finset L) = s
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (hG l).add ih

theorem labelPush_matrix_apply {I : Type*}
    (a : L → ℝ) (G : L → Matrix I I ℂ) (z : ℝ) (i j : I) :
    labelPush a G z i j = labelPush a (fun l => G l i j) z := by
  simp [labelPush,Matrix.sum_apply]

#print axioms labelImage_clockTime
#print axioms labelPush_posSemidef
end Vienna46
