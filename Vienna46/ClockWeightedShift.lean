module
public import Vienna46.ClockResidueChannel

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι L A : Type} [Fintype ι] [Fintype L] [Fintype A] [DecidableEq L]

noncomputable def weightedShiftPop (p : ℝ → ℝ) (tag : ℝ → L) (cls : A → L)
    (shift w : A → ℝ) (z : ℝ) : ℝ :=
  ∑ a, w a * (if tag (z+shift a) = cls a then p (z+shift a) else 0)

noncomputable def weightedShiftGram (e : ι → ℝ) (tag : ℝ → L) (cls : A → L)
    (shift w : A → ℝ) (G : GramFamily ι Unit Unit) : GramFamily ι Unit Unit :=
  fun z => ∑ a, w a • maskedClockBlock e tag (cls a) G (z+shift a)

omit [Fintype L] in
theorem weightedShiftGram_isometry (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (cls : A → L) (shift w : A → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hiso : IsometryEquation (oneLevelClock e p J) G) :
    IsometryEquation (oneLevelClock e (weightedShiftPop p tag cls shift w) J)
      (weightedShiftGram e tag cls shift w G) := by
  classical
  rintro g ⟨i,u,v⟩ ⟨i',u',v'⟩
  cases u; cases v; cases u'; cases v'
  simp only [weightedShiftGram,Matrix.sum_apply, Matrix.smul_apply, oneLevelClock, Complex.real_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have H (a : A) :
      (∑ j, maskedClockBlock e tag (cls a) G (g-e j+shift a) ((i,(),()),j) ((i',(),()),j)) =
        projectedInputGram (oneLevelClock e (fun z => if tag z = cls a then p z else 0) J)
          (g+shift a) (i,(),()) (i',(),()) := by
    have HH (j : ι) : g-e j+shift a = g+shift a-e j := by ring
    simp_rw [HH]
    exact maskedClockBlock_isometry_general e p tag (cls a) J G hiso (g+shift a) _ _
  simp_rw [H]
  by_cases hi : i=i'
  · subst i'
    have h (a : A) : g+shift a-e i = g-e i+shift a := by ring
    simp [projectedInputGram, oneLevelClock, h, weightedShiftPop, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all
  · simp [projectedInputGram, hi]

omit [Fintype ι] in
theorem weightedShiftGram_channel (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (cls : A → L) (shift w : A → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (S : Finset ℝ) (hS : ∀ z ∉ S, G z = 0)
    (hw : ∀ l, (∑ a, if cls a=l then w a else 0)=1)
    (hJ : ∀ x y, (∑ l, ∑ z ∈ S, maskedClockBlock e tag l G z
      (row x.1 () () x.2) (row y.1 () () y.2)) = J x y) :
    outputChoi (oneLevelClock e (weightedShiftPop p tag cls shift w) J)
      (componentTranslateSupport shift S) (weightedShiftGram e tag cls shift w G) = J := by
  classical
  ext x y
  simp only [outputChoi,oneLevelClock,Fintype.sum_unique,mul_one,Complex.ofReal_one,one_mul,
    weightedShiftGram,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have H (a : A) :
      (∑ z ∈ componentTranslateSupport shift S,
        maskedClockBlock e tag (cls a) G (z+shift a) (row x.1 () () x.2) (row y.1 () () y.2)) =
      ∑ z ∈ S, maskedClockBlock e tag (cls a) G z (row x.1 () () x.2) (row y.1 () () y.2) := by
    calc
      _ = ∑ z ∈ S.image (· - shift a),
          maskedClockBlock e tag (cls a) G (z+shift a) (row x.1 () () x.2) (row y.1 () () y.2) := by
        symm
        apply Finset.sum_subset
        · intro z hz
          exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hz⟩
        · intro z _ hz
          have hh : z + shift a ∉ S := fun h =>
            hz (Finset.mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
          simp [maskedClockBlock,hS _ hh]
      _ = _ := by
        rw [Finset.sum_image (by intro x _ y _ he; linarith)]
        simp
  simp_rw [H]
  let f (l : L) := ∑ z ∈ S, maskedClockBlock e tag l G z
    (row x.1 () () x.2) (row y.1 () () y.2)
  change (∑ a, (w a : ℂ) * f (cls a)) = _
  have HE (a : A) : (w a : ℂ) * f (cls a) = ∑ l, if cls a=l then (w a : ℂ)*f l else 0 := by
    simp
  simp_rw [HE]
  rw [Finset.sum_comm]
  have HF (l : L) (a : A) :
      (if cls a=l then (w a : ℂ)*f l else 0) = ((if cls a=l then w a else 0 : ℝ):ℂ) * f l := by
    split <;> simp
  simp_rw [HF,← Finset.sum_mul,← Complex.ofReal_sum,hw,Complex.ofReal_one,one_mul]
  exact hJ x y

noncomputable def weightedShiftCertificate (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L)
    (cls : A → L) (shift w : A → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    {S : Finset ℝ} {dim : ℝ → ℕ} (G : GramCertificate (oneLevelClock e p J) S dim)
    (hp : ∀ a, 0 ≤ w a) (hw : ∀ l, (∑ a, if cls a=l then w a else 0)=1)
    (hJ : ∀ x y, (∑ l, ∑ z ∈ S, maskedClockBlock e tag l G.family z
      (row x.1 () () x.2) (row y.1 () () y.2)) = J x y) :
    GramCertificate (oneLevelClock e (weightedShiftPop p tag cls shift w) J)
      (componentTranslateSupport shift S) (fun z => (weightedShiftGram e tag cls shift w G.family z).rank) where
  family := weightedShiftGram e tag cls shift w G.family
  offSupport z hz := by
    classical
    unfold weightedShiftGram
    apply Finset.sum_eq_zero
    intro a _
    have H : z + shift a ∉ S := fun hh =>
      hz (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,hh,add_sub_cancel_right _ _⟩⟩)
    ext r r'
    simp [maskedClockBlock,G.offSupport _ H]
  positive z := by
    classical
    unfold weightedShiftGram
    generalize (Finset.univ : Finset A) = s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((maskedClockBlock_psd e tag (cls a) G.family G.positive _).smul (hp a)).add ih
  rank_le _ := le_rfl
  isometry := weightedShiftGram_isometry e p tag cls shift w J G.family G.isometry
  channel := weightedShiftGram_channel e p tag cls shift w J G.family S G.offSupport hw hJ

#print axioms Vienna46.weightedShiftCertificate
end Vienna46

