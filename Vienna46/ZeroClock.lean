module
public import Vienna46.ClockSupport

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {ι : Type} [Fintype ι]

def dropClockRow (r : ClockRow ι) : ι × ι := (r.1.1,r.2)

noncomputable def zeroClockMask (e : ι → ℝ) (z : ℝ) (x : ι × ι) : ℂ := by
  classical
  exact if e x.1 - e x.2 = z then 1 else 0

noncomputable def zeroClockFamily (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) :
    GramFamily ι Unit Unit := fun z =>
  Matrix.of fun r r' => zeroClockMask e z (dropClockRow r) *
    J (dropClockRow r) (dropClockRow r') * zeroClockMask e z (dropClockRow r')

theorem zeroClockFamily_psd (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hJ : J.PosSemidef) (z : ℝ) : (zeroClockFamily e J z).PosSemidef := by
  obtain ⟨A,hA⟩ := exists_gram_factor_width J hJ J.rank (le_refl _)
  let B : Matrix (ClockRow ι) (Fin J.rank) ℂ :=
    fun r k => zeroClockMask e z (dropClockRow r) * A (dropClockRow r) k
  have hB : zeroClockFamily e J z = B * Bᴴ := by
    classical
    ext r r'
    simp only [zeroClockFamily, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← congrFun (congrFun hA (dropClockRow r)) (dropClockRow r'), Matrix.mul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    have hm : star (zeroClockMask e z (dropClockRow r')) = zeroClockMask e z (dropClockRow r') := by
      unfold zeroClockMask
      split <;> simp
    simp only [B, Matrix.conjTranspose_apply, star_mul, hm]
    ring
  rw [hB]
  exact Matrix.posSemidef_self_mul_conjTranspose B

noncomputable def zeroClockPop (a : ℝ) : ℝ := by
  classical
  exact if a = 0 then 1 else 0

noncomputable def bohrGaps (e : ι → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun x : ι × ι => e x.1 - e x.2)

theorem zeroClockFamily_choi (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hcov : ∀ x y, e x.1 - e x.2 ≠ e y.1 - e y.2 → J x y = 0) :
    outputChoi (oneLevelClock e zeroClockPop J) (bohrGaps e) (zeroClockFamily e J) = J := by
  classical
  ext x y
  simp only [outputChoi, oneLevelClock, mul_one, Complex.ofReal_one, one_mul,
    Fintype.sum_unique, zeroClockFamily, Matrix.of_apply]
  change (∑ z ∈ bohrGaps e, zeroClockMask e z x * J x y * zeroClockMask e z y) = J x y
  by_cases h : e x.1 - e x.2 = e y.1 - e y.2
  · rw [Finset.sum_eq_single (e x.1 - e x.2)]
    · simp [zeroClockMask, h]
    · intro z _ hz
      simp [zeroClockMask, Ne.symm hz]
    · intro H
      apply False.elim
      exact H (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  · simp [hcov x y h]

theorem zeroClockFamily_isometry (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hcov : ∀ x y, e x.1 - e x.2 ≠ e y.1 - e y.2 → J x y = 0)
    (htr : by classical exact ∀ i i', (∑ j, J (i,j) (i',j)) = (if i=i' then 1 else 0)) :
    IsometryEquation (oneLevelClock e zeroClockPop J) (zeroClockFamily e J) := by
  classical
  rintro g ⟨i,_,_⟩ ⟨i',_,_⟩
  simp only [zeroClockFamily, Matrix.of_apply, projectedInputGram, oneLevelClock]
  change (∑ j, zeroClockMask e (g-e j) (i,j) * J (i,j) (i',j) *
      zeroClockMask e (g-e j) (i',j)) =
    (if i = i' ∧ True then (zeroClockPop (g-e i-0) : ℂ) else 0)
  have hm (i j : ι) : e i - e j = g - e j ↔ g - e i = 0 := by
    constructor <;> intro h <;> linarith
  by_cases h : i = i'
  · subst i'
    by_cases hg : g-e i = 0 <;> simp [zeroClockMask, zeroClockPop, hm, hg, htr]
  · rw [ite_eq_right (fun hc => h hc.1)]
    by_cases hi : e i = e i'
    · by_cases hg : g-e i' = 0 <;> simp [zeroClockMask, hm, hi, hg, htr, h]
    · apply Finset.sum_eq_zero
      intro j _
      have hz : e i - e j ≠ e i' - e j := by
        intro hn
        apply hi
        linarith
      simp [hcov (i,j) (i',j) hz]


/-- Zero clock copies suffice exactly when the Choi matrix respects the
Bohr-gap blocks, at the level of finite-support rank-bounded Gram certificates. -/
theorem zeroClock_iff_bohr_covariance (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (hJ : J.PosSemidef)
    (htr : by classical exact ∀ i i', (∑ j, J (i,j) (i',j)) = (if i=i' then 1 else 0)) :
    (∃ S dim, Nonempty (GramCertificate (oneLevelClock e zeroClockPop J) S dim)) ↔
      ∀ x y, e x.1 - e x.2 ≠ e y.1 - e y.2 → J x y = 0 := by
  classical
  constructor
  · rintro ⟨S, _dim, ⟨G⟩⟩ x y h
    by_contra hxy
    obtain ⟨a,b,ha,hb,hab⟩ :=
      choi_nonzero_requires_clock_difference e zeroClockPop J G.family S G.positive
        G.isometry G.channel x y hxy
    have H (w : ℝ) (hw : zeroClockPop w ≠ 0) : w = 0 := by
      by_contra hn
      exact hw (by simp [zeroClockPop, hn])
    rw [H a ha, H b hb, sub_zero, sub_eq_zero] at hab
    exact h hab
  · intro h
    refine ⟨bohrGaps e, fun z => (zeroClockFamily e J z).rank,
      ⟨{ family := zeroClockFamily e J
         offSupport := ?_
         positive := zeroClockFamily_psd e J hJ
         rank_le := fun _ => le_rfl
         isometry := zeroClockFamily_isometry e J h htr
         channel := zeroClockFamily_choi e J h }⟩⟩
    intro z hz
    ext r r'
    have hh : e (dropClockRow r).1 - e (dropClockRow r).2 ≠ z := by
      intro hm
      exact hz (Finset.mem_image.mpr ⟨dropClockRow r, Finset.mem_univ _,hm⟩)
    simp [zeroClockFamily, zeroClockMask, hh]

#print axioms Vienna46.zeroClock_iff_bohr_covariance
#print axioms Vienna46.zeroClockFamily_psd
#print axioms Vienna46.zeroClockFamily_choi
#print axioms Vienna46.zeroClockFamily_isometry
end Vienna46

