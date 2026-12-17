module
public import Vienna46.ClockEnergyLabels

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι L : Type} [Fintype ι] [Fintype L]

/-- This finite test is indexed by labels, which need not be distinct as
energies. Its push-forward is the actual fixed-support clock test. -/
structure LabeledClockSDP (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) where
  p : L → ℝ
  gram : ClockEnvLabel ι L → Matrix (ClockRow ι) (ClockRow ι) ℂ
  pop_nonneg : ∀ l, 0 ≤ p l
  pop_norm : (∑ l, p l) = 1
  positive : ∀ l, (gram l).PosSemidef
  isometry : ∀ s : ClockTimeLabel ι L, ∀ b b' : Branch ι Unit Unit,
    (∑ j, labelPush (clockEnvLabelEnergy e a) gram (clockTimeLabelEnergy e a s-e j)
      (b,j) (b',j)) =
      projectedInputGram (oneLevelClock e (labelPush a p) J) (clockTimeLabelEnergy e a s) b b'
  channel : ∀ x y : ι × ι,
    (∑ l, gram l (row x.1 () () x.2) (row y.1 () () y.2)) = J x y

theorem clock_labeled_choi (e : ι → ℝ) (a : L → ℝ) (p : ℝ → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : ClockEnvLabel ι L → Matrix (ClockRow ι) (ClockRow ι) ℂ) (x y : ι × ι) :
    outputChoi (oneLevelClock e p J) (clockEnvSupport e (labelImage a))
      (labelPush (clockEnvLabelEnergy e a) G) x y =
      ∑ l, G l (row x.1 () () x.2) (row y.1 () () y.2) := by
  classical
  simp only [outputChoi,oneLevelClock,mul_one,Complex.ofReal_one,one_mul,Fintype.sum_unique]
  change (∑ z ∈ clockEnvSupport e (labelImage a),
    labelPush (clockEnvLabelEnergy e a) G z (row x.1 () () x.2) (row y.1 () () y.2)) = _
  simp_rw [labelPush_matrix_apply]
  rw [← labelImage_clockEnv, labelPush_total]

theorem labeledClockSDP_iff_fixed (e : ι → ℝ) (a : L → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    Nonempty (LabeledClockSDP e a J) ↔ Nonempty (FixedClockSDP e (labelImage a) J) := by
  classical
  let Z := clockEnvLabelEnergy e a
  constructor
  · rintro ⟨F⟩
    refine ⟨⟨labelPush a F.p, labelPush Z F.gram,
      fun x hx => labelPush_off a F.p hx,
      fun x _ => Finset.sum_nonneg (fun l _ => F.pop_nonneg l),
      (labelPush_total a F.p).trans F.pop_norm, ?_, ?_, ?_, ?_⟩⟩
    · intro z hz
      exact labelPush_off Z F.gram (by simpa [Z,labelImage_clockEnv] using hz)
    · intro z _
      exact labelPush_posSemidef Z F.gram F.positive z
    · intro g hg b b'
      rw [← labelImage_clockTime, mem_labelImage] at hg
      obtain ⟨s,rfl⟩ := hg
      exact F.isometry s b b'
    · ext x y
      exact (clock_labeled_choi e a (labelPush a F.p) J F.gram x y).trans (F.channel x y)
  · rintro ⟨F⟩
    let p := labelLift a F.p
    let G := labelLift Z F.family
    have hp : labelPush a p = F.p := funext (labelPush_lift a F.p F.pop_support)
    have hG : labelPush Z G = F.family := by
      funext z
      exact labelPush_lift Z F.family
        (fun x hx => F.gram_support x (by simpa [Z,labelImage_clockEnv] using hx)) z
    refine ⟨⟨p,G,?_,?_,?_,?_,?_⟩⟩
    · intro x
      dsimp [p,labelLift]
      split
      · exact F.pop_nonneg _ ((mem_labelImage a _).mpr ⟨x,rfl⟩)
      · exact le_rfl
    · rw [← labelPush_total a p,hp]
      exact F.pop_norm
    · intro x
      dsimp [G,labelLift]
      split
      · apply F.positive
        rw [← labelImage_clockEnv]
        exact (mem_labelImage Z _).mpr ⟨x,rfl⟩
      · exact Matrix.PosSemidef.zero
    · intro s b b'
      rw [show labelPush (clockEnvLabelEnergy e a) G = F.family from hG,hp]
      apply F.isometry
      rw [← labelImage_clockTime]
      exact (mem_labelImage (clockTimeLabelEnergy e a) _).mpr ⟨s,rfl⟩
    · intro x y
      rw [← clock_labeled_choi e a F.p J G x y,
        show labelPush (clockEnvLabelEnergy e a) G = F.family from hG, F.channel]

#print axioms labeledClockSDP_iff_fixed

end Vienna46
