module
public import Vienna46.ClockPhysical

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Average the clock spectral components in the one-occupied-level Gram model. -/
noncomputable def clockAveragePop (d : GramData ι κ Unit) (a : ℝ) : ℝ :=
  ∑ l, d.clockWeight l * (d.clockOverlap a l l).re

def selectClockRow (l : κ) (r : ClockRow ι) : Row ι κ Unit :=
  ((r.1.1,l,()),r.2)

noncomputable def clockAverageGram (d : GramData ι κ Unit) (G : GramFamily ι κ Unit) :
    GramFamily ι Unit Unit :=
  fun z => ∑ l, d.clockWeight l • (G z).submatrix (selectClockRow l) (selectClockRow l)

omit [Fintype ι] in
theorem clockAverageGram_positive (d : GramData ι κ Unit) (G : GramFamily ι κ Unit)
    (hp : ∀ l, 0 ≤ d.clockWeight l) (hG : ∀ z, (G z).PosSemidef) (z : ℝ) :
    (clockAverageGram d G z).PosSemidef := by
  classical
  unfold clockAverageGram
  have step (l : κ) : (d.clockWeight l •
      (G z).submatrix (selectClockRow l) (selectClockRow l)).PosSemidef :=
    ((hG z).submatrix _).smul (hp l)
  generalize (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert l s hl ih =>
    rw [Finset.sum_insert hl]
    exact (step l).add ih

theorem clockAverageGram_isometry (d : GramData ι κ Unit) (G : GramFamily ι κ Unit)
    (haux : d.auxiliaryEnergy () = 0)
    (hr : ∀ a l, ((d.clockOverlap a l l).re : ℂ) = d.clockOverlap a l l)
    (hiso : IsometryEquation d G) :
    IsometryEquation (oneLevelClock d.systemEnergy (clockAveragePop d) d.choi)
      (clockAverageGram d G) := by
  classical
  rintro g ⟨i,u,v⟩ ⟨i',u',v'⟩
  cases u; cases v; cases u'; cases v'
  simp only [clockAverageGram, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    oneLevelClock]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, l]
    rw [← Finset.smul_sum]
  have H (l : κ) :
      (∑ j, G (g - d.systemEnergy j) (selectClockRow l ((i,(),()),j))
          (selectClockRow l ((i',(),()),j))) =
        projectedInputGram d g (i,l,()) (i',l,()) := hiso g (i,l,()) (i',l,())
  simp_rw [H]
  by_cases hi : i=i'
  · simp only [projectedInputGram, hi, and_true, haux,
      sub_zero, ite_true, clockAveragePop, Complex.ofReal_sum, Complex.ofReal_mul, hr, Complex.real_smul]
  · simp [projectedInputGram, hi]

omit [Fintype ι] in
theorem clockAverageGram_choi (d : GramData ι κ Unit) (G : GramFamily ι κ Unit)
    (haux : d.auxiliaryWeight () = 1) (S : Finset ℝ) :
    outputChoi (oneLevelClock d.systemEnergy (clockAveragePop d) d.choi) S
      (clockAverageGram d G) = outputChoi d S G := by
  ext x y
  simp [outputChoi, oneLevelClock, clockAverageGram, Matrix.sum_apply, row,
    selectClockRow, Matrix.smul_apply, Matrix.submatrix_apply, Complex.real_smul, haux]

noncomputable def clockAverageCertificate (d : GramData ι κ Unit)
    {S : Finset ℝ} {dim : ℝ → ℕ} (G : GramCertificate d S dim)
    (hp : ∀ l, 0 ≤ d.clockWeight l)
    (haux : d.auxiliaryEnergy () = 0) (hq : d.auxiliaryWeight () = 1)
    (hr : ∀ a l, ((d.clockOverlap a l l).re : ℂ) = d.clockOverlap a l l) :
    GramCertificate (oneLevelClock d.systemEnergy (clockAveragePop d) d.choi) S
      (fun z => (clockAverageGram d G.family z).rank) where
  family := clockAverageGram d G.family
  offSupport z hz := by simp [clockAverageGram, G.offSupport z hz]
  positive := clockAverageGram_positive d G.family hp G.positive
  rank_le := fun _ => le_rfl
  isometry := clockAverageGram_isometry d G.family haux hr G.isometry
  channel := (clockAverageGram_choi d G.family hq S).trans G.channel

#print axioms Vienna46.clockAverageCertificate
end Vienna46

