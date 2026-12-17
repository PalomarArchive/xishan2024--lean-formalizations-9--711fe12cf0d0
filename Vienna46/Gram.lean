module

public import Vienna46.EnergyTables
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace Vienna46

open scoped BigOperators Matrix ComplexOrder

abbrev Branch (ι κ η : Type) := ι × κ × η
abbrev Row (ι κ η : Type) := Branch ι κ η × ι

def row {ι κ η : Type} (i : ι) (l : κ) (h : η) (j : ι) : Row ι κ η :=
  ((i,l,h),j)

/-- Input of the energy-resolved Gram problem. The clock matrix uses the
entry convention \(\langle u_{l'}|\Pi_a|u_l\rangle\). -/
structure GramData (ι κ η : Type) where
  systemEnergy : ι → ℝ
  auxiliaryEnergy : η → ℝ
  clockOverlap : ℝ → κ → κ → ℂ
  clockWeight : κ → ℝ
  auxiliaryWeight : η → ℝ
  choi : Matrix (ι × ι) (ι × ι) ℂ

variable {ι κ η ε : Type} [Fintype ι] [Fintype κ] [Fintype η]

/-- Clock overlap from the coordinates of eigenvectors of the input clock state
in a fixed clock energy eigenbasis; repeated energies are allowed. -/
noncomputable def spectralOverlap [Fintype ε] (energy : ε → ℝ)
    (clockVector : κ → ε → ℂ) (a : ℝ) (l l' : κ) : ℂ :=
  ∑ q, if energy q = a then clockVector l q * star (clockVector l' q) else 0

noncomputable def projectedInputGram (d : GramData ι κ η) (g : ℝ)
    (r r' : Branch ι κ η) : ℂ := by
  classical
  exact
  if r.1 = r'.1 ∧ r.2.2 = r'.2.2 then
    d.clockOverlap (g - d.systemEnergy r.1 - d.auxiliaryEnergy r.2.2) r.2.1 r'.2.1
  else 0

abbrev GramFamily (ι κ η : Type) := ℝ → Matrix (Row ι κ η) (Row ι κ η) ℂ

def IsometryEquation (d : GramData ι κ η) (G : GramFamily ι κ η) : Prop :=
  ∀ (g : ℝ) (r r' : Branch ι κ η),
    (∑ j, G (g - d.systemEnergy j) (r,j) (r',j)) = projectedInputGram d g r r'

/-- Choi coefficient after tracing out the environment and averaging inputs. -/
noncomputable def outputChoi (d : GramData ι κ η) (support : Finset ℝ)
    (G : GramFamily ι κ η) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun x y => ∑ z ∈ support, ∑ l, ∑ h,
    ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
      G z (row x.1 l h x.2) (row y.1 l h y.2)

structure GramCertificate (d : GramData ι κ η) (support : Finset ℝ)
    (dim : ℝ → ℕ) where
  family : GramFamily ι κ η
  offSupport : ∀ z ∉ support, family z = 0
  positive : ∀ z, (family z).PosSemidef
  rank_le : ∀ z, (family z).rank ≤ dim z
  isometry : IsometryEquation d family
  channel : outputChoi d support family = d.choi

abbrev Amplitudes (ι κ η : Type) (dim : ℝ → ℕ) :=
  (z : ℝ) → Matrix (Row ι κ η) (Fin (dim z)) ℂ

/-- Inner product convention uses the amplitude in the first row and the
conjugate amplitude in the second row, as does the manuscript. -/
noncomputable def amplitudeGram {dim : ℝ → ℕ} (A : Amplitudes ι κ η dim) :
    GramFamily ι κ η :=
  fun z => A z * (A z)ᴴ

omit [Fintype ι] [Fintype κ] [Fintype η] in
theorem amplitudeGram_apply {dim : ℝ → ℕ} (A : Amplitudes ι κ η dim)
    (z : ℝ) (r r' : Row ι κ η) :
    amplitudeGram A z r r' = ∑ k, A z r k * star (A z r' k) := by
  simp [amplitudeGram, Matrix.mul_apply]

theorem amplitudeGram_posSemidef {dim : ℝ → ℕ} (A : Amplitudes ι κ η dim) (z : ℝ) :
    (amplitudeGram A z).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem amplitudeGram_rank_le {dim : ℝ → ℕ} (A : Amplitudes ι κ η dim) (z : ℝ) :
    (amplitudeGram A z).rank ≤ dim z := by
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (A z))

/-- Equations directly on the coordinate amplitudes on the energy spaces.
The first is preservation of the input Gram within each total-energy sector;
the second specifies the reduced channel on a complete basis of matrix units. -/
structure AmplitudeCertificate (d : GramData ι κ η) (support : Finset ℝ)
    (dim : ℝ → ℕ) where
  amplitude : Amplitudes ι κ η dim
  offSupport : ∀ z ∉ support, amplitude z = 0
  isometry : ∀ (g : ℝ) (r r' : Branch ι κ η),
    (∑ j, ∑ k,
      amplitude (g - d.systemEnergy j) (r,j) k *
      star (amplitude (g - d.systemEnergy j) (r',j) k)) =
      projectedInputGram d g r r'
  channel : ∀ x y,
    (∑ z ∈ support, ∑ l, ∑ h,
      ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
      (∑ k, amplitude z (row x.1 l h x.2) k *
        star (amplitude z (row y.1 l h y.2) k))) = d.choi x y

/-- Energy-resolved coordinate amplitudes give feasible positive Gram matrices
with exactly the necessary environment rank upper bound. -/
noncomputable def AmplitudeCertificate.toGram {d : GramData ι κ η}
    {support : Finset ℝ} {dim : ℝ → ℕ} (A : AmplitudeCertificate d support dim) :
    GramCertificate d support dim where
  family := amplitudeGram A.amplitude
  offSupport z hz := by simp [amplitudeGram, A.offSupport z hz]
  positive := amplitudeGram_posSemidef A.amplitude
  rank_le := amplitudeGram_rank_le A.amplitude
  isometry g r r' := by simpa only [amplitudeGram_apply] using A.isometry g r r'
  channel := by
    ext x y
    simpa only [outputChoi, amplitudeGram_apply] using A.channel x y

/-- A row with zero diagonal in a positive semidefinite energy block vanishes,
the support rule used by the fixed-copy clock test. -/
theorem gram_zero_diag_row {G : Matrix (Row ι κ η) (Row ι κ η) ℂ}
    (h : G.PosSemidef) {r : Row ι κ η} (hr : G r r = 0) (r' : Row ι κ η) :
    G r' r = 0 := by
  classical
  let v : Row ι κ η → ℂ := Pi.single r 1
  have hv : G *ᵥ v = 0 := by
    apply (h.dotProduct_mulVec_zero_iff (x := v)).mp
    simp [v, Matrix.mulVec, dotProduct, hr, Pi.single_apply]
  simpa [v, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hv r'

end Vienna46

#print axioms Vienna46.AmplitudeCertificate.toGram
#print axioms Vienna46.gram_zero_diag_row

