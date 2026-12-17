module
public import Vienna46.ClockSDP
public import Vienna46.Factorization

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type} [Fintype ι]
noncomputable section

def finiteClockPopulation (A : Finset ℝ) (p : ↥A → ℝ) (a : ℝ) : ℝ := by
  classical
  exact if h : a ∈ A then p ⟨a,h⟩ else 0

abbrev FiniteClockFactors (e : ι → ℝ) (A : Finset ℝ) :=
  ↥(clockEnvSupport e A) → Matrix (ClockRow ι) (Fin (Fintype.card (ClockRow ι))) ℂ

def finiteClockFactorFamily (e : ι → ℝ) (A : Finset ℝ)
    (B : FiniteClockFactors e A) : GramFamily ι Unit Unit := by
  classical
  exact fun z => if h : z ∈ clockEnvSupport e A then B ⟨z,h⟩ * (B ⟨z,h⟩)ᴴ else 0

/-- Finite population variables and fixed-width Gram factors. The factor
width is just a size for a PSD witness, not a rank restriction or a
restriction on the physical auxiliary system. -/
def HasFiniteClockFactors (e : ι → ℝ) (A : Finset ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) : Prop :=
  ∃ (p : ↥A → ℝ) (B : FiniteClockFactors e A),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
    (∀ g : ↥(clockIsoSupport e A), ∀ b b' : Branch ι Unit Unit,
       (∑ j, finiteClockFactorFamily e A B (g.val-e j) (b,j) (b',j)) =
       projectedInputGram (oneLevelClock e (finiteClockPopulation A p) J) g.val b b') ∧
    outputChoi (oneLevelClock e (finiteClockPopulation A p) J)
      (clockEnvSupport e A) (finiteClockFactorFamily e A B) = J

/-- Replace the PSD predicates by existential finite Gram factorizations
without changing any of the exact population, isometry and Choi equations. -/
theorem fixedClockSDP_iff_finite_factors (e : ι → ℝ) (A : Finset ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    Nonempty (FixedClockSDP e A J) ↔ HasFiniteClockFactors e A J := by
  classical
  constructor
  · rintro ⟨F⟩
    let p : ↥A → ℝ := fun a => F.p a.val
    have hp : finiteClockPopulation A p = F.p := by
      funext a
      by_cases h : a ∈ A
      · simp [finiteClockPopulation,h,p]
      · simp [finiteClockPopulation,h,F.pop_support a h]
    have hG (z : ↥(clockEnvSupport e A)) :
        ∃ B : Matrix (ClockRow ι) (Fin (Fintype.card (ClockRow ι))) ℂ,
            B * Bᴴ = F.family z.val :=
      exists_gram_factor_width _ (F.positive z.val z.property) _ (Matrix.rank_le_card_width _)
    choose B hB using hG
    have hf : finiteClockFactorFamily e A B = F.family := by
      funext z
      by_cases h : z ∈ clockEnvSupport e A
      · simpa [finiteClockFactorFamily,h] using hB ⟨z,h⟩
      · simp [finiteClockFactorFamily,h,F.gram_support z h]
    refine ⟨p,B,fun a => F.pop_nonneg a.val a.property,?_,?_,?_⟩
    · simpa only [p,Finset.sum_coe_sort] using F.pop_norm
    · intro g b b'
      rw [hf,hp]
      exact F.isometry g.val g.property b b'
    · rw [hf,hp]
      exact F.channel
  · rintro ⟨p,B,hp,hn,hi,hJ⟩
    refine ⟨{
      p := finiteClockPopulation A p
      family := finiteClockFactorFamily e A B
      pop_support := fun a ha => by simp [finiteClockPopulation,ha]
      pop_nonneg := fun a ha => by simpa [finiteClockPopulation,ha] using hp ⟨a,ha⟩
      pop_norm := ?_
      gram_support := fun a ha => by simp [finiteClockFactorFamily,ha]
      positive := fun z hz => by
        simpa [finiteClockFactorFamily,hz] using Matrix.posSemidef_self_mul_conjTranspose (B ⟨z,hz⟩)
      isometry := fun g hg b b' => hi ⟨g,hg⟩ b b'
      channel := hJ }⟩
    rw [← Finset.sum_coe_sort]
    simpa [finiteClockPopulation] using hn

#print axioms Vienna46.fixedClockSDP_iff_finite_factors
end
end Vienna46
