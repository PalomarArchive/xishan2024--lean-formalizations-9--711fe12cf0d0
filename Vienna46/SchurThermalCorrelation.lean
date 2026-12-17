module
public import Vienna46.ZeroWorkEndpoint
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix

/-- Normalized Hilbert--Schmidt correlation of two matrices. -/
noncomputable def schurBlockCorrelation {D : Type*} [Fintype D]
    (U V : Matrix D D ℂ) : ℂ :=
  (∑ a, ∑ b, star (U b a) * V b a) / (Fintype.card D : ℂ)

/-- A controlled block environment with constant per-vector population
  in each labelled thermal block produces the weighted trace correlations. -/
theorem schur_thermal_block_correlation
    {J I : Type*} [Fintype J] {D : J → Type*} [∀ j, Fintype (D j)]
    (π : J → ℝ) (U : ∀ j, I → Matrix (D j) (D j) ℂ) (i k : I) :
    (∑ j, ∑ a, ∑ b, ((π j : ℂ) / Fintype.card (D j)) *
      (star (U j i b a) * U j k b a)) =
    ∑ j, (π j : ℂ) * schurBlockCorrelation (U j i) (U j k) := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [schurBlockCorrelation, ← Finset.mul_sum]
  ring

theorem schur_block_boltzmann_mass (π : ℝ) (d : ℕ) (hπ : 0 < π) (hd : 0 < d) :
    Real.exp (-(-Real.log (π / d))) * d = π := by
  rw [neg_neg, Real.exp_log (div_pos hπ (by exact_mod_cast hd))]
  exact div_mul_cancel₀ _ (by exact_mod_cast hd.ne')

/-- The finite diagonal/basis form of the contraction estimate: coordinate
  expectations differ by at most the ℓ¹ distance of their populations. -/
theorem schur_expectation_l1_bound {D : Type*} [Fintype D]
    (p q : D → ℝ) (z : D → ℂ) (hz : ∀ a, ‖z a‖ ≤ 1) :
    ‖(∑ a, (p a : ℂ) * z a) - ∑ a, (q a : ℂ) * z a‖ ≤ ∑ a, |p a - q a| := by
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul, ← Complex.ofReal_sub]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz a)

/-- Gibbs dominance gives the manuscript's quantitative trace-distance bound
in a simultaneous eigenbasis (stationary ancillary state). -/
theorem schur_gibbs_population_l1_bound {D : Type*} [Fintype D]
    (p q : D → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (ht : ∑ a, q a = 1)
    (hdom : ∀ a, Real.exp (-w) * p a ≤ q a) :
    (∑ a, |p a - q a|) ≤ 2 * (1 - Real.exp (-w)) := by
  let t := Real.exp (-w)
  have h1 : t ≤ 1 := by dsimp [t]; simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hw)
  have hsum : ∑ a, (p a - t * p a + (q a - t * p a)) = 2 * (1 - t) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ht]
    ring
  rw [← hsum]
  apply Finset.sum_le_sum
  intro a _
  have hpos : 0 ≤ p a - t * p a := sub_nonneg.mpr (mul_le_of_le_one_left (hp a) h1)
  have hpos' : 0 ≤ q a - t * p a := sub_nonneg.mpr (hdom a)
  apply abs_le.mpr
  constructor <;> linarith

#print axioms Vienna46.schur_thermal_block_correlation
#print axioms Vienna46.schur_block_boltzmann_mass
#print axioms Vienna46.schur_expectation_l1_bound
#print axioms Vienna46.schur_gibbs_population_l1_bound
end Vienna46

