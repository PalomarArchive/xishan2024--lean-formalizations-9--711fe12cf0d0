module
public import Vienna46.SchurRationalOuterCover

@[expose] public section
namespace Vienna46

/-- Uniform integer grid size for tolerance `1/(n+1)`. No search over
real radii or non-effective choice of grid fineness is needed. -/
def schurCoverGridSize (c n : ℕ) : ℕ := 8 * (2 * c + 1) * (n + 1)

theorem schurCoverGridSize_pos (c n : ℕ) : 0 < schurCoverGridSize c n := by
  unfold schurCoverGridSize
  positivity

theorem schurCoverGridSize_exact (c n : ℕ) :
    (2 : ℝ) / (schurCoverGridSize c n : ℝ) =
      (1 / ((n : ℝ) + 1)) * (1 / (2 * (c : ℝ) + 1)) / 4 := by
  push_cast [schurCoverGridSize]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hc : 0 < 2 * (c : ℝ) + 1 := by positivity
  field_simp; ring

/-- The compact/closed test works by enumerating this single explicit
natural sequence. Intersection decidability is a separate obligation. -/
theorem schur_sequence_cover_disjoint_iff {X : Type*} [MetricSpace X]
    {C A : Set X} (hc : IsCompact C) (hne : C.Nonempty) (ha : IsClosed A)
    (cover : ℕ → Set X) (K : ℝ)
    (hcover : ∀ n, C ⊆ cover n)
    (hexcess : ∀ n x, x ∈ cover n → Metric.infDist x C ≤ K / ((n : ℝ) + 1)) :
    Disjoint C A ↔ ∃ n, Disjoint (cover n) A := by
  constructor
  · intro h
    obtain ⟨ε,hε,hsep⟩ := schur_positive_infDist_separation hc hne ha h
    obtain ⟨n,hn⟩ := exists_nat_gt (K / ε)
    have hn' : 0 < (n : ℝ) + 1 := by positivity
    have hstrict : K / ((n : ℝ) + 1) < ε := by
      apply (div_lt_iff₀ hn').mpr
      have hh := (div_lt_iff₀ hε).mp hn
      nlinarith
    exact ⟨n, schur_outer_cover_disjoint (hexcess n) hsep hstrict⟩
  · rintro ⟨n, hn⟩
    exact hn.mono_left (hcover n)

#print axioms schurCoverGridSize_exact
#print axioms schur_sequence_cover_disjoint_iff
end Vienna46
