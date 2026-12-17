module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Vienna16

open Set Filter Topology

/-- The asymptotic cost per copy, with the zero-copy term excluded. -/
noncomputable def copyRate (C : ℕ → ℝ) : ℝ :=
  sInf ((fun n : ℕ => C n / (n : ℝ)) '' Ici 1)

/-- Independent preparations give the linear upper bound for a subadditive
cost sequence. This statement does not assume that the optimum is attained. -/
theorem cost_le_copies_mul {C : ℕ → ℝ} (hsub : Subadditive C)
    (hzero : C 0 = 0) (n : ℕ) : C n ≤ (n : ℝ) * C 1 := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    calc
      C (n + 1) ≤ C n + C 1 := hsub n 1
      _ ≤ (n : ℝ) * C 1 + C 1 := add_le_add_left ih _
      _ = ((n + 1 : ℕ) : ℝ) * C 1 := by push_cast; ring

/-- Once the Pauli-circuit lower bound and disjoint concatenation have been
established, the normalized costs converge to the infimum over positive copy
counts. Both bounds on the limit retain the constants of those estimates. -/
theorem normalized_cost_limit {C : ℕ → ℝ} {l : ℝ} (hsub : Subadditive C)
    (hl : ∀ n : ℕ, (n : ℝ) * l ≤ C n) :
    Tendsto (fun n : ℕ => C n / (n : ℝ)) atTop (𝓝 (copyRate C)) ∧
      l ≤ copyRate C ∧ copyRate C ≤ C 1 := by
  have hratio {n : ℕ} (hn : 0 < n) : l ≤ C n / (n : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).2
    simpa [mul_comm] using hl n
  have hbdd : BddBelow (range (fun n : ℕ => C n / (n : ℝ))) := by
    refine ⟨min l 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (min_le_left l 0).trans (hratio hn)
  have heq : hsub.lim = copyRate C := by
    rw [Subadditive.lim, copyRate]
  refine ⟨heq ▸ hsub.tendsto_lim hbdd, ?_, ?_⟩
  · unfold copyRate
    apply le_csInf
    · exact ⟨C 1 / (1 : ℕ), 1, by simp, by simp⟩
    · rintro _ ⟨n, hn, rfl⟩
      exact hratio (show 0 < n from hn)
  · simpa [← heq] using hsub.lim_le_div hbdd (n := 1) (by decide)

end Vienna16
