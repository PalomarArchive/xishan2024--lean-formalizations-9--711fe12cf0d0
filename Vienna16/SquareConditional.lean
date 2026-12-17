module

public import Vienna16.SquareIntermediate

@[expose] public section
namespace Vienna16

theorem compact_away_from_zero {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) (f : X → ℝ) (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, δ ≤ |f x| := by
  by_cases he : s.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn he hf.abs
    exact ⟨|f x|, abs_pos.mpr (hn x hx), fun _ hy => hmin hy⟩
  · exact ⟨1,by norm_num, fun x hx => (he ⟨x,hx⟩).elim⟩

/-- Common zero under the conditional lateral signs used in the rate-interval proof.
No assumptions about uniqueness or connectedness of level sets are needed. -/
theorem square_intermediate_value_conditional (F B : ℝ × ℝ → ℝ)
    (hF : Continuous F) (hB : Continuous B)
    (hbot : ∀ x ∈ Set.Icc (0 : ℝ) 1, F (x,0) < 0)
    (htop : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < F (x,1))
    (hleft : ∀ y ∈ Set.Icc (0 : ℝ) 1, F (0,y) = 0 → B (0,y) < 0)
    (hright : ∀ y ∈ Set.Icc (0 : ℝ) 1, F (1,y) = 0 → 0 < B (1,y)) :
    ∃ p ∈ unitSquare, F p = 0 ∧ B p = 0 := by
  let interval : Set ℝ := Set.Icc 0 1
  let lbad := interval ∩ {y : ℝ | 0 ≤ B (0,y)}
  let rbad := interval ∩ {y : ℝ | B (1,y) ≤ 0}
  have hcontF (a : ℝ) : Continuous (fun r : ℝ => F (a,r)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hcontB (a : ℝ) : Continuous (fun r : ℝ => B (a,r)) :=
    hB.comp (continuous_const.prodMk continuous_id)
  have hlc : IsCompact lbad := isCompact_Icc.inter_right (isClosed_Ici.preimage (hcontB 0))
  have hrc : IsCompact rbad := isCompact_Icc.inter_right (isClosed_Iic.preimage (hcontB 1))
  obtain ⟨dL, hL0, hL⟩ := compact_away_from_zero hlc (fun r => F (0,r))
    (hcontF 0).continuousOn
    (fun r hr hn => not_lt_of_ge hr.2 (hleft r hr.1 hn))
  obtain ⟨dR, hR0, hR⟩ := compact_away_from_zero hrc (fun r => F (1,r))
    (hcontF 1).continuousOn
    (fun r hr hn => not_lt_of_ge hr.2 (hright r hr.1 hn))
  let δ := min dL dR
  have hδ0 : 0 < δ := lt_min hL0 hR0
  obtain ⟨p, hp, hM⟩ := unitSquare_compact.exists_isMaxOn
    ⟨(0,0), by norm_num [unitSquare]⟩ hB.abs.continuousOn
  let A := (|B p| + 1) / δ
  have hA0 : 0 < A := div_pos (by positivity) hδ0
  have hAδ : A * δ = |B p| + 1 := div_mul_cancel₀ _ hδ0.ne'
  let B' (x : ℝ × ℝ) := B x + (2*x.1 - 1) * A * |F x|
  have hB' : Continuous B' := hB.add
    ((((continuous_const.mul continuous_fst).sub continuous_const).mul continuous_const).mul hF.abs)
  have hl (r : ℝ) (hr : r ∈ interval) : B' (0,r) < 0 := by
    have hform : B' (0,r) = B (0,r) - A * |F (0,r)| := by dsimp [B']; ring
    rw [hform]
    by_cases h : B (0,r) < 0
    · exact (sub_le_self _ (mul_nonneg hA0.le (abs_nonneg _))).trans_lt h
    · have hd := (min_le_left dL dR).trans (hL r ⟨hr, not_lt.mp h⟩)
      have hA := mul_le_mul_of_nonneg_left hd hA0.le
      rw [hAδ] at hA
      have hb : |B (0,r)| ≤ |B p| := hM ⟨by norm_num, hr⟩
      linarith [le_abs_self (B (0,r))]
  have hr (r : ℝ) (hri : r ∈ interval) : 0 < B' (1,r) := by
    have hform : B' (1,r) = B (1,r) + A * |F (1,r)| := by dsimp [B']; ring
    rw [hform]
    by_cases h : 0 < B (1,r)
    · exact h.trans_le (le_add_of_nonneg_right (mul_nonneg hA0.le (abs_nonneg _)))
    · have hd := (min_le_right dL dR).trans (hR r ⟨hri, not_lt.mp h⟩)
      have hA := mul_le_mul_of_nonneg_left hd hA0.le
      rw [hAδ] at hA
      have hb : |B (1,r)| ≤ |B p| := hM ⟨by norm_num, hri⟩
      linarith [neg_le_abs (B (1,r))]
  obtain ⟨q, hq, hBq, hFq⟩ := square_intermediate_value B' F hB'.continuousOn hF.continuousOn
    hl hr hbot htop
  refine ⟨q, hq, hFq, ?_⟩
  simpa [B', hFq] using hBq

end Vienna16

#print axioms Vienna16.square_intermediate_value_conditional

