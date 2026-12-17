module
public import Vienna46.ClockResidueMask

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type} [Fintype ι]

theorem maskedResidues_channel (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (k m : ℕ) (hk : 0 < k) (Δ : ℝ) (hΔ : Δ ≠ 0)
    {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)
    (hJ : ∀ x y, J x y ≠ 0 → bohrGap e x - bohrGap e y ∈ energyLattice ((k:ℝ)*Δ)) :
    ∀ x y, (∑ l, ∑ z ∈ S, maskedClockBlock e (clockResidueTag k m hk Δ) l G.family z
      (row x.1 () () x.2) (row y.1 () () y.2)) = J x y := by
  classical
  intro x y
  have HC : (∑ z ∈ S, G.family z (row x.1 () () x.2) (row y.1 () () y.2)) = J x y := by
    simpa [outputChoi,oneLevelClock] using congrFun (congrFun G.channel x) y
  rw [Finset.sum_comm]
  have H (z : ℝ) :
      (∑ l, maskedClockBlock e (clockResidueTag k m hk Δ) l G.family z
        (row x.1 () () x.2) (row y.1 () () y.2)) =
        if bohrGap e x - bohrGap e y ∈ energyLattice ((k:ℝ)*Δ)
        then G.family z (row x.1 () () x.2) (row y.1 () () y.2) else 0 := by
    by_cases hG : G.family z (row x.1 () () x.2) (row y.1 () () y.2) = 0
    · simp [maskedClockBlock,hG]
    · have ha : plusPop m Δ (z-bohrGap e x) ≠ 0 := fun H =>
        hG (forbiddenClockRow e _ J G.family G.positive G.isometry z x.1 x.2 _ H).1
      have hb : plusPop m Δ (z-bohrGap e y) ≠ 0 := fun H =>
        hG (forbiddenClockRow e _ J G.family G.positive G.isometry z y.1 y.2 _ H).2
      obtain ⟨a,ha⟩ := plusPop_ne_zero _ _ _ ha
      obtain ⟨b,hb⟩ := plusPop_ne_zero _ _ _ hb
      have hh : z-bohrGap e y - (z-bohrGap e x) = bohrGap e x-bohrGap e y := by ring
      have hiff := gridResidues_equal_iff k m hk Δ hΔ b a
      rw [← ha, ← hb, hh] at hiff
      let A := clockResidueTag k m hk Δ (z-bohrGap e x)
      let B := clockResidueTag k m hk Δ (z-bohrGap e y)
      change (∑ l, if A=l ∧ B=l then _ else 0) = _
      by_cases ht : B = A
      · rw [ite_eq_left (hiff.mp ht), Finset.sum_eq_single A]
        · simp [ht]
        · intro l _ hl
          simp [Ne.symm hl]
        · simp
      · rw [ite_eq_right (fun h => ht (hiff.mpr h))]
        exact Finset.sum_eq_zero fun l _ => ite_eq_right (fun h => ht (h.2.trans h.1.symm))
  simp_rw [H]
  by_cases hh : bohrGap e x - bohrGap e y ∈ energyLattice ((k:ℝ)*Δ)
  · simpa [hh] using HC
  · have h0 : J x y = 0 := by by_contra h; exact hh (hJ x y h)
    simp [hh,h0]

#print axioms Vienna46.maskedResidues_channel
end Vienna46

