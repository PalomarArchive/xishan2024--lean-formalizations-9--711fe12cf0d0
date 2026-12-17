module
public import Vienna46.ClockBins

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}

noncomputable def gridSupport (Q : ClockGrid e Δ A M) (m : ℕ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun x : A × Fin (m+2*M+1) => gridEnergy Q x.1 x.2)

omit [Fintype ι] [Fintype T] in
theorem gramFromBins_choi (Q : ClockGrid e Δ A M) (hΔ : Δ ≠ 0)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (B : ClockBins ι A M m) :
    outputChoi (oneLevelClock e (plusPop m Δ) J) (gridSupport Q m) (gramFromBins Q B) =
      fun x y => ∑ a, B a (row x.1 () () x.2) (row y.1 () () y.2) := by
  classical
  ext x y
  simp only [outputChoi, oneLevelClock, Fintype.sum_unique, mul_one, Complex.ofReal_one, one_mul]
  rw [gridSupport, Finset.sum_image (fun _ _ _ _ H => gridEnergy_injective Q hΔ H)]
  simp_rw [gramFromBins_sample Q hΔ B]

omit [Fintype ι] [Fintype T] in
theorem gramFromBins_offSupport (Q : ClockGrid e Δ A M) (B : ClockBins ι A M m)
    (z : ℝ) (hz : z ∉ gridSupport Q m) : gramFromBins Q B z = 0 := by
  classical
  unfold gramFromBins
  apply Finset.sum_eq_zero
  intro x _
  exact ite_eq_right (fun H => hz (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,H⟩))

omit [Fintype T] in
theorem gramFromBins_sampling_eq (Q : ClockGrid e Δ A M) (hΔ : Δ ≠ 0)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (G : GramFamily ι Unit Unit)
    (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e (plusPop m Δ) J) G) :
    gramFromBins Q (fun x : A × Fin (m+2*M+1) => G (gridEnergy Q x.1 x.2)) = G := by
  funext z
  ext r r'
  rw [grid_gram_expand Q hΔ J G hG hiso]
  unfold gramFromBins
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun x _ => by split <;> rfl

omit [Fintype T] in
theorem outputChoi_of_grid_support (Q : ClockGrid e Δ A M) (hΔ : Δ ≠ 0)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (S : Finset ℝ) (G : GramFamily ι Unit Unit)
    (hG : ∀ z, (G z).PosSemidef) (hS : ∀ z ∉ S, G z = 0)
    (hiso : IsometryEquation (oneLevelClock e (plusPop m Δ) J) G) :
    outputChoi (oneLevelClock e (plusPop m Δ) J) (gridSupport Q m) G =
      outputChoi (oneLevelClock e (plusPop m Δ) J) S G := by
  classical
  let X := gridSupport Q m
  have hX : ∀ z ∉ X, G z = 0 := by
    intro z hz
    rw [← gramFromBins_sampling_eq Q hΔ J G hG hiso]
    exact gramFromBins_offSupport Q _ z hz
  ext x y
  unfold outputChoi
  calc
    _ = ∑ z ∈ X ∪ S, ∑ l : Unit, ∑ h : Unit,
        ((((oneLevelClock e (plusPop m Δ) J).clockWeight l *
          (oneLevelClock e (plusPop m Δ) J).auxiliaryWeight h : ℝ)) : ℂ) *
          G z (row x.1 l h x.2) (row y.1 l h y.2) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro z _ hz
      simp [hX _ hz]
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro z _ hz
      simp [hS _ hz]

omit [Fintype T] in
/-- Exact finite-bin test at each fixed copy count, before the copy-count
independent Bernstein endpoint criterion. -/
theorem plusClock_gram_iff_bins (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (hΔ : 0 < Δ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) :
    (∃ S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)) ↔
    (∃ B : ClockBins ι A M m,
      (∀ x, (B x).PosSemidef) ∧
      (∀ t i i', clockGridLHS Q P m (gramFromBins Q B) t i i' = clockGridRHS Q P m t i i') ∧
      (∀ x y, (∑ a, B a (row x.1 () () x.2) (row y.1 () () y.2)) = J x y)) := by
  classical
  constructor
  · rintro ⟨S,dim,⟨G⟩⟩
    let B := fun x : A × Fin (m+2*M+1) => G.family (gridEnergy Q x.1 x.2)
    have hB : gramFromBins Q B = G.family := gramFromBins_sampling_eq Q hΔ.ne' J _ G.positive G.isometry
    refine ⟨B,fun x => G.positive _,?_,?_⟩
    · intro t i i'
      rw [hB]
      exact clockGridLaurent_identity Q P hΔ J _ G.positive G.isometry t i i'
    · have H := (gramFromBins_choi Q hΔ.ne' J B).symm
      rw [hB, outputChoi_of_grid_support Q hΔ.ne' J S G.family G.positive G.offSupport G.isometry, G.channel] at H
      exact fun x y => congrFun (congrFun H x) y
  · rintro ⟨B,hPSD,hLaurent,hChoi⟩
    refine ⟨gridSupport Q m,fun z => (gramFromBins Q B z).rank,
      ⟨{ family := gramFromBins Q B
         offSupport := gramFromBins_offSupport Q B
         positive := gramFromBins_positive Q B hPSD
         rank_le := fun _ => le_rfl
         isometry := gramFromBins_isometry Q P hΔ J B hLaurent
         channel := ?_ }⟩⟩
    rw [gramFromBins_choi Q hΔ.ne' J B]
    exact funext fun x => funext fun y => hChoi x y

#print axioms Vienna46.plusClock_gram_iff_bins
#print axioms Vienna46.gramFromBins_isometry
#print axioms Vienna46.gramFromBins_positive
end Vienna46

