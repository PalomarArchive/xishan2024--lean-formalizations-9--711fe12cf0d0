module
public import Vienna46.SchurLinearBoxes

@[expose] public section
namespace Vienna46
open Nat.Partrec (Code)

namespace SchurCodeGame

def coordSize (g : SchurCodeGame) : ℕ :=
  2 * ((1 + (g.questions*g.answers+g.questions*g.answers)) *
    (1 + (g.questions*g.answers+g.questions*g.answers)))

def labelEquiv (g : SchurCodeGame) :
    Fin (1 + (g.questions*g.answers+g.questions*g.answers)) ≃ g.L :=
  schurFinLabelEquiv g.questions g.answers

def coordEquiv (g : SchurCodeGame) : Fin g.coordSize ≃ SchurLinCoord g.L :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv
    (finProdFinEquiv.symm.trans (Equiv.prodCongr g.labelEquiv g.labelEquiv)))

def rationalRadius (n : ℕ) : ℚ := 3 / ((n : ℚ) + 1)

theorem rationalRadius_eq (n : ℕ) : rationalRadius n = radius n := rfl

def boxReject (g : SchurCodeGame) (n : ℕ) (l : List (g.L × g.L → ℚ × ℚ)) : Bool :=
  l.all fun F => !(schurBoxGameFeasible g.coordEquiv g.weight (3/4 : ℚ) (rationalRadius n) F)

def boxCover (g : SchurCodeGame) (G : g.Centers) (n : ℕ) : Set (g.L × g.L → ℂ) :=
  ⋃ F ∈ (↑(G n) : Set (g.L × g.L → ℚ × ℚ)), schurRatBox F (rationalRadius n)

theorem boxReject_iff (g : SchurCodeGame) (n : ℕ) (l : List (g.L × g.L → ℚ × ℚ))
    (G : g.Centers) (h : ∀ F, F ∈ l ↔ F ∈ G n) :
    g.boxReject n l = true ↔ Disjoint (g.boxCover G n)
        (schurSyncConstraints (fun e => (g.weight e : ℝ)) (3 / 4 : ℝ)) := by
  unfold boxReject
  rw [List.all_eq_true]
  simp only [Bool.not_eq_true',Bool.eq_false_iff,h]
  constructor
  · intro h'
    apply Set.disjoint_left.mpr
    intro x hx hC
    obtain ⟨F,hF,hx⟩ := Set.mem_iUnion₂.mp hx
    apply h' F hF
    apply (schurBoxGameFeasible_iff _ _ _ _ _).mpr
    refine ⟨x,?_ ,hx⟩
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hC
  · intro h' F hF htest
    obtain ⟨x,hC,hx⟩ := (schurBoxGameFeasible_iff _ _ _ _ _).mp htest
    apply Set.disjoint_left.mp h' (Set.mem_iUnion₂.mpr ⟨F,hF,hx⟩)
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hC

theorem cover_subset_boxCover (g : SchurCodeGame) (G : g.Centers) (n : ℕ) :
    g.cover G n ⊆ g.boxCover G n := by
  intro x hx
  obtain ⟨F,hF,hx⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨F,hF,
    schurRatBox_contains_ball F (radius_nonneg n) hx⟩

theorem boxCover_error (g : SchurCodeGame) (G : g.Centers) (K : ℝ)
    (correct : g.RatCoverCorrect G K) (n : ℕ) (x : g.L × g.L → ℂ)
    (hx : x ∈ g.boxCover G n) :
    Metric.infDist x (schurCorrelationHull g.L) ≤ (K+6) / ((n : ℝ) + 1) := by
  obtain ⟨F,hF,hx⟩ := Set.mem_iUnion₂.mp hx
  have HC : schurRatRealize F ∈ g.cover G n :=
    Set.mem_iUnion₂.mpr ⟨F,hF,Metric.mem_closedBall_self
      (by exact_mod_cast radius_nonneg n)⟩
  have HT := Metric.infDist_le_infDist_add_dist (x := x) (y := schurRatRealize F)
    (s := schurCorrelationHull g.L)
  have HD := Metric.mem_closedBall.mp (schurRatBox_subset_ball F (radius_nonneg n) hx)
  have HB := correct.2 n _ HC
  simp only [radius,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] at HD
  rw [add_div]
  rw [← mul_div_assoc, show (2 : ℝ) * 3 = 6 by norm_num] at HD
  exact HT.trans (add_le_add HB HD)

/-- The exact finite Boolean routine replaces a black-box algebraic
feasibility solver. Its input is a finite list of retained rational centers. -/
theorem no_uniform_box_list_with_effective_gap
    (input : ℕ) (game : Code → SchurCodeGame)
    (G : ∀ c, (game c).Centers) (K : ℝ)
    (hpos : ∀ c, (Code.eval c input).Dom → (game c).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (game c).NonhaltingCase)
    (hcover : ∀ c, (game c).RatCoverCorrect (G c) K)
    (l : ∀ c, ℕ → List ((game c).L × (game c).L → ℚ × ℚ))
    (hlist : ∀ c n F, F ∈ l c n ↔ F ∈ G c n)
    (hcomp : Computable₂ (fun c n => (game c).boxReject n (l c n))) : False := by
  apply no_uniform_halting_rejection input _ hcomp
  intro c
  let g := game c
  have hgap := schur_game_gap_cover_negative g.anchor
    (fun e => (g.weight e : ℝ)) (5/8 : ℝ) (3/4 : ℝ) (by norm_num)
    (g.boxCover (G c)) (K+6)
    (fun n => (hcover c).1 n |>.trans (g.cover_subset_boxCover (G c) n))
    (g.boxCover_error (G c) K (hcover c))
  constructor
  · rintro ⟨n,hn⟩ hhalt
    exact hgap.1 (hpos c hhalt) n ((g.boxReject_iff n (l c n) (G c) (hlist c n)).mp hn)
  · intro hh
    obtain ⟨n,hn⟩ := hgap.2 (hneg c hh)
    exact ⟨n,(g.boxReject_iff n (l c n) (G c) (hlist c n)).mpr hn⟩

#print axioms Vienna46.SchurCodeGame.no_uniform_box_list_with_effective_gap
end SchurCodeGame
end Vienna46
