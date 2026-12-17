module
public import Vienna46.ZeroWorkEndpoint
@[expose] public section
namespace Vienna46

/-- With a uniform work oracle, the finite thresholded grid produces the
specified closed-ball outer cover. The inner-grid and work-distance bounds
are separate inputs, not conclusions of this lemma. -/
theorem schur_work_oracle_outer_cover {X : Type*} [MetricSpace X]
    (C : Set X) (grid : Finset X) (w estimate : X → ℝ) (δ : ℝ)
    (he : ∀ x ∈ grid, |estimate x - w x| ≤ δ)
    (hgrid : ∀ x ∈ C, ∃ y ∈ grid, w y = 0 ∧ dist x y ≤ 3 * δ)
    (hwork : ∀ y ∈ grid, Metric.infDist y C ≤ 2 * (1 - Real.exp (-w y))) :
    let cover := ⋃ y ∈ ({y | y ∈ grid ∧ estimate y ≤ δ} : Set X),
      Metric.closedBall y (3 * δ)
    C ⊆ cover ∧ ∀ x ∈ cover, Metric.infDist x C ≤ 7 * δ := by
  dsimp only
  constructor
  · intro x hx
    obtain ⟨y,hy,hw,hd⟩ := hgrid x hx
    have hb := (abs_le.mp (he y hy)).2
    rw [hw,sub_zero] at hb
    exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨⟨hy,hb⟩, Metric.mem_closedBall.mpr hd⟩⟩
  · intro x hx
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨hg,ht⟩,hd⟩ := Set.mem_iUnion.mp hy
    have hb := (abs_le.mp (he y hg)).1
    have hdist := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := C)
    have hlog := Real.add_one_le_exp (-w y)
    have hl := hwork y hg
    have hd' := Metric.mem_closedBall.mp hd
    linarith

/-- An analogous cover for either exact zero decision oracle. -/
theorem schur_zero_oracle_outer_cover {X : Type*} [MetricSpace X]
    (C : Set X) (grid : Finset X) (yes : X → Prop) (δ : ℝ)
    (hgrid : ∀ x ∈ C, ∃ y ∈ grid, yes y ∧ dist x y ≤ 3 * δ)
    (hzero : ∀ y ∈ grid, yes y → Metric.infDist y C = 0) :
    let cover := ⋃ y ∈ ({y | y ∈ grid ∧ yes y} : Set X), Metric.closedBall y (3 * δ)
    C ⊆ cover ∧ ∀ x ∈ cover, Metric.infDist x C ≤ 3 * δ := by
  dsimp only
  constructor
  · intro x hx
    obtain ⟨y,hy,hw,hd⟩ := hgrid x hx
    exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨⟨hy,hw⟩, Metric.mem_closedBall.mpr hd⟩⟩
  · intro x hx
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨hg,ht⟩,hd⟩ := Set.mem_iUnion.mp hy
    have hdist := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := C)
    rw [hzero y hg ht, zero_add] at hdist
    exact hdist.trans (Metric.mem_closedBall.mp hd)

/-- Positive separation implies the finite outer cover no longer intersects
the constraints once its excess-distance bound drops below the separation. -/
theorem schur_outer_cover_disjoint {X : Type*} [MetricSpace X]
    {C A cover : Set X} {ε sep : ℝ}
    (hexcess : ∀ x ∈ cover, Metric.infDist x C ≤ ε)
    (hsep : ∀ x ∈ A, sep ≤ Metric.infDist x C)
    (h : ε < sep) : Disjoint cover A := by
  rw [Set.disjoint_left]
  intro x hx ha
  exact (not_lt_of_ge ((hsep x ha).trans (hexcess x hx))) h

#print axioms Vienna46.schur_work_oracle_outer_cover
#print axioms Vienna46.schur_zero_oracle_outer_cover
#print axioms Vienna46.schur_outer_cover_disjoint
end Vienna46

