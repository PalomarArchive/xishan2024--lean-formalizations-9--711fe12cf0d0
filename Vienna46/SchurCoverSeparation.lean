module
public import Vienna46.SchurRationalMesh
public import Vienna46.SchurOuterCover
@[expose] public section
namespace Vienna46

/-- The compact/closed separation used by the outer-cover procedure. -/
theorem schur_positive_infDist_separation {X : Type*} [MetricSpace X]
    {C A : Set X} (hc : IsCompact C) (hne : C.Nonempty) (ha : IsClosed A)
    (hdis : Disjoint C A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, ε ≤ Metric.infDist x C := by
  obtain ⟨r,hr,h⟩ := Metric.exists_pos_forall_lt_edist hc ha hdis
  refine ⟨r,by exact_mod_cast hr,?_⟩
  intro x hx
  apply (Metric.le_infDist hne).mpr
  intro y hy
  have he := h y hy x hx
  rw [edist_dist] at he
  have hd : 0 < dist y x := by
    by_contra hh
    rw [le_antisymm (le_of_not_gt hh) dist_nonneg,ENNReal.ofReal_zero] at he
    exact not_lt_of_ge bot_le he
  have hr' : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal (dist y x) := by simpa using he
  exact (ENNReal.ofReal_lt_ofReal_iff hd).mp hr' |>.le.trans_eq (dist_comm y x)

/-- This is the exact semantic correctness criterion for searching finer
outer covers. It does not assume a nonconstructive decidability instance
is an executable test for intersection. -/
theorem schur_outer_cover_disjoint_iff {X : Type*} [MetricSpace X]
    {C A : Set X} (hc : IsCompact C) (hne : C.Nonempty) (ha : IsClosed A)
    (cover : ℝ → Set X)
    (hcover : ∀ ε > 0, C ⊆ cover ε)
    (hexcess : ∀ ε > 0, ∀ x ∈ cover ε, Metric.infDist x C ≤ ε) :
    Disjoint C A ↔ ∃ ε > 0, Disjoint (cover ε) A := by
  constructor
  · intro h
    obtain ⟨δ,hδ,hd⟩ := schur_positive_infDist_separation hc hne ha h
    refine ⟨δ/2,by positivity,?_⟩
    exact schur_outer_cover_disjoint (hexcess (δ/2) (by positivity)) hd (by linarith)
  · rintro ⟨ε,hε,hd⟩
    exact hd.mono_left (hcover ε hε)

theorem schur_finite_ball_cover_disjoint {X : Type*} [MetricSpace X]
    (G : Finset X) (A : Set X) (r : ℝ) :
    Disjoint (⋃ x ∈ (↑G : Set X), Metric.closedBall x r) A ↔
      ∀ x ∈ G, Disjoint (Metric.closedBall x r) A := by
  simp only [Set.disjoint_left,Set.mem_iUnion,SetLike.mem_coe,Metric.mem_closedBall,
    forall_exists_index]
  exact ⟨fun h x hx a ha => h x hx ha,fun h a x hx ha => h x hx ha⟩

/-- A maximum-entry complex closed ball is exactly a finite list of real
quadratic inequalities. In particular rational centers and radii give
rational coefficients for the external real-algebraic decision procedure. -/
theorem schur_closedBall_polynomial {I : Type*} [Fintype I]
    (x c : I → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    x ∈ Metric.closedBall c r ↔
      ∀ i, ((x i).re - (c i).re)^2 + ((x i).im - (c i).im)^2 ≤ r^2 := by
  rw [Metric.mem_closedBall,dist_pi_le_iff hr]
  apply forall_congr'
  intro i
  rw [Complex.dist_eq, ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,pow_two ((x i).re - (c i).re),pow_two ((x i).im - (c i).im)]

#print axioms Vienna46.schur_closedBall_polynomial
#print axioms Vienna46.schur_outer_cover_disjoint_iff
#print axioms Vienna46.schur_finite_ball_cover_disjoint
end Vienna46

