module
public import Vienna46.SchurWorkDistance
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix

noncomputable def schurTracialGenerators (I : Type*) : Set (I × I → ℂ) :=
  {F | ∃ d : ℕ, 0 < d ∧ ∃ U : I → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, star (U i) * U i = 1) ∧
    ∀ ik, F ik = schurBlockCorrelation (U ik.1) (U ik.2)}

noncomputable def schurCorrelationHull (I : Type*) [Fintype I] : Set (I × I → ℂ) :=
  closure (convexHull ℝ (schurTracialGenerators I))

theorem schur_block_correlation_eq_trace {D : Type*} [Fintype D]
    (U V : Matrix D D ℂ) : schurBlockCorrelation U V =
    Matrix.trace (star U * V) / (Fintype.card D : ℂ) := by
  simp [schurBlockCorrelation, Matrix.trace, Matrix.mul_apply, Matrix.star_eq_conjTranspose]

theorem schur_replacement_correlation_mem_convexHull {I J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 0 < d j) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (U : ∀ j, I → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (hU : ∀ j i, star (U j i) * U j i = 1) :
    (∑ j, w j • fun ik : I × I => schurBlockCorrelation (U j ik.1) (U j ik.2))
      ∈ convexHull ℝ (schurTracialGenerators I) := by
  apply (convex_convexHull ℝ _).sum_mem (fun j _ => hw j) hs
  intro j _
  exact subset_convexHull ℝ _ ⟨d j, hd j, U j, hU j, fun _ => rfl⟩

theorem schur_replacement_correlation_mem_hull {I J : Type*} [Fintype I] [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 0 < d j) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (U : ∀ j, I → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (hU : ∀ j i, star (U j i) * U j i = 1) :
    (∑ j, w j • fun ik : I × I => schurBlockCorrelation (U j ik.1) (U j ik.2))
      ∈ schurCorrelationHull I :=
  subset_closure (schur_replacement_correlation_mem_convexHull d hd w hw hs U hU)

#print axioms Vienna46.schur_replacement_correlation_mem_hull
end Vienna46

