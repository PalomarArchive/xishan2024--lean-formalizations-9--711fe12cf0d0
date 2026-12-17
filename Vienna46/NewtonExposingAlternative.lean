module
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
namespace Vienna46
open scoped BigOperators

/-- Either all columns outside S strictly separate from its span or a
convex combination of outside columns belongs to that span. -/
theorem endpoint_exposing_alternative {I D : Type*} [Fintype I] [Fintype D]
    (V : I → D → ℝ) (S : Finset I) :
    (∃ L : (D → ℝ) →ₗ[ℝ] ℝ, (∀ i ∈ S, L (V i)=0) ∧ (∀ i ∉ S, 0<L (V i))) ∨
    (∃ (J : Type) (_ : Fintype J) (j : J → I) (w : J → ℝ) (v : S → ℝ),
      (∀ k, j k ∉ S) ∧ (∀ k, 0≤w k) ∧ (∑ k, w k=1) ∧
      ∑ k, w k • V (j k) = ∑ i : S, v i • V i) := by
  classical
  let W := Submodule.span ℝ (Set.range (fun i : S => V i))
  obtain ⟨C,hC⟩ := W.exists_isCompl
  let P : (D → ℝ) →ₗ[ℝ] (D → ℝ) := LinearMap.id - W.subtype.comp (W.projectionOnto C hC)
  have hPW (u : D → ℝ) (hu : u ∈ W) : P u=0 := by
    change u - ↑(W.projectionOnto C hC u) = 0
    rw [show W.projectionOnto C hC u = ⟨u,hu⟩ from
      Submodule.projectionOnto_apply_left hC ⟨u,hu⟩]
    exact sub_self _
  have hWP (u : D → ℝ) (hu : P u=0) : u ∈ W := by
    change u - ↑(W.projectionOnto C hC u) = 0 at hu
    rw [sub_eq_zero.mp hu]
    exact (W.projectionOnto C hC u).property
  let B := Set.range (fun i : {i : I // i ∉ S} => P (V i))
  by_cases H : 0 ∈ convexHull ℝ B
  · right
    obtain ⟨J,hJ,w,z,hw,hs,hz,hzsum⟩ := mem_convexHull_iff_exists_fintype.mp H
    choose l hl using hz
    have hZ : (∑ k, w k • V (l k)) ∈ W := by
      apply hWP
      simpa only [map_sum,map_smul,hl] using hzsum
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hZ
    exact ⟨J,hJ,fun k => l k,w,v,fun k => (l k).property,hw,hs,hv.symm⟩
  · left
    have hB : IsClosed (convexHull ℝ B) := (Set.finite_range _).isClosed_convexHull ℝ
    obtain ⟨F,r,hFr,hF⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ B) hB H
    refine ⟨F.toLinearMap.comp P,fun i hi => ?_,fun i hi => ?_⟩
    · have hI := hPW (V i) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
      simp [hI]
    · have hI := hF (P (V i)) (subset_convexHull ℝ B ⟨⟨i,hi⟩,rfl⟩)
      rw [map_zero] at hFr
      exact hFr.trans hI

#print axioms endpoint_exposing_alternative
end Vienna46
