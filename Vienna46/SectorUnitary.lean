module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section
namespace Vienna46

open scoped InnerProductSpace BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Linear maps with matching inner products on their images differ by a
unitary on the ambient finite-dimensional space. No independence assumption. -/
theorem exists_unitary_of_inner_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] H) (h : ∀ x y, ⟪f x, f y⟫_ℂ = ⟪g x, g y⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x, U (f x) = g x := by
  have hnorm (x : V) : ‖f x‖ = ‖g x‖ := by
    have hh := congrArg (RCLike.re (K := ℂ)) (h x x)
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (f x), norm_nonneg (g x)]
  have hk : LinearMap.ker f ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp (by simpa [hx] using (hnorm x).symm)
  let l : LinearMap.range f →ₗ[ℂ] H :=
    ((LinearMap.ker f).liftQ g hk).comp f.quotKerEquivRange.symm.toLinearMap
  have hl (x : V) (hx : f x ∈ LinearMap.range f) : l ⟨f x, hx⟩ = g x := by
    simp [l, LinearMap.quotKerEquivRange_symm_apply_image]
  let L : LinearMap.range f →ₗᵢ[ℂ] H :=
    { toLinearMap := l
      norm_map' := by
        rintro ⟨v, ⟨x, rfl⟩⟩
        exact (hl x _ ▸ (hnorm x).symm) }
  let U : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.injective_iff_surjective.mp L.extend.injective)
  refine ⟨U, fun x => ?_⟩
  have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
  change L.extend (f x) = g x
  exact (L.extend_apply ⟨f x, hx⟩).trans (hl x hx)

/-- A sectorwise match given equality of the indexed input and output Gram
matrices. Repeated or zero columns are allowed. -/
theorem exists_unitary_of_gram_eq {I : Type*} [Fintype I] (v w : I → H)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i, U (v i) = w i := by
  classical
  let b := Pi.basisFun ℂ I
  let f : (I → ℂ) →ₗ[ℂ] H := b.constr ℂ v
  let g : (I → ℂ) →ₗ[ℂ] H := b.constr ℂ w
  have hf (x : I → ℂ) : f x = ∑ i, x i • v i := by
    simp [f, Module.Basis.constr_apply_fintype, b]
  have hg (x : I → ℂ) : g x = ∑ i, x i • w i := by
    simp [g, Module.Basis.constr_apply_fintype, b]
  obtain ⟨U, hU⟩ := exists_unitary_of_inner_eq f g (fun x y => by
    simp only [hf, hg, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h])
  exact ⟨U, fun i => by simpa [f, g] using hU (b i)⟩

section DirectSum
variable {S : Type*} {V : S → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℂ (V z)]

/-- The direct sum of sector unitaries, in the finite product model for
the Hilbert space. It is diagonal in the energy decomposition. -/
def sectorDirectSum (U : ∀ z, V z ≃ₗᵢ[ℂ] V z) : (∀ z, V z) ≃ₗ[ℂ] (∀ z, V z) where
  toFun x z := U z (x z)
  invFun x z := (U z).symm (x z)
  left_inv _x := funext fun z => (U z).symm_apply_apply _
  right_inv _x := funext fun z => (U z).apply_symm_apply _
  map_add' x y := funext fun z => (U z).map_add (x z) (y z)
  map_smul' c x := funext fun z => (U z).map_smul c (x z)

theorem sectorDirectSum_inner [Fintype S] (U : ∀ z, V z ≃ₗᵢ[ℂ] V z)
    (x y : ∀ z, V z) :
    (∑ z, ⟪sectorDirectSum U x z, sectorDirectSum U y z⟫_ℂ) =
      ∑ z, ⟪x z, y z⟫_ℂ := by
  apply Finset.sum_congr rfl
  intro z _
  exact (U z).inner_map_map (x z) (y z)

theorem sectorDirectSum_commutes_energy (U : ∀ z, V z ≃ₗᵢ[ℂ] V z)
    (energy : S → ℝ) (x : ∀ z, V z) :
    sectorDirectSum U (fun z => (energy z : ℂ) • x z) =
      fun z => (energy z : ℂ) • sectorDirectSum U x z := by
  funext z
  exact (U z).map_smul (energy z : ℂ) (x z)

theorem exists_sectorDirectSum_of_gram_eq [∀ z, FiniteDimensional ℂ (V z)]
    {I : Type*} [Fintype I] (v w : ∀ z, I → V z)
    (h : ∀ z i j, ⟪v z i, v z j⟫_ℂ = ⟪w z i, w z j⟫_ℂ) :
    ∃ U : ∀ z, V z ≃ₗᵢ[ℂ] V z, ∀ i,
      sectorDirectSum U (fun z => v z i) = fun z => w z i := by
  choose U hU using fun z => exists_unitary_of_gram_eq (v z) (w z) (h z)
  exact ⟨U, fun i => funext fun z => hU z i⟩

end DirectSum

#print axioms Vienna46.exists_sectorDirectSum_of_gram_eq
#print axioms Vienna46.sectorDirectSum_commutes_energy
#print axioms Vienna46.exists_unitary_of_gram_eq
end Vienna46
