module
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace Vienna46
open scoped InnerProductSpace
variable {K V : Type} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
  [FiniteDimensional K V]

def endpointDropLayer (W : ℕ → Submodule K V) (j : ℕ) : Submodule K V :=
  W j ⊓ (W (j+1))ᗮ

/-- Every finite descending flag from the whole space to zero has an
orthonormal basis adapted to its orthogonal differences. -/
theorem exists_orthonormalBasis_chain (W : ℕ → Submodule K V) (N r : ℕ)
    (hW : Antitone W) (h0 : W 0=⊤) (hN : W (N+1)=⊥)
    (hr : Module.finrank K V=r) :
    ∃ (b : OrthonormalBasis (Fin r) K V) (label : Fin r → Fin (N+1)),
      ∀ i, b i∈endpointDropLayer W (label i) := by
  classical
  let A (i : Fin (N+1)) : Submodule K V := endpointDropLayer W i.val
  have hA : OrthogonalFamily K (fun i=>A i) (fun i=>(A i).subtypeₗᵢ) := by
    intro i j hij x y
    have hxy (a b : Fin (N+1)) (hab : a<b) (x : A a) (y : A b) :
        inner K (x : V) (y : V)=0 := by
      have hx : (x : V)∈(W (a.val+1))ᗮ := x.property.2
      have hy : (y : V)∈W (a.val+1) := hW (Nat.succ_le_of_lt hab) y.property.1
      exact (Submodule.mem_orthogonal' _ _).1 hx _ hy
    rcases lt_or_gt_of_ne hij with H|H
    · exact hxy i j H x y
    · exact inner_eq_zero_symm.mp (hxy j i H y x)
  let P := iSup A
  have hstep (j : ℕ) (hj : j<N+1) (H : W (j+1)≤P) : W j≤P := by
    intro x hx
    let p := (W (j+1)).starProjection x
    have hp : p∈W (j+1) := (W (j+1)).starProjection_apply_mem x
    have hz : x-p∈A ⟨j,hj⟩ :=
      ⟨(W j).sub_mem hx (hW (Nat.le_succ _) hp),Submodule.sub_starProjection_mem_orthogonal x⟩
    have HP := P.add_mem ((le_iSup A ⟨j,hj⟩) hz) (H hp)
    simpa using HP
  have hdown (k : ℕ) (hk : k≤N+1) : W (N+1-k)≤P := by
    induction k with
    | zero => simp [hN]
    | succ k IH =>
      have Hk : k≤N+1 := by omega
      have HH := IH Hk
      have HQ : N+1-(k+1)+1=N+1-k := by omega
      exact hstep _ (by omega) (by rwa [HQ])
  have htop : P=⊤ := by
    have H := hdown (N+1) le_rfl
    rw [Nat.sub_self,h0] at H
    exact top_le_iff.mp H
  have hI : DirectSum.IsInternal A := hA.isInternal_iff.mpr (by change Pᗮ=⊥; simp [htop])
  exact ⟨hI.subordinateOrthonormalBasis hr hA,
    fun i=>hI.subordinateOrthonormalBasisIndex hr i hA,
    fun i=>hI.subordinateOrthonormalBasis_subordinate hr i hA⟩

#print axioms Vienna46.exists_orthonormalBasis_chain
end Vienna46

