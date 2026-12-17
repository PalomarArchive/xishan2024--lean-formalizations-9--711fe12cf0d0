module
public import Vienna46.ExtremeExponential

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

/-- A kernel vector of a positive weighted sum lies in the kernel of
every positive semidefinite summand with strictly positive weight. -/
theorem psd_weighted_sum_kernel {n I : Type} [Fintype n] (s : Finset I)
    (A : I → Matrix n n ℂ) (w : I → ℝ)
    (hp : ∀ i ∈ s, (A i).PosSemidef) (hw : ∀ i ∈ s, 0 < w i)
    (x : n → ℂ) (hx : (∑ i ∈ s, (w i : ℂ) • A i).mulVec x = 0) :
    ∀ i ∈ s, (A i).mulVec x = 0 := by
  classical
  have hh : (∑ i ∈ s, (w i : ℂ) * (star x ⬝ᵥ (A i).mulVec x)) = 0 := by
    let F : Matrix n n ℂ →+ ℂ := {
      toFun M := star x ⬝ᵥ M.mulVec x
      map_zero' := by simp
      map_add' M N := by rw [Matrix.add_mulVec,dotProduct_add] }
    have h1 : F (∑ i ∈ s, (w i : ℂ) • A i) = 0 := by
      change star x ⬝ᵥ ((∑ i ∈ s, (w i : ℂ) • A i).mulVec x) = 0
      rw [hx,dotProduct_zero]
    rw [map_sum] at h1
    convert h1 using 1
    apply Finset.sum_congr rfl
    intro i _
    change _ = star x ⬝ᵥ (((w i : ℂ) • A i).mulVec x)
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hh' : (∑ i ∈ s, w i * (star x ⬝ᵥ (A i).mulVec x).re) = 0 := by
    simpa [Complex.mul_re] using congrArg Complex.re hh
  intro i hi
  have hq : 0 ≤ star x ⬝ᵥ (A i).mulVec x := (hp i hi).dotProduct_mulVec_nonneg x
  have hqi : w i * (star x ⬝ᵥ (A i).mulVec x).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      mul_nonneg (hw j hj).le (Complex.nonneg_iff.mp
        ((hp j hj).dotProduct_mulVec_nonneg x)).1)).mp hh' i hi
  have hzero := (mul_eq_zero.mp hqi).resolve_left (hw i hi).ne'
  exact (hp i hi).dotProduct_mulVec_zero_iff.mp
    (Complex.ext hzero (Complex.nonneg_iff.mp hq).2.symm)

/-- If a diagonal principal block kills a vector, all cross blocks on
those full columns kill that vector as well. -/
theorem psd_principal_kernel_full_columns {n m : Type} [Fintype n] [Fintype m]
    (G : Matrix n n ℂ) (hG : G.PosSemidef) (f : m ↪ n) (x : m → ℂ)
    (hx : (G.submatrix f f).mulVec x = 0) :
    G.mulVec (Function.extend f x 0) = 0 := by
  classical
  let u := Function.extend f x 0
  have he (y : m) : u (f y) = x y := f.injective.extend_apply _ _ _
  have hz (i : n) (hi : i ∉ Set.range f) : u i = 0 := Function.extend_apply' _ _ _ hi
  have h1 (i : n) :
      (G.mulVec u) i = ∑ j : m, G i (f j) * x j := by
    change (∑ j : n, G i j * u j) = _
    symm
    calc
      (∑ j : m, G i (f j) * x j) = ∑ j : m, G i (f j) * u (f j) := by simp [he]
      _ = ∑ j ∈ Finset.univ.map f, G i j * u j := (Finset.sum_map (Finset.univ : Finset m) f (fun j => G i j * u j)).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        rw [hz j (fun ⟨k,hk⟩ => hj (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,hk⟩)),mul_zero]
  apply hG.dotProduct_mulVec_zero_iff.mp
  change (∑ i : n, star (u i) * (G.mulVec u) i) = 0
  calc
    _ = ∑ i ∈ Finset.univ.map f, star (u i) * (G.mulVec u) i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      rw [hz j (fun ⟨k,hk⟩ => hj (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,hk⟩)),star_zero,zero_mul]
    _ = ∑ i : m, star (x i) * ((G.submatrix f f).mulVec x) i := by
      rw [Finset.sum_map]
      simp only [he,h1]
      rfl
    _ = 0 := by simp [hx]

#print axioms Vienna46.psd_weighted_sum_kernel
#print axioms Vienna46.psd_principal_kernel_full_columns
end Vienna46
