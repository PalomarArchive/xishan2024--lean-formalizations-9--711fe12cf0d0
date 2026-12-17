module
public import Vienna46.ClockRealPolynomialParts
public import Vienna46.HermitianPolynomialPencil
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
open Polynomial

abbrev ClockHermCoord (J : Type) := J × J × Bool

noncomputable def clockHermAlpha (b : Bool) : ℂ := if b then Complex.I/((2:ℕ):ℂ) else 1/((2:ℕ):ℂ)

noncomputable def clockHermBasis {J : Type} [DecidableEq J] (k : ClockHermCoord J) : Matrix J J ℂ :=
  Matrix.of fun i j =>
    (if i=k.1 ∧ j=k.2.1 then clockHermAlpha k.2.2 else 0)
    +(if j=k.1 ∧ i=k.2.1 then star (clockHermAlpha k.2.2) else 0)

theorem clockHermBasis_hermitian {J : Type} [DecidableEq J] (k : ClockHermCoord J) :
    (clockHermBasis k).IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  simp only [clockHermBasis,Matrix.of_apply,star_add,apply_ite star,star_zero,star_star,add_comm]

theorem clockHerm_part_pair (z : ℂ) :
    ((clockPart false z:ℂ)*clockHermAlpha false +
      (clockPart true z:ℂ)*clockHermAlpha true) = z/2 := by
  simp [clockPart,clockHermAlpha]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem clockHerm_part_star_pair (z : ℂ) :
    ((clockPart false z:ℂ)*star (clockHermAlpha false) +
      (clockPart true z:ℂ)*star (clockHermAlpha true)) = star z/2 := by
  have H := congrArg star (clockHerm_part_pair z)
  simpa only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm,star_div₀,
    map_ofNat] using H

theorem clockHermBasis_reassemble {J : Type} [Fintype J] [DecidableEq J]
    (F : Matrix J J ℂ) (hF : F.IsHermitian) :
    hermitianPencil clockHermBasis (fun k => clockPart k.2.2 (F k.1 k.2.1)) = F := by
  ext i j
  simp only [hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,clockHermBasis,
    Matrix.of_apply,mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_bool]
  have H (a b : J) (f : J → J → ℂ) :
      (∑ k : J, ∑ l : J, if a=k ∧ b=l then f k l else 0) = f a b := by
    rw [Finset.sum_eq_single a]
    · simp only [true_and]
      rw [Finset.sum_eq_single b]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  simp only [mul_ite,mul_zero,H]
  calc
    _ = ((clockPart false (F i j):ℂ)*clockHermAlpha false +
        (clockPart true (F i j):ℂ)*clockHermAlpha true) +
        ((clockPart false (F j i):ℂ)*star (clockHermAlpha false) +
          (clockPart true (F j i):ℂ)*star (clockHermAlpha true)) := by ring
    _ = _ := by rw [clockHerm_part_pair,clockHerm_part_star_pair,hF.apply]; ring

theorem clockHermBasis_poly_reassemble {J : Type} [Fintype J] [DecidableEq J]
    (F : Matrix J J ℂ[X]) (hF : ∀ n, (matrixPolyTaylor F n).IsHermitian) :
    polynomialHermitianPencil clockHermBasis (fun k => clockPolyPart k.2.2 (F k.1 k.2.1)) = F := by
  ext i j n
  have H := congrFun (congrFun (clockHermBasis_reassemble (matrixPolyTaylor F n) (hF n)) i) j
  change matrixPolyTaylor
    (polynomialHermitianPencil clockHermBasis (fun k => clockPolyPart k.2.2 (F k.1 k.2.1))) n i j =
    matrixPolyTaylor F n i j
  rw [polynomialHermitianPencil_taylor]
  simp only [clockPolyPart_coeff]
  exact H

end Vienna46

