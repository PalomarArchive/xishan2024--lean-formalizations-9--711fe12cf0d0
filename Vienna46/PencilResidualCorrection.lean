module
public import Vienna46.HermitianPolynomialPencil
public import Vienna46.GeneralClearedPolynomialSolution

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {I J : Type} [Fintype I]

noncomputable def pencilRealCoord (E : I → Matrix J J ℂ) (b : Bool) (x y : J) (i : I) : ℝ :=
  if b then (E i x y).im else (E i x y).re

noncomputable def pencilRealEntry (E : I → Matrix J J ℂ) (w : I → ℝ[X]) (b : Bool) (x y : J) : ℝ[X] :=
  ∑ i, C (pencilRealCoord E b x y i)*w i

theorem polynomialHermitianPencil_real_imag (E : I → Matrix J J ℂ) (w : I → ℝ[X]) (x y : J) :
    polynomialHermitianPencil E w x y =
      (pencilRealEntry E w false x y).map Complex.ofRealHom +
        C Complex.I * (pencilRealEntry E w true x y).map Complex.ofRealHom := by
  simp only [polynomialHermitianPencil,Matrix.of_apply,pencilRealEntry,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_C,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [pencilRealCoord]
  rw [← mul_assoc,← C_mul,← add_mul,← C_add]
  congr 2
  change E i x y = ((E i x y).re : ℂ) + Complex.I * ((E i x y).im : ℂ)
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (E i x y)).symm

theorem pencilRealEntry_dvd_of_complex_dvd (E : I → Matrix J J ℂ) (w : I → ℝ[X]) (x y : J)
    (k : ℕ) (h : X^k∣polynomialHermitianPencil E w x y) (b : Bool) :
    X^k ∣ pencilRealEntry E w b x y := by
  apply X_pow_dvd_iff.2
  intro j hj
  have H := X_pow_dvd_iff.1 h j hj
  rw [polynomialHermitianPencil_real_imag,coeff_add,coeff_C_mul,coeff_map,coeff_map] at H
  cases b
  · have H' := congrArg Complex.re H
    simpa using H'
  · have H' := congrArg Complex.im H
    simpa using H'

theorem polynomialHermitianPencil_add_Xpow (E : I → Matrix J J ℂ) (w v : I → ℝ[X])
    (n : ℕ) (x y : J) :
    polynomialHermitianPencil E (w+(X^n:ℝ[X]) • v) x y =
      polynomialHermitianPencil E w x y + X^n*polynomialHermitianPencil E v x y := by
  simp only [polynomialHermitianPencil,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem trailing_factor_positive (δ : ℝ[X]) (hδ : δ≠0) :
    ∃ l≤δ.natDegree, ∃ η : ℝ[X], 0<η.eval 0 ∧ ∃ sign : ℝ, (sign=1∨sign= -1) ∧
      C sign * δ = X^l*η := by
  let l := δ.natTrailingDegree
  have hdiv : X^l∣δ := X_pow_dvd_iff.2 (fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj)
  obtain ⟨η,hη⟩ := hdiv
  have h0 : η.eval 0≠0 := by
    intro H
    have h := congrArg (fun P : ℝ[X] => P.coeff l) hη
    simp only [coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self,coeff_zero_eq_eval_zero,H] at h
    exact hδ (trailingCoeff_eq_zero.mp h)
  rcases lt_or_gt_of_ne h0 with H|H
  · refine ⟨l,natTrailingDegree_le_natDegree δ,-η,?_,-1,Or.inr rfl,?_⟩
    · rw [eval_neg]; linarith
    · rw [hη,C_neg,C_1]; ring
  · exact ⟨l,natTrailingDegree_le_natDegree δ,η,H,1,Or.inl rfl,by simpa using hη⟩

end Vienna46

namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

theorem polynomialPencil_residual_correction
    (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X]) (w : I → ℝ[X])
    (d j : ℕ) (hd : ∀ a i, (T a i).natDegree ≤ d) (hw : T *ᵥ w = 0)
    (R : J → J → Prop) [DecidableRel R]
    (G : J → J → ℂ[X]) (hG : ∀ x y, R x y → polynomialHermitianPencil E w x y = X^j * G x y) :
    ∃ δ : ℝ[X], δ ≠ 0 ∧ δ.natDegree ≤ Fintype.card I*d ∧
      ∃ v : I → ℝ[X], T *ᵥ v = 0 ∧
        ∀ x y, R x y → polynomialHermitianPencil E v x y = δ.map Complex.ofRealHom * G x y := by
  classical
  let B := {p : J × J // R p.1 p.2} × Bool
  let M : Matrix (A ⊕ B) I ℝ[X] := fun a i => Sum.elim (fun a => T a i)
    (fun b => C (pencilRealCoord E b.2 b.1.val.1 b.1.val.2 i)) a
  have hM : ∀ a i, (M a i).natDegree ≤ d := by
    intro a i
    cases a with
    | inl a => exact hd a i
    | inr b => simp [M]
  have hex : ∀ b : B, ∃ g : ℝ[X], pencilRealEntry E w b.2 b.1.val.1 b.1.val.2 = X^j*g := by
    intro b
    exact pencilRealEntry_dvd_of_complex_dvd E w _ _ j ⟨_,hG _ _ b.1.property⟩ b.2
  choose q hq using hex
  let f : A ⊕ B → ℝ[X] := Sum.elim (fun _ => 0) q
  have hfull : M *ᵥ w = (X^j : ℝ[X]) • f := by
    funext a
    cases a with
    | inl a =>
      change (T *ᵥ w) a = X^j * 0
      rw [hw]; simp
    | inr b => exact hq b
  obtain ⟨δ,hδ,hdeg,v,hv⟩ := polynomial_cleared_solution M d hM f w (X^j) (by simp) hfull
  refine ⟨δ,hδ,hdeg,v,?_,?_⟩
  · funext a
    have h := congrFun hv (Sum.inl a)
    change (T *ᵥ v) a = δ * 0 at h
    simpa using h
  intro x y hR
  have hb (b : Bool) : (X^j:ℝ[X])*pencilRealEntry E v b x y =
      δ*pencilRealEntry E w b x y := by
    let u : B := (⟨(x,y),hR⟩,b)
    have H := congrFun hv (Sum.inr u)
    change pencilRealEntry E v b x y = δ*q u at H
    rw [H,show pencilRealEntry E w b x y = X^j*q u from hq u]
    ring
  have hbm (b : Bool) : (X^j:ℂ[X]) * (pencilRealEntry E v b x y).map Complex.ofRealHom =
      δ.map Complex.ofRealHom * (pencilRealEntry E w b x y).map Complex.ofRealHom := by
    simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X] using
      congrArg (Polynomial.map Complex.ofRealHom) (hb b)
  apply mul_left_cancel₀ (show (X^j : ℂ[X]) ≠ 0 by simp)
  have H : (X^j : ℂ[X]) * (δ.map Complex.ofRealHom * G x y) =
      δ.map Complex.ofRealHom * polynomialHermitianPencil E w x y := by
    rw [hG x y hR]; ring
  rw [H,polynomialHermitianPencil_real_imag E v,polynomialHermitianPencil_real_imag E w,mul_add,mul_add]
  rw [hbm false]
  congr 1
  calc
    _ = C Complex.I * (X^j * (pencilRealEntry E v true x y).map Complex.ofRealHom) := by ring
    _ = _ := by rw [hbm true]; ring

#print axioms Vienna46.polynomialPencil_residual_correction
end Vienna46

