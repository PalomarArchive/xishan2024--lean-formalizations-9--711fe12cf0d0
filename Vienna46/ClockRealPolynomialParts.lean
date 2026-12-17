module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section
namespace Vienna46
open scoped BigOperators
open Polynomial

noncomputable def clockPart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

noncomputable def clockPolyPart (b : Bool) (p : ℂ[X]) : ℝ[X] :=
  ∑ n ∈ Finset.range (p.natDegree+1), monomial n (clockPart b (p.coeff n))

theorem clockPart_add (b : Bool) (x y : ℂ) : clockPart b (x+y)=clockPart b x+clockPart b y := by
  cases b <;> simp [clockPart,Complex.add_re,Complex.add_im]

theorem clockPart_zero (b : Bool) : clockPart b 0 = 0 := by cases b <;> simp [clockPart]

theorem clockPart_mul_real (b : Bool) (z : ℂ) (r : ℝ) : clockPart b (z*(r:ℂ))=clockPart b z*r := by
  cases b <;> simp [clockPart,Complex.mul_re,Complex.mul_im]

theorem clockPolyPart_coeff (b : Bool) (p : ℂ[X]) (n : ℕ) :
    (clockPolyPart b p).coeff n = clockPart b (p.coeff n) := by
  classical
  simp only [clockPolyPart,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  split
  · rfl
  · rename_i h
    simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n), clockPart_zero]

theorem clockPolyPart_zero (b : Bool) : clockPolyPart b 0 = 0 := by
  ext n
  simp only [clockPolyPart_coeff,coeff_zero,clockPart_zero]

theorem clockPolyPart_add (b : Bool) (p q : ℂ[X]) :
    clockPolyPart b (p+q)=clockPolyPart b p+clockPolyPart b q := by
  ext n
  simp only [clockPolyPart_coeff,coeff_add,clockPart_add]

theorem clockPolyPart_sum {I : Type*} (s : Finset I) (f : I → ℂ[X]) (b : Bool) :
    clockPolyPart b (∑ i ∈ s, f i)=∑ i ∈ s, clockPolyPart b (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [clockPolyPart_zero]
  | insert x s hs ih => simp [Finset.sum_insert hs,clockPolyPart_add,ih]

theorem clockPolyPart_mul_map_real (b : Bool) (p : ℂ[X]) (q : ℝ[X]) :
    clockPolyPart b (p*q.map Complex.ofRealHom)=clockPolyPart b p*q := by
  ext n
  simp only [clockPolyPart_coeff,coeff_mul,coeff_map]
  have H (s : Finset (ℕ×ℕ)) (g : ℕ×ℕ → ℂ) :
      clockPart b (∑ i ∈ s, g i) = ∑ i ∈ s, clockPart b (g i) := by
    classical
    induction s using Finset.induction with
    | empty => simp [clockPart_zero]
    | insert i s hi ih => simp [Finset.sum_insert hi,clockPart_add,ih]
  rw [H]
  simp only [show ∀ x : ℝ, Complex.ofRealHom x = (x:ℂ) from fun _ => rfl,clockPart_mul_real]

theorem clockPolyParts_zero_iff (p : ℂ[X]) :
    (∀ b, clockPolyPart b p=0) ↔ p=0 := by
  constructor
  · intro h
    ext n
    have hr := congrArg (fun q : ℝ[X] => q.coeff n) (h false)
    have hi := congrArg (fun q : ℝ[X] => q.coeff n) (h true)
    apply Complex.ext
    · simpa [clockPolyPart_coeff,clockPart] using hr
    · simpa [clockPolyPart_coeff,clockPart] using hi
  · rintro rfl b
    exact clockPolyPart_zero b

theorem clockPolyParts_reassemble (p : ℂ[X]) :
    (clockPolyPart false p).map Complex.ofRealHom +
      C Complex.I * (clockPolyPart true p).map Complex.ofRealHom = p := by
  ext n
  simp only [coeff_add,coeff_C_mul,coeff_map,clockPolyPart_coeff,clockPart,Bool.false_eq_true,ite_false,ite_true,
    show ∀ x : ℝ, Complex.ofRealHom x = (x:ℂ) from fun _ => rfl]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

end Vienna46

