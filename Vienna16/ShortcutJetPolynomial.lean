module
public import Vienna16.DiagonalSeedTaylorCertificate
public import Mathlib.Algebra.Polynomial.Div
@[expose] public section
namespace Vienna16
open scoped BigOperators
open Polynomial

noncomputable def jetPolynomial (p : ShortcutJet) : ℂ[X] :=
  ∑ i ∈ Finset.range 10, monomial i (jetCoeff p i).eval

theorem coeff_jetPolynomial (p : ShortcutJet) (n : ℕ) :
    (jetPolynomial p).coeff n = if n < 10 then (jetCoeff p n).eval else 0 := by
  classical
  simp [jetPolynomial, finsetSum_coeff, coeff_monomial]

theorem jetCoeff_jetOf {n : ℕ} (h : n < 10) (f : ℕ → QComplex) :
    jetCoeff (jetOf f) n = f n := by
  unfold jetCoeff jetOf
  rw [getElem?_pos _ _ (by simpa only [List.length_ofFn] using h)]
  rw [Option.getD_some, List.getElem_ofFn]

theorem QComplex.eval_foldl_add (l : List QComplex) (c : QComplex) :
    (l.foldl QComplex.add c).eval = c.eval + (l.map QComplex.eval).sum := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih => simp [ih,eval_add,add_assoc]

theorem coeff_jetMul (p q : ShortcutJet) {n : ℕ} (hn : n < 10) :
    (jetPolynomial (jetMul p q)).coeff n = (jetPolynomial p * jetPolynomial q).coeff n := by
  rw [coeff_jetPolynomial,ite_eq_left hn,jetMul,jetCoeff_jetOf hn,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← List.foldl_map]
  simp only [QComplex.eval_foldl_add,List.map_map,
    QComplex.eval_ofRat,Rat.cast_zero,zero_add]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_apply, QComplex.eval_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_range.mp hx
  rw [coeff_jetPolynomial,coeff_jetPolynomial,ite_eq_left (by omega),ite_eq_left (by omega)]

theorem jetPolynomial_mul_dvd (p q : ShortcutJet) :
    (X:ℂ[X])^10 ∣ jetPolynomial p * jetPolynomial q - jetPolynomial (jetMul p q) := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, coeff_jetMul p q hn, sub_self]


theorem jetPolynomial_add (p q : ShortcutJet) :
    jetPolynomial (jetAdd p q) = jetPolynomial p + jetPolynomial q := by
  ext n
  simp only [coeff_jetPolynomial,coeff_add]
  split
  · rename_i hn
    rw [jetAdd,jetCoeff_jetOf hn,QComplex.eval_add]
  · simp

theorem jetPolynomial_zero : jetPolynomial jetZero = 0 := by
  ext n
  rw [coeff_jetPolynomial,coeff_zero]
  split
  · rename_i hn
    rw [jetZero,jetCoeff_jetOf hn,QComplex.eval_ofRat,Rat.cast_zero]
  · rfl


theorem jetMatVec_dvd (M : Fin 4 → Fin 4 → ShortcutJet) (u : Fin 4 → ShortcutJet) (i : Fin 4) :
    (X:ℂ[X])^10 ∣ ∑ j : Fin 4, jetPolynomial (M i j) * jetPolynomial (u j) -
      jetPolynomial (jetMatVec M u i) := by
  unfold jetMatVec
  simp only [jetPolynomial_add,Fin.sum_univ_four]
  have h (j : Fin 4) := jetPolynomial_mul_dvd (M i j) (u j)
  convert dvd_add (dvd_add (h 0) (h 1)) (dvd_add (h 2) (h 3)) using 1
  ring

theorem polynomialOrderTen_error {p q : ℂ[X]} (h : (X:ℂ[X])^10 ∣ p-q) :
    ∃ R : ℂ[X], ∀ z : ℂ, p.eval z - q.eval z = z^10 * R.eval z := by
  obtain ⟨R,hr⟩ := h
  refine ⟨R, fun z => ?_⟩
  simpa using congrArg (Polynomial.eval z) hr

end Vienna16
