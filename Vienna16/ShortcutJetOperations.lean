module
public import Vienna16.ShortcutOrderTen
public import Vienna16.DiagonalSeedFactors
@[expose] public section
namespace Vienna16
open scoped BigOperators
open Polynomial

theorem jetCoeff_scale (p : ShortcutJet) (c : QComplex) (n : ℕ) :
    jetCoeff (jetScale p c) n = c.mul (jetCoeff p n) := by
  unfold jetScale jetCoeff
  rw [List.getElem?_map]
  cases h : p[n]? with
  | none => simp [QComplex.mul]
  | some a => rfl

theorem jetPolynomial_scale (p : ShortcutJet) (c : QComplex) :
    jetPolynomial (jetScale p c) = C c.eval * jetPolynomial p := by
  ext n
  rw [coeff_C_mul,coeff_jetPolynomial,coeff_jetPolynomial]
  split
  · rw [jetCoeff_scale,QComplex.eval_mul]
  · simp

theorem jetCoeff_neg (p : ShortcutJet) (n : ℕ) :
    (jetCoeff (jetNeg p) n).eval = -(jetCoeff p n).eval := by
  unfold jetNeg jetCoeff
  rw [List.getElem?_map]
  cases h : p[n]? with
  | none => simp [QComplex.eval_ofRat]
  | some a => exact QComplex.eval_neg a

theorem jetPolynomial_neg (p : ShortcutJet) :
    jetPolynomial (jetNeg p) = -jetPolynomial p := by
  ext n
  rw [coeff_neg,coeff_jetPolynomial,coeff_jetPolynomial]
  split
  · exact jetCoeff_neg p n
  · simp

theorem jetPolynomial_monomial {n : ℕ} (hn : n < 10) (q : QComplex) :
    jetPolynomial (jetMonomial n q) = monomial n q.eval := by
  ext i
  rw [coeff_jetPolynomial,coeff_monomial]
  by_cases hi : i < 10
  · rw [ite_eq_left hi,jetMonomial,jetCoeff_jetOf hi]
    by_cases hn' : i=n
    · subst i; simp
    · simp [hn',Ne.symm hn',qZero,QComplex.eval_ofRat]
  · rw [ite_eq_right hi,ite_eq_right (by omega)]

theorem jetAt_monomial {n : ℕ} (hn : n < 10) (q : QComplex) (t : ℝ) :
    jetAt (jetMonomial n q) t = q.eval * (t:ℂ)^n := by
  rw [jetAt,jetPolynomial_monomial hn,eval_monomial]

theorem jetAt_add (p q : ShortcutJet) (t : ℝ) :
    jetAt (jetAdd p q) t = jetAt p t + jetAt q t := by
  simp only [jetAt,jetPolynomial_add,eval_add]

theorem jetAt_scale (p : ShortcutJet) (c : QComplex) (t : ℝ) :
    jetAt (jetScale p c) t = c.eval * jetAt p t := by
  simp only [jetAt,jetPolynomial_scale,eval_mul,eval_C]

theorem jetAt_neg (p : ShortcutJet) (t : ℝ) : jetAt (jetNeg p) t = -jetAt p t := by
  simp only [jetAt,jetPolynomial_neg,eval_neg]

theorem jetApprox_scale {f : ℝ → ℂ} {p : ShortcutJet} (h : orderTenNear f (jetAt p))
    (c : QComplex) : orderTenNear (fun t => c.eval*f t) (jetAt (jetScale p c)) := by
  obtain ⟨B,e,he,hB⟩ := h
  refine ⟨‖c.eval‖*B,e,he,?_⟩
  intro t ht hlt
  rw [jetAt_scale,← mul_sub,Complex.norm_mul,mul_assoc]
  gcongr
  exact hB t ht hlt

theorem jetApprox_add {f g : ℝ → ℂ} {p q : ShortcutJet}
    (hf : orderTenNear f (jetAt p)) (hg : orderTenNear g (jetAt q)) :
    orderTenNear (fun t => f t+g t) (jetAt (jetAdd p q)) := by
  have h : jetAt (jetAdd p q) = fun t => jetAt p t + jetAt q t := funext (jetAt_add p q)
  rw [h]
  exact hf.add hg

theorem jetApprox_power (p : ShortcutJet) (n : ℕ) :
    orderTenNear (fun t => jetAt p t ^ n) (jetAt (jetPower p n)) := by
  induction n with
  | zero =>
    have h : jetAt (jetPower p 0) = fun _ => 1 := by
      funext t
      simp [jetPower,jetAt_monomial (by decide : 0 < 10),qOne,QComplex.eval_ofRat]
    rw [h]
    simpa using orderTenNear.refl (fun _ => (1:ℂ))
  | succ n ih =>
    simp only [jetPower,pow_succ']
    exact jetApprox_mul (orderTenNear.refl _) ih

end Vienna16

