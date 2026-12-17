module
public import Vienna16.ShortcutJetOperations
public import Vienna16.CubicTrigRemainder
@[expose] public section
namespace Vienna16

theorem orderTenNear.symm {f g : ℝ → ℂ} (h : orderTenNear f g) : orderTenNear g f := by
  obtain ⟨B,e,he,hB⟩ := h
  exact ⟨B,e,he,fun t ht hlt => (norm_sub_rev _ _).trans_le (hB t ht hlt)⟩

theorem orderTenNear.congr_right {f g h : ℝ → ℂ} (H : orderTenNear f g)
    (eq : ∀ t, g t = h t) : orderTenNear f h := by
  have hi : g = h := funext eq
  exact hi ▸ H

theorem jetAt_const (q : QComplex) (t : ℝ) : jetAt (jetMonomial 0 q) t = q.eval := by
  rw [jetAt_monomial (by decide : 0 < 10),pow_zero,mul_one]

theorem jetAt_zero (t : ℝ) : jetAt jetZero t = 0 := by
  simp [jetAt,jetPolynomial_zero]

theorem jetApprox_ExpCubic
    (q : ShortcutJet) (H : Fin 4 → Fin 4 → ShortcutJet) (i j : Fin 4)
    (r : ℝ → ℝ) (A : ℝ → ℂ)
    (hq : orderTenNear (fun t => (((r t)^2:ℝ) : ℂ)) (jetAt q))
    (hA : orderTenNear A (jetAt (H i j))) :
    orderTenNear (fun t => cubicEntryTaylor (r t) (if i=j then 1 else 0) (A t))
      (jetAt (jetExpCubic q H i j)) := by
  have hone : orderTenNear (fun _ => (1:ℂ)) (jetAt (jetMonomial 0 qOne)) := by
    have H : jetAt (jetMonomial 0 qOne) = fun _ => 1 :=
      funext (by intro t; simp [jetAt_const,qOne,QComplex.eval_ofRat])
    rw [H]; exact orderTenNear.refl _
  have hq2 := (hq.mul hq
    (boundedNearZero.of_orderTen hq (polynomial_boundedNearZero _))
    (polynomial_boundedNearZero _)).trans (by simpa only [pow_two] using jetApprox_power q 2)
  have hodd := jetApprox_scale (jetApprox_mul
    (jetApprox_add hone (jetApprox_scale hq (QComplex.ofRat (-1/6)))) hA) qI
  have heven := jetApprox_add hone (jetApprox_add
    (jetApprox_scale hq (QComplex.ofRat (-1/2)))
    (jetApprox_scale hq2 (QComplex.ofRat (1/24))))
  unfold jetExpCubic
  by_cases hh : i=j
  · rw [ite_eq_left hh,ite_eq_left hh]
    convert jetApprox_add heven hodd using 1
    funext t
    simp [cubicEntryTaylor,qI,qOne,QComplex.eval_imag,QComplex.eval_ofRat]
    ring
  · rw [ite_eq_right hh,ite_eq_right hh]
    have hz : orderTenNear (fun _ => (0:ℂ)) (jetAt jetZero) := by
      rw [show jetAt jetZero = fun _ => 0 by exact funext jetAt_zero]
      exact orderTenNear.refl _
    convert jetApprox_add hz hodd using 1
    funext t
    simp [cubicEntryTaylor,qI,qOne,QComplex.eval_imag,QComplex.eval_ofRat]
    ring

end Vienna16

