module
public import Vienna16.ShortcutNearTwo
@[expose] public section
namespace Vienna16

theorem singleSeedJet_analytic (x : ShortcutJet) (P : Fin 4 → Fin 4 → QComplex)
    (r : ℝ → ℝ) (hr : nearOrderTwo r) (hx : ∀ t, jetAt x t = (r t : ℂ))
    (h0 : ∃ ξ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → r t ≠ 0) (i j : Fin 4) :
    orderTenNear (fun t => cubicEntry (r t) (if i=j then 1 else 0) ((r t:ℂ)*(P i j).eval))
      (jetAt (jetExpCubic (jetPower x 2) (singleSeedGen x P) i j)) := by
  let d : ℂ := if i=j then 1 else 0
  have hd : ‖d‖ ≤ 1 := by
    by_cases hij : i=j
    · simp only [d,hij,ite_true]
      rw [← Complex.ofReal_one,Complex.norm_real,Real.norm_eq_abs,abs_one]
    · simp [d,hij]
  have hA : nearOrderTwo (fun t => (r t:ℂ)*(P i j).eval) := by
    simpa only [mul_comm] using hr.realCast.mul_const (P i j).eval
  have hq : orderTenNear (fun t => (((r t)^2:ℝ):ℂ)) (jetAt (jetPower x 2)) := by
    simpa only [hx,Complex.ofReal_pow] using jetApprox_power x 2
  have hB : orderTenNear (fun t => (r t:ℂ)*(P i j).eval) (jetAt (singleSeedGen x P i j)) := by
    have h : jetAt (singleSeedGen x P i j) = fun t => (r t:ℂ)*(P i j).eval := by
      funext t
      simp [singleSeedGen,jetAt_scale,hx,mul_comm]
    rw [h]
    exact orderTenNear.refl _
  exact (orderTenNear.cubicTaylor r _ d hr hA hd h0).trans (jetApprox_ExpCubic _ _ i j r _ hq hB)

theorem doubleSeedJet_analytic (x y : ShortcutJet) (P Q : Fin 4 → Fin 4 → QComplex)
    (a b : ℝ → ℝ) (ha : nearOrderTwo a) (hb : nearOrderTwo b)
    (hx : ∀ t, jetAt x t = (a t : ℂ)) (hy : ∀ t, jetAt y t = (b t : ℂ))
    (h0 : ∃ ξ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → a t ≠ 0) (i j : Fin 4) :
    orderTenNear (fun t => cubicEntry (Real.sqrt ((a t)^2+(b t)^2)) (if i=j then 1 else 0)
      ((a t:ℂ)*(P i j).eval-(b t:ℂ)*(Q i j).eval))
      (jetAt (jetExpCubic (doubleSeedSq x y) (doubleSeedGen x y P Q) i j)) := by
  let r := fun t => Real.sqrt ((a t)^2+(b t)^2)
  let A := fun t => (a t:ℂ)*(P i j).eval - (b t:ℂ)*(Q i j).eval
  let d : ℂ := if i=j then 1 else 0
  have hd : ‖d‖ ≤ 1 := by
    by_cases hij : i=j
    · simp only [d,hij,ite_true]
      rw [← Complex.ofReal_one,Complex.norm_real,Real.norm_eq_abs,abs_one]
    · simp [d,hij]
  have hA : nearOrderTwo A := by
    have hh := (ha.realCast.mul_const (P i j).eval).add (hb.realCast.mul_const (Q i j).eval).neg
    simpa only [A,sub_eq_add_neg,mul_comm] using hh
  have hr : nearOrderTwo r := nearOrderTwo.radius ha hb
  obtain ⟨ξ,hξ,hno⟩ := h0
  have hr0 : ∃ ξ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → r t ≠ 0 := by
    refine ⟨ξ,hξ,fun t ht hlt => ?_⟩
    have ha' := sq_pos_of_ne_zero (hno t ht hlt)
    exact (Real.sqrt_pos_of_pos (by linarith [sq_nonneg (b t)])).ne'
  have hq : orderTenNear (fun t => (((r t)^2:ℝ):ℂ)) (jetAt (doubleSeedSq x y)) := by
    have heq (t : ℝ) : r t ^ 2 = (a t)^2+(b t)^2 := Real.sq_sqrt (by positivity)
    simp_rw [heq,Complex.ofReal_add,Complex.ofReal_pow,doubleSeedSq]
    exact jetApprox_add (by simpa only [hx] using jetApprox_power x 2)
      (by simpa only [hy] using jetApprox_power y 2)
  have hB : orderTenNear A (jetAt (doubleSeedGen x y P Q i j)) := by
    have h : jetAt (doubleSeedGen x y P Q i j) = A := by
      funext t
      simp [doubleSeedGen,jetAt_scale,jetAt_add,hx,hy,QComplex.eval_neg,A]
      ring
    rw [h]
    exact orderTenNear.refl _
  exact (orderTenNear.cubicTaylor r A d hr hA hd hr0).trans (jetApprox_ExpCubic _ _ i j r A hq hB)

end Vienna16

