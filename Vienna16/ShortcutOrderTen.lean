module
public import Vienna16.ShortcutJetPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Degree
@[expose] public section
namespace Vienna16
open scoped BigOperators
open Polynomial

def orderTenNear (f g : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    ‖f t - g t‖ ≤ C*t^10

def boundedNearZero (f : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → ‖f t‖ ≤ C

theorem polynomial_boundedNearZero (p : ℂ[X]) :
    boundedNearZero (fun t => p.eval (t:ℂ)) := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i‖, 1, one_pos, fun t ht hε => ?_⟩
  change ‖p.eval (t:ℂ)‖ ≤ _
  rw [eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le hε.le (n := i)) (norm_nonneg (p.coeff i))

theorem orderTenNear.refl (f : ℝ → ℂ) : orderTenNear f f :=
  ⟨0,1,one_pos, by simp⟩
theorem orderTenNear.trans {f g h : ℝ → ℂ} (hf : orderTenNear f g) (hg : orderTenNear g h) :
    orderTenNear f h := by
  obtain ⟨A,a,ha,hA⟩ := hf
  obtain ⟨B,b,hb,hB⟩ := hg
  refine ⟨A+B,min a b,lt_min ha hb,?_⟩
  intro t ht hh
  have h₁ := hA t ht (lt_of_lt_of_le hh (min_le_left _ _))
  have h₂ := hB t ht (lt_of_lt_of_le hh (min_le_right _ _))
  calc
    ‖f t - h t‖ = ‖(f t - g t) + (g t - h t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ A*t^10 + B*t^10 := add_le_add h₁ h₂
    _ = (A+B)*t^10 := by ring

theorem orderTenNear.add {f g h k : ℝ → ℂ} (hf : orderTenNear f g) (hh : orderTenNear h k) :
    orderTenNear (fun t => f t + h t) (fun t => g t + k t) := by
  obtain ⟨A,a,ha,hA⟩ := hf
  obtain ⟨B,b,hb,hB⟩ := hh
  refine ⟨A+B,min a b,lt_min ha hb,?_⟩
  intro t ht hlt
  have h₁ := hA t ht (lt_of_lt_of_le hlt (min_le_left _ _))
  have h₂ := hB t ht (lt_of_lt_of_le hlt (min_le_right _ _))
  calc
    ‖(f t + h t) - (g t + k t)‖ = ‖(f t - g t) + (h t - k t)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

theorem orderTenNear.of_poly_dvd {p q : ℂ[X]} (h : (X:ℂ[X])^10 ∣ p-q) :
    orderTenNear (fun t : ℝ => p.eval t) (fun t => q.eval t) := by
  obtain ⟨R,hR⟩ := polynomialOrderTen_error h
  obtain ⟨B,b,hb,hB⟩ := polynomial_boundedNearZero R
  refine ⟨B,b,hb,?_⟩
  intro t ht hlt
  change ‖p.eval (t:ℂ) - q.eval (t:ℂ)‖ ≤ _
  rw [hR,Complex.norm_mul,Complex.norm_pow,Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm (_^10)]
  gcongr
  exact hB t ht hlt

theorem boundedNearZero.of_orderTen {f g : ℝ → ℂ} (hf : orderTenNear f g) (hg : boundedNearZero g) :
    boundedNearZero f := by
  obtain ⟨A,a,ha,hA⟩ := hf
  obtain ⟨B,b,hb,hB⟩ := hg
  refine ⟨|A|+B,min (min a b) 1,lt_min (lt_min ha hb) one_pos,?_⟩
  intro t ht h
  have hmin := h.trans_le (min_le_left _ _)
  have h₁ := hA t ht (hmin.trans_le (min_le_left _ _))
  have h₂ := hB t ht (hmin.trans_le (min_le_right _ _))
  have hpow : t^10 ≤ 1 := pow_le_one₀ ht.le (h.trans_le (min_le_right _ _)).le
  calc
    ‖f t‖ = ‖(f t-g t)+g t‖ := by rw [sub_add_cancel]
    _ ≤ ‖f t-g t‖+‖g t‖ := norm_add_le _ _
    _ ≤ A*t^10+B := add_le_add h₁ h₂
    _ ≤ |A| * 1+B := by
      exact add_le_add_left ((mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg ht.le _)).trans
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg A))) B
    _ = _ := by ring

theorem orderTenNear.mul {f g h k : ℝ → ℂ} (hf : orderTenNear f g)
    (hh : orderTenNear h k) (hk : boundedNearZero h) (hg : boundedNearZero g) :
    orderTenNear (fun t => f t * h t) (fun t => g t * k t) := by
  obtain ⟨A,a,ha,hA⟩ := hf
  obtain ⟨B,b,hb,hB⟩ := hh
  obtain ⟨H,u,hu,hH⟩ := hk
  obtain ⟨G,v,hv,hG⟩ := hg
  refine ⟨|A| * |H|+|B| * |G|,min (min a b) (min u v),lt_min (lt_min ha hb) (lt_min hu hv),?_⟩
  intro t ht hlt
  have ha' := hlt.trans_le (min_le_left _ _)
  have hu' := hlt.trans_le (min_le_right _ _)
  have h₁ := hA t ht (ha'.trans_le (min_le_left _ _))
  have h₂ := hB t ht (ha'.trans_le (min_le_right _ _))
  have h₃ := hH t ht (hu'.trans_le (min_le_left _ _))
  have h₄ := hG t ht (hu'.trans_le (min_le_right _ _))
  have hp : 0 ≤ t^10 := pow_nonneg ht.le _
  calc
    ‖f t*h t-g t*k t‖ = ‖(f t-g t)*h t+g t*(h t-k t)‖ := by congr 1; ring
    _ ≤ ‖f t-g t‖*‖h t‖+‖g t‖*‖h t-k t‖ := by
      simpa only [Complex.norm_mul] using norm_add_le ((f t-g t)*h t) (g t*(h t-k t))
    _ ≤ (|A| * t^10)*|H| + |G| * (|B| * t^10) := by
      exact add_le_add
        (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right (le_abs_self A) hp))
          (h₃.trans (le_abs_self H)) (norm_nonneg _) (mul_nonneg (abs_nonneg A) hp))
        (mul_le_mul (h₄.trans (le_abs_self G))
          (h₂.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hp)) (norm_nonneg _) (abs_nonneg G))
    _ = (|A| * |H|+|B| * |G|)*t^10 := by ring

noncomputable def jetAt (p : ShortcutJet) (t : ℝ) : ℂ := (jetPolynomial p).eval (t:ℂ)

theorem jetApprox_mul {f g : ℝ → ℂ} {p q : ShortcutJet}
    (hf : orderTenNear f (jetAt p)) (hg : orderTenNear g (jetAt q)) :
    orderTenNear (fun t => f t*g t) (jetAt (jetMul p q)) := by
  apply (hf.mul hg (boundedNearZero.of_orderTen hg (polynomial_boundedNearZero _))
    (polynomial_boundedNearZero _)).trans
  unfold jetAt
  simpa only [Polynomial.eval_mul] using orderTenNear.of_poly_dvd (jetPolynomial_mul_dvd p q)

theorem jetApprox_matVec {f : ℝ → Fin 4 → Fin 4 → ℂ} {g : ℝ → Fin 4 → ℂ}
    {M : Fin 4 → Fin 4 → ShortcutJet} {u : Fin 4 → ShortcutJet}
    (hf : ∀ i j, orderTenNear (fun t => f t i j) (jetAt (M i j)))
    (hg : ∀ j, orderTenNear (fun t => g t j) (jetAt (u j))) (i : Fin 4) :
    orderTenNear (fun t => ∑ j : Fin 4, f t i j*g t j) (jetAt (jetMatVec M u i)) := by
  have H (j : Fin 4) := jetApprox_mul (hf i j) (hg j)
  have hsum := ((H 0).add (H 1)).add ((H 2).add (H 3))
  unfold jetAt
  simpa only [Fin.sum_univ_four,jetMatVec,jetAt,jetPolynomial_add,Polynomial.eval_add,
    add_assoc] using hsum

end Vienna16

