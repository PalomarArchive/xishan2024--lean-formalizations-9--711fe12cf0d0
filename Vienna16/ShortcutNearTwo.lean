module
public import Vienna16.ShortcutCubicJet
@[expose] public section
namespace Vienna16

def nearOrderTwo {F : Type} [Norm F] (g : ℝ → F) : Prop :=
  ∃ B ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε → ‖g t‖ ≤ B*t^2

theorem nearOrderTwo.realCast {g : ℝ → ℝ} (h : nearOrderTwo g) :
    nearOrderTwo (fun t => (g t : ℂ)) := by
  obtain ⟨B,e,he,hB⟩ := h
  exact ⟨B,e,he,by simpa using hB⟩

theorem nearOrderTwo.mul_const {g : ℝ → ℂ} (h : nearOrderTwo g) (c : ℂ) :
    nearOrderTwo (fun t => c*g t) := by
  obtain ⟨B,e,he,hB⟩ := h
  refine ⟨‖c‖*B,e,he,fun t ht hlt => ?_⟩
  rw [Complex.norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB t ht hlt) (norm_nonneg _)

theorem nearOrderTwo.add {F : Type} [SeminormedAddCommGroup F] {g h : ℝ → F}
    (hg : nearOrderTwo g) (hh : nearOrderTwo h) : nearOrderTwo (fun t => g t+h t) := by
  obtain ⟨A,a,ha,hA⟩ := hg
  obtain ⟨B,b,hb,hB⟩ := hh
  refine ⟨A+B,min a b,lt_min ha hb,?_⟩
  intro t ht hlt
  calc
    _ ≤ ‖g t‖+‖h t‖ := norm_add_le _ _
    _ ≤ A*t^2+B*t^2 := add_le_add (hA t ht (hlt.trans_le (min_le_left _ _)))
      (hB t ht (hlt.trans_le (min_le_right _ _)))
    _ = _ := by ring

theorem nearOrderTwo.monomial (a : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    nearOrderTwo (fun t => a*t^n) := by
  refine ⟨|a|,1,one_pos,?_⟩
  intro t ht hlt
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg ht.le _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le hlt.le hn) (abs_nonneg _)

theorem nearOrderTwo.neg {F : Type} [SeminormedAddCommGroup F] {g : ℝ → F}
    (hg : nearOrderTwo g) : nearOrderTwo (fun t => -g t) := by
  obtain ⟨A,a,ha,hA⟩ := hg
  exact ⟨A,a,ha,by simpa using hA⟩

theorem nearOrderTwo.radius {a b : ℝ → ℝ} (ha : nearOrderTwo a) (hb : nearOrderTwo b) :
    nearOrderTwo (fun t => Real.sqrt ((a t)^2+(b t)^2)) := by
  obtain ⟨A,e,he,hA⟩ := ha
  obtain ⟨B,f,hf,hB⟩ := hb
  refine ⟨|A|+|B|,min e f,lt_min he hf,?_⟩
  intro t ht hlt
  have ha := hA t ht (hlt.trans_le (min_le_left _ _))
  have hb := hB t ht (hlt.trans_le (min_le_right _ _))
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hx : 0 ≤ (|A|+|B|)*t^2 := by positivity
  apply (Real.sqrt_le_iff).mpr ⟨hx,?_⟩
  have h1 : |a t| ≤ |A| * t^2 := ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have h2 : |b t| ≤ |B| * t^2 := hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have h1' := pow_le_pow_left₀ (abs_nonneg (a t)) h1 2
  have h2' := pow_le_pow_left₀ (abs_nonneg (b t)) h2 2
  rw [sq_abs] at h1' h2'
  nlinarith [mul_nonneg (abs_nonneg A) (mul_nonneg (abs_nonneg B) (pow_nonneg ht.le 4))]

theorem orderTenNear.cubicTaylor
    (r : ℝ → ℝ) (A : ℝ → ℂ) (d : ℂ)
    (hr : nearOrderTwo r) (hA : nearOrderTwo A) (hd : ‖d‖ ≤ 1)
    (h0 : ∃ ξ, 0 < ξ ∧ ∀ t, 0 < t → t < ξ → r t ≠ 0) :
    orderTenNear (fun t => cubicEntry (r t) d (A t)) (fun t => cubicEntryTaylor (r t) d (A t)) := by
  obtain ⟨R,e,he,hR⟩ := hr
  obtain ⟨B,f,hf,hB⟩ := hA
  obtain ⟨ξ,hξ,hz⟩ := h0
  have hδ : 0 < (1:ℝ)/(|R|+1) := by positivity
  refine ⟨R^5+R^4*B,min (min e f) (min ξ (min 1 (1/(|R|+1)))),
    lt_min (lt_min he hf) (lt_min hξ (lt_min one_pos hδ)),?_⟩
  intro t ht hlt
  have hEf := hlt.trans_le (min_le_left _ _)
  have hX := hlt.trans_le (min_le_right _ _)
  have h1 := (hX.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hd' := (hX.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hR' := hR t ht (hEf.trans_le (min_le_left _ _))
  have hRt : |R| * t ≤ 1 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < |R|+1)).mp hd'
    nlinarith
  have ht2 : t^2 ≤ t := by nlinarith
  have hr1 : |r t| ≤ 1 := calc
    _ ≤ R*t^2 := hR'
    _ ≤ |R| * t^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ |R| * t := mul_le_mul_of_nonneg_left ht2 (abs_nonneg _)
    _ ≤ _ := hRt
  have hres := cubicEntry_order10 (t:=t) hr1 (hz t ht (hX.trans_le (min_le_left _ _)))
    (by rwa [abs_of_nonneg ht.le])
    (by rw [abs_of_nonneg ht.le]; exact hB t ht (hEf.trans_le (min_le_right _ _))) hd
  simpa only [abs_of_nonneg ht.le] using hres

end Vienna16

