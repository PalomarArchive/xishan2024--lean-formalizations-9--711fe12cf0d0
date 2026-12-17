module
public import Vienna16.CalibrationLocalCharts

@[expose] public section
namespace Vienna16
open Set

theorem calibTrig_finite_levels {f : ℝ → ℝ} (hf : CalibTrig f)
    (hn : ¬ ∀ t, f t = f 0) (a b k : ℝ) : {t ∈ Icc a b | f t = k}.Finite := by
  have hconst : CalibTrig (fun _ => k) := ⟨0,0,k,by simp⟩
  rcases (hf.sub hconst).zeros a b with h|h
  · exfalso
    apply hn
    intro t
    have h1 := sub_eq_zero.mp (h t)
    have h2 := sub_eq_zero.mp (h 0)
    exact h1.trans h2.symm
  · simpa [sub_eq_zero] using h

theorem constant_y_of_constant_xz {x y z : ℝ → ℝ}
    (hy : Continuous y) (hs : ∀ t, x t^2+y t^2+z t^2=1)
    (hx : ∀ t, x t = x 0) (hz : ∀ t, z t = z 0) :
    ∀ t, y t = y 0 := by
  intro t
  have hs' (u : ℝ) : y u^2 = y 0^2 := by
    have h := hs u
    rw [hx u,hz u] at h
    linarith [hs 0]
  by_contra hn
  have H : y t = -y 0 := by
    have h := mul_eq_zero.mp (show (y t-y 0)*(y t+y 0)=0 by nlinarith [hs' t])
    rcases h with h|h
    · exact False.elim (hn (sub_eq_zero.mp h))
    · linarith
  have H0 : y 0 ≠ 0 := by intro h; apply hn; linarith
  have hb : (0:ℝ) ∈ uIcc (y 0) (y t) := by
    rw [H]
    rcases le_total 0 (y 0) with h|h
    · exact mem_uIcc.mpr (Or.inr ⟨by linarith,h⟩)
    · exact mem_uIcc.mpr (Or.inl ⟨h,by linarith⟩)
  obtain ⟨u,_,hu⟩ := intermediate_value_uIcc hy.continuousOn hb
  have Hsq := hs' u
  rw [hu] at Hsq
  exact H0 (by nlinarith)

theorem calibration_interior_off_finite {x y z : ℝ → ℝ} (hx : CalibTrig x)
    (hy : CalibTrig y) (hz : CalibTrig z) (hs : ∀ t, x t^2+y t^2+z t^2=1) (a b : ℝ) :
    (∀ t, x t = x 0 ∧ y t = y 0 ∧ z t = z 0) ∨
      ∃ bad : Finset ℝ, ∀ t ∈ Icc a b, t ∉ bad →
        0 < max |x t| |y t| ∧ (min |x t| |y t|)^2 < 1/2 := by
  classical
  have Hxy (t : ℝ) : (max |x t| |y t|)^2+(min |x t| |y t|)^2+z t^2=1 := by
    rcases le_total |x t| |y t| with H|H <;>
      simp [max_eq_left H,max_eq_right H,min_eq_left H,min_eq_right H,sq_abs,add_comm,hs t]
  have Hr (t : ℝ) : (min |x t| |y t|)^2 ≤ (max |x t| |y t|)^2 :=
    pow_le_pow_left₀ (le_min (abs_nonneg _) (abs_nonneg _))
      ((min_le_left _ _).trans (le_max_left _ _)) _
  by_cases hzc : ∀ t, z t = z 0
  · by_cases hxc : ∀ t, x t = x 0
    · exact Or.inl (fun t => ⟨hxc t,constant_y_of_constant_xz hy.continuous hs hxc hzc t,hzc t⟩)
    · right
      let r := Real.sqrt 2/2
      have hr : r^2 = 1/2 := by dsimp [r]; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
      let A := calibTrig_finite_levels hx hxc a b 0
      let B := calibTrig_finite_levels hx hxc a b r
      let C := calibTrig_finite_levels hx hxc a b (-r)
      refine ⟨A.toFinset ∪ B.toFinset ∪ C.toFinset,fun t ht hn => ?_⟩
      have h₀ : x t ≠ 0 := fun H => hn (by simp [ht.1, ht.2, H])
      have h₁ : x t ≠ r := fun H => hn (by simp [ht.1, ht.2, H])
      have h₂ : x t ≠ -r := fun H => hn (by simp [ht.1, ht.2, H])
      refine ⟨(abs_pos.mpr h₀).trans_le (le_max_left _ _),?_⟩
      by_contra! H
      have hxy : x t^2 = r^2 := by
        have H1 : (min |x t| |y t|)^2 ≤ (|x t|)^2 := pow_le_pow_left₀
          (le_min (abs_nonneg _) (abs_nonneg _)) (min_le_left _ _) _
        have H2 : (|x t|)^2 ≤ (max |x t| |y t|)^2 := pow_le_pow_left₀
          (abs_nonneg _) (le_max_left _ _) _
        rw [sq_abs] at H1 H2
        nlinarith [Hxy t,Hr t,sq_nonneg (z t)]
      rcases mul_eq_zero.mp (show (x t-r)*(x t+r)=0 by nlinarith) with hu|hu
      · exact h₁ (sub_eq_zero.mp hu)
      · exact h₂ (by linarith)
  · right
    let A := calibTrig_finite_levels hz hzc a b 0
    let B := calibTrig_finite_levels hz hzc a b 1
    let C := calibTrig_finite_levels hz hzc a b (-1)
    refine ⟨A.toFinset ∪ B.toFinset ∪ C.toFinset,fun t ht hn => ?_⟩
    have h₀ : z t ≠ 0 := fun H => hn (by simp [ht.1, ht.2, H])
    have h₁ : z t ≠ 1 := fun H => hn (by simp [ht.1, ht.2, H])
    have h₂ : z t ≠ -1 := fun H => hn (by simp [ht.1, ht.2, H])
    constructor
    · by_contra! H
      have hh (r : ℝ) (h : |r| ≤ 0) : r = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
      have Hx := hh (x t) ((le_max_left _ _).trans H)
      have Hy := hh (y t) ((le_max_right _ _).trans H)
      have Hs := hs t
      rw [Hx,Hy] at Hs
      rcases mul_eq_zero.mp (show (z t-1)*(z t+1)=0 by nlinarith) with hu|hu
      · exact h₁ (sub_eq_zero.mp hu)
      · exact h₂ (by linarith)
    · nlinarith [Hxy t, Hr t, sq_pos_of_ne_zero h₀]

end Vienna16
