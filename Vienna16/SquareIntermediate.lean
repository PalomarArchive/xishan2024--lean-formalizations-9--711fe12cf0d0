module

public import Vienna16.SquareCrossing
public import Vienna16.RateContinuity

@[expose] public section
namespace Vienna16

def unitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

theorem unitSquare_compact : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc

noncomputable def squareSignLabel (a b : ℝ) : SquareLabel :=
  if a < 0 then .zero else if b < 0 then .one else .two

theorem squareSign_zero {a b : ℝ} (h : squareSignLabel a b = .zero) : a < 0 := by
  by_contra! hn
  rw [squareSignLabel, ite_eq_right (not_lt.mpr hn)] at h
  split at h <;> contradiction

theorem squareSign_one {a b : ℝ} (h : squareSignLabel a b = .one) : b < 0 := by
  by_contra! hn
  unfold squareSignLabel at h
  split at h
  · contradiction
  · rw [ite_eq_right (not_lt.mpr hn)] at h
    contradiction

theorem squareSign_two {a b : ℝ} (h : squareSignLabel a b = .two) : 0 ≤ a ∧ 0 ≤ b := by
  unfold squareSignLabel at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact ⟨not_lt.mp ‹¬a < 0›, not_lt.mp ‹¬b < 0›⟩

theorem squareFullTriangle_contains (a b c q : SquareLabel) (h : squareFullTriangle a b c) :
    q = a ∨ q = b ∨ q = c := by
  cases a <;> cases b <;> cases c <;> cases q <;> simp_all [squareFullTriangle]

theorem cell_grid_close (n i j a b c d : ℕ) (hn : 0 < (n : ℝ))
    (ha : i ≤ a) (ha' : a ≤ i+1) (hb : j ≤ b) (hb' : b ≤ j+1)
    (hc : i ≤ c) (hc' : c ≤ i+1) (hd : j ≤ d) (hd' : d ≤ j+1) :
    dist ((a : ℝ) / n, (b : ℝ) / n) ((c : ℝ) / n, (d : ℝ) / n) ≤ 1 / n := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, ← sub_div, ← sub_div, abs_div, abs_div,
    abs_of_pos hn]
  apply max_le
  · apply (div_le_div_iff_of_pos_right hn).mpr
    apply abs_le.2
    have haR : (i : ℝ) ≤ a := by exact_mod_cast ha
    have hcR : (i : ℝ) ≤ c := by exact_mod_cast hc
    have haR' : (a : ℝ) ≤ i+1 := by exact_mod_cast ha'
    have hcR' : (c : ℝ) ≤ i+1 := by exact_mod_cast hc'
    constructor <;> linarith
  · apply (div_le_div_iff_of_pos_right hn).mpr
    apply abs_le.2
    have hbR : (j : ℝ) ≤ b := by exact_mod_cast hb
    have hdR : (j : ℝ) ≤ d := by exact_mod_cast hd
    have hbR' : (b : ℝ) ≤ j+1 := by exact_mod_cast hb'
    have hdR' : (d : ℝ) ≤ j+1 := by exact_mod_cast hd'
    constructor <;> linarith

/-- Two-dimensional intermediate-value principle, checked from a
finite grid flux plus compactness. -/
theorem square_intermediate_value (F B : ℝ × ℝ → ℝ)
    (hF : ContinuousOn F unitSquare) (hB : ContinuousOn B unitSquare)
    (hleft : ∀ y ∈ Set.Icc (0 : ℝ) 1, F (0,y) < 0)
    (hright : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < F (1,y))
    (hbot : ∀ x ∈ Set.Icc (0 : ℝ) 1, B (x,0) < 0)
    (htop : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < B (x,1)) :
    ∃ p ∈ unitSquare, F p = 0 ∧ B p = 0 := by
  classical
  by_contra! hnz
  let cost (p : ℝ × ℝ) := max |F p| |B p|
  have hcont : ContinuousOn cost unitSquare := hF.abs.sup hB.abs
  obtain ⟨p, hp, hmin⟩ := unitSquare_compact.exists_isMinOn
    ⟨(0,0), by norm_num [unitSquare]⟩ hcont
  let ε := cost p
  have hε : 0 < ε := by
    by_contra! hn
    have hfa : |F p| ≤ 0 := (le_max_left _ _).trans hn
    have hba : |B p| ≤ 0 := (le_max_right _ _).trans hn
    exact hnz p hp (abs_eq_zero.mp (le_antisymm hfa (abs_nonneg _)))
      (abs_eq_zero.mp (le_antisymm hba (abs_nonneg _)))
  obtain ⟨dF, hdF0, hdF⟩ := Metric.uniformContinuousOn_iff.mp
    (unitSquare_compact.uniformContinuousOn_of_continuous hF) ε hε
  obtain ⟨dB, hdB0, hdB⟩ := Metric.uniformContinuousOn_iff.mp
    (unitSquare_compact.uniformContinuousOn_of_continuous hB) ε hε
  let δ := min dF dB
  have hδ : 0 < δ := lt_min hdF0 hdB0
  obtain ⟨n, hn⟩ := exists_nat_gt (δ⁻¹)
  have hn0 : 0 < (n : ℝ) := (inv_pos.mpr hδ).trans hn
  have hnz' : (n : ℝ) ≠ 0 := hn0.ne'
  have hmesh : 1 / (n : ℝ) < δ := by
    apply (div_lt_iff₀ hn0).mpr
    simpa only [mul_comm δ] using (inv_lt_iff_one_lt_mul₀ hδ).mp hn
  let grid (i j : ℕ) : ℝ × ℝ := ((i : ℝ)/n, (j : ℝ)/n)
  have hfrac (i : ℕ) (hi : i ≤ n) : (i : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn0.le, (div_le_one hn0).mpr (by exact_mod_cast hi)⟩
  have hgrid (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : grid i j ∈ unitSquare :=
    ⟨hfrac i hi, hfrac j hj⟩
  let L (i j : ℕ) := squareSignLabel (F (grid i j)) (B (grid i j))
  have hl (j : ℕ) (hj : j ≤ n) : L 0 j = .zero := by
    simp [L, grid, squareSignLabel, hleft _ (hfrac j hj)]
  have hr (j : ℕ) (hj : j ≤ n) : L n j ≠ .zero := by
    intro h
    have hh := squareSign_zero h
    simp only [grid, div_self hnz'] at hh
    exact (not_lt_of_ge (hright _ (hfrac j hj)).le) hh
  have hb (i : ℕ) (hi : i ≤ n) : L i 0 ≠ .two := by
    intro h
    have hh := (squareSign_two h).2
    simp only [grid, Nat.cast_zero, zero_div] at hh
    exact (not_le_of_gt (hbot _ (hfrac i hi))) hh
  have ht (i : ℕ) (hi : i ≤ n) : L i n ≠ .one := by
    intro h
    have hh := squareSign_one h
    simp only [grid, div_self hnz'] at hh
    exact (not_lt_of_ge (htop _ (hfrac i hi)).le) hh
  obtain ⟨i, hi, j, hj, hx⟩ := square_tricolored_cell L n hl hr hb ht
  have labels (q : SquareLabel) :
      ∃ a b : ℕ, i ≤ a ∧ a ≤ i+1 ∧ j ≤ b ∧ b ≤ j+1 ∧ L a b = q := by
    rcases hx with h | h
    · rcases squareFullTriangle_contains _ _ _ q h with hq | hq | hq
      · exact ⟨i, j, le_rfl, Nat.le_succ _, le_rfl, Nat.le_succ _, hq.symm⟩
      · exact ⟨i+1,j,Nat.le_succ _,le_rfl,le_rfl,Nat.le_succ _,hq.symm⟩
      · exact ⟨i+1,j+1,Nat.le_succ _,le_rfl,Nat.le_succ _,le_rfl,hq.symm⟩
    · rcases squareFullTriangle_contains _ _ _ q h with hq | hq | hq
      · exact ⟨i, j, le_rfl, Nat.le_succ _, le_rfl, Nat.le_succ _, hq.symm⟩
      · exact ⟨i+1,j+1,Nat.le_succ _,le_rfl,Nat.le_succ _,le_rfl,hq.symm⟩
      · exact ⟨i,j+1,le_rfl,Nat.le_succ _,Nat.le_succ _,le_rfl,hq.symm⟩
  obtain ⟨a0,b0,ha0,ha'0,hb0,hb'0,hL0⟩ := labels .zero
  obtain ⟨a1,b1,ha1,ha'1,hb1,hb'1,hL1⟩ := labels .one
  obtain ⟨a2,b2,ha2,ha'2,hb2,hb'2,hL2⟩ := labels .two
  have hm0 := hgrid a0 b0 (ha'0.trans hi) (hb'0.trans hj)
  have hm1 := hgrid a1 b1 (ha'1.trans hi) (hb'1.trans hj)
  have hm2 := hgrid a2 b2 (ha'2.trans hi) (hb'2.trans hj)
  have h02 := (cell_grid_close n i j _ _ _ _ hn0 ha2 ha'2 hb2 hb'2 ha0 ha'0 hb0 hb'0).trans_lt
    (hmesh.trans_le (min_le_left _ _))
  have h12 := (cell_grid_close n i j _ _ _ _ hn0 ha2 ha'2 hb2 hb'2 ha1 ha'1 hb1 hb'1).trans_lt
    (hmesh.trans_le (min_le_right _ _))
  have hDF := hdF _ hm2 _ hm0 h02
  have hDB := hdB _ hm2 _ hm1 h12
  rw [Real.dist_eq] at hDF hDB
  have hF0 := squareSign_zero hL0
  have hB1 := squareSign_one hL1
  have hP2 := squareSign_two hL2
  have hF2 : |F (grid a2 b2)| < ε := by
    rw [abs_of_nonneg hP2.1]
    linarith [(le_abs_self (F (grid a2 b2) - F (grid a0 b0))).trans_lt hDF]
  have hB2 : |B (grid a2 b2)| < ε := by
    rw [abs_of_nonneg hP2.2]
    linarith [(le_abs_self (B (grid a2 b2) - B (grid a1 b1))).trans_lt hDB]
  exact (not_lt_of_ge (hmin hm2)) (max_lt hF2 hB2)

end Vienna16

#print axioms Vienna16.square_intermediate_value

