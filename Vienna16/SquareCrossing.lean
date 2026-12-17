module

public import Vienna16.Model

@[expose] public section
namespace Vienna16

open scoped BigOperators

inductive SquareLabel where
  | zero | one | two
  deriving DecidableEq

def squareEdge : SquareLabel → SquareLabel → ℤ
  | .zero, .one => 1
  | .one, .zero => -1
  | _, _ => 0

def squareFullTriangle (a b c : SquareLabel) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem squareEdge_anti (a b : SquareLabel) : squareEdge a b = -squareEdge b a := by
  cases a <;> cases b <;> decide

theorem square_triangle_zero (a b c : SquareLabel) (h : ¬squareFullTriangle a b c) :
    squareEdge a b + squareEdge b c + squareEdge c a = 0 := by
  cases a <;> cases b <;> cases c <;>
    simp_all [squareFullTriangle, squareEdge]

theorem square_cell_zero (a b c d : SquareLabel)
    (h₁ : ¬squareFullTriangle a b c) (h₂ : ¬squareFullTriangle a c d) :
    squareEdge a b + squareEdge b c + squareEdge c d + squareEdge d a = 0 := by
  have hl := square_triangle_zero a b c h₁
  have hr := square_triangle_zero a c d h₂
  rw [squareEdge_anti c a] at hl
  linarith

def squareHorizontal (L : ℕ → ℕ → SquareLabel) (j n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, squareEdge (L i j) (L (i+1) j)

def squareVertical (L : ℕ → ℕ → SquareLabel) (i n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, squareEdge (L i j) (L i (j+1))

theorem square_row_flux (L : ℕ → ℕ → SquareLabel) (j n : ℕ)
    (hc : ∀ i < n, squareEdge (L i j) (L (i+1) j) +
        squareEdge (L (i+1) j) (L (i+1) (j+1)) +
        squareEdge (L (i+1) (j+1)) (L i (j+1)) +
        squareEdge (L i (j+1)) (L i j) = 0) :
    squareHorizontal L j n - squareHorizontal L (j+1) n +
      squareEdge (L n j) (L n (j+1)) - squareEdge (L 0 j) (L 0 (j+1)) = 0 := by
  induction n with
  | zero => simp [squareHorizontal]
  | succ n ih =>
    have hh := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hn := hc n (Nat.lt_succ_self n)
    rw [squareEdge_anti (L (n+1) (j+1)) (L n (j+1)),
      squareEdge_anti (L n (j+1)) (L n j)] at hn
    unfold squareHorizontal at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

theorem square_grid_flux (L : ℕ → ℕ → SquareLabel) (m n : ℕ)
    (hc : ∀ i < m, ∀ j < n, squareEdge (L i j) (L (i+1) j) +
        squareEdge (L (i+1) j) (L (i+1) (j+1)) +
        squareEdge (L (i+1) (j+1)) (L i (j+1)) +
        squareEdge (L i (j+1)) (L i j) = 0) :
    squareHorizontal L 0 m - squareHorizontal L n m +
      squareVertical L m n - squareVertical L 0 n = 0 := by
  induction n with
  | zero => simp [squareVertical]
  | succ n ih =>
    have hh := ih (fun i hi j hj => hc i hi j (Nat.lt_succ_of_lt hj))
    have hn := square_row_flux L n m (fun i hi => hc i hi n (Nat.lt_succ_self n))
    unfold squareVertical at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

def squareLabelOne (a : SquareLabel) : ℤ :=
  if a = .one then 1 else 0

theorem edge_eq_diff_of_not_two (a b : SquareLabel)
    (ha : a ≠ .two) (hb : b ≠ .two) :
    squareEdge a b = squareLabelOne b - squareLabelOne a := by
  cases a <;> cases b <;> simp_all [squareEdge, squareLabelOne]

theorem square_bottom_flux (L : ℕ → ℕ → SquareLabel) (n : ℕ)
    (h : ∀ i ≤ n, L i 0 ≠ .two) :
    squareHorizontal L 0 n = squareLabelOne (L n 0) - squareLabelOne (L 0 0) := by
  induction n with
  | zero => simp [squareHorizontal]
  | succ n ih =>
    unfold squareHorizontal at *
    rw [Finset.sum_range_succ, ih (fun i hi => h i (Nat.le_succ_of_le hi)),
      edge_eq_diff_of_not_two _ _ (h n (Nat.le_succ n)) (h (n+1) le_rfl)]
    ring

theorem square_edge_zero_of_not_one (a b : SquareLabel)
    (ha : a ≠ .one) (hb : b ≠ .one) : squareEdge a b = 0 := by
  cases a <;> cases b <;> simp_all [squareEdge]

theorem square_edge_zero_of_not_zero (a b : SquareLabel)
    (ha : a ≠ .zero) (hb : b ≠ .zero) : squareEdge a b = 0 := by
  cases a <;> cases b <;> simp_all [squareEdge]

/-- Discrete square crossing. One triangular half-cell contains all three
labels whenever the boundary labels follow the prescribed orientation. -/
theorem square_tricolored_cell (L : ℕ → ℕ → SquareLabel) (n : ℕ)
    (hleft : ∀ j ≤ n, L 0 j = .zero) (hright : ∀ j ≤ n, L n j ≠ .zero)
    (hbot : ∀ i ≤ n, L i 0 ≠ .two) (htop : ∀ i ≤ n, L i n ≠ .one) :
    ∃ i < n, ∃ j < n,
      squareFullTriangle (L i j) (L (i+1) j) (L (i+1) (j+1)) ∨
      squareFullTriangle (L i j) (L (i+1) (j+1)) (L i (j+1)) := by
  by_contra! h
  have hg := square_grid_flux L n n
    (fun i hi j hj => square_cell_zero _ _ _ _ (h i hi j hj).1 (h i hi j hj).2)
  have hb := square_bottom_flux L n hbot
  have hbr : L n 0 = .one := by
    cases he : L n 0 with
    | zero => exact (hright 0 (Nat.zero_le _) he).elim
    | one => rfl
    | two => exact (hbot n le_rfl he).elim
  rw [hbr, hleft 0 (Nat.zero_le _)] at hb
  have htop0 : squareHorizontal L n n = 0 := by
    unfold squareHorizontal
    apply Finset.sum_eq_zero
    intro i hi
    have hl := Finset.mem_range.1 hi
    exact square_edge_zero_of_not_one _ _ (htop i hl.le) (htop (i+1) hl)
  have hr0 : squareVertical L n n = 0 := by
    unfold squareVertical
    apply Finset.sum_eq_zero
    intro j hj
    have hl := Finset.mem_range.1 hj
    exact square_edge_zero_of_not_zero _ _ (hright j hl.le) (hright (j+1) hl)
  have hl0 : squareVertical L 0 n = 0 := by
    unfold squareVertical
    apply Finset.sum_eq_zero
    intro j hj
    have hl := Finset.mem_range.1 hj
    rw [hleft j hl.le, hleft (j+1) hl]
    rfl
  rw [hb, htop0, hr0, hl0] at hg
  norm_num [squareLabelOne] at hg

end Vienna16

#print axioms Vienna16.square_tricolored_cell

