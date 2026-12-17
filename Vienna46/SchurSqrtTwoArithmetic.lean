module
public import Vienna46.SchurLinearElimination

@[expose] public section
namespace Vienna46

/-- Exact arithmetic in the ordered quadratic extension used by the
manuscript's normalized phase unitary. -/
structure SchurQuad where
  a : ℚ
  b : ℚ
  deriving DecidableEq, Repr

namespace SchurQuad

noncomputable def real (x : SchurQuad) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2

def ofRat (a : ℚ) : SchurQuad := ⟨a,0⟩

instance : Zero SchurQuad := ⟨ofRat 0⟩
instance : One SchurQuad := ⟨ofRat 1⟩
instance : Add SchurQuad := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Sub SchurQuad := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Neg SchurQuad := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Mul SchurQuad := ⟨fun x y => ⟨x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a⟩⟩

theorem sqrtTwo_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

@[simp] theorem real_rat (a : ℚ) : (ofRat a).real = a := by simp [ofRat, real]
@[simp] theorem real_zero : (0 : SchurQuad).real = 0 := by change (ofRat 0).real = _; simp
@[simp] theorem real_one : (1 : SchurQuad).real = 1 := by change (ofRat 1).real = _; simp
@[simp] theorem real_add (x y : SchurQuad) : (x+y).real = x.real+y.real := by
  change ((x.a+y.a : ℚ) : ℝ) + ((x.b+y.b : ℚ) : ℝ) * _ = _
  push_cast
  unfold real
  ring
@[simp] theorem real_neg (x : SchurQuad) : (-x).real = -x.real := by
  change ((-x.a : ℚ) : ℝ) + ((-x.b : ℚ) : ℝ) * _ = _
  push_cast
  unfold real
  ring
@[simp] theorem real_sub (x y : SchurQuad) : (x-y).real = x.real-y.real := by
  change ((x.a-y.a : ℚ) : ℝ) + ((x.b-y.b : ℚ) : ℝ) * _ = _
  push_cast
  unfold real
  ring
@[simp] theorem real_mul (x y : SchurQuad) : (x*y).real = x.real*y.real := by
  change ((x.a*y.a+2*x.b*y.b : ℚ) : ℝ) + ((x.a*y.b+x.b*y.a : ℚ) : ℝ) * _ = _
  push_cast
  unfold real
  linear_combination -((x.b : ℝ)*(y.b : ℝ))*sqrtTwo_sq

theorem real_injective : Function.Injective real := by
  intro x y h
  have hba : x.b = y.b := by
    by_contra hne
    have hB : ((x.b : ℝ) - (y.b : ℝ)) ≠ 0 := by
      exact sub_ne_zero.mpr (fun he => hne (Rat.cast_injective he))
    apply irrational_sqrt_two.ne_rat ((y.a-x.a)/(x.b-y.b))
    push_cast
    apply (eq_div_iff hB).mpr
    unfold real at h
    linarith
  have haa : x.a = y.a := by
    unfold real at h
    rw [hba,add_left_inj] at h
    exact Rat.cast_injective h
  cases x
  cases y
  simp_all

/-- Sign testing needs rational comparisons only; the squared comparison
is used precisely when the two real summands have opposite signs. -/
def nonneg (x : SchurQuad) : Bool :=
  if 0 ≤ x.b then
    if 0 ≤ x.a then true else decide (x.a^2 ≤ 2*x.b^2)
  else
    if 0 ≤ x.a then decide (2*x.b^2 ≤ x.a^2) else false

theorem nonneg_correct (x : SchurQuad) : x.nonneg = true ↔ 0 ≤ x.real := by
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hS (b : ℝ) : (b * Real.sqrt 2)^2 = 2 * b^2 := by
    rw [mul_pow,sqrtTwo_sq]
    ring
  unfold nonneg real
  split <;> rename_i hb
  · have heb : 0 ≤ (x.b : ℝ) := by exact_mod_cast hb
    split <;> rename_i ha
    · have hea : 0 ≤ (x.a : ℝ) := by exact_mod_cast ha
      simp [add_nonneg hea (mul_nonneg heb hs)]
    · have hea : (x.a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      simp only [decide_eq_true_eq]
      have H := sq_le_sq₀ (show 0 ≤ -(x.a : ℝ) by linarith) (mul_nonneg heb hs)
      rw [neg_sq,hS] at H
      constructor
      · intro hz
        have hz' : (x.a : ℝ)^2 ≤ 2*(x.b : ℝ)^2 := by exact_mod_cast hz
        linarith [H.mp hz']
      · intro hz
        have hz' : -(x.a : ℝ) ≤ (x.b : ℝ) * Real.sqrt 2 := by linarith
        exact_mod_cast H.mpr hz'
  · have heb : (x.b : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hb
    split <;> rename_i ha
    · have hea : 0 ≤ (x.a : ℝ) := by exact_mod_cast ha
      have H := sq_le_sq₀ (mul_nonneg (show 0 ≤ -(x.b : ℝ) by linarith) hs) hea
      rw [hS,neg_sq] at H
      simp only [decide_eq_true_eq]
      constructor
      · intro hz
        have hz' : 2*(x.b : ℝ)^2 ≤ (x.a : ℝ)^2 := by exact_mod_cast hz
        linarith [H.mp hz']
      · intro hz
        have hz' : -(x.b : ℝ) * Real.sqrt 2 ≤ (x.a : ℝ) := by linarith
        exact_mod_cast H.mpr hz'
    · have hea : (x.a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      have hneg := add_neg_of_neg_of_nonpos hea (mul_nonpos_of_nonpos_of_nonneg heb.le hs)
      simp [not_le.mpr hneg]

instance linearOrder : LinearOrder SchurQuad where
  le x y := x.real ≤ y.real
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h h' := real_injective (le_antisymm h h')
  le_total _ _ := le_total _ _
  toDecidableLE x y := decidable_of_iff ((y-x).nonneg = true) (by
    change (y - x).nonneg = true ↔ x.real ≤ y.real
    rw [nonneg_correct,real_sub,sub_nonneg])

@[simp] theorem real_le {x y : SchurQuad} : x.real ≤ y.real ↔ x ≤ y := Iff.rfl
@[simp] theorem real_lt {x y : SchurQuad} : x.real < y.real ↔ x < y := by
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge,real_le,real_le]
@[simp] theorem real_eq {x y : SchurQuad} : x.real = y.real ↔ x = y :=
  real_injective.eq_iff

#print axioms Vienna46.SchurQuad.nonneg_correct
end SchurQuad

namespace SchurLinRow

noncomputable def realify (r : SchurLinRow SchurQuad n) : SchurLinRow ℝ n :=
  ⟨r.constant.real, fun i => (r.coeff i).real⟩

theorem realify_tail (r : SchurLinRow SchurQuad (n+1)) :
    r.tail.realify = r.realify.tail := rfl

theorem realify_cross (p q : SchurLinRow SchurQuad (n+1)) :
    (p.cross q).realify = p.realify.cross q.realify := by
  unfold realify cross sub scale tail
  simp only [SchurQuad.real_sub,SchurQuad.real_mul]

theorem realify_elim (S : List (SchurLinRow SchurQuad (n+1))) :
    (elim S).map realify = elim (S.map realify) := by
  have refzero (r : SchurLinRow SchurQuad (n+1)) :
      decide (r.realify.coeff 0 = 0) = @decide (r.coeff 0 = 0) (SchurQuad.linearOrder.toDecidableEq _ _) := by
    apply decide_eq_decide.mpr
    change (r.coeff 0).real = 0 ↔ _
    rw [← SchurQuad.real_zero,SchurQuad.real_eq]
  have refpos (r : SchurLinRow SchurQuad (n+1)) :
      decide (0 < r.realify.coeff 0) = decide (0 < r.coeff 0) := by
    apply decide_eq_decide.mpr
    change 0 < (r.coeff 0).real ↔ _
    rw [← SchurQuad.real_zero,SchurQuad.real_lt]
  have refneg (r : SchurLinRow SchurQuad (n+1)) :
      decide (r.realify.coeff 0 < 0) = decide (r.coeff 0 < 0) := by
    apply decide_eq_decide.mpr
    change (r.coeff 0).real < 0 ↔ _
    rw [← SchurQuad.real_zero,SchurQuad.real_lt]
  simp only [elim,List.map_append,List.map_flatMap,List.filter_map,Function.comp_def,
    List.flatMap_map,List.map_map,refzero,refpos,refneg,realify_tail,realify_cross]

theorem feasible_quad_iff (n : ℕ) (S : List (SchurLinRow SchurQuad n)) :
    feasible n S = true ↔ ∃ x, Satisfies (S.map realify) x := by
  rw [← feasible_real_iff]
  induction n with
  | zero =>
    simp only [feasible,List.all_map,Function.comp_def,List.all_eq_true,decide_eq_true_eq]
    simp [realify, ← SchurQuad.real_zero, SchurQuad.real_le]
  | succ n ih =>
    rw [feasible,feasible,← realify_elim]
    exact ih _

#print axioms Vienna46.SchurLinRow.feasible_quad_iff
end SchurLinRow
end Vienna46
