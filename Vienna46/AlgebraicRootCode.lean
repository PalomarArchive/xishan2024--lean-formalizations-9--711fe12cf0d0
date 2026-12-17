module
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Vienna46

/-- Finite input data for a particular real root, with no real-valued
constants in the code. -/
structure AlgebraicRootCode where
  polynomial : Polynomial ℤ
  lo : ℚ
  hi : ℚ

def AlgebraicRootCode.Accepts (d : AlgebraicRootCode) (x : ℝ) : Prop :=
  (d.lo : ℝ) < x ∧ x < (d.hi : ℝ) ∧ Polynomial.eval₂ (Int.castRingHom ℝ) x d.polynomial = 0


/-- Polynomial describing the strict lower bound after clearing the
positive rational denominator. -/
noncomputable def AlgebraicRootCode.lowerTest (d : AlgebraicRootCode) : Polynomial ℤ :=
  Polynomial.C (d.lo.den : ℤ) * Polynomial.X - Polynomial.C d.lo.num

/-- Polynomial describing the strict upper bound. -/
noncomputable def AlgebraicRootCode.upperTest (d : AlgebraicRootCode) : Polynomial ℤ :=
  Polynomial.C d.hi.num - Polynomial.C (d.hi.den : ℤ) * Polynomial.X

theorem AlgebraicRootCode.accepts_iff_integer_tests (d : AlgebraicRootCode) (x : ℝ) :
    d.Accepts x ↔
      0 < Polynomial.eval₂ (Int.castRingHom ℝ) x d.lowerTest ∧
      0 < Polynomial.eval₂ (Int.castRingHom ℝ) x d.upperTest ∧
      Polynomial.eval₂ (Int.castRingHom ℝ) x d.polynomial = 0 := by
  have hL : (0 : ℝ) < d.lo.den := by exact_mod_cast d.lo.den_pos
  have hH : (0 : ℝ) < d.hi.den := by exact_mod_cast d.hi.den_pos
  simp only [AlgebraicRootCode.Accepts,AlgebraicRootCode.lowerTest,
    AlgebraicRootCode.upperTest,Polynomial.eval₂_sub,Polynomial.eval₂_mul,
    Polynomial.eval₂_C,Polynomial.eval₂_X,Int.coe_castRingHom,Int.cast_natCast,sub_pos]
  rw [Rat.cast_def, Rat.cast_def, div_lt_iff₀ hL, lt_div_iff₀ hH]
  rw [mul_comm (d.lo.den : ℝ) x, mul_comm (d.hi.den : ℝ) x]

theorem exists_integer_root_code {x : ℝ} (h : IsAlgebraic ℚ x) :
    ∃ d : AlgebraicRootCode, ∀ y, d.Accepts y ↔ y = x := by
  classical
  obtain ⟨p,hp,hx⟩ := h
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  have hp' : P ≠ 0 := by
    exact fun ht => hp (IsFractionRing.integerNormalization_eq_zero_iff.mp ht)
  have hP : Polynomial.eval₂ (Int.castRingHom ℝ) x P = 0 := by
    simpa [P, Polynomial.aeval_def] using
      (IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) p hx)
  let PR := P.map (Int.castRingHom ℝ)
  have hpR : PR ≠ 0 := ((Polynomial.map_ne_zero_iff (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))).2 hp')
  let other : Set ℝ := {y | Polynomial.IsRoot PR y} \ {x}
  have hfinite : other.Finite := (Polynomial.finite_setOfPred_isRoot hpR).sdiff
  have hopen : IsOpen otherᶜ := hfinite.isClosed.isOpen_compl
  have hxOpen : x ∈ otherᶜ := by simp [other]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen x hxOpen
  obtain ⟨lo,hlo,hlox⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨hi,hxhi,hhi⟩ := exists_rat_btwn (show x < x + δ by linarith)
  refine ⟨⟨P,lo,hi⟩,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨hyl,hyh,hyroot⟩
    have hy : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    by_contra hne
    have hyR : Polynomial.IsRoot PR y := by
      simpa [PR,Polynomial.IsRoot,Polynomial.eval_map] using hyroot
    exact (hball hy) ⟨hyR,by simpa using hne⟩
  · rintro rfl
    exact ⟨hlox,hxhi,hP⟩

/-- Replacing a finite family of constants by isolated root variables changes
neither feasibility nor infeasibility. The remaining free variables can
still be arbitrary reals. -/
theorem existential_isolated_constant_lift {K X : Type*}
    (c : K → ℝ) (d : K → AlgebraicRootCode)
    (hd : ∀ k y, (d k).Accepts y ↔ y = c k)
    (φ : (K → ℝ) → (X → ℝ) → Prop) :
    (∃ v, φ c v) ↔ ∃ b v, (∀ k, (d k).Accepts (b k)) ∧ φ b v := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨c,v,fun k => (hd k _).2 rfl,hv⟩
  · rintro ⟨b,v,hb,hv⟩
    have he : b = c := funext fun k => (hd k _).1 (hb k)
    exact ⟨v,he ▸ hv⟩

#print axioms AlgebraicRootCode.accepts_iff_integer_tests
#print axioms exists_integer_root_code
#print axioms existential_isolated_constant_lift

end Vienna46
