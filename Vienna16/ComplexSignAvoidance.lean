module
public import Vienna16.RademacherTail
@[expose] public section
namespace Vienna16
open scoped BigOperators
noncomputable def signedComplex {ι : Type*} [Fintype ι] (a : ι → ℂ) (b : ι → Bool) : ℂ :=
  ∑ i, signBit (b i) • a i

theorem signedComplex_component_cover {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (b : ι → Bool) {z : ℝ} (hz : 0 ≤ z)
    (hb : Real.sqrt 2 * z ≤ ‖signedComplex a b‖) :
    z ≤ signedSum (fun i => (a i).re) b ∨
    z ≤ signedSum (fun i => -(a i).re) b ∨
    z ≤ signedSum (fun i => (a i).im) b ∨
    z ≤ signedSum (fun i => -(a i).im) b := by
  have hr : (signedComplex a b).re = signedSum (fun i => (a i).re) b := by
    simp [signedComplex, signedSum, Complex.re_sum, mul_comm]
  have hi : (signedComplex a b).im = signedSum (fun i => (a i).im) b := by
    simp [signedComplex, signedSum, Complex.im_sum, mul_comm]
  have hn (f : ι → ℝ) : signedSum (fun i => -f i) b = -signedSum f b := by
    simp [signedSum, Finset.sum_neg_distrib]
  rw [hn, hn, ← hr, ← hi]
  by_contra! hh
  obtain ⟨h1,h2,h3,h4⟩ := hh
  have ha : |(signedComplex a b).re| < z := abs_lt.mpr ⟨by linarith, h1⟩
  have hc : |(signedComplex a b).im| < z := abs_lt.mpr ⟨by linarith, h3⟩
  have hra : (signedComplex a b).re ^ 2 < z^2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ ha (abs_nonneg _) (by decide)
  have hia : (signedComplex a b).im ^ 2 < z^2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hc (abs_nonneg _) (by decide)
  have hh' := pow_le_pow_left₀ (show 0 ≤ Real.sqrt 2*z by positivity) hb 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Complex.sq_norm, Complex.normSq_apply] at hh'
  nlinarith

theorem card_signedComplex_ge_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) {z V : ℝ} (hz : 0 ≤ z) (hV : 0 < V)
    (ha : ∑ i, ‖a i‖^2 ≤ V) :
    ((Finset.univ.filter (fun b : ι → Bool => Real.sqrt 2*z ≤ ‖signedComplex a b‖)).card : ℝ) ≤
      4 * (2:ℝ)^Fintype.card ι * Real.exp (-(z^2)/(2*V)) := by
  classical
  let rePos (i : ι) := (a i).re
  let reNeg (i : ι) := -(a i).re
  let imPos (i : ι) := (a i).im
  let imNeg (i : ι) := -(a i).im
  let bad (f : ι → ℝ) := Finset.univ.filter (fun b : ι → Bool => z ≤ signedSum f b)
  have hr : ∑ i, rePos i ^ 2 ≤ V := le_trans
    (Finset.sum_le_sum (fun i _ => by dsimp [rePos]; rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg ((a i).im)])) ha
  have hi : ∑ i, imPos i ^ 2 ≤ V := le_trans
    (Finset.sum_le_sum (fun i _ => by dsimp [imPos]; rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg ((a i).re)])) ha
  have hr' : ∑ i, reNeg i ^ 2 ≤ V := by simpa [reNeg, rePos] using hr
  have hi' : ∑ i, imNeg i ^ 2 ≤ V := by simpa [imNeg, imPos] using hi
  have hs : Finset.univ.filter (fun b : ι → Bool => Real.sqrt 2*z ≤ ‖signedComplex a b‖) ⊆
      ((bad rePos ∪ bad reNeg) ∪ (bad imPos ∪ bad imNeg)) := by
    intro b hb
    have hc := signedComplex_component_cover a b hz (Finset.mem_filter.mp hb).2
    simp only [Finset.mem_union, bad, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hc := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have hh := (show ((Finset.univ.filter (fun b : ι → Bool => Real.sqrt 2*z ≤ ‖signedComplex a b‖)).card : ℝ) ≤
      (bad rePos).card + (bad reNeg).card + ((bad imPos).card + (bad imNeg).card) by exact_mod_cast hc)
  have h1 := card_signedSum_ge_gaussian rePos hz hV hr
  have h2 := card_signedSum_ge_gaussian reNeg hz hV hr'
  have h3 := card_signedSum_ge_gaussian imPos hz hV hi
  have h4 := card_signedSum_ge_gaussian imNeg hz hV hi'
  dsimp [bad] at hh
  linarith

theorem exists_sign_avoiding_tests {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (a : J → ι → ℂ) {z V : ℝ} (hz : 0 ≤ z) (hV : 0 < V)
    (ha : ∀ j, ∑ i, ‖a j i‖^2 ≤ V)
    (hsmall : 4 * (Fintype.card J : ℝ) * Real.exp (-(z^2)/(2*V)) < 1) :
    ∃ b : ι → Bool, ∀ j, ‖signedComplex (a j) b‖ < Real.sqrt 2*z := by
  classical
  let bad (j : J) := Finset.univ.filter (fun b : ι → Bool =>
    Real.sqrt 2*z ≤ ‖signedComplex (a j) b‖)
  let allBad := Finset.univ.biUnion bad
  let base := (2:ℝ)^Fintype.card ι
  have hcard : (allBad.card : ℝ) ≤ ∑ j, ((bad j).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := (Finset.univ : Finset J)) (t := bad))
  have hb : (∑ j, ((bad j).card : ℝ)) ≤ (Fintype.card J : ℝ) *
      (4 * base * Real.exp (-(z^2)/(2*V))) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => card_signedComplex_ge_gaussian _ hz hV (ha j)
  have hp : 0 < base := by dsimp [base]; positivity
  have hb' : (allBad.card : ℝ) < base := by
    apply lt_of_le_of_lt (hcard.trans hb)
    nlinarith [mul_lt_mul_of_pos_right hsmall hp]
  have hUniv : (Finset.univ : Finset (ι → Bool)).card = 2^Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hl : allBad.card < (Finset.univ : Finset (ι → Bool)).card := by
    rw [hUniv]
    dsimp [base] at hb'
    exact_mod_cast hb'
  obtain ⟨b, _, hnb⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  refine ⟨b, fun j => lt_of_not_ge ?_⟩
  intro hb
  exact hnb (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩)

end Vienna16
#print axioms Vienna16.exists_sign_avoiding_tests

