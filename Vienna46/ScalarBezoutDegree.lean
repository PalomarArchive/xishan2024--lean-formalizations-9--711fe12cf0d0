module
public import Vienna46.PolynomialBezout
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section
namespace Vienna46
open scoped BigOperators Polynomial
open Polynomial

/-- When finitely many scalar polynomials of degree at most L generate 1,
choose a polynomial Bézout row with each coefficient of degree at most L. -/
theorem scalar_unit_row_degree_bound {I K : Type*} [Fintype I] [Field K]
    (g : I → K[X]) (L : ℕ) (hg : ∀ i, (g i).natDegree ≤ L)
    (hgen : ∃ a : I → K[X], ∑ i, a i * g i = 1) :
    ∃ a : I → K[X], (∑ i, a i * g i = 1) ∧ ∀ i, (a i).natDegree ≤ L := by
  classical
  obtain ⟨a,ha⟩ := hgen
  have H : ∃ i, g i ≠ 0 := by
    by_contra! z
    simp [z] at ha
  obtain ⟨i₀,hi₀⟩ := H
  let q := g i₀
  have hq : q ≠ 0 := hi₀
  by_cases hqd0 : q.natDegree=0
  · have hconst : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqd0
    have h0 : q.coeff 0 ≠ 0 := by
      intro hz
      exact hq (by rw [hconst,hz,map_zero])
    let v : I → K[X] := fun i => if i=i₀ then C ((q.coeff 0)⁻¹) else 0
    refine ⟨v,?_ , fun i => ?_⟩
    · rw [Finset.sum_eq_single i₀]
      · have H : g i₀ = C (q.coeff 0) := hconst
        simp only [v,ite_true,H,← C_mul,inv_mul_cancel₀ h0,map_one]
      · intro i _ hi; simp [v,hi]
      · simp
    · unfold v
      split <;> simp
  · let r := fun i => a i % q
    let S := ∑ i, (a i / q) * g i
    let v : I → K[X] := fun i => r i + (if i=i₀ then S else 0)
    have hr (i : I) : (r i).natDegree < q.natDegree := natDegree_mod_lt _ hqd0
    have hv : ∑ i, v i * g i = 1 := by
      have hS : (∑ i, (if i=i₀ then S else 0)*g i) = S*q := by
        rw [Finset.sum_eq_single i₀]
        · simp [q]
        · intro i _ hi; simp [hi]
        · simp
      calc
        _ = (∑ i, r i * g i) + S*q := by simp only [v, add_mul, Finset.sum_add_distrib, hS]
        _ = ∑ i, (r i + a i/q*q)*g i := by
          simp only [S,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
          congr 2
          funext i
          ring
        _ = _ := by
          have hx (i : I) : r i + a i/q*q = a i := by
            unfold r
            rw [add_comm,mul_comm (a i/q) q,EuclideanDomain.div_add_mod]
          simp only [hx,ha]
    refine ⟨v,hv,fun i => ?_⟩
    by_cases hi : i=i₀
    · subst i
      by_cases hv0 : v i₀=0
      · simp [hv0]
      · have hs : (∑ i ∈ Finset.univ.erase i₀, v i*g i).natDegree ≤ L+q.natDegree := by
          apply natDegree_sum_le_of_forall_le
          intro i hmem
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hmem).1
          have hh : v i = r i := by simp [v,hne]
          rw [hh]
          apply (natDegree_mul_le_of_le (hr i).le (hg i)).trans_eq
          omega
        have hprod : v i₀*q = 1-(∑ i ∈ Finset.univ.erase i₀, v i*g i) := by
          have H := Finset.sum_erase_add (f := fun i => v i*g i) Finset.univ (Finset.mem_univ i₀)
          rw [hv] at H
          change (∑ i ∈ Finset.univ.erase i₀, v i*g i) + v i₀*q = 1 at H
          exact eq_sub_of_add_eq (add_comm _ _ |>.trans H)
        have hdeg : (v i₀*q).natDegree ≤ L+q.natDegree := by
          rw [hprod]
          exact natDegree_sub_le_of_le (by rw [natDegree_one]) hs
        rw [natDegree_mul hv0 hq] at hdeg
        omega
    · have hh : v i = r i := by simp [v,hi]
      rw [hh]
      exact (hr i).le.trans (hg i₀)

/-- A real polynomial family with no common complex zero admits a Bézout
row with the same uniform degree bound as the generators. -/
theorem real_polynomial_bezout_bounded {I : Type} [Fintype I]
    (g : I → ℝ[X]) (L : ℕ) (hg : ∀ i, (g i).natDegree ≤ L)
    (h : ∀ z : ℂ, ∃ i, ((g i).map Complex.ofRealHom).eval z ≠ 0) :
    ∃ a : I → ℝ[X], (∑ i, a i*g i=1) ∧ ∀ i, (a i).natDegree ≤ L :=
  scalar_unit_row_degree_bound g L hg (real_polynomial_bezout_of_no_complex_root g h)

theorem scalar_unit_row_finite_test {I K : Type*} [Fintype I] [Field K]
    (g : I → K[X]) (L : ℕ) (hg : ∀ i, (g i).natDegree ≤ L) :
    (∃ a : I → K[X], ∑ i, a i*g i=1) ↔
      ∃ a : I → K[X], (∑ i, a i*g i=1) ∧ ∀ i, (a i).natDegree ≤ L :=
  ⟨scalar_unit_row_degree_bound g L hg,fun ⟨a,ha,_⟩ => ⟨a,ha⟩⟩

theorem scalar_unit_row_manuscript_bound {I K : Type*} [Fintype I] [Field K]
    (g : I → K[X]) {n L : ℕ} (hI : Fintype.card I ≤ n*(L+1))
    (hg : ∀ i, (g i).natDegree ≤ L)
    (hgen : ∃ a : I → K[X], ∑ i, a i*g i=1) :
    ∃ a : I → K[X], (∑ i, a i*g i=1) ∧
      ∀ i, (a i).natDegree ≤ n*(L+1)*(L+1) := by
  classical
  have hNZ : Nonempty I := by
    by_contra H
    have : IsEmpty I := not_nonempty_iff.mp H
    obtain ⟨a,ha⟩ := hgen
    simp at ha
  have hc : 0 < Fintype.card I := Fintype.card_pos_iff.mpr hNZ
  obtain ⟨a,h1,ha⟩ := scalar_unit_row_degree_bound g L hg hgen
  refine ⟨a,h1,fun i => (ha i).trans ?_⟩
  have H := Nat.mul_le_mul_right (L+1) (show 1 ≤ n*(L+1) by omega)
  omega

end Vienna46




