module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
@[expose] public section
namespace Vienna46
open scoped Matrix BigOperators
variable {D A : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

omit [DecidableEq D] in
theorem schurGame_projection_overlap (P Q : Matrix D D ℂ)
    (hp : Pᴴ = P) (hq : Qᴴ = Q) (hi : P*P=P) (hj : Q*Q=Q) :
    (P*Q).trace = ((P*Q)ᴴ * (P*Q)).trace := by
  rw [Matrix.conjTranspose_mul, hp, hq, Matrix.mul_assoc Q P (P*Q), ← Matrix.mul_assoc P P Q, hi]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle Q P Q, hj]
  exact Matrix.trace_mul_comm P Q

theorem schurGame_overlap_nonneg (P Q : Matrix D D ℂ)
    (hp : Pᴴ = P) (hq : Qᴴ = Q) (hi : P*P=P) (hj : Q*Q=Q) :
    0 ≤ (P*Q).trace.re := by
  rw [schurGame_projection_overlap P Q hp hq hi hj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
    rw [Complex.star_def, Complex.conj_mul']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _

theorem schurGame_offdiagonal_trace_sum (P : A → Matrix D D ℂ)
    (hp : ∀ a, P a * P a = P a) :
    let S := ∑ a, P a
    ∑ a, ∑ b ∈ Finset.univ.erase a, (P a * P b).trace =
      ((S-1)*(S-1)+(S-1)).trace := by
  dsimp only
  let S := ∑ a, P a
  have hS : (∑ a, ∑ b, (P a*P b).trace) = (S*S).trace := by
    rw [Finset.sum_comm]
    simp [S, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  have hrow (a : A) : (∑ b ∈ Finset.univ.erase a, (P a*P b).trace) =
      (∑ b, (P a*P b).trace) - (P a).trace := by
    have h := Finset.sum_erase_add (f := fun b => (P a * P b).trace)
      Finset.univ (Finset.mem_univ a)
    rw [hp] at h
    exact eq_sub_of_add_eq h
  simp only [hrow, Finset.sum_sub_distrib]
  rw [hS, ← Matrix.trace_sum]
  rw [← Matrix.trace_sub]
  congr 1
  change S*S-S=(S-1)*(S-1)+(S-1)
  noncomm_ring
theorem schurGame_single_overlap_bound (P : A → Matrix D D ℂ)
    (hs : ∀ a, (P a)ᴴ=P a) (hp : ∀ a, P a*P a=P a) (a b : A) (hab : a ≠ b) :
    let E := (∑ a, P a) - 1
    (P a*P b).trace.re ≤ (E*E+E).trace.re := by
  dsimp only
  rw [← schurGame_offdiagonal_trace_sum P hp]
  simp only [Complex.re_sum]
  have hn (i j : A) := schurGame_overlap_nonneg (P i) (P j) (hs i) (hs j) (hp i) (hp j)
  exact (Finset.single_le_sum (f := fun j => (P a * P j).trace.re) (fun j _ => hn a j)
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)).trans
    (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.erase i, (P i*P j).trace.re)
      (fun i _ => Finset.sum_nonneg (fun j _ => hn i j)) (Finset.mem_univ _))
end Vienna46
