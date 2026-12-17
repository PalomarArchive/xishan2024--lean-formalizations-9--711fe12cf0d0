module
public import Vienna46.Factorization

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

theorem gram_diag_re_eq {n : Type} [Fintype n] {G : Matrix n n ℂ}
    (hG : G.PosSemidef) (i : n) : 0 ≤ (G i i).re := by
  obtain ⟨A,hA⟩ := exists_gram_factor_width G hG G.rank (le_refl G.rank)
  rw [← hA, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  change 0 ≤ Complex.reAddGroupHom (∑ k, A i k * star (A i k))
  rw [map_sum]
  change 0 ≤ ∑ k, (A i k * star (A i k)).re
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem gram_row_zero_of_diag_re_zero {n : Type} [Fintype n] {G : Matrix n n ℂ}
    (hG : G.PosSemidef) (i j : n) (hi : (G i i).re = 0) :
    G i j = 0 ∧ G j i = 0 := by
  obtain ⟨A,hA⟩ := exists_gram_factor_width G hG G.rank (le_refl G.rank)
  rw [← hA, Matrix.mul_apply] at hi
  simp only [Matrix.conjTranspose_apply] at hi
  change Complex.reAddGroupHom (∑ k, A i k * star (A i k)) = _ at hi
  rw [map_sum] at hi
  change (∑ k, (A i k * star (A i k)).re) = 0 at hi
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hi
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hi
  have ha (k) : A i k = 0 := Complex.normSq_eq_zero.mp (h0 k (Finset.mem_univ _))
  rw [← hA, Matrix.mul_apply, Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, ha]

variable {ι : Type} [Fintype ι]

/-- A pure clock, with its population table, and a single zero-energy occupied auxiliary level. -/
noncomputable def oneLevelClock (e : ι → ℝ) (p : ℝ → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) : GramData ι Unit Unit where
  systemEnergy := e
  auxiliaryEnergy := fun _ => 0
  clockOverlap := fun a _ _ => (p a : ℂ)
  clockWeight := fun _ => 1
  auxiliaryWeight := fun _ => 1
  choi := J

abbrev ClockRow (ι : Type) := Row ι Unit Unit

theorem forbiddenClockRow (e : ι → ℝ) (p : ℝ → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e p J) G)
    (z : ℝ) (i j : ι) (r : ClockRow ι) (hz : p (z - (e i - e j)) = 0) :
    G z (row i () () j) r = 0 ∧ G z r (row i () () j) = 0 := by
  classical
  have H := hiso (z + e j) (i,(),()) (i,(),())
  change (∑ k, G (z + e j - e k) (row i () () k) (row i () () k)) =
    projectedInputGram (oneLevelClock e p J) (z + e j) (i,(),()) (i,(),()) at H
  have hv : projectedInputGram (oneLevelClock e p J) (z + e j) (i,(),()) (i,(),()) = 0 := by
    have hh : z + e j - e i = z - (e i - e j) := by ring
    simp [projectedInputGram, oneLevelClock, hh, hz]
  rw [hv] at H
  have Hr := congrArg Complex.reAddGroupHom H
  rw [map_sum] at Hr
  have Hnz : ∀ k : ι, 0 ≤ (G (z + e j - e k) (row i () () k) (row i () () k)).re :=
    fun k => gram_diag_re_eq (hG _) _
  have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Hnz k)).mp Hr j (Finset.mem_univ _)
  rw [add_sub_cancel_right] at hd
  exact gram_row_zero_of_diag_re_zero (hG z) _ _ hd


/-- A nonzero reduced Choi entry forces a common environment energy
and hence two occupied clock energies differing by the Bohr-gap difference. -/
theorem choi_nonzero_requires_clock_difference (e : ι → ℝ) (p : ℝ → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (G : GramFamily ι Unit Unit)
    (S : Finset ℝ) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e p J) G)
    (hchoi : outputChoi (oneLevelClock e p J) S G = J)
    (x y : ι × ι) (hxy : J x y ≠ 0) :
    ∃ a b : ℝ, p a ≠ 0 ∧ p b ≠ 0 ∧
      (e x.1 - e x.2) - (e y.1 - e y.2) = b - a := by
  have HS := congrFun (congrFun hchoi x) y
  have H : (∑ z ∈ S, G z (row x.1 () () x.2) (row y.1 () () y.2)) = J x y := by
    simpa [outputChoi, oneLevelClock] using HS
  obtain ⟨z, _, hz⟩ : ∃ z ∈ S, G z (row x.1 () () x.2) (row y.1 () () y.2) ≠ 0 := by
    by_contra! hall
    apply hxy
    rw [← H]
    exact Finset.sum_eq_zero hall
  refine ⟨z - (e x.1 - e x.2), z - (e y.1 - e y.2), ?_, ?_, by ring⟩
  · exact fun h => hz (forbiddenClockRow e p J G hG hiso z x.1 x.2 _ h).1
  · exact fun h => hz (forbiddenClockRow e p J G hG hiso z y.1 y.2 _ h).2

theorem choi_nonzero_requires_equal_gap_indices (e : ι → ℝ) (p : ℝ → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (G : GramFamily ι Unit Unit)
    (S : Finset ℝ) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e p J) G)
    (hchoi : outputChoi (oneLevelClock e p J) S G = J)
    (m : ℕ) (Δ : ℝ)
    (hp : ∀ a, p a ≠ 0 → ∃ k : Fin (m+1), a = (k.val : ℝ) * Δ)
    (x y : ι × ι) (hxy : J x y ≠ 0) :
    ∃ k l : Fin (m+1),
      (e x.1 - e x.2) - (e y.1 - e y.2) = ((l.val : ℝ) - k.val) * Δ := by
  obtain ⟨a,b,ha,hb,h⟩ := choi_nonzero_requires_clock_difference e p J G S hG hiso hchoi x y hxy
  obtain ⟨k,rfl⟩ := hp a ha
  obtain ⟨l,rfl⟩ := hp b hb
  exact ⟨k,l, h.trans (sub_mul _ _ _).symm⟩

#print axioms Vienna46.choi_nonzero_requires_equal_gap_indices
#print axioms Vienna46.forbiddenClockRow

end Vienna46


