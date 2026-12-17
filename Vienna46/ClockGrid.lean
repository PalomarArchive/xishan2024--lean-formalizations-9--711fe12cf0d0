module
public import Vienna46.ClockPhysical

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {ι A : Type} [Fintype ι] [Fintype A]

/-- Data for the unique congruence classes of the Bohr gaps at spacing Δ. -/
structure ClockGrid (e : ι → ℝ) (Δ : ℝ) (A : Type) (M : ℕ) where
  rep : A → ℝ
  loc : ι × ι → A
  quot : ι × ι → ℤ
  represented : ∀ ij, e ij.1 - e ij.2 = rep (loc ij) + (quot ij : ℝ) * Δ
  bounded : ∀ ij, |quot ij| ≤ (M : ℤ)
  distinct : ∀ a b, (∃ n : ℤ, rep a - rep b = (n : ℝ) * Δ) → a = b

noncomputable def gridEnergy {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
    (Q : ClockGrid e Δ A M) {m : ℕ} (a : A) (k : Fin (m+2*M+1)) : ℝ :=
  Q.rep a + ((k.val : ℤ) - M : ℤ) * Δ

omit [Fintype ι] [Fintype A] in
theorem gridEnergy_injective {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
    (Q : ClockGrid e Δ A M) (hΔ : Δ ≠ 0) {m : ℕ} :
    Function.Injective (fun x : A × Fin (m+2*M+1) => gridEnergy Q x.1 x.2) := by
  rintro ⟨a,k⟩ ⟨b,l⟩ hh
  change Q.rep a + ((k.val : ℤ) - M : ℤ) * Δ =
    Q.rep b + ((l.val : ℤ) - M : ℤ) * Δ at hh
  have ha : a = b := Q.distinct a b ⟨(l.val : ℤ)-k.val, by push_cast at *; linarith⟩
  subst b
  have hk : (k.val : ℝ) * Δ = (l.val : ℝ)*Δ := by push_cast at hh; linarith
  have he := mul_right_cancel₀ hΔ hk
  have h' : k.val = l.val := by exact_mod_cast he
  exact congrArg (Prod.mk a) (Fin.ext h')

omit [Fintype A] in
/-- Every nonzero matrix entry has an index on the actual finite grid;
the range uses the manuscript's padding M on both sides. -/
theorem plusClock_gridSupport {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}
    (Q : ClockGrid e Δ A M) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit)
    (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e (plusPop m Δ) J) G)
    (z : ℝ) (r r' : ClockRow ι) (hz : G z r r' ≠ 0) :
    ∃ k : Fin (m+2*M+1), z = gridEnergy Q (Q.loc (dropClockRow r)) k := by
  classical
  obtain ⟨⟨i,u,v⟩,j⟩ := r
  cases u
  cases v
  have hp : plusPop m Δ (z - (e i - e j)) ≠ 0 := by
    intro hh
    exact hz (forbiddenClockRow e _ J G hG hiso z i j r' hh).1
  obtain ⟨n,hn⟩ := plusPop_ne_zero m Δ _ hp
  have hb := abs_le.mp (Q.bounded (i,j))
  let u : ℤ := Q.quot (i,j) + n.val + M
  have hu₀ : 0 ≤ u := by dsimp [u]; omega
  have hu₁ : u.toNat < m+2*M+1 := by
    have hn := n.isLt
    dsimp [u] at *
    omega
  refine ⟨⟨u.toNat,hu₁⟩,?_⟩
  have ha : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu₀
  change z = Q.rep (Q.loc (i,j)) + ((u.toNat : ℤ)-M : ℤ)*Δ
  rw [ha]
  dsimp [u]
  push_cast
  have he := Q.represented (i,j)
  change e i-e j = _ at he
  linarith


/-- Recover the original coefficients from the finite grid, using zero
outside it. This is a termwise identity, not only equality after a transform. -/
theorem grid_gram_expand {e : ι → ℝ} {Δ : ℝ} {M m : ℕ}
    (Q : ClockGrid e Δ A M) (hΔ : Δ ≠ 0) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hG : ∀ z, (G z).PosSemidef)
    (hiso : IsometryEquation (oneLevelClock e (plusPop m Δ) J) G)
    (z : ℝ) (r r' : ClockRow ι) :
    G z r r' = (by
      classical
      exact ∑ x : A × Fin (m+2*M+1), if gridEnergy Q x.1 x.2 = z then
        G (gridEnergy Q x.1 x.2) r r' else 0) := by
  classical
  by_cases h : ∃ x : A × Fin (m+2*M+1), gridEnergy Q x.1 x.2 = z
  · obtain ⟨x,hx⟩ := h
    rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro y _ hy
      apply ite_eq_right
      exact fun hh => hy (gridEnergy_injective Q hΔ (hh.trans hx.symm))
    · simp
  · push_neg at h
    rw [Finset.sum_eq_zero (fun x _ => ite_eq_right (h x))]
    by_contra hh
    obtain ⟨k,hk⟩ := plusClock_gridSupport Q J G hG hiso z r r' hh
    exact h ⟨Q.loc (dropClockRow r),k⟩ hk.symm

#print axioms Vienna46.grid_gram_expand
#print axioms Vienna46.gridEnergy_injective
#print axioms Vienna46.plusClock_gridSupport
end Vienna46

