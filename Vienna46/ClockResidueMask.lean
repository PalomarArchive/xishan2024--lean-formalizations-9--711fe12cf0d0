module
public import Vienna46.ClockComponentTranslation

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type} [Fintype ι]

theorem maskedClockBlock_isometry_general {L : Type} [DecidableEq L]
    (e : ι → ℝ) (p : ℝ → ℝ) (tag : ℝ → L) (l : L)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (G : GramFamily ι Unit Unit) (hiso : IsometryEquation (oneLevelClock e p J) G) :
    IsometryEquation (oneLevelClock e (fun a => if tag a = l then p a else 0) J)
      (maskedClockBlock e tag l G) := by
  classical
  rintro g ⟨i,u,v⟩ ⟨i',u',v'⟩
  cases u; cases v; cases u'; cases v'
  change (∑ j, maskedClockBlock e tag l G (g-e j) ((i,(),()),j) ((i',(),()),j)) = _
  simp only [maskedClockBlock, dropClockRow, bohrGap]
  have h (s j : ι) : g-e j-(e s-e j) = g-e s := by ring
  simp_rw [h]
  have H := hiso g (i,(),()) (i',(),())
  change (∑ j, G (g-e j) ((i,(),()),j) ((i',(),()),j)) = _ at H
  by_cases ht : tag (g-e i)=l ∧ tag (g-e i')=l
  · simpa [ht,ht.1,projectedInputGram,oneLevelClock] using H
  · by_cases hi : i=i'
    · subst i'; simp_all [projectedInputGram,oneLevelClock]
    · simp [ht,hi,projectedInputGram]

noncomputable def clockResidueTag (k m : ℕ) (hk : 0 < k) (Δ : ℝ) (a : ℝ) : Fin k := by
  classical
  exact if h : ∃ n : Fin (m+1), a = (n.val : ℝ)*Δ then
    ⟨h.choose.val % k, Nat.mod_lt _ hk⟩ else ⟨0,hk⟩

theorem clockResidueTag_grid (k m : ℕ) (hk : 0 < k) (Δ : ℝ) (hΔ : Δ ≠ 0) (n : Fin (m+1)) :
    (clockResidueTag k m hk Δ ((n.val:ℝ)*Δ)).val = n.val % k := by
  classical
  have h : ∃ q : Fin (m+1), (n.val:ℝ)*Δ = (q.val:ℝ)*Δ := ⟨n,rfl⟩
  rw [clockResidueTag,dite_eq_left h]
  have H := h.choose_spec
  rw [mul_left_inj' hΔ] at H
  have hh : n.val = h.choose.val := by exact_mod_cast H
  exact congrArg (· % k) hh.symm

theorem gridResidues_equal_iff (k m : ℕ) (hk : 0 < k) (Δ : ℝ) (hΔ : Δ ≠ 0)
    (a b : Fin (m+1)) :
    clockResidueTag k m hk Δ ((a.val:ℝ)*Δ) = clockResidueTag k m hk Δ ((b.val:ℝ)*Δ) ↔
    (a.val:ℝ)*Δ - (b.val:ℝ)*Δ ∈ energyLattice ((k:ℝ)*Δ) := by
  rw [← Fin.val_inj, clockResidueTag_grid k m hk Δ hΔ,clockResidueTag_grid k m hk Δ hΔ]
  constructor
  · intro h
    let an : ℕ := a.val/k
    let bn : ℕ := b.val/k
    refine ⟨(Int.ofNat an : ℤ) - (Int.ofNat bn : ℤ),?_⟩
    rw [Int.cast_sub]
    have Ha : ((Int.ofNat an : ℤ):ℝ) = (an:ℝ) := Int.cast_natCast an
    have Hb : ((Int.ofNat bn : ℤ):ℝ) = (bn:ℝ) := Int.cast_natCast bn
    rw [Ha,Hb]
    have A : (k:ℝ)*(an:ℝ)+(a.val%k:ℕ) = a.val := by exact_mod_cast Nat.div_add_mod a.val k
    have B : (k:ℝ)*(bn:ℝ)+(b.val%k:ℕ) = b.val := by exact_mod_cast Nat.div_add_mod b.val k
    have C : ((a.val%k:ℕ):ℝ) = (b.val%k:ℕ) := by exact_mod_cast h
    linear_combination (-A+B+C)*Δ
  · rintro ⟨z,hz⟩
    have H : (a.val:ℝ)-(b.val:ℝ) = (z:ℝ)*(k:ℝ) := by
      apply (mul_left_inj' hΔ).mp
      linear_combination hz
    have H' : (a.val:ℤ)-(b.val:ℤ) = z*k := by exact_mod_cast H
    have H'' : (a.val:ℤ) % k = (b.val:ℤ) % k := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,H',Int.mul_emod_left]
    exact_mod_cast H''

#print axioms Vienna46.maskedClockBlock_isometry_general
#print axioms Vienna46.gridResidues_equal_iff
end Vienna46

