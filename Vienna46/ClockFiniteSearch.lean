module
public import Vienna46.ClockGapUpgrade

@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {ι : Type} [Fintype ι]

theorem plusClock_cyclic_candidates_iff (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (b : ℝ) (hb : 0<b) (hgen : requiredGapGroup e J = energyLattice b) (m : ℕ) :
    (∃ Δ, 0<Δ ∧ PlusClockFeasible e J m Δ) ↔
      (∃ k : Fin m, PlusClockFeasible e J m (b/(k.val+1:ℕ))) := by
  constructor
  · rintro ⟨Δ,hΔ,S,dim,⟨G⟩⟩
    obtain ⟨k,hk,he⟩ := cyclic_group_gap_candidates e J m Δ b hΔ hb G hgen
    refine ⟨⟨k.val-1,by have := k.isLt; omega⟩,?_⟩
    have H : k.val-1+1=k.val := by omega
    simpa only [H,← he] using (show PlusClockFeasible e J m Δ from ⟨S,dim,⟨G⟩⟩)
  · rintro ⟨k,hk⟩
    exact ⟨_, div_pos hb (by positivity),hk⟩

theorem plusClock_cyclic_finite_search (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (b : ℝ) (hb : 0<b) (hgen : requiredGapGroup e J = energyLattice b)
    (N : ℕ) (hN : PlusClockFeasible e J N b) :
    ∃ m : Fin (N+1), (∃ k : Fin m.val, PlusClockFeasible e J m.val (b/(k.val+1:ℕ))) ∧
      (∀ m' < m.val, ∀ Δ, 0<Δ → ¬ PlusClockFeasible e J m' Δ) := by
  classical
  let P (m : ℕ) := ∃ Δ, 0<Δ ∧ PlusClockFeasible e J m Δ
  have h : ∃ m, P m := ⟨N,b,hb,hN⟩
  have hn : Nat.find h ≤ N := Nat.find_min' h ⟨b,hb,hN⟩
  refine ⟨⟨Nat.find h, Nat.lt_succ_of_le hn⟩,
    (plusClock_cyclic_candidates_iff e J b hb hgen _).mp (Nat.find_spec h),?_⟩
  intro m' hm Δ hΔ hP
  exact Nat.find_min h hm ⟨Δ,hΔ,hP⟩

#print axioms Vienna46.plusClock_cyclic_candidates_iff
#print axioms Vienna46.plusClock_cyclic_finite_search
end Vienna46

