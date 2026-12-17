module
public import Vienna46.ResidueMix

@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {ι : Type} [Fintype ι]

abbrev PlusClockFeasible (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) (m : ℕ) (Δ : ℝ) : Prop :=
  ∃ S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)

/-- Upgrading a feasible submultiple Δ of the required cyclic generator to
the generator kΔ preserves finite-copy feasibility. -/
theorem plusClock_gap_upgrade (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (k m : ℕ) (hk : 0<k) (hm : k≤m) (Δ : ℝ) (hΔ : 0<Δ)
    (hJ : ∀ x y, J x y ≠ 0 → bohrGap e x - bohrGap e y ∈ energyLattice ((k:ℝ)*Δ))
    (H : PlusClockFeasible e J m Δ) :
    ∃ N, PlusClockFeasible e J N ((k:ℝ)*Δ) := by
  by_cases h : k=1
  · subst k
    exact ⟨m,by simpa using H⟩
  · obtain ⟨N,w,hw,hn,hconv⟩ := residue_convolution_exists m k (by omega) hm
    obtain ⟨S,dim,⟨G⟩⟩ := H
    exact ⟨N,plusClock_gap_upgrade_of_convolution e J k m N N hk Δ hΔ G hJ w hw hn hconv⟩

/-- For a nonzero cyclic gap group there exists a common gap with finitely
many copies iff the positive cyclic generator itself works. -/
theorem plusClock_cyclic_generator_iff (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (b : ℝ) (hb : 0<b) (hgen : requiredGapGroup e J = energyLattice b) :
    (∃ m Δ, 0<Δ ∧ PlusClockFeasible e J m Δ) ↔ (∃ N, PlusClockFeasible e J N b) := by
  constructor
  · rintro ⟨m,Δ,hΔ,S,dim,⟨G⟩⟩
    obtain ⟨k,hk,he⟩ := cyclic_group_gap_candidates e J m Δ b hΔ hb G hgen
    have hkn : (k.val:ℝ) ≠ 0 := by exact_mod_cast hk
    have H : (k.val:ℝ)*Δ=b := by
      rw [mul_comm,(eq_div_iff hkn).mp he]
    have hJ (x y : ι × ι) (h : J x y ≠ 0) :
        bohrGap e x-bohrGap e y ∈ energyLattice ((k.val:ℝ)*Δ) := by
      rw [H,← hgen]
      exact AddSubgroup.subset_closure ⟨x,y,h,rfl⟩
    simpa only [H] using plusClock_gap_upgrade e J k.val m (Nat.pos_of_ne_zero hk)
      (Nat.lt_succ_iff.mp k.isLt) Δ hΔ hJ ⟨S,dim,⟨G⟩⟩
  · rintro ⟨N,hN⟩
    exact ⟨N,b,hb,hN⟩

#print axioms Vienna46.plusClock_gap_upgrade
#print axioms Vienna46.plusClock_cyclic_generator_iff
end Vienna46

