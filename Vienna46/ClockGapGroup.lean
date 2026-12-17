module
public import Vienna46.ClockPhysical

@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {ι : Type} [Fintype ι]

def bohrGap (e : ι → ℝ) (x : ι × ι) : ℝ := e x.1 - e x.2

def requiredGapDiff (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) : Set ℝ :=
  {v | ∃ x y, J x y ≠ 0 ∧ v = bohrGap e x - bohrGap e y}

def requiredGapGroup (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) : AddSubgroup ℝ :=
  AddSubgroup.closure (requiredGapDiff e J)

def energyLattice (Δ : ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ n : ℤ, x = (n : ℝ)*Δ}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨n+m,by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨n,rfl⟩
    exact ⟨-n,by push_cast; ring⟩

theorem plusClock_group_sub_lattice (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (m : ℕ) (Δ : ℝ) {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim) :
    requiredGapGroup e J ≤ energyLattice Δ := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨i,j,h,rfl⟩
  obtain ⟨n,_,hn⟩ := plusClock_bounded_difference e J m Δ G i j h
  exact ⟨n,hn⟩

theorem plusClock_requiredGap_bounded (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (m : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim) :
    ∀ v ∈ requiredGapDiff e J, |v| ≤ (m : ℝ)*Δ := by
  rintro v ⟨i,j,h,rfl⟩
  obtain ⟨n,hn,he⟩ := plusClock_bounded_difference e J m Δ G i j h
  change |e i.1-e i.2-(e j.1-e j.2)| ≤ _
  rw [he, abs_mul, abs_of_pos hΔ, ← Int.cast_abs]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hΔ.le

/-- If the required gap group is cyclic with positive generator b, every
feasible gap is b/k, with k bounded by the copy count, provided the
required differences are reduced to the generator by a nonzero entry. -/
theorem gap_divides_positive_generator (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (m : ℕ) (Δ b : ℝ) (hΔ : 0 < Δ) (hb : 0 < b)
    {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)
    (hgen : b ∈ requiredGapGroup e J)
    (hnonzero : ∃ v ∈ requiredGapDiff e J, v ∈ energyLattice b ∧ v ≠ 0) :
    ∃ k : Fin (m+1), k.val ≠ 0 ∧ Δ = b / (k.val : ℝ) := by
  have H := plusClock_group_sub_lattice e J m Δ G hgen
  obtain ⟨n,hn⟩ : ∃ n : ℤ, b = (n : ℝ)*Δ := H
  have hn₀ : 0 < n := by
    have h' : (0 : ℝ) < (n : ℝ) := pos_of_mul_pos_left (hn ▸ hb) hΔ.le
    exact_mod_cast h'
  obtain ⟨v,hv,⟨l,hl⟩,hv0⟩ := hnonzero
  have hl0 : l ≠ 0 := by intro h; apply hv0; simp [hl,h]
  have hl1 : (1:ℝ) ≤ |(l:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (Int.one_le_abs hl0)
  have hvb : b ≤ |v| := by
    rw [hl, abs_mul, abs_of_pos hb]
    simpa using mul_le_mul_of_nonneg_right hl1 hb.le
  have H' := hvb.trans (plusClock_requiredGap_bounded e J m Δ hΔ G v hv)
  rw [hn, mul_le_mul_iff_left₀ hΔ] at H'
  have hn_m : n.toNat ≤ m := by
    have hm : n ≤ (m : ℤ) := by exact_mod_cast H'
    omega
  refine ⟨⟨n.toNat,Nat.lt_succ_of_le hn_m⟩, by change n.toNat ≠ 0; omega, ?_⟩
  change Δ = b / (n.toNat : ℝ)
  have he : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn₀.le
  rw [he, eq_div_iff (by exact_mod_cast hn₀.ne')]
  linarith


theorem cyclic_group_gap_candidates (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) (m : ℕ) (Δ b : ℝ) (hΔ : 0 < Δ) (hb : 0 < b)
    {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)
    (hgen : requiredGapGroup e J = energyLattice b) :
    ∃ k : Fin (m+1), k.val ≠ 0 ∧ Δ = b / (k.val : ℝ) := by
  have hbG : b ∈ requiredGapGroup e J := by
    rw [hgen]
    exact ⟨1,by norm_num⟩
  apply gap_divides_positive_generator e J m Δ b hΔ hb G hbG
  by_contra! h
  have H : requiredGapGroup e J ≤ ⊥ := by
    apply (AddSubgroup.closure_le _).2
    intro v hv
    have hvG : v ∈ requiredGapGroup e J := AddSubgroup.subset_closure hv
    rw [hgen] at hvG
    exact AddSubgroup.mem_bot.mpr (h v hv hvG)
  exact hb.ne' (AddSubgroup.mem_bot.mp (H hbG))

theorem incompatible_gap_group (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (h : ∀ Δ, 0 < Δ → ¬ requiredGapGroup e J ≤ energyLattice Δ) :
    ∀ m Δ, 0 < Δ → ¬ ∃ S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim) := by
  rintro m Δ hΔ ⟨S,dim,⟨G⟩⟩
  exact h Δ hΔ (plusClock_group_sub_lattice e J m Δ G)

#print axioms Vienna46.cyclic_group_gap_candidates
#print axioms Vienna46.incompatible_gap_group
#print axioms Vienna46.plusClock_group_sub_lattice
#print axioms Vienna46.gap_divides_positive_generator
end Vienna46

