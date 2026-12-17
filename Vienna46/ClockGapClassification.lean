module
public import Vienna46.ClockCanonicalFiniteTest
public import Vienna46.ZeroClock

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
variable {ι : Type} [Fintype ι]

/-- A nonzero subgroup contained in a discrete positive energy lattice
has a positive generator. -/
theorem subgroup_le_energyLattice_bot_or_cyclic (G : AddSubgroup ℝ) (Δ : ℝ)
    (hΔ : 0<Δ) (hG : G≤energyLattice Δ) :
    G=⊥ ∨ ∃ b>0, G=energyLattice b := by
  classical
  by_cases G0 : G=⊥
  · exact Or.inl G0
  have hx : ∃ x ∈ G, x≠0 := by
    by_contra! H
    apply G0
    exact le_antisymm (fun x hx=>AddSubgroup.mem_bot.mpr (H x hx)) bot_le
  obtain ⟨x,hx,hx0⟩ := hx
  obtain ⟨n,hn⟩ := hG hx
  have hn0 : n≠0 := by
    intro H
    apply hx0
    simp [hn,H]
  let P (k : ℕ) := 0<k ∧ (k:ℝ)*Δ∈G
  have hp : ∃ k,P k := by
    rcases lt_or_gt_of_ne hn0 with H|H
    · have Hn : 0 ≤ -n := by omega
      have Hto := Int.toNat_of_nonneg Hn
      refine ⟨(-n).toNat,by omega,?_⟩
      have He : (((-n).toNat : ℕ):ℝ) = ((-n : ℤ) : ℝ) := by exact_mod_cast Hto
      rw [He,Int.cast_neg,neg_mul,← hn]
      exact G.neg_mem hx
    · have Hto := Int.toNat_of_nonneg H.le
      refine ⟨n.toNat,by omega,?_⟩
      have He : ((n.toNat:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast Hto
      rwa [He,← hn]
  let k := Nat.find hp
  have hk : 0<k ∧ (k:ℝ)*Δ∈G := Nat.find_spec hp
  let b : ℝ := (k:ℝ)*Δ
  have hb : 0<b := mul_pos (by exact_mod_cast hk.1) hΔ
  refine Or.inr ⟨b,hb,le_antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨m,hm⟩ := hG hy
    let q := m/(k:ℤ)
    let r := m%(k:ℤ)
    have hdiv : q*(k:ℤ)+r=m := Int.ediv_mul_add_emod _ _
    have hdiv' : (q:ℝ)*(k:ℝ)+(r:ℝ)=(m:ℝ) := by exact_mod_cast hdiv
    have hr0 : 0≤r := Int.emod_nonneg _ (by exact_mod_cast hk.1.ne')
    have hrk : r<k := Int.emod_lt_of_pos _ (by exact_mod_cast hk.1)
    have hq : (q:ℝ)*b∈G := by simpa only [zsmul_eq_mul] using G.zsmul_mem hk.2 q
    have hrG : (r:ℝ)*Δ∈G := by
      have H : (r:ℝ)*Δ = y - (q:ℝ)*b := by dsimp [b]; rw [hm,← hdiv']; ring
      exact H ▸ G.sub_mem hy hq
    have hr : r=0 := by
      by_contra hrne
      have Hto := Int.toNat_of_nonneg hr0
      have Hr : ((r.toNat:ℕ):ℝ)=(r:ℝ) := by exact_mod_cast Hto
      have Hpos : 0<r.toNat := by omega
      have HH : P r.toNat := ⟨Hpos,by rwa [Hr]⟩
      have Hmin : k≤r.toNat := Nat.find_min' hp HH
      omega
    refine ⟨q,?_⟩
    have H : (r:ℝ)=0 := by exact_mod_cast hr
    rw [H,add_zero] at hdiv'
    rw [hm,← hdiv']
    unfold b
    ring
  · rintro y ⟨a,rfl⟩
    simpa only [zsmul_eq_mul] using G.zsmul_mem hk.2 a

omit [Fintype ι] in
theorem requiredGapGroup_bot_iff_bohr_covariance (e : ι → ℝ) (J : Matrix (ι×ι) (ι×ι) ℂ) :
    requiredGapGroup e J=⊥ ↔
      ∀ x y, e x.1-e x.2 ≠ e y.1-e y.2 → J x y=0 := by
  constructor
  · intro HG x y h
    by_contra hJ
    have H : bohrGap e x-bohrGap e y∈requiredGapGroup e J :=
      AddSubgroup.subset_closure ⟨x,y,hJ,rfl⟩
    rw [HG,AddSubgroup.mem_bot] at H
    exact h (sub_eq_zero.mp H)
  · intro h
    apply le_antisymm _ bot_le
    apply (AddSubgroup.closure_le _).2
    rintro x ⟨i,j,hij,rfl⟩
    apply AddSubgroup.mem_bot.mpr
    apply sub_eq_zero.mpr
    by_contra H
    exact hij (h i j H)

theorem plusClock_zero_iff_gapGroup_bot (e : ι → ℝ) (J : Matrix (ι×ι) (ι×ι) ℂ)
    (hJ : J.PosSemidef)
    (htr : by classical exact ∀ i i', (∑ j, J (i,j) (i',j)) = (if i=i' then 1 else 0))
    (Δ : ℝ) (hΔ : 0<Δ) :
    PlusClockFeasible e J 0 Δ ↔ requiredGapGroup e J=⊥ := by
  classical
  have H : plusPop 0 Δ=zeroClockPop := by
    funext x
    have h : (plusPop 0 Δ x:ℂ) = (zeroClockPop x:ℂ) := by
      rw [plusPop_sum 0 Δ x hΔ]
      by_cases H : x=0 <;> simp [zeroClockPop,H,eq_comm]
    exact_mod_cast h
  change (∃ S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop 0 Δ) J) S dim)) ↔ _
  rw [H,zeroClock_iff_bohr_covariance e J hJ htr,requiredGapGroup_bot_iff_bohr_covariance]

/-- Exact all-gap case split: the zero group needs no clock copies; a
nonzero feasible group must be cyclic, and only its positive generator
needs the finite coefficient test. -/
theorem plusClock_exists_iff_gapGroup_cases (e : ι → ℝ) (J : Matrix (ι×ι) (ι×ι) ℂ)
    (hJ : J.PosSemidef)
    (htr : by classical exact ∀ i i', (∑ j, J (i,j) (i',j)) = (if i=i' then 1 else 0)) :
    (∃ m Δ, 0<Δ ∧ PlusClockFeasible e J m Δ) ↔
      requiredGapGroup e J=⊥ ∨
        ∃ b>0, requiredGapGroup e J=energyLattice b ∧ CanonicalClockFiniteCoefficientTest e J b := by
  constructor
  · rintro ⟨m,Δ,hΔ,S,dim,⟨G⟩⟩
    have hG := plusClock_group_sub_lattice e J m Δ G
    rcases subgroup_le_energyLattice_bot_or_cyclic (requiredGapGroup e J) Δ hΔ hG with Hz|⟨b,hb,Hb⟩
    · exact Or.inl Hz
    · exact Or.inr ⟨b,hb,Hb,(plusClock_cyclic_iff_canonicalFiniteCoefficientTest e J b hb Hb).1
        ⟨m,Δ,hΔ,S,dim,⟨G⟩⟩⟩
  · rintro (H|⟨b,hb,Hb,hC⟩)
    · exact ⟨0,1,zero_lt_one,(plusClock_zero_iff_gapGroup_bot e J hJ htr 1 zero_lt_one).2 H⟩
    · exact (plusClock_cyclic_iff_canonicalFiniteCoefficientTest e J b hb Hb).2 hC

#print axioms Vienna46.plusClock_exists_iff_gapGroup_cases
end Vienna46

