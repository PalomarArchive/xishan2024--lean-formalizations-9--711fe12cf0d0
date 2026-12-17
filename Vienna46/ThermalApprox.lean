module
public import Vienna46.ThermalSupportCount

@[expose] public section
namespace Vienna46
open scoped BigOperators
open Filter Topology

theorem certificate_level (β a : ℝ) (ha : 0 < a)
    (L H : EnergyTable) (hL : Nonneg L) (hH : Nonneg H)
    (hLp : 0 < partition β L) (n : ℕ) :
    ∃ E : ℝ, let P := L * certificate (a • L) H (n+1)
      0 < P.coeff E ∧
      a^n * partition β L^(n+1) ≤
        ((n+2 : ℕ) : ℝ)^L.coeff.support.card *
          (P.coeff E * Real.exp (-β*E)) := by
  classical
  have hX : Nonneg (a • L) := fun t => by
    simpa [smul_eq_mul] using mul_nonneg ha.le (hL t)
  have hLn : Nonneg (L ^ (n+1)) := nonneg_pow_table hL _
  have hnz : L ^ (n+1) ≠ 0 := by
    intro hz
    have h := congrArg (partition β) hz
    rw [map_pow, map_zero] at h
    exact (pow_ne_zero _ hLp.ne') h
  obtain ⟨E,_,hE,hmean⟩ := exists_level_partition_bound β _ hLn hnz
    (card_power_support L (n+1))
  have hle : a^n * (L^(n+1)).coeff E ≤ (L * certificate (a • L) H (n+1)).coeff E := by
    rw [certificate, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hg : L * (a • L)^n = a^n • L^(n+1) := by
      rw [smul_pow, mul_smul_comm, pow_succ, mul_comm L]
    rw [hg]
    change _ ≤ a^n * (L^(n+1)).coeff E + _
    exact le_add_of_nonneg_right
      (nonneg_mul_table hL (nonneg_mul_table hH (nonneg_certificate hX hH n)) E)
  refine ⟨E, (mul_pos (pow_pos ha _) hE).trans_le hle, ?_⟩
  have hcount : 0 ≤ ((n+2 : ℕ) : ℝ)^L.coeff.support.card := by positivity
  have hh := mul_le_mul_of_nonneg_left hmean (pow_nonneg ha.le n)
  rw [map_pow, Nat.cast_pow] at hh
  calc
    _ ≤ _ := hh
    _ = ((n+2 : ℕ) : ℝ)^L.coeff.support.card *
          ((a^n * (L^(n+1)).coeff E) * Real.exp (-β*E)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) hcount

#print axioms Vienna46.certificate_level

theorem partition_level_correction (β E M : ℝ) (H : EnergyTable) (N : ℕ) :
    partition β (M⁻¹ • (AddMonoidAlgebra.single (-E) 1 * H^N)) =
      partition β H^N / (M * Real.exp (-β*E)) := by
  rw [map_smul, map_mul, partition_single, map_pow, one_mul, smul_eq_mul,
    mul_neg, Real.exp_neg, div_eq_mul_inv, mul_inv]
  ring

theorem exists_small_partition_padding (β a : ℝ) (L H : EnergyTable)
    (hL : Nonneg L) (hH : Nonneg H) (hLp : 0 < partition β L)
    (ha : 0 < a) (hsmall : partition β H < a * partition β L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ E : ℝ,
      let Q := certificate (a • L) H N
      let M := (L * Q).coeff E
      let F : EnergyTable := M⁻¹ • (AddMonoidAlgebra.single (-E) 1 * H^N)
      0 < M ∧ (∀ z, (H*Q).coeff z ≤ (((a • L) + F*L)*Q).coeff z) ∧
        partition β F < ε := by
  let q := partition β H / (a * partition β L)
  have hq0 : 0 ≤ q := div_nonneg (partition_nonneg β H hH) (mul_pos ha hLp).le
  have hq : |q| < 1 := by
    rw [abs_of_nonneg hq0, div_lt_one (mul_pos ha hLp)]
    exact hsmall
  have htail := tendsto_polynomial_thermal_tail a q L.coeff.support.card hq
  have hevent := htail.eventually (eventually_lt_nhds hε)
  obtain ⟨N,hN,hbound⟩ := ((eventually_gt_atTop (0 : ℕ)).and hevent).exists
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨E,hM,hE⟩ := certificate_level β a ha L H hL hH hLp n
  refine ⟨n+1, by omega, E, hM, certificate_padding_covers a hL hH ha.le (n+1) E hM, ?_⟩
  rw [partition_level_correction]
  apply lt_of_le_of_lt _ hbound
  have hpos := mul_pos hM (Real.exp_pos (-β*E))
  rw [div_le_iff₀ hpos]
  have hE' := mul_le_mul_of_nonneg_left hE (pow_nonneg hq0 (n+1))
  have heq : q ^ (n+1) * (a^n * partition β L^(n+1)) =
      partition β H^(n+1) / a := by
    dsimp [q]
    rw [div_pow, mul_pow, pow_succ a n]
    have hn : a^n * a ≠ 0 := mul_ne_zero (pow_ne_zero _ ha.ne') ha.ne'
    have hl : partition β L^(n+1) ≠ 0 := pow_ne_zero _ hLp.ne'
    field_simp
  rw [heq] at hE'
  have hm := mul_le_mul_of_nonneg_left hE' ha.le
  rw [mul_div_cancel₀ _ ha.ne'] at hm
  push_cast at hm
  convert hm using 1; push_cast; simp only [Nat.succ_eq_add_one]; ring

#print axioms Vienna46.exists_small_partition_padding
end Vienna46
