module
public import Vienna46.ThermalApprox

@[expose] public section
namespace Vienna46

theorem partition_pos_of_nonneg_ne_zero (β : ℝ) (T : EnergyTable)
    (hT : Nonneg T) (hne : T ≠ 0) : 0 < partition β T :=
  lt_of_le_of_ne (partition_nonneg β T hT)
    (Ne.symm fun h => hne ((partition_eq_zero_iff_of_nonneg β T hT).mp h))

/-- The upper bound's exact rank table inequalities and strict partition
budget, at the convolution-table level. The scalar a may subsequently be
chosen rational for the integral multiplicity construction. -/
theorem strict_budget_padding_tables (β a c : ℝ) (R B H : EnergyTable)
    (hR : Nonneg R) (hB : Nonneg B) (hH : Nonneg H)
    (hRp : 0 < partition β R) (hBp : 0 < partition β B)
    (ha : 1 < a) (hc : a < c)
    (hratio : partition β H < a * (partition β R * partition β B)) :
    ∃ (N : ℕ) (E : ℝ) (Q D : EnergyTable),
      Q = certificate (a • (R*B)) H N ∧
      D = a • (B*Q) + (((R*B)*Q).coeff E)⁻¹ •
          (AddMonoidAlgebra.single (-E) 1 * H^N) * (B*Q) ∧
      Nonneg Q ∧ Nonneg D ∧ 0 < partition β (B*Q) ∧
      (∀ z, (B*Q).coeff z ≤ D.coeff z) ∧
      (∀ z, (H*Q).coeff z ≤ (R*D).coeff z) ∧
      partition β D / partition β (B*Q) < c := by
  classical
  let L := R * B
  have hL := nonneg_mul_table hR hB
  have hLp : 0 < partition β L := by rw [map_mul]; exact mul_pos hRp hBp
  have hap : 0 < a := by linarith
  have hs : partition β H < a * partition β L := by rw [map_mul]; exact hratio
  obtain ⟨N,hN,E,hM,hcover,hF⟩ :=
    exists_small_partition_padding β a L H hL hH hLp hap hs (c-a) (sub_pos.mpr hc)
  let Q := certificate (a • L) H N
  let M := (L*Q).coeff E
  let F : EnergyTable := M⁻¹ • (AddMonoidAlgebra.single (-E) 1 * H^N)
  let D : EnergyTable := a • (B*Q) + F*(B*Q)
  have hX : Nonneg (a • L) := fun z => by
    simpa [smul_eq_mul] using mul_nonneg hap.le (hL z)
  have hQ : Nonneg Q := nonneg_certificate hX hH N
  have hFnon : Nonneg F := by
    intro z
    dsimp [F]
    rw [AddMonoidAlgebra.coeff_single_mul_apply]
    exact mul_nonneg (inv_nonneg.mpr hM.le)
      (mul_nonneg zero_le_one (nonneg_pow_table hH N _))
  have hBQ := nonneg_mul_table hB hQ
  have hfBQ := nonneg_mul_table hFnon hBQ
  have hd : Nonneg D := nonneg_add_table
    (fun z => by simpa [smul_eq_mul] using mul_nonneg hap.le (hBQ z)) hfBQ
  have hQne : Q ≠ 0 := by
    intro h
    change 0 < (L*Q).coeff E at hM
    rw [h, mul_zero] at hM
    simp at hM
  have hBQp : 0 < partition β (B*Q) := by
    rw [map_mul]
    exact mul_pos hBp (partition_pos_of_nonneg_ne_zero β Q hQ hQne)
  refine ⟨N,E,Q,D,rfl,rfl,hQ,hd,hBQp,?_,?_,?_⟩
  · intro z
    have h1 : (B*Q).coeff z ≤ a * (B*Q).coeff z :=
      le_mul_of_one_le_left (hBQ z) ha.le
    change _ ≤ (a • (B*Q) + F*(B*Q)).coeff z
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul]
    linarith [hfBQ z]
  · intro z
    have hr : R*D = ((a • L) + F*L)*Q := by
      dsimp [D,L]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      ac_rfl
    rw [hr]
    exact hcover z
  · have hF' : partition β F < c-a := hF
    rw [div_lt_iff₀ hBQp]
    change partition β (a • (B*Q) + F*(B*Q)) < _
    rw [map_add, map_smul, map_mul (partition β) F (B*Q), smul_eq_mul, ← add_mul]
    exact mul_lt_mul_of_pos_right (by linarith) hBQp

#print axioms Vienna46.strict_budget_padding_tables
end Vienna46
