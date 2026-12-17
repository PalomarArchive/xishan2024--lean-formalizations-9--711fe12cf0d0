module
public import Vienna46.ThermalInteger

@[expose] public section
namespace Vienna46

noncomputable def rationalCastTable : RationalEnergyTable →+* EnergyTable :=
  AddMonoidAlgebra.mapRingHom ℝ (algebraMap ℚ ℝ)

@[simp] theorem coeff_rationalCastTable (T : RationalEnergyTable) (x : ℝ) :
    (rationalCastTable T).coeff x = (T.coeff x : ℝ) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

@[simp] theorem single_rationalCastTable (c : ℚ) (x : ℝ) :
    rationalCastTable (AddMonoidAlgebra.single x c) =
      AddMonoidAlgebra.single x (c : ℝ) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

@[simp] theorem rationalCastTable_smul (r : ℚ) (T : RationalEnergyTable) :
    rationalCastTable (r • T) = (r : ℝ) • rationalCastTable T := by
  ext x
  simp

noncomputable def rationalCertificate (X H : RationalEnergyTable) : ℕ → RationalEnergyTable
  | 0 => 0
  | n+1 => X^n + H * rationalCertificate X H n

@[simp] theorem cast_rationalCertificate (X H : RationalEnergyTable) (n : ℕ) :
    rationalCastTable (rationalCertificate X H n) =
      certificate (rationalCastTable X) (rationalCastTable H) n := by
  induction n with
  | zero => simp [rationalCertificate, certificate]
  | succ n ih => simp [rationalCertificate, certificate, ih]

theorem strict_budget_rational_tables (β c : ℝ) (a : ℚ) (R B H : RationalEnergyTable)
    (hR : Nonneg (rationalCastTable R)) (hB : Nonneg (rationalCastTable B))
    (hH : Nonneg (rationalCastTable H))
    (hRp : 0 < partition β (rationalCastTable R))
    (hBp : 0 < partition β (rationalCastTable B))
    (ha : 1 < (a : ℝ)) (hc : (a : ℝ) < c)
    (hratio : partition β (rationalCastTable H) <
      (a : ℝ) * (partition β (rationalCastTable R) * partition β (rationalCastTable B))) :
    ∃ Q D : RationalEnergyTable,
      Nonneg (rationalCastTable Q) ∧ Nonneg (rationalCastTable D) ∧
      0 < partition β (rationalCastTable (B*Q)) ∧
      (∀ z, (rationalCastTable (B*Q)).coeff z ≤ (rationalCastTable D).coeff z) ∧
      (∀ z, (rationalCastTable (H*Q)).coeff z ≤ (rationalCastTable (R*D)).coeff z) ∧
      partition β (rationalCastTable D) / partition β (rationalCastTable (B*Q)) < c := by
  obtain ⟨N,E,Q,D,hQ,hD,hQnon,hDnon,hBp',hB',hH',hbudget⟩ :=
    strict_budget_padding_tables β a c _ _ _ hR hB hH hRp hBp ha hc hratio
  let q := rationalCertificate (a • (R*B)) H N
  let d := a • (B*q) + (((R*B)*q).coeff E)⁻¹ •
    (AddMonoidAlgebra.single (-E) 1 * H^N) * (B*q)
  have hq : rationalCastTable q = Q := by rw [hQ]; simp [q]
  have hcoef : ((R*B*q).coeff E : ℝ) =
      (rationalCastTable R * rationalCastTable B * Q).coeff E := by
    rw [← coeff_rationalCastTable, map_mul, map_mul, hq]
  have hd : rationalCastTable d = D := by
    rw [hD]
    simp [d, hq, hcoef]
  refine ⟨q,d,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hq] using hQnon
  · simpa only [hd] using hDnon
  · simpa only [map_mul, hq, hd] using hBp'
  · simpa only [map_mul, hq, hd] using hB'
  · simpa only [map_mul, hq, hd] using hH'
  · simpa only [map_mul, hq, hd] using hbudget

#print axioms Vienna46.strict_budget_rational_tables

/-- A strict thermal budget admits nonnegative integer multiplicity tables.
The common scale acts on both the mixing table and the full table; it
does not change the dimensionless partition budget. -/
theorem strict_budget_integer_tables (β c : ℝ) (a : ℚ)
    (R B H : RationalEnergyTable)
    (hR : Nonneg (rationalCastTable R)) (hB : Nonneg (rationalCastTable B))
    (hH : Nonneg (rationalCastTable H))
    (hRp : 0 < partition β (rationalCastTable R))
    (hBp : 0 < partition β (rationalCastTable B))
    (ha : 1 < (a : ℝ)) (hc : (a : ℝ) < c)
    (hratio : partition β (rationalCastTable H) <
      (a : ℝ) * (partition β (rationalCastTable R) * partition β (rationalCastTable B))) :
    ∃ Q D : RationalEnergyTable,
      (∀ z, ∃ u : ℕ, Q.coeff z = u) ∧ (∀ z, ∃ u : ℕ, D.coeff z = u) ∧
      0 < partition β (rationalCastTable (B*Q)) ∧
      (∀ z, (rationalCastTable (B*Q)).coeff z ≤ (rationalCastTable D).coeff z) ∧
      (∀ z, (rationalCastTable (H*Q)).coeff z ≤ (rationalCastTable (R*D)).coeff z) ∧
      partition β (rationalCastTable D) / partition β (rationalCastTable (B*Q)) < c := by
  obtain ⟨Q,D,hQ,hD,hp,h1,h2,h3⟩ :=
    strict_budget_rational_tables β c a R B H hR hB hH hRp hBp ha hc hratio
  let A : Bool → RationalEnergyTable := fun b => if b then Q else D
  have hA (i : Bool) (z : ℝ) : 0 ≤ (A i).coeff z := by
    cases i
    · simpa only [A, Bool.false_eq_true, ite_false] using
        (Rat.cast_nonneg.mp (by simpa only [coeff_rationalCastTable] using hD z))
    · simpa only [A, ite_true] using
        (Rat.cast_nonneg.mp (by simpa only [coeff_rationalCastTable] using hQ z))
  obtain ⟨K,hK,hKcoeff⟩ := clear_nonnegative_table_denominators A hA
  let k : ℚ := K
  have hk : 0 < (k : ℝ) := by dsimp [k]; exact_mod_cast hK
  have hm (T V : RationalEnergyTable) :
      rationalCastTable (T * (k • V)) = (k : ℝ) • rationalCastTable (T*V) := by
    rw [mul_smul_comm, rationalCastTable_smul]
  have hscale : 0 < (k : ℝ) * partition β (rationalCastTable (B*Q)) := mul_pos hk hp
  refine ⟨k • Q, k • D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    simpa [A, k, smul_eq_mul] using hKcoeff true z
  · intro z
    simpa [A, k, smul_eq_mul] using hKcoeff false z
  · rw [hm, map_smul, smul_eq_mul]
    exact hscale
  · intro z
    rw [hm, rationalCastTable_smul]
    exact mul_le_mul_of_nonneg_left (h1 z) hk.le
  · intro z
    rw [hm, hm]
    exact mul_le_mul_of_nonneg_left (h2 z) hk.le
  · rw [hm, rationalCastTable_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ hk.ne']
    exact h3

#print axioms Vienna46.strict_budget_integer_tables
end Vienna46
