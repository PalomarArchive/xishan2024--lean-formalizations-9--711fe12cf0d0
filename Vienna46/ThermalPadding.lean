module
public import Vienna46.ThermalTail

@[expose] public section
namespace Vienna46
open scoped BigOperators
abbrev Nonneg (D : EnergyTable) := ∀ x, 0 ≤ D.coeff x

theorem nonneg_add_table {U V : EnergyTable} (hU : Nonneg U) (hV : Nonneg V) :
    Nonneg (U+V) := fun x => by simpa using add_nonneg (hU x) (hV x)

theorem nonneg_mul_table {U V : EnergyTable} (hU : Nonneg U) (hV : Nonneg V) :
    Nonneg (U*V) := by
  intro x
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hU a) (hV (-a+x))

theorem nonneg_one_table : Nonneg (1 : EnergyTable) := by
  classical
  intro x
  change 0 ≤ (AddMonoidAlgebra.single 0 1 : EnergyTable).coeff x
  change 0 ≤ (Finsupp.single (0 : ℝ) (1 : ℝ)) x
  rw [Finsupp.single_apply]
  split <;> norm_num

theorem nonneg_pow_table {X : EnergyTable} (hX : Nonneg X) (n : ℕ) :
    Nonneg (X^n) := by
  induction n with
  | zero => simpa using nonneg_one_table
  | succ n ih => rw [pow_succ]; exact nonneg_mul_table ih hX

theorem nonneg_certificate {X H : EnergyTable} (hX : Nonneg X) (hH : Nonneg H) (n : ℕ) :
    Nonneg (certificate X H n) := by
  induction n with
  | zero => intro a; simp [certificate]
  | succ n ih =>
    rw [certificate]
    exact nonneg_add_table (nonneg_pow_table hX n) (nonneg_mul_table hH ih)

theorem coeff_le_mul_at_level {H P : EnergyTable} (hH : Nonneg H) (hP : Nonneg P)
    (E : ℝ) (hM : 0 < P.coeff E) :
    ∀ z, H.coeff z ≤ ((P.coeff E)⁻¹ •
      (AddMonoidAlgebra.single (-E) 1 * H) * P).coeff z := by
  classical
  intro z
  let F : EnergyTable := (P.coeff E)⁻¹ • (AddMonoidAlgebra.single (-E) 1 * H)
  have hf (x : ℝ) : F.coeff x = (P.coeff E)⁻¹ * H.coeff (x+E) := by
    simp [F, add_comm]
  change _ ≤ (F * P).coeff z
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  change _ ≤ ∑ p ∈ P.coeff.support, F.coeff (z + -p) * P.coeff p
  have hE : E ∈ P.coeff.support := Finsupp.mem_support_iff.mpr hM.ne'
  calc
    H.coeff z = F.coeff (z + -E) * P.coeff E := by
      rw [hf, neg_add_cancel_right]
      field_simp [hM.ne']
    _ ≤ _ := by
      have hn : ∀ a ∈ P.coeff.support, 0 ≤ F.coeff (z + -a) * P.coeff a := by
        intro a _
        rw [hf]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hM.le) (hH _)) (hP _)
      exact Finset.single_le_sum hn hE

/-- With Q the geometric convolution certificate and P=LQ, the correction
from a single positive coefficient of P supplies the exact rank deficit. -/
theorem certificate_padding_covers (a : ℝ) {L H : EnergyTable}
    (hL : Nonneg L) (hH : Nonneg H) (ha : 0 ≤ a) (N : ℕ) (E : ℝ)
    (hM : 0 < (L * certificate (a • L) H N).coeff E) :
    let Q := certificate (a • L) H N
    let F : EnergyTable := ((L * Q).coeff E)⁻¹ •
      (AddMonoidAlgebra.single (-E) 1 * H ^ N)
    ∀ z, (H*Q).coeff z ≤ (((a • L) + F*L)*Q).coeff z := by
  dsimp only
  intro z
  have hX : Nonneg (a • L) := fun x => by
    simpa [smul_eq_mul] using mul_nonneg ha (hL x)
  have h := coeff_le_mul_at_level (nonneg_pow_table hH N)
    (nonneg_mul_table hL (nonneg_certificate hX hH N)) E hM z
  have ht := congrArg (fun T : EnergyTable => T.coeff z) (certificate_telescope (a • L) H N)
  rw [sub_mul] at ht
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at ht
  rw [add_mul, mul_assoc]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  linarith [nonneg_pow_table hX N z]

#print axioms Vienna46.certificate_padding_covers
end Vienna46
