module
public import Vienna46.ClockWeightedShift
public import Vienna46.ClockSeries

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι : Type} [Fintype ι]

noncomputable def binomialClockWeight (m n : ℕ) : ℝ := (m.choose n : ℝ)/2^m

theorem plusPop_sum_real (m : ℕ) (Δ z : ℝ) (hΔ : 0 < Δ) :
    plusPop m Δ z = ∑ n : Fin (m+1), if (n.val:ℝ)*Δ=z then binomialClockWeight m n.val else 0 := by
  classical
  apply Complex.ofReal_injective
  rw [plusPop_sum m Δ z hΔ, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : (n.val:ℝ)*Δ=z
  · simp [h,binomialClockWeight,div_eq_mul_inv,inv_pow,mul_comm]
  · simp [h]

noncomputable def radixShift {k T : ℕ} (Δ : ℝ) (a : Fin k × Fin (T+1)) : ℝ :=
    (a.1.val:ℝ)*Δ - (a.2.val:ℝ)*((k:ℝ)*Δ)

/-- Finite coefficient identity for the nonnegative polynomials that
remix coarse-gap residue populations into a binomial distribution. -/
def ClockResidueConvolution (m k T N : ℕ) (w : Fin k → Fin (T+1) → ℝ) : Prop := by
  classical
  exact ∀ n : ℕ,
    (∑ a : Fin k × Fin (T+1), ∑ i : Fin (m+1),
      if i.val % k = a.1.val ∧ i.val/k+a.2.val=n then
        w a.1 a.2 * binomialClockWeight m i.val else 0) = binomialClockWeight N n

theorem weightedResiduePop_eq (k m T N : ℕ) (hk : 0 < k) (Δ : ℝ) (hΔ : 0 < Δ)
    (w : Fin k → Fin (T+1) → ℝ) (H : ClockResidueConvolution m k T N w) :
    weightedShiftPop (plusPop m Δ) (clockResidueTag k m hk Δ) Prod.fst (radixShift Δ)
      (fun a => w a.1 a.2) = plusPop N ((k:ℝ)*Δ) := by
  classical
  let b := (k:ℝ)*Δ
  have hb : 0 < b := mul_pos (by exact_mod_cast hk) hΔ
  funext z
  unfold weightedShiftPop
  change (∑ a : Fin k × Fin (T+1), w a.1 a.2 * (if clockResidueTag k m hk Δ (z + radixShift Δ a)=a.1 then plusPop m Δ (z+radixShift Δ a) else 0)) = plusPop N b z
  simp_rw [plusPop_sum_real m Δ _ hΔ, plusPop_sum_real N b _ hb, mul_ite, mul_zero, Finset.mul_sum]
  have step (a : Fin k × Fin (T+1)) (i : Fin (m+1)) :
      (if clockResidueTag k m hk Δ (z + radixShift Δ a) = a.1 then
        w a.1 a.2 * (if (i.val:ℝ)*Δ = z + radixShift Δ a then binomialClockWeight m i.val else 0)
        else 0) =
      if i.val % k = a.1.val ∧ ((i.val/k+a.2.val : ℕ) : ℝ)*b=z then
        w a.1 a.2 * binomialClockWeight m i.val else 0 := by
    have HA (h : (i.val:ℝ)*Δ = z + radixShift Δ a) :
        (clockResidueTag k m hk Δ (z + radixShift Δ a) = a.1 ↔ i.val % k = a.1.val) := by
      rw [← h,← Fin.val_inj,clockResidueTag_grid k m hk Δ hΔ.ne']
    have HB (h : i.val % k = a.1.val) :
        ((i.val:ℝ)*Δ = z+radixShift Δ a ↔ ((i.val/k+a.2.val : ℕ):ℝ)*b=z) := by
      have HN := Nat.div_add_mod i.val k
      rw [h] at HN
      let q : ℕ := i.val/k
      have HH : (k:ℝ)*(q:ℝ)+(a.1.val:ℝ) = i.val := by exact_mod_cast HN
      change (i.val:ℝ)*Δ = z+radixShift Δ a ↔ ((q+a.2.val:ℕ):ℝ)*b=z
      simp only [radixShift,b,Nat.cast_add]
      constructor
      · intro hg; linear_combination hg + HH*Δ
      · intro hg; linear_combination hg - HH*Δ
    by_cases h : (i.val:ℝ)*Δ = z + radixShift Δ a
    · by_cases h' : i.val % k = a.1.val
      · rw [ite_eq_left ((HA h).mpr h'),ite_eq_left h,ite_eq_left ⟨h',(HB h').mp h⟩]
      · rw [ite_eq_right (fun hh => h' ((HA h).mp hh)),ite_eq_right (fun hh => h' hh.1)]
    · by_cases h' : i.val % k = a.1.val
      · rw [ite_eq_right h,mul_zero,ite_self,ite_eq_right (fun hh => h ((HB h').mpr hh.2))]
      · rw [ite_eq_right h,mul_zero,ite_self,ite_eq_right (fun hh => h' hh.1)]
  have he : (∑ a : Fin k × Fin (T+1),
      (if clockResidueTag k m hk Δ (z + radixShift Δ a) = a.1 then
        ∑ i : Fin (m+1), w a.1 a.2 *
          (if (i.val:ℝ)*Δ = z+radixShift Δ a then binomialClockWeight m i.val else 0)
        else 0)) =
      ∑ a : Fin k × Fin (T+1), ∑ i : Fin (m+1),
        if i.val % k = a.1.val ∧ ((i.val/k+a.2.val:ℕ):ℝ)*b=z then
          w a.1 a.2*binomialClockWeight m i.val else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    split
    · rename_i ht
      exact Finset.sum_congr rfl (by intro i _; simpa only [ht,ite_true] using step a i)
    · rename_i ht
      symm
      exact Finset.sum_eq_zero (by intro i _; simpa only [ht,ite_false] using (step a i).symm)
  rw [he]
  by_cases hz : ∃ n : ℕ, (n:ℝ)*b=z
  · obtain ⟨n,hn⟩ := hz
    have HZ (j : ℕ) : (j:ℝ)*b=z ↔ j=n := by
      rw [← hn,mul_left_inj' hb.ne',Nat.cast_inj]
    simp_rw [HZ]
    rw [H n]
    by_cases hN : n ≤ N
    · let u : Fin (N+1) := ⟨n, by omega⟩
      rw [Finset.sum_eq_single u]
      · simp [u]
      · intro j _ hj
        exact ite_eq_right (fun hf => hj (Fin.ext hf))
      · simp
    · have hzero : binomialClockWeight N n = 0 := by
        simp [binomialClockWeight,Nat.choose_eq_zero_of_lt (lt_of_not_ge hN)]
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro j _
      apply ite_eq_right
      intro hj
      exact hN (hj ▸ (Nat.lt_succ_iff.mp j.isLt))
  · have HC (j : ℕ) : ¬(j:ℝ)*b=z := fun hh => hz ⟨j,hh⟩
    simp only [HC, and_false, ite_false, Finset.sum_const_zero]

#print axioms Vienna46.weightedResiduePop_eq
/-- Each normalized nonnegative binomial residue convolution upgrades the
original clock certificate to gap kΔ. -/
theorem plusClock_gap_upgrade_of_convolution (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (k m T N : ℕ) (hk : 0 < k) (Δ : ℝ) (hΔ : 0 < Δ)
    {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)
    (hJ : ∀ x y, J x y ≠ 0 → bohrGap e x - bohrGap e y ∈ energyLattice ((k:ℝ)*Δ))
    (w : Fin k → Fin (T+1) → ℝ) (hw : ∀ c s, 0 ≤ w c s) (hn : ∀ c, (∑ s, w c s)=1)
    (hconv : ClockResidueConvolution m k T N w) :
    ∃ S' dim', Nonempty (GramCertificate (oneLevelClock e (plusPop N ((k:ℝ)*Δ)) J) S' dim') := by
  classical
  let tag := clockResidueTag k m hk Δ
  have HH (c : Fin k) : (∑ a : Fin k × Fin (T+1), if a.1=c then w a.1 a.2 else 0)=1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_irrel]
    simp [hn]
  let G' := weightedShiftCertificate e (plusPop m Δ) tag Prod.fst (radixShift Δ)
    (fun a => w a.1 a.2) J G (fun a => hw a.1 a.2) HH
    (maskedResidues_channel e J k m hk Δ hΔ.ne' G hJ)
  have hp := weightedResiduePop_eq k m T N hk Δ hΔ w hconv
  exact ⟨_,_,⟨hp ▸ G'⟩⟩

#print axioms Vienna46.plusClock_gap_upgrade_of_convolution
end Vienna46

