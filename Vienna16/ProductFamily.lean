module
public import Vienna16.CostTransport

@[expose] public section
namespace Vienna16

open scoped BigOperators

noncomputable def bitAmplitude (t : ℝ) (b : Bool) : ℂ :=
  if b then Real.sin t else Real.cos t

noncomputable def angleProduct {m : ℕ} (a : Fin m → ℝ) : State m :=
  fun b => ∏ i, bitAmplitude (a i) (b i)

theorem angleProduct_factor {m : ℕ} (a : Fin m → ℝ) (b : Bits m) (i : Fin m) :
    angleProduct a b = bitAmplitude (a i) (b i) *
      ∏ j ∈ Finset.univ.erase i, bitAmplitude (a j) (b j) := by
  unfold angleProduct
  exact (Finset.mul_prod_erase _ (fun j => bitAmplitude (a j) (b j)) (Finset.mem_univ i)).symm

theorem angleProduct_update {m : ℕ} (a : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    pulse (singleSite i Axis.y) (-t) (angleProduct a) =
      angleProduct (Function.update a i (a i + t)) := by
  funext b
  rw [pulse_singleSite_y_apply]
  rw [angleProduct_factor a b i,
    angleProduct_factor a (Function.update b i (!(b i))) i,
    angleProduct_factor (Function.update a i (a i + t)) b i]
  have ha : (∏ j ∈ Finset.univ.erase i, bitAmplitude (Function.update a i (a i + t) j) (b j)) =
      ∏ j ∈ Finset.univ.erase i, bitAmplitude (a j) (b j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hb : (∏ j ∈ Finset.univ.erase i, bitAmplitude (a j) (Function.update b i (!(b i)) j)) =
      ∏ j ∈ Finset.univ.erase i, bitAmplitude (a j) (b j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [ha, hb, Function.update_self, Function.update_self, Real.cos_neg, Real.sin_neg]
  cases b i <;>
    simp [bitAmplitude, zSign, Real.sin_add, Real.cos_add] <;> ring

theorem exists_angleProduct_transport {m : ℕ} (a d : Fin m → ℝ) (s : Finset (Fin m)) :
    ∃ c : Circuit m,
      run c (angleProduct a) =
        angleProduct (fun i => if i ∈ s then a i + d i else a i) ∧
      circuitCost c = ∑ i ∈ s, |d i| := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[], by simp [run], by simp [circuitCost]⟩
  | @insert i s hi ih =>
    obtain ⟨c, hc, hcost⟩ := ih
    refine ⟨c ++ [(singleSite i Axis.y, -d i)], ?_, ?_⟩
    · rw [run_append, hc]
      change pulse (singleSite i Axis.y) (-d i) (angleProduct _) = _
      rw [angleProduct_update]
      congr 1
      funext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · simp [hji]
    · rw [circuitCost_append, hcost, Finset.sum_insert hi]
      simp [circuitCost, add_comm]

theorem angleProduct_zero (m : ℕ) :
    angleProduct (fun _ : Fin m => 0) = zeroKet m := by
  classical
  funext b
  by_cases hb : ∀ i, b i = false
  · have he : b = fun _ => false := funext hb
    subst b
    simp [angleProduct, bitAmplitude, zeroKet, basis]
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have he : (fun _ : Fin m => false) ≠ b := by
      intro h
      exact hi (congrFun h i).symm
    have ht : b i = true := by cases h : b i <;> simp_all
    rw [angleProduct_factor _ b i]
    simp [bitAmplitude, ht, zeroKet, basis, he]

theorem exists_productFamily_transport (m : ℕ) (s t : ℝ) :
    ∃ c : Circuit m,
      run c (angleProduct (fun _ : Fin m => s)) = angleProduct (fun _ : Fin m => t) ∧
      circuitCost c = (m : ℝ) * |t - s| := by
  obtain ⟨c, hc, hcost⟩ := exists_angleProduct_transport
    (fun _ : Fin m => s) (fun _ => t - s) Finset.univ
  exact ⟨c, by simpa [add_sub_cancel] using hc, by simpa using hcost⟩

theorem energy_productFamily (m : ℕ) (t : ℝ) :
    energy (angleProduct (fun _ : Fin m => t)) = 1 := by
  obtain ⟨c, hc, _⟩ := exists_productFamily_transport m 0 t
  rw [angleProduct_zero] at hc
  rw [← hc, energy_run, zeroKet, energy_basis]

theorem prepCost_productFamily_lipschitz (m : ℕ) (s t : ℝ) :
    |prepCost (angleProduct (fun _ : Fin m => t)) -
      prepCost (angleProduct (fun _ : Fin m => s))| ≤ (m : ℝ) * |t - s| := by
  obtain ⟨c, hrun, hcost⟩ := exists_productFamily_transport m s t
  simpa only [hrun, hcost] using prepCost_run_abs_diff c _ (energy_productFamily m s)

theorem amplitudeOne_productFamily (m : ℕ) (t : ℝ) :
    amplitudeOne (angleProduct (fun _ : Fin m => t)) =
      (|Real.cos t| + |Real.sin t|) ^ m := by
  simp only [amplitudeOne, angleProduct, norm_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => ‖bitAmplitude t b‖)]
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  simp [h, bitAmplitude, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem prepCost_productFamily_bounds (m : ℕ) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ Real.pi / 4) :
    (m : ℝ) * Real.log (Real.cos t + Real.sin t) ≤
        prepCost (angleProduct (fun _ : Fin m => t)) ∧
    prepCost (angleProduct (fun _ : Fin m => t)) ≤ m * t := by
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h₀
    (by linarith [Real.pi_pos])
  have hl : 0 < Real.cos t + Real.sin t := by linarith
  have hamp : amplitudeOne (angleProduct (fun _ : Fin m => t)) =
        (Real.cos t + Real.sin t) ^ m := by
    rw [amplitudeOne_productFamily, abs_of_pos hcos, abs_of_nonneg hsin]
  constructor
  · have h := log_amplitudeOne_le_prepCost (angleProduct (fun _ : Fin m => t))
      (by rw [hamp]; exact pow_pos hl m)
      (reachable_cost_nonempty _ (energy_productFamily m t))
    rwa [hamp, Real.log_pow] at h
  · have h := prepCost_productFamily_lipschitz m 0 t
    rw [angleProduct_zero, zeroKet_prepCost, sub_zero, sub_zero, abs_of_nonneg h₀] at h
    exact (le_abs_self _).trans h

#print axioms Vienna16.prepCost_productFamily_bounds
#print axioms Vienna16.prepCost_productFamily_lipschitz
#print axioms Vienna16.angleProduct_update
end Vienna16
