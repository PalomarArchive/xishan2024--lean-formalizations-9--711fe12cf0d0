module

public import Vienna16.CubicRotation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
namespace Vienna16

open Filter Topology

variable {S E : Type*} [NormedRing S] [NormedAlgebra ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cubicRotation_hasStrictDerivAt_zero (A : S) :
    HasStrictDerivAt (cubicRotation A) A 0 := by
  have hc := (hasStrictDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasStrictDerivAt_cos 0)
  have hs := Real.hasStrictDerivAt_sin 0
  have h := ((hasStrictDerivAt_const (0 : ℝ) (1 : S)).add
    (hc.smul_const (A * A))).add (hs.smul_const A)
  change HasStrictDerivAt (((fun _ : ℝ => (1 : S)) + fun y => (1 - Real.cos y) • (A * A)) +
    fun y => Real.sin y • A) A 0
  simpa using h

theorem product_strictTangent_at_zero {ι : Type*}
    (f : ι → E → S) (D : ι → E →L[ℝ] S)
    (hf : ∀ i, f i 0 = 1) (hd : ∀ i, HasStrictFDerivAt (f i) (D i) 0) (l : List ι) :
    HasStrictFDerivAt (fun t => (l.map (fun i => f i t)).prod) (l.map D).sum 0 := by
  induction l with
  | nil => simpa using hasStrictFDerivAt_const (1 : S) (0 : E)
  | cons i l ih =>
    have h := (hd i).mul' ih
    have hz : (l.map (fun i => f i 0)).prod = 1 := by
      have hm : l.map (fun i => f i 0) = l.map (fun _ => (1 : S)) := by
        simp only [hf]
      simp [hm]
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    change HasStrictFDerivAt (f i * fun t => (l.map (fun j => f j t)).prod)
      (D i + (l.map D).sum) 0
    simpa [hf i, hz, add_comm] using h

/-- Ordered pulse sequence parameterized by real continuous linear functionals. -/
noncomputable def orderedPulseChart {ι : Type*}
    (A : ι → S) (p : ι → E →L[ℝ] ℝ) (l : List ι) (x : E) : S :=
  (l.map (fun i => cubicRotation (A i) (p i x))).prod

@[simp] theorem orderedPulseChart_zero {ι : Type*}
    (A : ι → S) (p : ι → E →L[ℝ] ℝ) (l : List ι) :
      orderedPulseChart A p l 0 = 1 := by
  simp [orderedPulseChart]

theorem orderedPulseChart_strictTangent {ι : Type*}
    (A : ι → S) (p : ι → E →L[ℝ] ℝ) (l : List ι) :
      HasStrictFDerivAt (orderedPulseChart A p l)
        (l.map (fun i => (p i).smulRight (A i))).sum 0 := by
  apply product_strictTangent_at_zero
  · simp
  · intro i
    have hf : HasStrictDerivAt (cubicRotation (A i)) (A i) (p i 0) := by
      simpa using cubicRotation_hasStrictDerivAt_zero (A i)
    apply (hf.hasStrictFDerivAt.comp 0 (p i).hasStrictFDerivAt).congr_fderiv
    ext x
    simp [ContinuousLinearMap.smulRight_apply]

/-- Once the derivative of the decoded pulse coordinates is the identity,
the ordered pulses realize nearby coordinates exactly with angles tending to zero. -/
theorem orderedPulseChart_local_inverse [CompleteSpace E] {ι : Type*}
    (A : ι → S) (p : ι → E →L[ℝ] ℝ) (l : List ι) (decode : S →L[ℝ] E)
    (hz : decode 1 = 0)
    (hframe : decode.comp (l.map (fun i => (p i).smulRight (A i))).sum =
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap) :
    ∃ inv : E → E, Tendsto inv (𝓝 0) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 0, decode (orderedPulseChart A p l (inv y)) = y := by
  have h := (decode.hasStrictFDerivAt.comp 0 (orderedPulseChart_strictTangent A p l)).congr_fderiv hframe
  refine ⟨h.localInverse _ _ _, ?_, ?_⟩
  · simpa [hz] using h.localInverse_tendsto
  · simpa [hz] using h.eventually_right_inverse

section Realization

variable [StarRing S] [StarModule ℝ S] [ContinuousStar S]

omit [ContinuousStar S] in
theorem orderedPulseChart_unitary {ι : Type*}
    (A : ι → S) (p : ι → E →L[ℝ] ℝ) (l : List ι)
    (hA : ∀ i, A i * A i * A i = -A i) (hs : ∀ i, star (A i) = -A i) (x : E) :
    star (orderedPulseChart A p l x) * orderedPulseChart A p l x = 1 ∧
      orderedPulseChart A p l x * star (orderedPulseChart A p l x) = 1 := by
  induction l with
  | nil => simp [orderedPulseChart]
  | cons i l ih =>
    obtain ⟨hl, hr⟩ := cubicRotation_unitary (A i) (hA i) (hs i) (p i x)
    change star (cubicRotation (A i) (p i x) * orderedPulseChart A p l x) *
        (cubicRotation (A i) (p i x) * orderedPulseChart A p l x) = 1 ∧
      (cubicRotation (A i) (p i x) * orderedPulseChart A p l x) *
        star (cubicRotation (A i) (p i x) * orderedPulseChart A p l x) = 1
    rw [star_mul]
    exact ⟨by rw [mul_assoc, ← mul_assoc (star (cubicRotation (A i) (p i x))),
                  hl, one_mul, ih.1],
           by rw [mul_assoc, ← mul_assoc (orderedPulseChart A p l x), ih.2, one_mul, hr]⟩

/-- Exact local unitary realization, with pulse parameters tending to zero.
The only basis-specific obligations are derivative normalization and recovery
of the skew part from the chosen coordinate map. -/
theorem orderedPulseChart_realize_unitary [CompleteSpace E] {ι : Type*}
    (A : ι → S) (p : ι → E →L[ℝ] ℝ) (l : List ι) (decode : S →L[ℝ] E)
    (hz : decode 1 = 0)
    (hframe : decode.comp (l.map (fun i => (p i).smulRight (A i))).sum =
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap)
    (hfaith : ∀ U V, decode U = decode V → U - star U = V - star V)
    (hA : ∀ i, A i * A i * A i = -A i) (hs : ∀ i, star (A i) = -A i) :
    ∃ inv : S → E, Tendsto inv (𝓝 1) (𝓝 0) ∧
      ∀ᶠ U in 𝓝 (1 : S), star U * U = 1 → U * star U = 1 →
        orderedPulseChart A p l (inv U) = U := by
  obtain ⟨g, hg, hright⟩ := orderedPulseChart_local_inverse A p l decode hz hframe
  have hc : Tendsto decode (𝓝 (1 : S)) (𝓝 (0 : E)) := by
    simpa [ContinuousAt, hz] using decode.continuous.continuousAt (x := (1 : S))
  have hi := hg.comp hc
  have hnear : ∀ᶠ U in 𝓝 (1 : S), ‖(1 / 2 : ℝ) • (U + star U) - 1‖ < 1 := by
    have hcont : Continuous fun U : S => ‖(1 / 2 : ℝ) • (U + star U) - 1‖ :=
      ((continuous_const.smul (continuous_id.add continuous_star)).sub continuous_const).norm
    have hv : ‖(1 / 2 : ℝ) • ((1 : S) + star (1 : S)) - 1‖ < 1 := by
      rw [star_one, ← two_smul ℝ, smul_smul]
      norm_num
    exact hcont.continuousAt.eventually (gt_mem_nhds hv)
  have hChart : Tendsto (orderedPulseChart A p l) (𝓝 0) (𝓝 (1 : S)) := by
    simpa [ContinuousAt] using (orderedPulseChart_strictTangent A p l).continuousAt
  refine ⟨g ∘ decode, hi, ?_⟩
  filter_upwards [hc.eventually hright, hnear, (hChart.comp hi).eventually hnear] with U hδ hu hv hl hr
  obtain ⟨hl', hr'⟩ := orderedPulseChart_unitary A p l hA hs (g (decode U))
  exact unitary_eq_of_skew_eq_near_one hl' hr' hl hr hv hu (hfaith _ _ hδ)

end Realization

end Vienna16

#print axioms Vienna16.orderedPulseChart_strictTangent
#print axioms Vienna16.orderedPulseChart_local_inverse

#print axioms Vienna16.orderedPulseChart_realize_unitary

