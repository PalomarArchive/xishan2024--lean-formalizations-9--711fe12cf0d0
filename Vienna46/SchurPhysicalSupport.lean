module
public import Vienna46.PhysicalChannel
@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {I D H : Type} [Fintype D] [Fintype H]

/-- An occupied environment column cannot populate a different system
basis state if the exact channel fixes the pure input basis projector. -/
theorem schur_fixed_projector_column_zero
    (p : H → ℝ) (hp : ∀ h, 0 < p h)
    (A : I → H → I → D → ℂ) (i j : I)
    (hf : (∑ h, (p h : ℂ) * ∑ a, A i h j a * star (A i h j a)) = 0) :
    ∀ h a, A i h j a = 0 := by
  classical
  have hr : (∑ h, p h * ∑ a, Complex.normSq (A i h j a)) = 0 := by
    have hh := congrArg Complex.re hf
    simpa [Complex.mul_conj, Complex.ofReal_mul, ← Complex.ofReal_sum] using hh
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun h (_ : h ∈ Finset.univ) =>
    mul_nonneg (hp h).le (Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _))).mp hr
  intro h a
  have hh := (mul_eq_zero.mp (hz h (Finset.mem_univ h))).resolve_left (hp h).ne'
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ Finset.univ) =>
    Complex.normSq_nonneg (A i h j a))).mp hh a (Finset.mem_univ a)
  exact Complex.normSq_eq_zero.mp ha

/-- Directly from the physical Choi equation, for a unit clock and strictly
positive occupied populations. Only the off-output diagonal entries of
the Schur Choi matrix need be used here. -/
theorem schur_physical_amplitude_supported
    {E : Type} [Fintype E]
    (g : GramData I Unit H) (a : E → ℝ) (b : D → ℝ)
    (A : Amplitudes I Unit H (jointEnvDim a b))
    (hc : g.clockWeight () = 1) (hp : ∀ h, 0 < g.auxiliaryWeight h)
    (hchoi : physicalReducedChoi g a b A = g.choi)
    (hfix : ∀ i j : I, j ≠ i → g.choi (i,j) (i,j) = 0)
    (i j : I) (hji : j ≠ i) :
    ∀ h x, physicalAmplitude a b A (i,(),h) j x = 0 := by
  apply schur_fixed_projector_column_zero g.auxiliaryWeight hp
    (fun i h j x => physicalAmplitude a b A (i,(),h) j x) i j
  have h := congrFun (congrFun hchoi (i,j)) (i,j)
  simpa [physicalReducedChoi, traceOutputMatrixUnit, Fintype.sum_unique, hc, hfix i j hji] using h

#print axioms Vienna46.schur_fixed_projector_column_zero
#print axioms Vienna46.schur_physical_amplitude_supported
end Vienna46

