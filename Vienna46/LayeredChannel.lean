module
public import Vienna46.LayeredGram

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η L : Type} [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η] [Fintype L]

omit [Fintype ι] in
theorem layeredGram_channel (d : GramData ι κ η) (G : GramFamily ι κ η)
    (β : ℝ) (hβ : β ≠ 0) (θ : ℝ)
    (C : ThermalLayers (L := L) (fun h => d.auxiliaryWeight h *
      Real.exp (β*d.auxiliaryEnergy h)) θ)
    (S : Finset ℝ) (hS : ∀ z ∉ S, G z = 0) :
    outputChoi (layeredData d β C) (layeredSupport β C S) (layeredGram G β C) =
      outputChoi d S G := by
  classical
  ext x y
  unfold outputChoi
  simp only [layeredData, layeredGram_apply, ite_true, row, refinedEnergy]
  simp_rw [Fintype.sum_sigma]
  rw [Finset.sum_comm (s := layeredSupport β C S), Finset.sum_comm (s := S)]
  apply Finset.sum_congr rfl
  intro t _
  let f (h : η) (z : ℝ) :=
    (d.clockWeight t : ℂ) * G z ((x.1,t,h),x.2) ((y.1,t,h),y.2)
  let e (l : L) (h : η) := Real.exp (-β * (d.auxiliaryEnergy h + thermalLayerShift β C l))
  have he (z : ℝ) (l : L) (h : η) :
      ((d.clockWeight t * e l h : ℝ) : ℂ) *
          G (z - thermalLayerShift β C l) ((x.1,t,h),x.2) ((y.1,t,h),y.2) =
        (e l h : ℂ) * f h (z - thermalLayerShift β C l) := by
    rw [Complex.ofReal_mul]
    simp only [f]
    ring
  change (∑ z ∈ layeredSupport β C S, ∑ l, ∑ h : {h : η // h ∈ C.keep l},
      ((d.clockWeight t * e l h.val : ℝ) : ℂ) *
        G (z - thermalLayerShift β C l) ((x.1,t,h.val),x.2) ((y.1,t,h.val),y.2)) =
      ∑ z ∈ S, ∑ h, ((d.clockWeight t * d.auxiliaryWeight h : ℝ) : ℂ) *
        G z ((x.1,t,h),x.2) ((y.1,t,h),y.2)
  simp_rw [he]
  rw [Finset.sum_comm]
  have H (l : L) (h : {h : η // h ∈ C.keep l}) :
      (∑ z ∈ layeredSupport β C S, (e l h.val : ℂ) * f h.val (z - thermalLayerShift β C l)) =
      ∑ z ∈ S, (e l h.val : ℂ) * f h.val z := by
    calc
      _ = ∑ z ∈ S.image (fun z => z + thermalLayerShift β C l),
          (e l h.val : ℂ) * f h.val (z-thermalLayerShift β C l) := by
        symm
        apply Finset.sum_subset
        · intro z hz
          exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _, hz⟩
        · intro z _ hz
          have hh : z - thermalLayerShift β C l ∉ S :=
            fun h => hz (Finset.mem_image.mpr ⟨_,h, sub_add_cancel _ _⟩)
          simp [f, hS _ hh]
      _ = _ := by
        rw [Finset.sum_image (by intro x _ y _ he; linarith)]
        simp
  have HL (l : L) :
      (∑ z ∈ layeredSupport β C S, ∑ h : {h : η // h ∈ C.keep l},
        (e l h.val : ℂ) * f h.val (z - thermalLayerShift β C l)) =
      ∑ z ∈ S, ∑ h : {h : η // h ∈ C.keep l}, (e l h.val : ℂ) * f h.val z := by
    rw [Finset.sum_comm (s := layeredSupport β C S), Finset.sum_comm (s := S)]
    exact Finset.sum_congr rfl fun h _ => H l h
  simp_rw [HL]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have HS (l : L) :
      (∑ h : {h : η // h ∈ C.keep l}, (e l h.val : ℂ) * f h.val z) =
      ∑ h, if h ∈ C.keep l then (e l h : ℂ) * f h z else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) _
  simp_rw [HS]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  have HH (l : L) :
      (if h ∈ C.keep l then (e l h : ℂ) * f h z else 0) =
        ((if h ∈ C.keep l then e l h else 0 : ℝ) : ℂ) * f h z := by
    by_cases H₀ : h ∈ C.keep l <;> simp [H₀]
  simp_rw [HH]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have Hpop := layer_population_recovery β hβ d.auxiliaryEnergy d.auxiliaryWeight θ C h
  change (∑ l, if h ∈ C.keep l then e l h else 0) = d.auxiliaryWeight h at Hpop
  rw [Hpop, Complex.ofReal_mul]
  dsimp only [f]
  ring

#print axioms Vienna46.layeredGram_channel
end Vienna46

