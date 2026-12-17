module
public import Vienna46.StationaryCharge

@[expose] public section
namespace Vienna46
open scoped BigOperators

variable {η L : Type} [Fintype η] [DecidableEq η] [Fintype L]

/-- A finite layer decomposition of the positive weighted populations.
Each layer keeps a subset of occupied input labels. -/
structure ThermalLayers (w : η → ℝ) (θ : ℝ) where
  keep : L → Finset η
  increment : L → ℝ
  positive : ∀ l, 0 < increment l
  mass : (∑ l, increment l) = θ
  recover : ∀ h, (∑ l, if h ∈ keep l then increment l else 0) = w h

noncomputable def thermalLayerShift {w : η → ℝ} {θ : ℝ}
    (β : ℝ) (C : ThermalLayers (L := L) w θ) (l : L) : ℝ :=
  -(β⁻¹ * Real.log (C.increment l))

omit [Fintype η] in
theorem exp_thermalLayerShift {w : η → ℝ} {θ : ℝ}
    (β : ℝ) (hβ : β ≠ 0) (C : ThermalLayers (L := L) w θ) (l : L) :
    Real.exp (-β * thermalLayerShift β C l) = C.increment l := by
  unfold thermalLayerShift
  rw [show -β * -(β⁻¹ * Real.log (C.increment l)) =
      Real.log (C.increment l) by field_simp [hβ], Real.exp_log (C.positive l)]

omit [Fintype η] in
theorem layer_population_recovery (β : ℝ) (hβ : β ≠ 0) (ξ p : η → ℝ) (θ : ℝ)
    (C : ThermalLayers (L := L) (fun h => p h * Real.exp (β*ξ h)) θ) (h : η) :
    (∑ l, if h ∈ C.keep l then Real.exp (-β*(ξ h + thermalLayerShift β C l)) else 0) = p h := by
  classical
  simp only [mul_add, Real.exp_add, exp_thermalLayerShift β hβ]
  have h₀ (l : L) : (if h ∈ C.keep l then
        Real.exp (-β * ξ h) * C.increment l else 0) =
      Real.exp (-β * ξ h) * (if h ∈ C.keep l then C.increment l else 0) := by
    by_cases H : h ∈ C.keep l <;> simp [H]
  simp_rw [h₀]
  rw [← Finset.mul_sum, C.recover]
  rw [show -β * ξ h = -(β * ξ h) by ring, Real.exp_neg]
  rw [mul_left_comm, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]

abbrev RefinedOccupied {w : η → ℝ} {θ : ℝ}
    (C : ThermalLayers (L := L) w θ) := Σ l : L, {h : η // h ∈ C.keep l}

noncomputable def refinedEnergy {w : η → ℝ} {θ : ℝ}
    (β : ℝ) (ξ : η → ℝ) (C : ThermalLayers (L := L) w θ) :
    RefinedOccupied C → ℝ := fun x => ξ x.2.val + thermalLayerShift β C x.1

theorem refined_partition_is_one (β : ℝ) (hβ : β ≠ 0) (ξ p : η → ℝ) (θ : ℝ)
    (C : ThermalLayers (L := L) (fun h => p h * Real.exp (β*ξ h)) θ)
    (hp : (∑ h, p h) = 1) :
    partition β (eigenbasisTable (refinedEnergy β ξ C)) = 1 := by
  classical
  rw [partition_eigenbasisTable, Fintype.sum_sigma, ← hp]
  simp only [refinedEnergy]
  have H (l : L) :
      (∑ h : {h : η // h ∈ C.keep l}, Real.exp (-β*(ξ h.val + thermalLayerShift β C l))) =
      ∑ h, if h ∈ C.keep l then Real.exp (-β*(ξ h + thermalLayerShift β C l)) else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) _
  simp_rw [H]
  rw [Finset.sum_comm]
  simp_rw [layer_population_recovery β hβ ξ p θ C]

omit [Fintype η] in
theorem refined_full_partition (β : ℝ) (hβ : β ≠ 0)
    {w : η → ℝ} {θ : ℝ} (C : ThermalLayers (L := L) w θ)
    {D : Type} [Fintype D] (b : D → ℝ) :
    partition β (eigenbasisTable (fun x : L × D => b x.2 + thermalLayerShift β C x.1)) =
      θ * partition β (eigenbasisTable b) := by
  rw [partition_eigenbasisTable, Fintype.sum_prod_type, partition_eigenbasisTable]
  simp only [mul_add, Real.exp_add, exp_thermalLayerShift β hβ]
  conv_lhs =>
    enter [2, l]
    rw [← Finset.sum_mul]
  rw [← Finset.mul_sum, C.mass, mul_comm]


/-- Positive finite weights always have the required sorted layer
decomposition; the upper endpoint is their actual maximum. -/
theorem exists_thermalLayers [Nonempty η] (w : η → ℝ) (hw : ∀ h, 0 < w h) :
    ∃ k : ℕ, Nonempty (ThermalLayers (L := Fin k) w
      (Finset.univ.sup' Finset.univ_nonempty w)) := by
  classical
  let W := Finset.univ.image w
  let k := W.card
  let f : Fin k ↪o ℝ := W.orderEmbOfFin rfl
  have hr : Set.range f = (W : Set ℝ) := Finset.range_orderEmbOfFin _ _
  have hex (h : η) : ∃ i : Fin k, f i = w h := by
    apply Set.mem_range.mp
    rw [hr]
    exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩
  let s (n : ℕ) : ℝ := if hn : n ≠ 0 ∧ n-1 < k then f ⟨n-1,hn.2⟩ else 0
  have s0 : s 0 = 0 := by simp [s]
  have sstep (i : Fin k) : s (i.val+1) = f i := by
    have h : i.val+1 ≠ 0 ∧ i.val+1-1 < k := ⟨by omega, by simp⟩
    simp only [s, dite_eq_left h, Nat.add_sub_cancel]
  have hpos (i : Fin k) : 0 < s (i.val+1) - s i.val := by
    rw [sstep]
    by_cases hi : i.val = 0
    · rw [hi,s0,sub_zero]
      have hfi : f i ∈ W := W.orderEmbOfFin_mem rfl i
      obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hfi
      exact hr ▸ hw r
    · have h : i.val ≠ 0 ∧ i.val-1 < k := ⟨hi,by omega⟩
      dsimp only [s]
      rw [dite_eq_left h]
      exact sub_pos.mpr (f.strictMono (show (⟨i.val-1,h.2⟩ : Fin k) < i by
        change i.val-1 < i.val
        omega))
  let keep (i : Fin k) := Finset.univ.filter (fun h => f i ≤ w h)
  have hprefix (i : Fin k) :
      (∑ l : Fin k, if f l ≤ f i then s (l.val+1)-s l.val else 0) = f i := by
    have H (l : Fin k) : f l ≤ f i ↔ l.val < i.val+1 := by
      rw [f.le_iff_le]
      change l.val ≤ i.val ↔ _
      omega
    simp_rw [H]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val+1 then s (j+1)-s j else 0), ← Finset.sum_filter]
    have he : (Finset.range k).filter (fun j => j < i.val+1) =
        Finset.range (i.val+1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hi := i.isLt
      omega
    rw [he, Finset.sum_range_sub, sstep, s0, sub_zero]
  obtain ⟨hmax,_,hm⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨imax, himax⟩ := hex hmax
  have hsup : Finset.univ.sup' Finset.univ_nonempty w = w hmax :=
    le_antisymm (Finset.sup'_le _ _ hm) (Finset.le_sup' _ (Finset.mem_univ _))
  refine ⟨k, ⟨⟨keep, fun l => s (l.val+1) - s l.val, hpos, ?_, ?_⟩⟩⟩
  · rw [hsup, ← himax, ← hprefix imax]
    apply Finset.sum_congr rfl
    intro l _
    rw [ite_eq_left]
    have hfl : f l ∈ W := W.orderEmbOfFin_mem rfl l
    obtain ⟨h,_,hh⟩ := Finset.mem_image.mp hfl
    rw [himax, ← hh]
    exact hm h (Finset.mem_univ _)
  · intro h
    obtain ⟨i,hi⟩ := hex h
    simpa [keep, ← hi] using hprefix i

#print axioms Vienna46.exists_thermalLayers
#print axioms Vienna46.refined_partition_is_one
#print axioms Vienna46.refined_full_partition
end Vienna46

