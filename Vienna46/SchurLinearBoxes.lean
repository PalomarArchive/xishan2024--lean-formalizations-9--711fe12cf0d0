module
public import Vienna46.SchurLinearGameRows

@[expose] public section
namespace Vienna46
open scoped BigOperators

def schurRealCoord {I : Type} (F : I × I → ℂ) (j : SchurLinCoord I) : ℝ :=
  if j.1 then (F j.2).im else (F j.2).re

def schurRatCoord {I : Type} (F : I × I → ℚ × ℚ) (j : SchurLinCoord I) : ℚ :=
  if j.1 then (F j.2).2 else (F j.2).1

@[simp] theorem schurRealCoord_rat {I : Type} (F : I × I → ℚ × ℚ) (j : SchurLinCoord I) :
    schurRealCoord (schurRatRealize F) j = schurRatCoord F j := by
  rcases j with ⟨b,j⟩
  cases b <;> rfl

@[simp] theorem schurRealCoord_complex {I : Type} (z : SchurLinCoord I → ℝ) (j : SchurLinCoord I) :
    schurRealCoord (complexOfCoords z) j = z j := by
  rcases j with ⟨b,ij⟩
  cases b <;> rfl

@[simp] theorem complexOfCoords_real {I : Type} (F : I × I → ℂ) :
    complexOfCoords (schurRealCoord F) = F := by
  funext x
  exact Complex.ext rfl rfl

def schurRatBox {I : Type} (F : I × I → ℚ × ℚ) (r : ℚ) : Set (I × I → ℂ) :=
  {G | ∀ j : SchurLinCoord I, |schurRealCoord G j - (schurRatCoord F j : ℝ)| ≤ (r : ℝ)}

def schurBoxRows {I : Type} (e : Fin N ≃ SchurLinCoord I)
    (F : I × I → ℚ × ℚ) (r : ℚ) : List (SchurLinRow SchurQuad N) :=
  (List.finRange N).flatMap fun i =>
    [⟨SchurQuad.ofRat (r - schurRatCoord F (e i)),fun j => qDelta i j⟩,
     ⟨SchurQuad.ofRat (r + schurRatCoord F (e i)),fun j => -(qDelta i j)⟩]

theorem schurBoxRows_correct {I : Type} (e : Fin N ≃ SchurLinCoord I)
    (F : I × I → ℚ × ℚ) (r : ℚ) (z : Fin N → ℝ) :
    SchurLinRow.Satisfies ((schurBoxRows e F r).map SchurLinRow.realify) z ↔
      complexOfCoords (z ∘ e.symm) ∈ schurRatBox F r := by
  have hD (i : Fin N) : (∑ j, (qDelta i j).real * z j) = z i := by
    classical
    simp [qDelta, apply_ite, ite_mul,Finset.sum_ite_eq']
  have hL (i : Fin N) :
      (SchurLinRow.realify (⟨SchurQuad.ofRat (r - schurRatCoord F (e i)),
        fun j => qDelta i j⟩ : SchurLinRow SchurQuad N)).value z =
          (r : ℝ) - (schurRatCoord F (e i) : ℝ) + z i := by
    simp [SchurLinRow.realify,SchurLinRow.value,hD]
  have hU (i : Fin N) :
      (SchurLinRow.realify (⟨SchurQuad.ofRat (r + schurRatCoord F (e i)),
        fun j => -(qDelta i j)⟩ : SchurLinRow SchurQuad N)).value z =
          (r : ℝ) + (schurRatCoord F (e i) : ℝ) - z i := by
    simp [SchurLinRow.realify,SchurLinRow.value,neg_mul,Finset.sum_neg_distrib,hD,sub_eq_add_neg]
  have he : ∀ j, ((schurRealCoord (complexOfCoords (z ∘ e.symm)) j) : ℝ) =
      z (e.symm j) := by simp [Function.comp_def]
  change _ ↔ ∀ j, |schurRealCoord (complexOfCoords (z ∘ e.symm)) j - _| ≤ _
  simp only [he]
  constructor
  · intro H j
    let i := e.symm j
    have h1 := H _ (List.mem_map.mpr ⟨_,List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_cons_self⟩,rfl⟩)
    have h2 := H _ (List.mem_map.mpr ⟨_,List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_cons_of_mem _ List.mem_cons_self⟩,rfl⟩)
    rw [hL] at h1
    rw [hU] at h2
    simp [i] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  · intro H f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hs := abs_le.mp (H (e i))
    rw [Equiv.symm_apply_apply] at hs
    rcases hi with rfl | rfl
    · rw [hL]
      linarith [hs.1]
    · rw [hU]
      linarith [hs.2]

theorem schurRatBox_contains_ball {I : Type} [Fintype I] (F : I × I → ℚ × ℚ)
    {r : ℚ} (hr : 0 ≤ r) :
    Metric.closedBall (schurRatRealize F) (r : ℝ) ⊆ schurRatBox F r := by
  intro G hG j
  rw [Metric.mem_closedBall,dist_pi_le_iff (by exact_mod_cast hr : (0 : ℝ) ≤ (r : ℝ))] at hG
  rw [← schurRealCoord_rat]
  rcases j with ⟨b,ij⟩
  cases b
  · exact (Complex.abs_re_le_norm _).trans (by simpa [dist_eq_norm] using hG ij)
  · exact (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hG ij)

theorem schurRatBox_subset_ball {I : Type} [Fintype I] (F : I × I → ℚ × ℚ)
    {r : ℚ} (hr : 0 ≤ r) :
    schurRatBox F r ⊆ Metric.closedBall (schurRatRealize F) (2 * (r : ℝ)) := by
  intro G hG
  rw [Metric.mem_closedBall,dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))]
  intro ij
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hR := hG (false,ij)
  have hI := hG (true,ij)
  rw [← schurRealCoord_rat] at hR hI
  simp only [schurRealCoord, Bool.false_eq_true, ↓reduceIte] at hR hI
  rw [Complex.sub_re,Complex.sub_im]
  linarith

def schurBoxGameFeasible (e : Fin N ≃ SchurLinCoord (SchurFinLabels q a))
    (w : (Fin q × Fin a) × (Fin q × Fin a) → ℚ) (t r : ℚ)
    (F : SchurFinLabels q a × SchurFinLabels q a → ℚ × ℚ) : Bool :=
  SchurLinRow.feasible N (schurGameLinearRows e w t ++ schurBoxRows e F r)

theorem schurBoxGameFeasible_iff (e : Fin N ≃ SchurLinCoord (SchurFinLabels q a))
    (w : (Fin q × Fin a) × (Fin q × Fin a) → ℚ) (t r : ℚ)
    (F : SchurFinLabels q a × SchurFinLabels q a → ℚ × ℚ) :
    schurBoxGameFeasible e w t r F = true ↔
      (schurSyncConstraints (fun j => (w j : ℝ)) (t : ℝ) ∩ schurRatBox F r).Nonempty := by
  rw [schurBoxGameFeasible,SchurLinRow.feasible_quad_iff,List.map_append]
  have ha (z : Fin N → ℝ) :
      SchurLinRow.Satisfies
          (List.map SchurLinRow.realify (schurGameLinearRows e w t) ++
            List.map SchurLinRow.realify (schurBoxRows e F r)) z ↔
        complexOfCoords (z ∘ e.symm) ∈
          schurSyncConstraints (fun j => (w j : ℝ)) (t : ℝ) ∩ schurRatBox F r := by
    have hsplit (l m : List (SchurLinRow ℝ N)) :
        SchurLinRow.Satisfies (l ++ m) z ↔ SchurLinRow.Satisfies l z ∧
          SchurLinRow.Satisfies m z := by
      simp only [SchurLinRow.Satisfies,List.mem_append,or_imp,forall_and]
    rw [hsplit,Set.mem_inter_iff,schurGameLinearRows_correct,schurBoxRows_correct]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,(ha z).mp hz⟩
  · rintro ⟨G,hG⟩
    refine ⟨schurRealCoord G ∘ e,(ha _).mpr ?_⟩
    simpa [Function.comp_def] using hG

#print axioms schurBoxGameFeasible_iff
end Vienna46
