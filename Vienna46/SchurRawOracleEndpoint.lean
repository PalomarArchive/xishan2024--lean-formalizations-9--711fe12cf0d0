module
public import Vienna46.SchurRawOracleComposition

@[expose] public section
namespace Vienna46
open Nat.Partrec (Code)
open SchurRawGame
noncomputable section
set_option maxHeartbeats 500000

namespace SchurCodeGame

def rawCenters (g : SchurCodeGame) (n : ℕ) (keep : SchurRawMatrix → Bool) :
    List (g.L × g.L → ℚ × ℚ) :=
  (((gridLevel g.questions g.answers n).filter keep).map g.reflectRawMatrix)

theorem rawCenters_mem (g : SchurCodeGame) (n : ℕ) (keep : SchurRawMatrix → Bool)
    (F : g.L × g.L → ℚ × ℚ) :
    F ∈ g.rawCenters n keep ↔
      ∃ M ∈ gridLevel g.questions g.answers n, keep M = true ∧ g.reflectRawMatrix M = F := by
  simp [rawCenters,and_assoc]

theorem gridLevel_match (g : SchurCodeGame) (n : ℕ) (F : g.L × g.L → ℚ × ℚ) :
    (∃ M ∈ gridLevel g.questions g.answers n, g.reflectRawMatrix M = F) ↔ F ∈ g.PDGrid n :=
  g.codedPDGrid_reflect n F

def retainedRaw (g : SchurCodeGame) (keep : ℕ → SchurRawMatrix → Bool) : g.Centers := by
  classical
  exact fun n => (g.rawCenters n (keep n)).toFinset

theorem retainedRaw_mem (g : SchurCodeGame) (keep : ℕ → SchurRawMatrix → Bool) (n : ℕ)
    (F : g.L × g.L → ℚ × ℚ) : F ∈ g.retainedRaw keep n ↔ F ∈ g.rawCenters n (keep n) := by
  classical
  simp [retainedRaw]

/-- Select a representative of a real grid point, preferring a retained
representative. Used only in the logical comparison with the exact physical
work-cover theorem, not by the algorithm. -/
def preferredRaw (g : SchurCodeGame) (n : ℕ) (keep : SchurRawMatrix → Bool)
    (F : g.L × g.L → ℚ × ℚ) : SchurRawMatrix := by
  classical
  exact if h : ∃ M ∈ gridLevel g.questions g.answers n, keep M = true ∧ g.reflectRawMatrix M = F then
    h.choose
  else if h : ∃ M ∈ gridLevel g.questions g.answers n, g.reflectRawMatrix M = F then h.choose else []

theorem preferredRaw_correct (g : SchurCodeGame) (n : ℕ) (keep : SchurRawMatrix → Bool)
    (F : g.L × g.L → ℚ × ℚ) (hf : F ∈ g.PDGrid n) :
    g.preferredRaw n keep F ∈ gridLevel g.questions g.answers n ∧
      g.reflectRawMatrix (g.preferredRaw n keep F) = F ∧
      (keep (g.preferredRaw n keep F) = true ↔ F ∈ g.rawCenters n keep) := by
  classical
  unfold preferredRaw
  split <;> rename_i hp
  · exact ⟨hp.choose_spec.1,hp.choose_spec.2.2,⟨fun _ => (g.rawCenters_mem n keep F).mpr hp,fun _ => hp.choose_spec.2.1⟩⟩
  · have hx := (g.gridLevel_match n F).mpr hf
    rw [dif_pos hx]
    refine ⟨hx.choose_spec.1,hx.choose_spec.2,?_⟩
    constructor
    · intro h
      exact (hp ⟨_,hx.choose_spec.1,h,hx.choose_spec.2⟩).elim
    · intro h
      exact (hp ((g.rawCenters_mem n keep F).mp h)).elim

theorem retainedRaw_eq_centers (g : SchurCodeGame) (keep : ℕ → SchurRawMatrix → Bool) :
    g.retainedRaw keep = g.ratCenters (fun n F => keep n (g.preferredRaw n (keep n) F) = true) := by
  classical
  funext n
  ext F
  rw [g.retainedRaw_mem]
  simp only [ratCenters,Finset.mem_filter]
  constructor
  · intro h
    obtain ⟨M,hM,hk,hF⟩ := (g.rawCenters_mem n (keep n) F).mp h
    have hf := (g.gridLevel_match n F).mp ⟨M,hM,hF⟩
    exact ⟨hf,(g.preferredRaw_correct n (keep n) F hf).2.2.mpr h⟩
  · rintro ⟨hf,hk⟩
    exact (g.preferredRaw_correct n (keep n) F hf).2.2.mp hk

theorem rawReject_eq (g : SchurCodeGame) (w : WeightTable)
    (hw : ∀ (x y : Fin g.questions) (i k : Fin g.answers),
      (w x.val i.val y.val k.val).value = g.weight ((x,i),(y,k)))
    (n : ℕ) (keep : SchurRawMatrix → Bool) :
    rawReject g.questions g.answers w n keep = g.boxReject n (g.rawCenters n keep) := by
  apply Bool.eq_iff_iff.mpr
  unfold rawReject boxReject rawCenters
  simp only [List.all_eq_true,List.mem_map,List.mem_filter,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,boxFeasible_reflect g w hw]
  constructor
  · rintro h F ⟨M,⟨hm,hk⟩,rfl⟩
    intro hf
    exact (h M hm).resolve_left (by simp [hk]) ((boxFeasible_reflect g w hw n M).mpr hf)
  · intro h M hm
    by_cases hk : keep M = true
    · refine Or.inr (fun hmF => h _ ⟨M,⟨hm,hk⟩,rfl⟩ ?_)
      exact (boxFeasible_reflect g w hw n M).mp hmF
    · exact Or.inl hk

end SchurCodeGame

abbrev RawWorkInput := ℕ × SchurRawRat × SchurRawMatrix
abbrev RawZeroInput := ℕ × SchurRawMatrix

/-- Oracle contract on rational positive-definite Schur channels, with
variable system dimension, no clock, zero system Hamiltonian, and β = 1.
Only points used by the algorithm appear in the hypotheses. -/
def RawWorkAccurate (canon : RawWorkInput → SchurRawRat) : Prop :=
  ∀ (g : SchurCodeGame) n M, M ∈ gridLevel g.questions g.answers n →
    |((canon (g.labelSize,toleranceRaw n,M)).value : ℝ) -
      schurPhysicalInfimum (schurRatRealize (g.reflectRawMatrix M))| ≤ schurCoverTolerance n

def RawZeroAccurate (infimum : Bool) (canon : RawZeroInput → Bool) : Prop :=
  ∀ (g : SchurCodeGame) n M, M ∈ gridLevel g.questions g.answers n →
    (canon (g.labelSize,M) = true ↔ if infimum then
      schurPhysicalInfimum (schurRatRealize (g.reflectRawMatrix M)) = 0 else
      Nonempty (SchurPhysicalBudget g.L (schurPhysicalChoi
        (schurRatRealize (g.reflectRawMatrix M))) 0))

def keepRawWork (canon : RawWorkInput → SchurRawRat) (m n : ℕ) (M : SchurRawMatrix) : Bool :=
  (canon (m,toleranceRaw n,M)).le (toleranceRaw n)

theorem work_oracle_cover (canon : RawWorkInput → SchurRawRat) (hc : RawWorkAccurate canon)
    (g : SchurCodeGame) :
    g.RatCoverCorrect (g.retainedRaw (keepRawWork canon g.labelSize)) 7 := by
  let keep := keepRawWork canon g.labelSize
  let est n (F : g.L × g.L → ℚ × ℚ) :=
    (canon (g.labelSize,toleranceRaw n,g.preferredRaw n (keep n) F)).value
  have he n F (hF : F ∈ g.PDGrid n) :
      |(est n F : ℝ) - schurPhysicalInfimum (schurRatRealize F)| ≤ schurCoverTolerance n := by
    have hp := g.preferredRaw_correct n (keep n) F hF
    simpa only [est,hp.2.1] using hc g n _ hp.1
  rw [g.retainedRaw_eq_centers]
  convert g.workEstimates_ratCover est he using 2
  funext n
  congr 1
  funext F
  simp [est,keep,keepRawWork,SchurRawRat.le_correct,toleranceRaw_value]

theorem zero_oracle_cover (infimum : Bool) (canon : RawZeroInput → Bool)
    (hc : RawZeroAccurate infimum canon) (g : SchurCodeGame) :
    g.RatCoverCorrect (g.retainedRaw (fun _ M => canon (g.labelSize,M))) 3 := by
  let keep : SchurRawMatrix → Bool := fun M => canon (g.labelSize,M)
  have hF n F (hh : F ∈ g.PDGrid n) :
      (keep (g.preferredRaw n keep F) = true ↔ if infimum then
        schurPhysicalInfimum (schurRatRealize F) = 0 else
        Nonempty (SchurPhysicalBudget g.L (schurPhysicalChoi (schurRatRealize F)) 0)) := by
    have hp := g.preferredRaw_correct n keep F hh
    simpa only [keep,hp.2.1] using hc g n _ hp.1
  -- For the zero decisions use a level-specific sound predicate, since a
  -- rational matrix may belong to one mesh level but not another.
  let yes (F : g.L × g.L → ℂ) : Prop := if infimum then schurPhysicalInfimum F = 0 else
    Nonempty (SchurPhysicalBudget g.L (schurPhysicalChoi F) 0)
  have hpkeep : g.retainedRaw (fun _ => keep) =
      g.physicalCenters (fun _ => yes) := by
    rw [g.retainedRaw_eq_centers]
    classical
    funext n
    ext F
    simp only [SchurCodeGame.ratCenters,SchurCodeGame.physicalCenters,Finset.mem_filter]
    exact and_congr_right (fun h => hF n F h)
  rw [hpkeep]
  have HC (n : ℕ) : schurCorrelationHull g.L ⊆ schurPhysicalFiniteCover (fun _ => yes) n ∧
      ∀ F ∈ schurPhysicalFiniteCover (fun _ => yes) n,
        Metric.infDist F (schurCorrelationHull g.L) ≤ 3 / ((n : ℝ) + 1) := by
    cases infimum
    · exact schur_physical_zero_attainment_cover yes (by simp [yes]) n
    · exact schur_physical_zero_infimum_cover yes (by simp [yes]) n
  exact ⟨fun n => by rw [g.physicalCenters_cover]; exact (HC n).1,
    fun n F hF' => (HC n).2 F (g.physicalCenters_cover _ _ ▸ hF')⟩

#print axioms Vienna46.work_oracle_cover
#print axioms Vienna46.zero_oracle_cover
end
end Vienna46
