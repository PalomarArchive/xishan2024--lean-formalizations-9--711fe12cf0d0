module
public import Vienna16.ExactCubicCost
@[expose] public section
namespace Vienna16

structure InfimalSegment (m : ℕ) where
  action : State m → State m
  angleCost : ℝ
  realizable : ∀ ε : ℝ, 0 < ε → ∃ c : Circuit m, circuitCost c < angleCost+ε ∧
    ∀ v, run c v = action v

def runInfimalSegments {m : ℕ} (l : List (InfimalSegment m)) (v : State m) : State m :=
  l.foldl (fun u s => s.action u) v

def infimalSegmentsCost {m : ℕ} (l : List (InfimalSegment m)) : ℝ :=
  (l.map InfimalSegment.angleCost).sum

theorem infimalSegments_realizable {m : ℕ} (l : List (InfimalSegment m))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : Circuit m, circuitCost c < infimalSegmentsCost l + ε ∧
      ∀ v, run c v = runInfimalSegments l v := by
  induction l generalizing ε with
  | nil => exact ⟨[], by simpa [infimalSegmentsCost,circuitCost] using hε, fun _ => rfl⟩
  | cons s ss ih =>
    obtain ⟨c,hc,hC⟩ := s.realizable (ε/2) (by linarith)
    obtain ⟨d,hd,hD⟩ := ih (ε/2) (by linarith)
    refine ⟨c++d, ?_, ?_⟩
    · rw [circuitCost_append]
      simp only [infimalSegmentsCost,List.map_cons,List.sum_cons] at hd ⊢
      linarith
    · intro v
      rw [run_append,hC,hD]
      rfl

noncomputable def pauliInfimalSegment {m : ℕ} (P : PauliWord m) (a : ℝ) : InfimalSegment m :=
  ⟨pulse P a, |a|, by
    intro ε hε
    exact ⟨[(P,a)],by simpa [circuitCost] using hε, fun _ => rfl⟩⟩

end Vienna16

