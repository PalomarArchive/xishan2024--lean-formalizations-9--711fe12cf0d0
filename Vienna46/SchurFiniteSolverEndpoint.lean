module
public import Vienna46.SchurHaltingEndpoint

@[expose] public section
namespace Vienna46
open Nat.Partrec (Code)

/-- Aggregation of a finite list of outputs of an external algebraic solver
requires only primitive-recursive Boolean operations. -/
theorem primrec_all_flags : Primrec (fun l : List Bool => l.all id) := by
  have H : Primrec (fun l : List Bool => l.foldr (· && ·) true) :=
    Primrec.list_foldr Primrec.id (Primrec.const true)
      (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  apply H.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.all_cons, ih]

/-- One candidate result per retained grid center, with each flag recording
infeasibility of that center's exact rational polynomial system. -/
abbrev SchurCodeGame.CenterChecks (g : SchurCodeGame) :=
  ℕ → List ((g.L × g.L → ℚ × ℚ) × Bool)

def SchurCodeGame.ChecksMatch
    (g : SchurCodeGame) (G : g.Centers) (checks : g.CenterChecks) : Prop :=
  (∀ n F, F ∈ G n ↔ ∃ b, (F,b) ∈ checks n) ∧
  (∀ n F b, (F,b) ∈ checks n → (b = true ↔
    ¬ ∃ z, schurGameBallConstraints g.weight (3/4 : ℚ) (SchurCodeGame.radius n) F z))

theorem SchurCodeGame.checks_reflect_rejection (g : SchurCodeGame)
    (G : g.Centers) (checks : g.CenterChecks) (h : g.ChecksMatch G checks) (n : ℕ) :
    ((checks n).map Prod.snd).all id = true ↔ g.Rejection G n := by
  rw [List.all_eq_true]
  constructor
  · intro ha F hF
    obtain ⟨b,hb⟩ := (h.1 n F).mp hF
    exact (h.2 n F b hb).mp (ha b (List.mem_map.mpr ⟨(F,b),hb,rfl⟩))
  · intro hn b hb
    rcases List.mem_map.mp hb with ⟨⟨F,a⟩,hFa,rfl⟩
    exact (h.2 n F a hFa).mpr (hn F ((h.1 n F).mpr ⟨a,hFa⟩))

/-- The work algorithm and a real-algebraic solver need supply uniformly
computable finite per-center flags only. All further rejection search
and combination with the original halting problem is formalized. -/
theorem no_schur_algorithm_with_effective_gap_and_finite_solver
    (input : ℕ) (game : Code → SchurCodeGame)
    (G : ∀ c, (game c).Centers) (K : ℝ)
    (hpos : ∀ c, (Code.eval c input).Dom → (game c).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (game c).NonhaltingCase)
    (hcov : ∀ c n, schurCorrelationHull (game c).L ⊆ (game c).cover (G c) n)
    (herr : ∀ c n F, F ∈ (game c).cover (G c) n →
      Metric.infDist F (schurCorrelationHull (game c).L) ≤ K / ((n : ℝ) + 1))
    (checks : ∀ c, (game c).CenterChecks)
    (hchecks : ∀ c, (game c).ChecksMatch (G c) (checks c))
    (hcomp : Computable₂ (fun c n => (checks c n).map Prod.snd)) :
    False :=
  no_schur_algorithm_with_effective_gap_and_rejection input game G K hpos hneg hcov herr
    (fun c n => ((checks c n).map Prod.snd).all id)
    (primrec_all_flags.to_comp.comp hcomp)
    (fun c n => (game c).checks_reflect_rejection (G c) (checks c) (hchecks c) n)

#print axioms Vienna46.primrec_all_flags
#print axioms Vienna46.no_schur_algorithm_with_effective_gap_and_finite_solver
end Vienna46

