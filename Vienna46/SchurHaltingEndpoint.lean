module
public import Mathlib.Computability.Halting
public import Vienna46.SchurGameCoverBridge
public import Vienna46.SchurGameBallPolynomial

@[expose] public section
namespace Vienna46
open scoped Matrix BigOperators
open Nat.Partrec (Code)

/-- Unbounded search over a uniformly computable sequence of total Boolean
tests. Its domain is precisely the existence of an accepting index. -/
theorem re_exists_uniform_code_test (test : Code → ℕ → Bool)
    (htest : Computable₂ test) : REPred (fun c => ∃ n, test c n = true) := by
  have hrec : Partrec (fun c : Code => Nat.rfind (fun n => Part.some (test c n))) :=
    Partrec.rfind htest.partrec.to₂
  apply hrec.dom_re.of_eq
  intro c
  let f : ℕ →. Bool := fun n => Part.some (test c n)
  change (Nat.rfind f).Dom ↔ _
  exact Nat.rfind_dom.trans (by simp [f])

/-- A computable bounded-level rejection test for which some index rejects
exactly on nonhalting inputs would make the complement r.e., contradicting
Mathlib's Kleene-code halting theorem (Post's theorem plus Rice). -/
theorem no_uniform_halting_rejection (input : ℕ) (test : Code → ℕ → Bool)
    (htest : Computable₂ test)
    (hcorrect : ∀ c, (∃ n, test c n = true) ↔ ¬ (Code.eval c input).Dom) : False :=
  ComputablePred.halting_problem_not_re input
    ((re_exists_uniform_code_test test htest).of_eq hcorrect)

/-- The fixed finite dimensions, payoff table and anchor carried by one
instance of the external synchronous-game reduction. -/
structure SchurCodeGame where
  questions : ℕ
  answers : ℕ
  anchor : Fin answers
  weight : (Fin questions × Fin answers) × (Fin questions × Fin answers) → ℚ

namespace SchurCodeGame
abbrev L (g : SchurCodeGame) := SchurSynchronousLabels (Fin g.questions) (Fin g.answers)

def HaltingCase (g : SchurCodeGame) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ Q : Fin g.questions → Fin g.answers → Matrix (Fin d) (Fin d) ℂ,
    (∀ x a, (Q x a)ᴴ = Q x a ∧ Q x a * Q x a = Q x a) ∧
    (∀ x, ∑ a, Q x a = 1) ∧
    (3 / 4 : ℝ) ≤ schurGameTraceScore (fun e => (g.weight e : ℝ)) (fun e => Q e.1 e.2)

def NonhaltingCase (g : SchurCodeGame) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ Q : Fin g.questions → Fin g.answers → Matrix (Fin d) (Fin d) ℂ,
    (∀ x a, (Q x a)ᴴ = Q x a ∧ Q x a * Q x a = Q x a) →
    (∀ x a b, a ≠ b → Q x a * Q x b = 0) →
    (∀ x, ∑ a, Q x a = 1) →
    schurGameTraceScore (fun e => (g.weight e : ℝ)) (fun e => Q e.1 e.2) ≤ (5 / 8 : ℝ)

noncomputable def radius (n : ℕ) : ℚ := 3 / ((n : ℚ) + 1)

theorem radius_nonneg (n : ℕ) : 0 ≤ radius n := by unfold radius; positivity

/-- The outputs of the candidate work algorithm are converted to a finite
set of retained rational centers before calling the real-algebraic test. -/
abbrev Centers (g : SchurCodeGame) := ℕ → Finset (g.L × g.L → ℚ × ℚ)

noncomputable def cover (g : SchurCodeGame) (G : g.Centers) (n : ℕ) :
    Set (g.L × g.L → ℂ) := schurRatBallUnion (G n) (radius n)

def Rejection (g : SchurCodeGame) (G : g.Centers) (n : ℕ) : Prop :=
  ∀ c ∈ G n, ¬ ∃ z, schurGameBallConstraints g.weight (3/4 : ℚ) (radius n) c z

theorem rejection_iff_disjoint (g : SchurCodeGame) (G : g.Centers) (n : ℕ) :
    g.Rejection G n ↔ Disjoint (g.cover G n)
      (schurSyncConstraints (fun e => (g.weight e : ℝ)) (3 / 4 : ℝ)) := by
  have h := schur_rat_ball_union_disjoint_iff g.weight (3/4 : ℚ) (radius n) (radius_nonneg n) (G n)
  simpa [cover, Rejection] using h.symm

end SchurCodeGame

/-- Exact computability endpoint of the physical Schur reduction. The
mathematical game and ball-polynomial equivalences are used as theorems.
The external assumptions are the synchronous-game halting gap and a
uniformly computable (not merely classically decidable) Boolean test for
the finite rational polynomial feasibility problems produced by the
candidate work algorithm. -/
theorem no_schur_algorithm_with_effective_gap_and_rejection
    (input : ℕ) (game : Code → SchurCodeGame)
    (G : ∀ c, (game c).Centers) (K : ℝ)
    (hpos : ∀ c, (Code.eval c input).Dom → (game c).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (game c).NonhaltingCase)
    (hcov : ∀ c n, schurCorrelationHull (game c).L ⊆ (game c).cover (G c) n)
    (herr : ∀ c n F, F ∈ (game c).cover (G c) n →
      Metric.infDist F (schurCorrelationHull (game c).L) ≤ K / ((n : ℝ) + 1))
    (test : Code → ℕ → Bool) (htest : Computable₂ test)
    (hrefl : ∀ c n, test c n = true ↔ (game c).Rejection (G c) n) :
    False := by
  apply no_uniform_halting_rejection input test htest
  intro c
  have hgap := schur_game_gap_cover_negative (game c).anchor
    (fun e => ((game c).weight e : ℝ)) (5/8 : ℝ) (3/4 : ℝ) (by norm_num)
    ((game c).cover (G c)) K (hcov c) (herr c)
  constructor
  · rintro ⟨n,hn⟩ hhalt
    exact hgap.1 (hpos c hhalt) n
      (((game c).rejection_iff_disjoint (G c) n).mp ((hrefl c n).mp hn))
  · intro hh
    obtain ⟨n,hn⟩ := hgap.2 (hneg c hh)
    exact ⟨n, (hrefl c n).mpr (((game c).rejection_iff_disjoint (G c) n).mpr hn)⟩

#print axioms Vienna46.re_exists_uniform_code_test
#print axioms Vienna46.no_schur_algorithm_with_effective_gap_and_rejection
end Vienna46

