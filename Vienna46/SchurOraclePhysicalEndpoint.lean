module
public import Vienna46.SchurFiniteSolverEndpoint

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder
open Nat.Partrec (Code)

variable {I : Type} [Fintype I] [LinearOrder I]

noncomputable def schurRatRealize (F : I × I → ℚ × ℚ) (ij : I × I) : ℂ :=
  ⟨(F ij).1,(F ij).2⟩

def schurRatMesh (N : ℕ) (k : SchurMeshCode I N) (ij : I × I) : ℚ × ℚ :=
  if h : ij.1 < ij.2 then
    let (a,b) := k ⟨ij,h⟩
    (schurGridValue N a,schurGridValue N b)
  else if h : ij.2 < ij.1 then
    let (a,b) := k ⟨(ij.2,ij.1),h⟩
    (schurGridValue N a,-schurGridValue N b)
  else (1,0)

omit [Fintype I] in
theorem schurRatMesh_realize (N : ℕ) (k : SchurMeshCode I N) :
    schurRatRealize (schurRatMesh N k) = schurMeshMatrix N k := by
  funext ij
  unfold schurRatMesh schurMeshMatrix schurRatRealize
  split <;> rename_i h
  · cases hk : k ⟨ij,h⟩
    apply Complex.ext <;> simp [h,hk,Complex.mul_re,Complex.mul_im]
  · split <;> rename_i h'
    · cases hk : k ⟨(ij.2,ij.1),h'⟩
      apply Complex.ext <;> simp [h,h',hk,Complex.mul_re,Complex.mul_im]
    · apply Complex.ext <;> simp [h,h']

noncomputable def schurPDGridRat (N : ℕ) : Finset (I × I → ℚ × ℚ) := by
  classical
  exact (Finset.univ.filter (fun k : SchurMeshCode I N =>
    (schurMatrix (schurMeshMatrix N k)).PosDef)).image (schurRatMesh N)

theorem schurPDGridRat_image (N : ℕ) :
    (schurPDGridRat (I := I) N).image schurRatRealize = schurPDGrid I N := by
  classical
  simp only [schurPDGridRat, schurPDGrid, Finset.image_image]
  congr 1
  funext k
  exact schurRatMesh_realize N k

theorem schurPDGridRat_realized {N : ℕ} {F : I × I → ℚ × ℚ}
    (hF : F ∈ schurPDGridRat N) : schurRatRealize F ∈ schurPDGrid I N := by
  classical
  rw [← schurPDGridRat_image]
  exact Finset.mem_image_of_mem _ hF

def schurFinLabelEquiv (q a : ℕ) :
    Fin (1 + (q*a+q*a)) ≃ SchurSynchronousLabels (Fin q) (Fin a) :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr finOneEquiv
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)))

instance schurLabelsLinearOrder : LinearOrder (SchurSynchronousLabels (Fin q) (Fin a)) :=
  LinearOrder.lift' (schurFinLabelEquiv q a).symm (schurFinLabelEquiv q a).symm.injective

namespace SchurCodeGame

noncomputable def PDGrid (g : SchurCodeGame) (n : ℕ) : Finset (g.L × g.L → ℚ × ℚ) :=
  schurPDGridRat (schurPhysicalGridSize g.L n)

noncomputable def physicalCenters (g : SchurCodeGame)
    (keep : ℕ → (g.L × g.L → ℂ) → Prop) : g.Centers := by
  classical
  exact fun n => (g.PDGrid n).filter (fun F => keep n (schurRatRealize F))

theorem physicalCenters_cover (g : SchurCodeGame)
    (keep : ℕ → (g.L × g.L → ℂ) → Prop) (n : ℕ) :
    g.cover (g.physicalCenters keep) n = schurPhysicalFiniteCover keep n := by
  classical
  have hrad : ((radius n : ℚ) : ℝ) = 3 * schurCoverTolerance n := by
    norm_num [radius,schurCoverTolerance,div_eq_mul_inv]
  rw [cover]
  unfold schurRatBallUnion schurPhysicalFiniteCover physicalCenters
  rw [hrad]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F,⟨hF,hk⟩,hx⟩
    exact ⟨schurRatRealize F,⟨schurPDGridRat_realized hF,hk⟩,hx⟩
  · rintro ⟨F,⟨hF,hk⟩,hx⟩
    rw [← schurPDGridRat_image] at hF
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hF
    exact ⟨c,⟨hc,hk⟩,hx⟩

/-- Read-only rational input interface. The lift to arbitrary complex matrices
is used only to apply the physical approximation theorem; it is never queried
outside the positive-definite grid. -/
noncomputable def liftRat (g : SchurCodeGame) {B : Type} (o : ℕ → (g.L × g.L → ℚ × ℚ) → B)
    (n : ℕ) (F : g.L × g.L → ℂ) : B :=
  o n (Function.invFun schurRatRealize F)

theorem realize_injective (g : SchurCodeGame) :
    Function.Injective (schurRatRealize (I := g.L)) := by
  intro F G h
  funext ij
  have hh := congrFun h ij
  apply Prod.ext
  · exact Rat.cast_injective (congrArg Complex.re hh)
  · exact Rat.cast_injective (congrArg Complex.im hh)

theorem liftRat_realize (g : SchurCodeGame) {B : Type}
    (o : ℕ → (g.L × g.L → ℚ × ℚ) → B) (n : ℕ) (F : g.L × g.L → ℚ × ℚ) :
    g.liftRat o n (schurRatRealize F) = o n F := by
  unfold liftRat
  rw [Function.leftInverse_invFun g.realize_injective]

noncomputable def ratCenters (g : SchurCodeGame) (o : ℕ → (g.L × g.L → ℚ × ℚ) → Prop) : g.Centers := by
  classical
  exact fun n => (g.PDGrid n).filter (o n)

theorem ratCenters_eq_lift (g : SchurCodeGame)
    (o : ℕ → (g.L × g.L → ℚ × ℚ) → Prop) :
    g.ratCenters o = g.physicalCenters (g.liftRat o) := by
  classical
  funext n
  ext F
  simp [ratCenters, physicalCenters, g.liftRat_realize]

def RatCoverCorrect (g : SchurCodeGame) (G : g.Centers) (K : ℝ) : Prop :=
  (∀ n, schurCorrelationHull g.L ⊆ g.cover G n) ∧
  (∀ n F, F ∈ g.cover G n →
      Metric.infDist F (schurCorrelationHull g.L) ≤ K / ((n : ℝ) + 1))

/-- All retained points are queried as rational, positive-definite,
Hermitian, unit-diagonal matrices, at rational tolerance. -/
theorem workEstimates_ratCover (g : SchurCodeGame)
    (o : ℕ → (g.L × g.L → ℚ × ℚ) → ℚ)
    (h : ∀ n F, F ∈ g.PDGrid n →
      |(o n F : ℝ) - schurPhysicalInfimum (schurRatRealize F)| ≤ schurCoverTolerance n) :
    g.RatCoverCorrect (g.ratCenters (fun n F => o n F ≤ 1 / ((n : ℚ) + 1))) 7 := by
  have H (n : ℕ) (F : g.L × g.L → ℂ)
      (hF : F ∈ schurPDGrid g.L (schurPhysicalGridSize g.L n)) :
      |((g.liftRat (B := ℚ) o n F : ℚ) : ℝ) - schurPhysicalInfimum F| ≤ schurCoverTolerance n := by
    classical
    rw [← schurPDGridRat_image] at hF
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hF
    rw [g.liftRat_realize]
    exact h n c hc
  let keep : ℕ → (g.L × g.L → ℂ) → Prop :=
    fun n F => ((g.liftRat (B := ℚ) o n F : ℚ) : ℝ) ≤ schurCoverTolerance n
  have heq : g.ratCenters (fun n F => o n F ≤ 1 / ((n : ℚ) + 1)) =
      g.physicalCenters keep := by
    classical
    funext n
    ext F
    have hcast : (((1 : ℚ) / ((n : ℚ) + 1) : ℚ) : ℝ) = schurCoverTolerance n := by
      simp [schurCoverTolerance]
    simp only [ratCenters,physicalCenters,keep,g.liftRat_realize,← hcast,Finset.mem_filter,Rat.cast_le]
  rw [heq]
  exact ⟨fun n => by
    rw [g.physicalCenters_cover]
    exact (schur_physical_work_estimates_cover (fun n F => ((g.liftRat (B := ℚ) o n F : ℚ) : ℝ)) H n).1,
    fun n F hF => by
      rw [g.physicalCenters_cover] at hF
      exact (schur_physical_work_estimates_cover (fun n F => ((g.liftRat (B := ℚ) o n F : ℚ) : ℝ)) H n).2 F hF⟩

/-- Two distinct decision interfaces for the two zero endpoint properties. -/
theorem workZero_ratCover (g : SchurCodeGame) (infimum : Bool)
    (o : (g.L × g.L → ℚ × ℚ) → Bool)
    (h : ∀ n F, F ∈ g.PDGrid n → (o F = true ↔ if infimum then
      schurPhysicalInfimum (schurRatRealize F) = 0 else
      Nonempty (SchurPhysicalBudget g.L (schurPhysicalChoi (schurRatRealize F)) 0))) :
    g.RatCoverCorrect (g.ratCenters (fun _ F => o F = true)) 3 := by
  let keep := fun F : g.L × g.L → ℂ => g.liftRat (fun _ => o) 0 F = true
  have H (n : ℕ) (F : g.L × g.L → ℂ)
      (hF : F ∈ schurPDGrid g.L (schurPhysicalGridSize g.L n)) :
      keep F ↔ if infimum then schurPhysicalInfimum F = 0 else
        Nonempty (SchurPhysicalBudget g.L (schurPhysicalChoi F) 0) := by
    classical
    rw [← schurPDGridRat_image] at hF
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hF
    simpa only [keep,g.liftRat_realize] using h n c hc
  have heq : g.ratCenters (fun _ F => o F = true) =
      g.physicalCenters (fun _ => keep) := by
    classical
    funext n
    ext F
    simp [ratCenters,physicalCenters,keep,g.liftRat_realize]
  rw [heq]
  have HC (n : ℕ) : schurCorrelationHull g.L ⊆ schurPhysicalFiniteCover (fun _ => keep) n ∧
      ∀ F ∈ schurPhysicalFiniteCover (fun _ => keep) n,
        Metric.infDist F (schurCorrelationHull g.L) ≤ 3 / ((n : ℝ) + 1) := by
    cases infimum
    · exact schur_physical_zero_attainment_cover keep (by simpa using H) n
    · exact schur_physical_zero_infimum_cover keep (by simpa using H) n
  exact ⟨fun n => by rw [g.physicalCenters_cover]; exact (HC n).1,
    fun n F hF => (HC n).2 F (g.physicalCenters_cover _ _ ▸ hF)⟩

#print axioms Vienna46.SchurCodeGame.workEstimates_ratCover
#print axioms Vienna46.SchurCodeGame.workZero_ratCover
/-- Nonexistence of a work approximation with an effective game reduction
and finite algebraic solver for the resulting physical grid. -/
theorem no_work_estimate
    (input : ℕ) (game : Code → SchurCodeGame)
    (hpos : ∀ c, (Code.eval c input).Dom → (game c).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (game c).NonhaltingCase)
    (o : ∀ c, ℕ → ((game c).L × (game c).L → ℚ × ℚ) → ℚ)
    (h : ∀ c n F, F ∈ (game c).PDGrid n →
      |(o c n F : ℝ) - schurPhysicalInfimum (schurRatRealize F)| ≤ schurCoverTolerance n)
    (checks : ∀ c, (game c).CenterChecks)
    (hchecks : ∀ c, (game c).ChecksMatch
      ((game c).ratCenters (fun n F => o c n F ≤ 1 / ((n : ℚ) + 1))) (checks c))
    (hcomp : Computable₂ (fun c n => (checks c n).map Prod.snd)) : False :=
  no_schur_algorithm_with_effective_gap_and_finite_solver input game
    (fun c => (game c).ratCenters (fun n F => o c n F ≤ 1 / ((n : ℚ) + 1))) 7 hpos hneg
    (fun c => ((game c).workEstimates_ratCover (o c) (h c)).1)
    (fun c => ((game c).workEstimates_ratCover (o c) (h c)).2)
    checks hchecks hcomp

/-- With the same effective ingredients, neither exact attainment of zero
work nor zero infimum admits a uniform algorithm on the physical grid. -/
theorem no_work_zero_test (infimum : Bool)
    (input : ℕ) (game : Code → SchurCodeGame)
    (hpos : ∀ c, (Code.eval c input).Dom → (game c).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (game c).NonhaltingCase)
    (o : ∀ c, ((game c).L × (game c).L → ℚ × ℚ) → Bool)
    (h : ∀ c n F, F ∈ (game c).PDGrid n → (o c F = true ↔ if infimum then
      schurPhysicalInfimum (schurRatRealize F) = 0 else
      Nonempty (SchurPhysicalBudget (game c).L (schurPhysicalChoi (schurRatRealize F)) 0)))
    (checks : ∀ c, (game c).CenterChecks)
    (hchecks : ∀ c, (game c).ChecksMatch
      ((game c).ratCenters (fun _ F => o c F = true)) (checks c))
    (hcomp : Computable₂ (fun c n => (checks c n).map Prod.snd)) : False :=
  no_schur_algorithm_with_effective_gap_and_finite_solver input game
    (fun c => (game c).ratCenters (fun _ F => o c F = true)) 3 hpos hneg
    (fun c => ((game c).workZero_ratCover infimum (o c) (h c)).1)
    (fun c => ((game c).workZero_ratCover infimum (o c) (h c)).2)
    checks hchecks hcomp

#print axioms Vienna46.SchurCodeGame.no_work_estimate
#print axioms Vienna46.SchurCodeGame.no_work_zero_test
end SchurCodeGame
end Vienna46
