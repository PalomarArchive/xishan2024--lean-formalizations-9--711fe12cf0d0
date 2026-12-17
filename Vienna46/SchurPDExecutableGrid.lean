module
public import Vienna46.SchurPDDecider

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder

/-- Enumerate assignments, with the supplied default used only for coordinates
outside the listed keys.  Repetitions do not affect the meaning. -/
def schurAssignments [DecidableEq I] (v : List A) (d : A) : List I → List (I → A)
  | [] => [fun _ => d]
  | i::is => v.flatMap fun a => (schurAssignments v d is).map fun f => Function.update f i a

theorem schurAssignments_covers [DecidableEq I] {v : List A} (d : A)
    (ks : List I) (f : I → A) (hf : ∀ i, f i ∈ v) :
    ∃ h ∈ schurAssignments v d ks, ∀ i ∈ ks, h i = f i := by
  induction ks with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,hk,hks⟩ := ih
    refine ⟨Function.update k x (f x),List.mem_flatMap.mpr
      ⟨f x,hf x,List.mem_map.mpr ⟨k,hk,rfl⟩⟩,?_⟩
    intro i hi
    by_cases h : i = x
    · simp [h]
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact (h rfl).elim
      · simp [Function.update_of_ne h,hks i hi]

def schurMeshCoordList (N : ℕ) : List (SchurMeshCoord N) :=
  List.ofFn fun i : Fin (2*N+1) =>
    ⟨(i.val : ℤ) - (N : ℤ), by
      have hi := i.isLt
      change -(N : ℤ) ≤ (i.val : ℤ) - (N : ℤ) ∧ (i.val : ℤ) - (N : ℤ) ≤ (N : ℤ)
      omega⟩

theorem schurMeshCoordList_complete (N : ℕ) (k : SchurMeshCoord N) :
    k ∈ schurMeshCoordList N := by
  have hk : -(N : ℤ) ≤ k.val ∧ k.val ≤ (N : ℤ) := k.property
  apply List.mem_ofFn.mpr
  let v : Fin (2*N+1) := ⟨(k.val+(N : ℤ)).toNat,by omega⟩
  refine ⟨v,Subtype.ext ?_⟩
  dsimp [v]
  omega

def schurMeshPairList (N : ℕ) : List (SchurMeshCoord N × SchurMeshCoord N) :=
  (schurMeshCoordList N).flatMap fun x => (schurMeshCoordList N).map fun y => (x,y)

theorem schurMeshPairList_complete (N : ℕ) (k : SchurMeshCoord N × SchurMeshCoord N) :
    k ∈ schurMeshPairList N :=
  List.mem_flatMap.mpr ⟨k.1,schurMeshCoordList_complete N _,List.mem_map.mpr
    ⟨k.2,schurMeshCoordList_complete N _,Prod.eta _⟩⟩

namespace SchurCodeGame
local instance (g : SchurCodeGame) : LT g.L := (schurLabelsLinearOrder (q := g.questions) (a := g.answers)).toLT
local instance (g : SchurCodeGame) : DecidableRel ((· < ·) : g.L → g.L → Prop) :=
  (schurLabelsLinearOrder (q := g.questions) (a := g.answers)).toDecidableLT
local instance (g : SchurCodeGame) : DecidableEq g.L :=
  (schurLabelsLinearOrder (q := g.questions) (a := g.answers)).toDecidableEq
local instance (g : SchurCodeGame) : DecidableEq (schurPairIndex g.L) := by
  unfold schurPairIndex
  infer_instance

def labels (g : SchurCodeGame) : List g.L := List.ofFn g.labelEquiv

theorem labels_complete (g : SchurCodeGame) (i : g.L) : i ∈ g.labels :=
  List.mem_ofFn.mpr ⟨g.labelEquiv.symm i,g.labelEquiv.apply_symm_apply i⟩

def meshPairs (g : SchurCodeGame) : List (schurPairIndex g.L) :=
  g.labels.flatMap fun i => g.labels.filterMap fun j =>
    if h : i < j then some ⟨(i,j),h⟩ else none

theorem meshPairs_complete (g : SchurCodeGame) (k : schurPairIndex g.L) : k ∈ g.meshPairs := by
  obtain ⟨⟨i,j⟩,hij⟩ := k
  apply List.mem_flatMap.mpr
  refine ⟨i,g.labels_complete i,List.mem_filterMap.mpr ⟨j,g.labels_complete j,?_⟩⟩
  simp [hij]

def meshCodeList (g : SchurCodeGame) (N : ℕ) : List (SchurMeshCode g.L N) :=
  let z : SchurMeshCoord N := ⟨0,by
    change -(N : ℤ) ≤ 0 ∧ 0 ≤ (N : ℤ)
    omega⟩
  schurAssignments (schurMeshPairList N) (z,z) g.meshPairs

theorem meshCodeList_complete (g : SchurCodeGame) (N : ℕ) (F : SchurMeshCode g.L N) :
    F ∈ g.meshCodeList N := by
  obtain ⟨k,hk,h⟩ := schurAssignments_covers (by exact ⟨⟨0,by change -(N : ℤ) ≤ 0 ∧ 0 ≤ (N : ℤ); omega⟩,⟨0,by change -(N : ℤ) ≤ 0 ∧ 0 ≤ (N : ℤ); omega⟩⟩) g.meshPairs F (fun _ => schurMeshPairList_complete N _)
  have he : k = F := funext fun i => h i (g.meshPairs_complete i)
  exact he ▸ hk

def gridMatrix (g : SchurCodeGame) (N : ℕ) (k : SchurMeshCode g.L N) :
    SchurRatMatrix (1 + (g.questions*g.answers+g.questions*g.answers)) :=
  fun i j => schurRatMesh N k (g.labelEquiv i,g.labelEquiv j)

theorem gridMatrix_realizes (g : SchurCodeGame) (N : ℕ) (k : SchurMeshCode g.L N) :
    ratMatrixRealize (g.gridMatrix N k) =
      (schurMatrix (schurMeshMatrix N k)).submatrix g.labelEquiv g.labelEquiv := by
  ext i j
  exact congrFun (schurRatMesh_realize N k) (g.labelEquiv i,g.labelEquiv j)

theorem gridMatrix_PD (g : SchurCodeGame) (N : ℕ) (k : SchurMeshCode g.L N) :
    schurPDTest _ (g.gridMatrix N k) = true ↔ (schurMatrix (schurMeshMatrix N k)).PosDef := by
  have hHerm : (schurMatrix (schurMeshMatrix N k)).IsHermitian := by
    apply Matrix.IsHermitian.ext
    exact fun i j => schur_mesh_herm N k j i
  have htest := schurPDTest_correct _ (g.gridMatrix N k)
    (g.gridMatrix_realizes N k ▸ hHerm.submatrix g.labelEquiv)
  rw [htest,g.gridMatrix_realizes]
  constructor
  · intro h
    convert h.submatrix g.labelEquiv.symm.injective using 1
    ext i j
    simp
  · exact fun h => h.submatrix g.labelEquiv.injective

def executablePDGrid (g : SchurCodeGame) (n : ℕ) : List (g.L × g.L → ℚ × ℚ) :=
  let N := schurPhysicalGridSize g.L n
  ((g.meshCodeList N).filter fun k => schurPDTest _ (g.gridMatrix N k)).map (schurRatMesh N)

theorem executablePDGrid_iff (g : SchurCodeGame) (n : ℕ) (F : g.L × g.L → ℚ × ℚ) :
    F ∈ g.executablePDGrid n ↔ F ∈ g.PDGrid n := by
  classical
  simp only [executablePDGrid,PDGrid,schurPDGridRat,List.mem_map,List.mem_filter,
    Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,gridMatrix_PD]
  exact ⟨fun ⟨k,⟨_,hp⟩,he⟩ => ⟨k,hp,he⟩,
    fun ⟨k,hp,he⟩ => ⟨k,⟨g.meshCodeList_complete _ _,hp⟩,he⟩⟩

/-- Exact enumeration of the positive-definite oracle inputs, followed by
a single pass of per-input work and finite Gram-feasibility tests. -/
def executableReject (g : SchurCodeGame) (n : ℕ)
    (keep : (g.L × g.L → ℚ × ℚ) → Bool) : Bool :=
  g.boxReject n ((g.executablePDGrid n).filter keep)

theorem executableReject_iff (g : SchurCodeGame) (n : ℕ)
    (keep : (g.L × g.L → ℚ × ℚ) → Bool) :
    g.executableReject n keep = true ↔ Disjoint
      (g.boxCover (g.ratCenters (fun _ F => keep F = true)) n)
      (schurSyncConstraints (fun e => (g.weight e : ℝ)) (3/4 : ℝ)) := by
  apply g.boxReject_iff
  intro F
  simp [ratCenters,executablePDGrid_iff]

open Nat.Partrec (Code)

/-- Exact logical endpoint with fully defined Boolean rejection, now
including mesh enumeration and positive definiteness. -/
theorem no_executable_work_estimate (input : ℕ) (game : Code → SchurCodeGame)
    (hpos : ∀ c, (Code.eval c input).Dom → (game c).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (game c).NonhaltingCase)
    (o : ∀ c, ℕ → ((game c).L × (game c).L → ℚ × ℚ) → ℚ)
    (ho : ∀ c n F, F ∈ (game c).PDGrid n →
      |(o c n F : ℝ) - schurPhysicalInfimum (schurRatRealize F)| ≤ schurCoverTolerance n)
    (hcomp : Computable₂ (fun c n => (game c).executableReject n
      (fun F => decide (o c n F ≤ 1 / ((n : ℚ)+1))))) : False := by
  let keep c n F := decide (o c n F ≤ 1 / ((n : ℚ)+1))
  apply no_uniform_box_list_with_effective_gap input game
    (fun c => (game c).ratCenters (fun n F => o c n F ≤ 1 / ((n : ℚ)+1))) 7 hpos hneg
    (fun c => (game c).workEstimates_ratCover (o c) (ho c))
    (fun c n => ((game c).executablePDGrid n).filter (keep c n)) _ hcomp
  intro c n F
  classical
  simp [ratCenters,keep,executablePDGrid_iff]

theorem no_executable_zero_test (infimum : Bool) (input : ℕ) (game : Code → SchurCodeGame)
    (hpos : ∀ c, (Code.eval c input).Dom → (game c).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (game c).NonhaltingCase)
    (o : ∀ c, ((game c).L × (game c).L → ℚ × ℚ) → Bool)
    (ho : ∀ c n F, F ∈ (game c).PDGrid n → (o c F = true ↔ if infimum then
      schurPhysicalInfimum (schurRatRealize F) = 0 else
      Nonempty (SchurPhysicalBudget (game c).L (schurPhysicalChoi (schurRatRealize F)) 0)))
    (hcomp : Computable₂ (fun c n => (game c).executableReject n (o c))) : False := by
  apply no_uniform_box_list_with_effective_gap input game
    (fun c => (game c).ratCenters (fun _ F => o c F = true)) 3 hpos hneg
    (fun c => (game c).workZero_ratCover infimum (o c) (ho c))
    (fun c n => ((game c).executablePDGrid n).filter (o c)) _ hcomp
  intro c n F
  classical
  simp [ratCenters,executablePDGrid_iff]

#print axioms Vienna46.SchurCodeGame.no_executable_work_estimate
#print axioms Vienna46.SchurCodeGame.no_executable_zero_test
#print axioms Vienna46.SchurCodeGame.executablePDGrid_iff
#print axioms Vienna46.SchurCodeGame.executableReject_iff
end SchurCodeGame
end Vienna46
