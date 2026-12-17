module
public import Vienna46.SchurRawTotalize
public import Vienna46.SchurBudgetReindex

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators

def RationalCorrelation (n : ℕ) (M : SchurRawMatrix) : Prop :=
  0 < n ∧ M.length = n ∧ (∀ r ∈ M, r.length = n) ∧
  (ratMatrixRealize (M.value n)).PosDef ∧ ∀ i : Fin n, M.value n i i = (1,0)

noncomputable def schurInput (n : ℕ) (M : SchurRawMatrix) : Fin n × Fin n → ℂ :=
  fun x => (M.value n x.1 x.2).realize

def RationalWorkProgram (p : RawWorkInput → Part SchurRawRat) : Prop :=
  ∀ (n : ℕ) (M : SchurRawMatrix), RationalCorrelation n M →
    ∀ (ε : SchurRawRat), 0 < ε.value →
      ∃ z ∈ p (n,ε,M), |(z.value : ℝ) - schurPhysicalInfimum (schurInput n M)| ≤ (ε.value : ℝ)

def RationalZeroProgram (infimum : Bool) (p : RawZeroInput → Part Bool) : Prop :=
  ∀ (n : ℕ) (M : SchurRawMatrix), RationalCorrelation n M →
    ∃ z ∈ p (n,M), (z = true ↔
      if infimum then schurPhysicalInfimum (schurInput n M) = 0
      else Nonempty (SchurPhysicalBudget (Fin n) (schurPhysicalChoi (schurInput n M)) 0))

def correlationTest (a : RawZeroInput) : Bool :=
  if 0 < a.1 ∧ a.2.length = a.1 ∧ (∀ r ∈ a.2, r.length = a.1) then a.2.valid a.1 else false

theorem correlationTest_iff (n : ℕ) (M : SchurRawMatrix) :
    correlationTest (n,M) = true ↔ RationalCorrelation n M := by
  simp [correlationTest,RationalCorrelation,SchurRawMatrix.valid_iff,and_assoc]

theorem correlationTest_prim : Primrec correlationTest := by
  have hr : PrimrecRel (fun l : List SchurRawC => fun n : ℕ => l.length = n) :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
  exact Primrec.ite ((Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and
    ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst).and
      (hr.forall_mem_list.comp Primrec.snd Primrec.fst)))
    (SchurRawMatrix.valid_prim.comp Primrec.fst Primrec.snd) (Primrec.const false)

theorem SchurCodeGame.grid_correlation (g : SchurCodeGame) (n : ℕ) (M : SchurRawMatrix)
    (hm : M ∈ SchurRawGame.gridLevel g.questions g.answers n) :
    RationalCorrelation g.labelSize M := by
  refine ⟨by unfold labelSize; omega,?_,?_,(SchurRawMatrix.valid_iff _ _).mp (g.rawGrid_valid n M hm)⟩
  all_goals
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    simp [SchurRawMatrix.fromUpper,SchurRawGame.labelWidth,labelSize]

def workTest (a : RawWorkInput) : Bool :=
  SchurRawRat.zero.lt a.2.1 && correlationTest (a.1,a.2.2)

theorem workTest_prim : Primrec workTest :=
  Primrec.and.comp (SchurRawRat.lt_prim.comp (Primrec.const SchurRawRat.zero)
    (Primrec.fst.comp Primrec.snd))
    (correlationTest_prim.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))

theorem workTest_iff (n : ℕ) (ε : SchurRawRat) (M : SchurRawMatrix) :
    workTest (n,ε,M) = true ↔ 0 < ε.value ∧ RationalCorrelation n M := by
  simp only [workTest,Bool.and_eq_true,SchurRawRat.lt_correct,SchurRawRat.value_zero,correlationTest_iff]

theorem RationalWorkProgram.total {p : RawWorkInput → Part SchurRawRat} (hp : Partrec p)
    (hc : RationalWorkProgram p) :
    ∃ f : RawWorkInput → SchurRawRat, Computable f ∧ RawWorkAccurate f := by
  have ht : ∀ a, workTest a = true → (p a).Dom := by
    rintro ⟨n,ε,M⟩ h
    obtain ⟨he,hM⟩ := (workTest_iff _ _ _).mp h
    obtain ⟨_,⟨hd,_⟩,_⟩ := hc n M hM ε he
    exact hd
  refine ⟨_,totalizeOracle_computable p workTest ht SchurRawRat.zero hp workTest_prim.to_comp,?_⟩
  intro g n M hm
  have he : 0 < (SchurRawGame.toleranceRaw n).value := by
    rw [SchurRawGame.toleranceRaw_value]
    positivity
  have hM := g.grid_correlation n M hm
  obtain ⟨z,hz,ha⟩ := hc _ M hM _ he
  have hv := (workTest_iff _ _ _).mpr ⟨he,hM⟩
  have heq := Part.mem_unique (totalizeOracle_mem p workTest ht SchurRawRat.zero _ hv) hz
  rw [heq]
  rw [← schurInfimum_reindex g.labelEquiv.symm (schurInput g.labelSize M),
      SchurRawGame.toleranceRaw_value] at ha
  push_cast at ha
  exact ha

theorem RationalZeroProgram.total {p : RawZeroInput → Part Bool} {b : Bool} (hp : Partrec p)
    (hc : RationalZeroProgram b p) :
    ∃ f : RawZeroInput → Bool, Computable f ∧ RawZeroAccurate b f := by
  have ht : ∀ a, correlationTest a = true → (p a).Dom := by
    rintro ⟨n,M⟩ h
    obtain ⟨_,⟨hd,_⟩,_⟩ := hc n M ((correlationTest_iff _ _).mp h)
    exact hd
  refine ⟨_,totalizeOracle_computable p correlationTest ht false hp correlationTest_prim.to_comp,?_⟩
  intro g n M hm
  have hM := g.grid_correlation n M hm
  obtain ⟨z,hz,ha⟩ := hc _ M hM
  have hv := (correlationTest_iff _ _).mpr hM
  have heq := Part.mem_unique (totalizeOracle_mem p correlationTest ht false _ hv) hz
  rw [heq]
  rw [← schurInfimum_reindex g.labelEquiv.symm (schurInput g.labelSize M),
      ← schurBudget_reindex_iff g.labelEquiv.symm (schurInput g.labelSize M)] at ha
  exact ha

end Vienna46
