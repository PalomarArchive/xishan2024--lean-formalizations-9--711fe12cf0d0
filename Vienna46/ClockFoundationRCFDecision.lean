module
public import Vienna46.ClockOrderedFieldTheory
public import Vienna46.ClockFoundationLanguage
public import Vienna46.ClockLKCertificate
public import Vienna46.ClockUniformFieldTransfer

@[expose] public section
namespace Vienna46
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder

abbrev ClockFFLSentence := FFL.FirstOrder.Sentence clockFFLLanguage

def clockFFLEqAxioms : List ClockFFLSentence :=
  [Theory.Eq.refl clockFFLLanguage,Theory.Eq.symm clockFFLLanguage,Theory.Eq.trans clockFFLLanguage,
   Theory.Eq.funcExt (.zero : clockFFLLanguage.Func 0),
   Theory.Eq.funcExt (.one : clockFFLLanguage.Func 0),
   Theory.Eq.funcExt (.neg : clockFFLLanguage.Func 1),
   Theory.Eq.funcExt (.add : clockFFLLanguage.Func 2),
   Theory.Eq.funcExt (.mul : clockFFLLanguage.Func 2),
   Theory.Eq.relExt (.eq : clockFFLLanguage.Rel 2),
   Theory.Eq.relExt (.le : clockFFLLanguage.Rel 2)]

theorem clockFFLEqAxioms_iff (a : ClockFFLSentence) :
    a ∈ clockFFLEqAxioms ↔ a ∈ 𝗘𝗤 clockFFLLanguage := by
  constructor
  · simp only [clockFFLEqAxioms,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first | exact Theory.eqAxiom.refl | exact Theory.eqAxiom.symm |
      exact Theory.eqAxiom.trans | exact Theory.eqAxiom.funcExt _ | exact Theory.eqAxiom.relExt _
  · intro h
    cases h with
    | refl => simp [clockFFLEqAxioms]
    | symm => simp [clockFFLEqAxioms]
    | trans => simp [clockFFLEqAxioms]
    | funcExt f => cases f <;> simp [clockFFLEqAxioms]
    | relExt r => cases r <;> simp [clockFFLEqAxioms]

def clockFFLFieldAxiom (n : ℕ) : ClockFFLSentence :=
  clockToFFLFormula id (clockRealFieldAxiom n)

def clockFFLAxiom (n : ℕ) : ClockFFLSentence :=
  if h : n < clockFFLEqAxioms.length then clockFFLEqAxioms[n]
  else clockFFLFieldAxiom (n-clockFFLEqAxioms.length)

def clockFFLTheory : Theory clockFFLLanguage :=
  𝗘𝗤 clockFFLLanguage ∪ Set.range clockFFLFieldAxiom

theorem clockFFLAxiom_mem (n : ℕ) : clockFFLAxiom n ∈ clockFFLTheory := by
  unfold clockFFLAxiom clockFFLTheory
  split
  · exact Or.inl ((clockFFLEqAxioms_iff _).mp (List.getElem_mem _))
  · exact Or.inr ⟨_,rfl⟩

theorem clockFFLAxiom_exhaustive (a : ClockFFLSentence) (ha : a ∈ clockFFLTheory) :
    ∃ n, clockFFLAxiom n = a := by
  rcases ha with ha | ⟨n,rfl⟩
  · obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp ((clockFFLEqAxioms_iff _).mpr ha)
    exact ⟨i,by simpa [clockFFLAxiom,hi] using h⟩
  · exact ⟨clockFFLEqAxioms.length+n,by simp [clockFFLAxiom]⟩

instance : 𝗘𝗤 clockFFLLanguage ⪯ clockFFLTheory :=
  Entailment.Axiomatized.le_of_subset (fun _ h => Or.inl h)

theorem clockFFLSentence_realize (M : Type) [s : Tarski.Structure clockFFLLanguage M]
    [Nonempty M] [Tarski.Structure.Eq clockFFLLanguage M] (a : ClockOrderedSentence) :
    M↓[clockFFLLanguage] ⊧ clockToFFLFormula id a ↔
      @FirstOrder.Language.Sentence.Realize ClockOrderedLanguage M (clockMathlibFromFFL M) a := by
  letI := clockMathlibFromFFL M
  rw [models_iff, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  have hv : (default : Empty → M) = Empty.elim := funext fun z => z.elim
  rw [hv]
  exact clockToFFLFormula_realize id a Fin.elim0

def clockFFLTarget (a : ClockRingFormula 0) : ClockFFLSentence :=
  clockToFFLFormula id (clockOrderedFormula id a)

theorem clockFFLModel_holds (M : Type) [s : Tarski.Structure clockFFLLanguage M] [Nonempty M]
    [Tarski.Structure.Eq clockFFLLanguage M] [M↓[clockFFLLanguage] ⊧* clockFFLTheory]
    (a : ClockRingFormula 0) :
    M↓[clockFFLLanguage] ⊧ clockFFLTarget a ↔ a.HoldsIn (Fin.elim0 : Fin 0 → ℝ) := by
  letI S := clockMathlibFromFFL M
  have h (n : ℕ) : M ⊨ clockRealFieldAxiom n :=
    (clockFFLSentence_realize M _).mp (models_of_mem (show clockFFLFieldAxiom n ∈ clockFFLTheory from Or.inr ⟨n,rfl⟩))
  let hc : ClockModelsCore M := fun a ha =>
    (clockRealFieldAxiom_exists_of_mem_core a ha).elim fun n hn => hn ▸ h n
  letI f := clockFieldFromCore M hc
  letI o := clockOrderFromCore M hc
  letI strict := clockStrictOrderFromCore M hc
  have hclosed : IsRealClosed M := clockIsRealClosedFromAxioms M h
  letI : IsRealClosed M := hclosed
  letI rs := clockFieldLift.reduct M
  letI rc := clockRingCompatibleFromCore M hc
  letI os := (FirstOrder.Language.LHom.sumInr : FirstOrder.Language.order →ᴸ ClockOrderedLanguage).reduct M
  have ho : FirstOrder.Language.order.OrderedStructure M := ⟨(clockOrderedStructureFromCore M hc).relMap_leSymb⟩
  have ord := @clockSumOrder M _ rs os ho
  rw [clockFFLTarget, clockFFLSentence_realize]
  change @FirstOrder.Language.Sentence.Realize ClockOrderedLanguage M S _ ↔ _
  rw [← clockSumOfReducts M]
  exact (@clockOrderedSentence_realize M f.toRing o rc os ord a).trans
    (ClockRingFormula.closed_holdsIn_field_independent M ℝ a)

theorem clockFFLTarget_complete (a : ClockRingFormula 0) :
    Nonempty (Theory.Proof clockFFLTheory (clockFFLTarget a)) ∨
    Nonempty (Theory.Proof clockFFLTheory (∼clockFFLTarget a)) := by
  classical
  by_cases h : a.HoldsIn (Fin.elim0 : Fin 0 → ℝ)
  · exact Or.inl (Theory.Proof.complete_on_eq_models _ fun M _ _ _ _ =>
      (clockFFLModel_holds M a).mpr h)
  · apply Or.inr
    apply Theory.Proof.complete_on_eq_models
    intro M _ _ _ _
    simpa [models_iff] using (show ¬M↓[clockFFLLanguage] ⊧ clockFFLTarget a from
      fun hm => h ((clockFFLModel_holds M a).mp hm))

section RealModel
local instance rcReal : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ
local instance osReal : FirstOrder.Language.order.Structure ℝ := FirstOrder.Language.orderStructure ℝ
local instance hoReal : FirstOrder.Language.order.OrderedStructure ℝ := ⟨fun _ => Iff.rfl⟩
local instance realFFL : Tarski.Structure clockFFLLanguage ℝ := clockFFLFromMathlib ℝ
local instance realFFLEq : Tarski.Structure.Eq clockFFLLanguage ℝ := ⟨fun _ _ => Iff.rfl⟩

private theorem realFFL_roundtrip : clockMathlibFromFFL ℝ =
    (inferInstance : ClockOrderedLanguage.Structure ℝ) := by
  apply FirstOrder.Language.Structure.ext <;> funext n f x <;> cases f with
  | inl f => first | rfl | cases f
  | inr f => cases f <;> rfl

local instance realFFLModel : ℝ↓[clockFFLLanguage] ⊧* clockFFLTheory := by
  apply models_theory_iff.mpr
  intro a ha
  rcases ha with heq | ⟨n,rfl⟩
  · exact models_of_mem heq
  · apply (clockFFLSentence_realize ℝ _).mpr
    rw [realFFL_roundtrip]
    exact clockRealFieldAxiom_of_realClosed ℝ n

theorem clockFFLTarget_sound (a : ClockRingFormula 0)
    (h : Nonempty (Theory.Proof clockFFLTheory (clockFFLTarget a))) :
    a.HoldsIn (Fin.elim0 : Fin 0 → ℝ) :=
  (clockFFLModel_holds ℝ a).mp (consequence_iff.mp (Theory.Proof.sound h) ℝ inferInstance)

theorem clockFFLTarget_neg_sound (a : ClockRingFormula 0)
    (h : Nonempty (Theory.Proof clockFFLTheory (∼clockFFLTarget a))) :
    ¬a.HoldsIn (Fin.elim0 : Fin 0 → ℝ) := by
  have hm := consequence_iff.mp (Theory.Proof.sound h) ℝ (inferInstance : ℝ↓[clockFFLLanguage] ⊧* clockFFLTheory)
  have hn : ¬ℝ↓[clockFFLLanguage] ⊧ clockFFLTarget a := by simpa [models_iff] using hm
  exact fun p => hn ((clockFFLModel_holds ℝ a).mpr p)
end RealModel

theorem clockFFLDovetailTerminates (a : ClockRingFormula 0) :
    ∃ n, clockTheoryCodeAccepts clockFFLAxiom (clockFFLTarget a) n ||
      clockTheoryCodeAccepts clockFFLAxiom (∼clockFFLTarget a) n = true :=
  clockFirstOrderProofDovetail_terminates _ _ clockFFLAxiom_exhaustive _ (clockFFLTarget_complete a)

def clockDecideClosedReal (a : ClockRingFormula 0) : Bool :=
  clockFirstOrderProofDovetail clockFFLAxiom (clockFFLTarget a) (clockFFLDovetailTerminates a)

theorem clockDecideClosedReal_correct (a : ClockRingFormula 0) :
    clockDecideClosedReal a = true ↔ a.HoldsIn (Fin.elim0 : Fin 0 → ℝ) :=
  clockFirstOrderProofDovetail_correct _ _ clockFFLAxiom_mem _ _
    (clockFFLTarget_sound a) (clockFFLTarget_neg_sound a) _

end Vienna46
