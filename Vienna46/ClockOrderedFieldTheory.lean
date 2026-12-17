module
public import Vienna46.ClockRealClosedModel
public import Mathlib.ModelTheory.Algebra.Field.Basic

@[expose] public section
namespace Vienna46
open FirstOrder FirstOrder.Language
open scoped Matrix

abbrev ClockOrderedSentence := ClockOrderedLanguage.Sentence

def clockFieldNames : List Field.FieldAxiom :=
  [.addAssoc,.zeroAdd,.negAddCancel,.mulAssoc,.mulComm,.oneMul,.existsInv,.leftDistrib,.existsPairNE]

theorem clockFieldNames_complete (a : Field.FieldAxiom) : a ∈ clockFieldNames := by
  cases a <;> simp only [clockFieldNames,List.mem_cons,List.not_mem_nil,or_false,eq_self,true_or,or_true]

def clockFieldLift : Language.ring →ᴸ ClockOrderedLanguage := LHom.sumInl

def clockOrderAxiomList : List ClockOrderedSentence :=
  [leSymb.reflexive,leSymb.transitive,leSymb.antisymmetric,leSymb.total]

theorem clockOrderAxiomList_iff (a : ClockOrderedSentence) :
    a ∈ clockOrderAxiomList ↔ a ∈ ClockOrderedLanguage.linearOrderTheory := by
  simp only [clockOrderAxiomList,List.mem_cons,List.not_mem_nil,or_false,
    linearOrderTheory,partialOrderTheory,preorderTheory,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

def clockOrderVar {n : ℕ} (i : Fin n) : ClockOrderedTerm n := .var (.inr i)

def clockOrderPositive {n : ℕ} (t : ClockOrderedTerm n) : ClockOrderedFormula n :=
  (clockOrderedLe t clockOrderedZero).not

def clockZeroLeOneAxiom : ClockOrderedSentence := clockOrderedLe clockOrderedZero clockOrderedOne

def clockAddOrderAxiom : ClockOrderedSentence :=
  let x : ClockOrderedTerm 3 := clockOrderVar 0
  let y : ClockOrderedTerm 3 := clockOrderVar 1
  let z : ClockOrderedTerm 3 := clockOrderVar 2
  .all (.all (.all (.imp (clockOrderedLe x y)
    (clockOrderedLe (clockOrderedAdd x z) (clockOrderedAdd y z)))))

def clockMulOrderAxiom : ClockOrderedSentence :=
  let x : ClockOrderedTerm 2 := clockOrderVar 0
  let y : ClockOrderedTerm 2 := clockOrderVar 1
  .all (.all (.imp ((clockOrderPositive x) ⊓ (clockOrderPositive y))
    (clockOrderPositive (clockOrderedMul x y))))

def clockOrderedCore : List ClockOrderedSentence :=
  clockFieldNames.map (clockFieldLift.onSentence ∘ Field.FieldAxiom.toSentence) ++
    clockOrderAxiomList ++ [clockZeroLeOneAxiom,clockAddOrderAxiom,clockMulOrderAxiom]

def clockRealFieldAxiom (n : ℕ) : ClockOrderedSentence :=
  if h : n < clockOrderedCore.length then clockOrderedCore[n]
  else clockOrderedFormula id (clockRealClosureScheme (n-clockOrderedCore.length))

theorem clockRealFieldAxiom_exists_of_mem_core (a : ClockOrderedSentence) (ha : a ∈ clockOrderedCore) :
    ∃ n, clockRealFieldAxiom n = a := by
  obtain ⟨n,hn,h⟩ := List.mem_iff_getElem.mp ha
  exact ⟨n,by simpa [clockRealFieldAxiom,hn] using h⟩

theorem clockRealFieldAxiom_at_closure (n : ℕ) :
    clockRealFieldAxiom (clockOrderedCore.length+n) = clockOrderedFormula id (clockRealClosureScheme n) := by
  simp [clockRealFieldAxiom]

section BuildModel
variable (M : Type) [ClockOrderedLanguage.Structure M]

abbrev ClockModelsCore (M : Type) [ClockOrderedLanguage.Structure M] :=
  ∀ a ∈ clockOrderedCore, M ⊨ a

theorem clockModelsCore_field (h : ClockModelsCore M) :
    M ⊨ clockFieldLift.onTheory Theory.field := by
  refine ⟨?_⟩
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  apply h
  simp only [clockOrderedCore,List.mem_append,List.mem_map]
  exact Or.inl (Or.inl ⟨a,clockFieldNames_complete a,rfl⟩)

theorem clockModelsCore_order (h : ClockModelsCore M) :
    M ⊨ ClockOrderedLanguage.linearOrderTheory := by
  refine ⟨?_⟩
  intro a ha
  apply h a
  simp only [clockOrderedCore,List.mem_append]
  exact Or.inl (Or.inr ((clockOrderAxiomList_iff _).mpr ha))

@[instance_reducible]
noncomputable def clockFieldFromCore (h : ClockModelsCore M) : Field M := by
  letI := clockFieldLift.reduct M
  letI : M ⊨ Theory.field := (clockFieldLift.onTheory_model Theory.field).mp (clockModelsCore_field M h)
  exact Field.fieldOfModelField M

@[instance_reducible]
noncomputable def clockOrderFromCore (h : ClockModelsCore M) : LinearOrder M := by
  classical
  letI := clockModelsCore_order M h
  letI : DecidableRel (fun (a b : M) => Structure.RelMap (leSymb : ClockOrderedLanguage.Relations 2) ![a,b]) :=
    Classical.decRel _
  exact ClockOrderedLanguage.linearOrderOfModels M

@[instance_reducible]
noncomputable def clockRingCompatibleFromCore (h : ClockModelsCore M) :
    letI := clockFieldLift.reduct M
    letI := clockFieldFromCore M h
    Ring.CompatibleRing M := by
  letI := clockFieldLift.reduct M
  letI : M ⊨ Theory.field := (clockFieldLift.onTheory_model Theory.field).mp (clockModelsCore_field M h)
  letI := Field.fieldOfModelField M
  exact Field.compatibleRingOfModelField M

@[instance_reducible]
def clockOrderedStructureFromCore (h : ClockModelsCore M) :
    letI := clockOrderFromCore M h
    ClockOrderedLanguage.OrderedStructure M := by
  change @OrderedStructure ClockOrderedLanguage M _ (ClockOrderedLanguage.leOfStructure M) _
  infer_instance

end BuildModel

section Compatibility
variable {M : Type} [Field M] [LinearOrder M] [Ring.CompatibleRing M]
variable [Language.order.Structure M] [ClockOrderedLanguage.OrderedStructure M]

theorem clockOrderVar_realize (n : ℕ) (i : Fin n) (v : Fin n → M) :
    (clockOrderVar i).realize (Sum.elim Empty.elim v) = v i := rfl

theorem clockZeroLeOneAxiom_realize : (M ⊨ clockZeroLeOneAxiom) ↔ (0 : M) ≤ 1 := by
  simp [clockZeroLeOneAxiom,clockOrderedLe,clockOrderedZero,clockOrderedOne,Sentence.Realize,
    Formula.Realize,BoundedFormula.Realize,Term.realize]

theorem clockAddOrderAxiom_realize :
    (M ⊨ clockAddOrderAxiom) ↔ ∀ a b : M, a≤b → ∀ c : M, a+c≤b+c := by
  simp only [clockAddOrderAxiom,Sentence.Realize,Formula.Realize,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,clockOrderedLe,BoundedFormula.Realize,relMap_leSymb,
    Matrix.cons_val_zero,Matrix.cons_val_one,clockOrderedAdd,Term.realize,
    funMap_sumInl,Ring.CompatibleRing.funMap_add,clockOrderVar,Sum.elim_inr,
    Fin.snoc,Fin.succAboveCases,Fin.cases]
  constructor <;> intro h a b c d <;> first | exact h a b c d | exact h a b d c

theorem clockMulOrderAxiom_realize :
    (M ⊨ clockMulOrderAxiom) ↔ ∀ a b : M, 0<a → 0<b → 0<a*b := by
  simp [clockMulOrderAxiom,clockOrderPositive,Sentence.Realize,Formula.Realize,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,clockOrderedLe,BoundedFormula.Realize,
    clockOrderedZero,clockOrderedMul,Term.realize,clockOrderVar, Fin.snoc, and_imp]

end Compatibility

theorem clockSumOfReducts (M : Type) [S : ClockOrderedLanguage.Structure M] :
    @Language.sumStructure Language.ring Language.order M
      (clockFieldLift.reduct M) ((LHom.sumInr : Language.order →ᴸ ClockOrderedLanguage).reduct M) = S := by
  apply Language.Structure.ext <;> funext n f x <;> cases f <;> rfl

theorem clockSumOrder {M : Type} [LE M] [rs : Language.ring.Structure M]
    [os : Language.order.Structure M] [ho : Language.order.OrderedStructure M] :
    @OrderedStructure ClockOrderedLanguage M _ _ (Language.sumStructure _ _ M) := by
  constructor
  intro v
  exact ho.relMap_leSymb v

noncomputable def clockStrictOrderFromCore (M : Type) [S : ClockOrderedLanguage.Structure M]
    (h : ClockModelsCore M) :
    letI := clockFieldFromCore M h
    letI := clockOrderFromCore M h
    IsStrictOrderedRing M := by
  letI f := clockFieldFromCore M h
  letI o := clockOrderFromCore M h
  letI rs := clockFieldLift.reduct M
  letI rc := clockRingCompatibleFromCore M h
  letI os := (LHom.sumInr : Language.order →ᴸ ClockOrderedLanguage).reduct M
  have ho : Language.order.OrderedStructure M := ⟨(clockOrderedStructureFromCore M h).relMap_leSymb⟩
  letI ord : @OrderedStructure ClockOrderedLanguage M _ _ (@Language.sumStructure _ _ M rs os) :=
    @clockSumOrder M _ rs os ho
  have hm (a : ClockOrderedSentence) (ha : a ∈ clockOrderedCore) :
      @Sentence.Realize ClockOrderedLanguage M (@Language.sumStructure _ _ M rs os) a := by
    rw [clockSumOfReducts M]
    exact h a ha
  letI : ZeroLEOneClass M := ⟨(@clockZeroLeOneAxiom_realize M f o rc os ord).mp
    (hm _ (by simp [clockOrderedCore]))⟩
  have hadd := (@clockAddOrderAxiom_realize M f o rc os ord).mp
    (hm _ (by simp [clockOrderedCore]))
  letI : IsOrderedAddMonoid M := ⟨hadd,fun a b hab c => by simpa [add_comm] using hadd a b hab c⟩
  exact IsStrictOrderedRing.of_mul_pos
    ((@clockMulOrderAxiom_realize M f o rc os ord).mp
      (hm _ (by simp [clockOrderedCore])))

theorem clockIsRealClosedFromAxioms (M : Type) [S : ClockOrderedLanguage.Structure M]
    (h : ∀ n, M ⊨ clockRealFieldAxiom n) :
    let hcore : ClockModelsCore M := fun a ha =>
      (clockRealFieldAxiom_exists_of_mem_core a ha).elim fun n hn => hn ▸ h n
    letI := clockFieldFromCore M hcore
    letI := clockOrderFromCore M hcore
    letI := clockStrictOrderFromCore M hcore
    IsRealClosed M := by
  dsimp only
  let hc : ClockModelsCore M := fun a ha =>
    (clockRealFieldAxiom_exists_of_mem_core a ha).elim fun n hn => hn ▸ h n
  letI f := clockFieldFromCore M hc
  letI o := clockOrderFromCore M hc
  letI := clockStrictOrderFromCore M hc
  letI rs := clockFieldLift.reduct M
  letI rc := clockRingCompatibleFromCore M hc
  letI os := (LHom.sumInr : Language.order →ᴸ ClockOrderedLanguage).reduct M
  have ho : Language.order.OrderedStructure M := ⟨(clockOrderedStructureFromCore M hc).relMap_leSymb⟩
  have ord := @clockSumOrder M _ rs os ho
  apply clockRealClosureScheme_iff_isRealClosed.mp
  intro n
  apply (@clockOrderedSentence_realize M f.toRing o rc os ord _).mp
  rw [clockSumOfReducts M, ← clockRealFieldAxiom_at_closure]
  exact h _

section ModelSound
variable (M : Type) [Field M] [LinearOrder M] [IsStrictOrderedRing M]
variable [rc : Ring.CompatibleRing M] [os : Language.order.Structure M] [ho : Language.order.OrderedStructure M]

local instance : ClockOrderedLanguage.OrderedStructure M := clockSumOrder

theorem clockModelsCore_of_field : ClockModelsCore M := by
  intro a
  simp only [clockOrderedCore,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
  rintro ((⟨f,_,rfl⟩ | horder) | (rfl|rfl|rfl))
  · exact (LHom.realize_onSentence M (LHom.sumInl : Language.ring →ᴸ ClockOrderedLanguage) f.toSentence).mpr
      (Theory.field.realize_sentence_of_mem ⟨f,rfl⟩)
  · exact ClockOrderedLanguage.linearOrderTheory.realize_sentence_of_mem ((clockOrderAxiomList_iff _).mp horder)
  · exact clockZeroLeOneAxiom_realize.mpr zero_le_one
  · exact clockAddOrderAxiom_realize.mpr fun a b hab c => by simpa [add_comm] using add_le_add_left hab c
  · exact clockMulOrderAxiom_realize.mpr fun a b ha hb => mul_pos ha hb

theorem clockRealFieldAxiom_of_realClosed [IsRealClosed M] (n : ℕ) :
    M ⊨ clockRealFieldAxiom n := by
  unfold clockRealFieldAxiom
  split
  · exact clockModelsCore_of_field M _ (List.getElem_mem _)
  · exact (clockOrderedSentence_realize _).mpr
      ((clockRealClosureScheme_iff_isRealClosed.mpr (inferInstance : IsRealClosed M)) _)

end ModelSound

end Vienna46
