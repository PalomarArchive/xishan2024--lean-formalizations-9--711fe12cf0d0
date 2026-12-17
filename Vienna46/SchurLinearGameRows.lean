module
public import Vienna46.SchurSqrtTwoArithmetic

@[expose] public section
namespace Vienna46
open scoped BigOperators

namespace SchurQuad
theorem real_list_sum (xs : List SchurQuad) : xs.sum.real = (xs.map real).sum := by
  induction xs <;> simp_all
end SchurQuad

noncomputable def qComplex (z : SchurQuad × SchurQuad) : ℂ := ⟨z.1.real,z.2.real⟩

def qPairSub (z w : SchurQuad × SchurQuad) : SchurQuad × SchurQuad :=
  (z.1-w.1,z.2-w.2)

def qPairMulStar (z w : SchurQuad × SchurQuad) : SchurQuad × SchurQuad :=
  (z.1*w.1+z.2*w.2,z.1*w.2-z.2*w.1)

@[simp] private theorem qComplex_sub (z w : SchurQuad × SchurQuad) :
    qComplex (qPairSub z w) = qComplex z - qComplex w := by
  apply Complex.ext <;> simp [qComplex,qPairSub]

@[simp] private theorem qComplex_mulStar (z w : SchurQuad × SchurQuad) :
    qComplex (qPairMulStar z w) = star (qComplex z) * qComplex w := by
  apply Complex.ext <;> simp [qComplex,qPairMulStar,Complex.mul_re,Complex.mul_im] <;> ring

def qDelta {I : Type} [DecidableEq I] (i j : I) : SchurQuad :=
  SchurQuad.ofRat (if j = i then 1 else 0)
def qHalf : SchurQuad := SchurQuad.ofRat (1/2)
def qInvSqrtTwo : SchurQuad := ⟨0,1/2⟩

def qPhase {I : Type} [DecidableEq I] (o u v j : I) : SchurQuad × SchurQuad :=
  (qInvSqrtTwo * qDelta o j - qDelta v j, qInvSqrtTwo * qDelta u j)

def qEncoded {I : Type} [DecidableEq I] (o u j : I) : SchurQuad × SchurQuad :=
  (qHalf * (qDelta o j - qDelta u j), 0)

def qSumB {I : Type} [DecidableEq I] (o : I) (u : Fin a → I) (j : I) :
    SchurQuad × SchurQuad :=
  (((List.ofFn fun i => (qEncoded o (u i) j).1).sum) - qDelta o j,0)

private theorem qPhase_correct {I : Type} [DecidableEq I] (o u v j : I) :
    qComplex (qPhase o u v j) = schurGamePhaseCoeff o u v j := by
  have hr : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith [SchurQuad.sqrtTwo_sq]
  have hq : qInvSqrtTwo.real = Real.sqrt 2 / 2 := by
    simp [qInvSqrtTwo,SchurQuad.real]; ring
  apply Complex.ext <;>
    simp [qPhase,qComplex,qDelta,schurGamePhaseCoeff,Pi.single_apply,smul_eq_mul,
      ← Complex.ofReal_inv,hq,hr] <;> split_ifs <;>
    simp [Complex.mul_re,Complex.mul_im] <;> ring

private theorem qEncoded_correct {I : Type} [DecidableEq I] (o u j : I) :
    qComplex (qEncoded o u j) = schurGameEncodedCoeff o u j := by
  apply Complex.ext <;>
    simp [qEncoded,qComplex,qHalf,qDelta,schurGameEncodedCoeff,Pi.single_apply,
      Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> split_ifs <;> simp <;> ring

private theorem qSumB_correct {I : Type} [DecidableEq I] (o : I) (u : Fin a → I) (j : I) :
    qComplex (qSumB o u j) = schurGameSumCoeff o (fun _ : Unit => u) () j := by
  apply Complex.ext
  · have hk (i : Fin a) := congrArg Complex.re (qEncoded_correct o (u i) j)
    simp [qComplex] at hk
    simp [qComplex,qSumB,SchurQuad.real_list_sum,List.map_ofFn,List.sum_ofFn,
      schurGameSumCoeff,Complex.re_sum,qDelta,Pi.single_apply,hk]
    split_ifs <;> simp
  · have hi (i : Fin a) := congrArg Complex.im (qEncoded_correct o (u i) j)
    simp [qComplex,qEncoded] at hi
    simp [qComplex,qSumB,schurGameSumCoeff,Complex.im_sum,Pi.single_apply,← hi]
    split_ifs <;> simp

/-- Real-linear coordinate system for the complex correlation matrix. -/
abbrev SchurLinCoord (I : Type) := Bool × (I × I)

def qGramCoeff {I : Type} (p q : I → SchurQuad × SchurQuad) (j : SchurLinCoord I) :
    SchurQuad :=
  let v := qPairMulStar (p j.2.1) (q j.2.2)
  if j.1 then -v.2 else v.1

noncomputable def complexOfCoords {I : Type} (z : SchurLinCoord I → ℝ)
    (ij : I × I) : ℂ := ⟨z (false,ij), z (true,ij)⟩

private theorem qGramCoeff_correct {I : Type} [Fintype I]
    (p q : I → SchurQuad × SchurQuad) (z : SchurLinCoord I → ℝ) :
    (∑ j, (qGramCoeff p q j).real * z j) =
      (schurGameGramPair (complexOfCoords z) (fun i => qComplex (p i)) (fun i => qComplex (q i))).re := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, qGramCoeff, Bool.false_eq_true, ↓reduceIte, SchurQuad.real_neg,
    schurGameGramPair, Complex.re_sum, qComplex, complexOfCoords,
    Complex.mul_re]
  rw [← Finset.sum_add_distrib,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [qPairMulStar,Complex.mul_re,Complex.mul_im,Complex.star_def]
  ring

abbrev SchurFinLabels (q a : ℕ) := SchurSynchronousLabels (Fin q) (Fin a)

def qStageSum (x : Fin q) : SchurFinLabels q a → SchurQuad × SchurQuad :=
  qSumB (schurSyncOrigin (Fin q) (Fin a)) (schurSyncU x)

def qStagePhase (x : Fin q) (i : Fin a) :
    SchurFinLabels q a → SchurQuad × SchurQuad :=
  qPhase (schurSyncOrigin (Fin q) (Fin a)) (schurSyncU x i) (schurSyncV x i)

def qStageProj (x : Fin q) (i : Fin a) :
    SchurFinLabels q a → SchurQuad × SchurQuad :=
  qEncoded (schurSyncOrigin (Fin q) (Fin a)) (schurSyncU x i)

def qScoreCoeff (w : (Fin q × Fin a) × (Fin q × Fin a) → ℚ)
    (j : SchurLinCoord (SchurFinLabels q a)) : SchurQuad :=
  (List.ofFn fun x : Fin q =>
    (List.ofFn fun i : Fin a =>
      (List.ofFn fun y : Fin q =>
        (List.ofFn fun k : Fin a =>
          SchurQuad.ofRat (w ((x,i),(y,k))) * qGramCoeff (qStageProj x i) (qStageProj y k) j).sum).sum).sum).sum

private theorem qScoreCoeff_correct (w : (Fin q × Fin a) × (Fin q × Fin a) → ℚ)
    (z : SchurLinCoord (SchurFinLabels q a) → ℝ) :
    (∑ j, (qScoreCoeff w j).real * z j) =
      schurGameGramScore (schurSyncOrigin (Fin q) (Fin a)) schurSyncU
        (fun e => (w e : ℝ)) (complexOfCoords z) := by
  simp only [qScoreCoeff,SchurQuad.real_list_sum,List.map_ofFn,List.sum_ofFn,
    SchurQuad.real_mul,SchurQuad.real_rat,Finset.sum_mul,Function.comp_apply]
  conv_rhs => simp only [schurGameGramScore,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y hy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k hk
  simp only [mul_assoc,← Finset.mul_sum,qGramCoeff_correct,qStageProj,qEncoded_correct]

def qEqRows (f : Fin N → SchurQuad) : List (SchurLinRow SchurQuad N) :=
  [⟨0,f⟩,⟨0,fun i => -f i⟩]

private theorem qEqRows_iff (f : Fin N → SchurQuad) (z : Fin N → ℝ) :
    SchurLinRow.Satisfies ((qEqRows f).map SchurLinRow.realify) z ↔
      (∑ i, (f i).real * z i) = 0 := by
  simp [SchurLinRow.Satisfies,qEqRows,SchurLinRow.realify,SchurLinRow.value,
    neg_mul,Finset.sum_neg_distrib]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => by simp [h]⟩

def schurGameLinearRows (e : Fin N ≃ SchurLinCoord (SchurFinLabels q a))
    (w : (Fin q × Fin a) × (Fin q × Fin a) → ℚ) (t : ℚ) :
    List (SchurLinRow SchurQuad N) :=
  ((List.finRange q).flatMap fun x => (List.finRange a).flatMap fun i =>
    qEqRows (fun j => qGramCoeff (qStagePhase x i) (qStagePhase x i) (e j))) ++
  ((List.finRange q).flatMap fun x =>
    qEqRows (fun j => qGramCoeff (qStageSum x) (qStageSum x) (e j))) ++
  [⟨SchurQuad.ofRat (-t),fun j => qScoreCoeff w (e j)⟩]

private theorem list_satisfies_append (l m : List (SchurLinRow ℝ N)) (z : Fin N → ℝ) :
    SchurLinRow.Satisfies (l ++ m) z ↔
      SchurLinRow.Satisfies l z ∧ SchurLinRow.Satisfies m z := by
  simp only [SchurLinRow.Satisfies,List.mem_append,or_imp,forall_and]

private theorem list_satisfies_flatMap {A : Type*} (l : List A) (f : A → List (SchurLinRow ℝ N))
    (z : Fin N → ℝ) :
    SchurLinRow.Satisfies (l.flatMap f) z ↔ ∀ i ∈ l, SchurLinRow.Satisfies (f i) z := by
  constructor
  · intro h i hi r hr
    exact h r (List.mem_flatMap.mpr ⟨i,hi,hr⟩)
  · intro h r hr
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hr
    exact h i hi r hr

theorem schurGameLinearRows_correct (e : Fin N ≃ SchurLinCoord (SchurFinLabels q a))
    (w : (Fin q × Fin a) × (Fin q × Fin a) → ℚ) (t : ℚ) (z : Fin N → ℝ) :
    SchurLinRow.Satisfies ((schurGameLinearRows e w t).map SchurLinRow.realify) z ↔
      complexOfCoords (z ∘ e.symm) ∈ schurSyncConstraints (fun j => (w j : ℝ)) (t : ℝ) := by
  have hphase x i :
      ((fun j => qComplex (qStagePhase x i j))) =
        schurGamePhaseCoeff (schurSyncOrigin (Fin q) (Fin a)) (schurSyncU x i) (schurSyncV x i) := by
    funext j
    exact qPhase_correct _ _ _ _
  have hsum x : (fun j => qComplex (qStageSum x j)) =
      schurGameSumCoeff (schurSyncOrigin (Fin q) (Fin a)) schurSyncU x := by
    funext j
    exact qSumB_correct _ _ _
  have hf (f : SchurLinCoord (SchurFinLabels q a) → SchurQuad) :
      (∑ i, (f (e i)).real * z i) = ∑ i, (f i).real * (z ∘ e.symm) i := by
    simpa [Function.comp_def] using e.sum_comp (fun i => (f i).real * (z ∘ e.symm) i)
  simp only [schurGameLinearRows,List.map_append,list_satisfies_append,List.map_flatMap,
    list_satisfies_flatMap,List.mem_finRange,forall_true_left,qEqRows_iff,hf,qGramCoeff_correct,
    hphase,hsum,List.map_cons,List.map_nil]
  simp only [schurSyncConstraints, Set.mem_inter_iff,Set.mem_iInter, Set.mem_ofPred_eq]
  rw [and_assoc]
  congr 1
  congr 1
  simp only [SchurLinRow.Satisfies,List.mem_singleton,forall_eq,SchurLinRow.realify,
    SchurLinRow.value,SchurQuad.real_rat,Rat.cast_neg,hf,qScoreCoeff_correct]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁,h₂,by linarith⟩

#print axioms schurGameLinearRows_correct
#print axioms qGramCoeff_correct
end Vienna46
