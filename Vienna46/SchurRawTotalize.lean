module
public import Vienna46.SchurNoClockUndecidability
public import Vienna46.SchurRawChannelValidity

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

namespace SchurRawC

def equals (a b : SchurRawC) : Bool := a.1.eq b.1 && a.2.eq b.2

theorem equals_correct (a b : SchurRawC) : a.equals b = true ↔ a.value = b.value := by
  rw [equals,Bool.and_eq_true,SchurRawRat.eq_correct,SchurRawRat.eq_correct]
  exact ⟨fun h => Prod.ext h.1 h.2,
    fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem equals_prim : Primrec₂ equals :=
  Primrec.and.comp
    (SchurRawRat.eq_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (SchurRawRat.eq_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

end SchurRawC
namespace SchurRawMatrix

def valid (m : ℕ) (M : SchurRawMatrix) : Bool :=
  let L := List.range m
  (L.all fun i => (M.entry i i).equals SchurRawC.one) &&
  (L.all fun i => L.all fun j => (M.entry i j).equals (M.entry j i).conj) &&
  M.posDef m

theorem valid_iff (m : ℕ) (M : SchurRawMatrix) :
    M.valid m = true ↔
      (ratMatrixRealize (M.value m)).PosDef ∧ (∀ i : Fin m, M.value m i i = (1,0)) := by
  have hdiag : (∀ i ∈ List.range m, (M.entry i i).equals SchurRawC.one = true) ↔
      ∀ i : Fin m, M.value m i i = (1,0) := by
    simp only [SchurRawC.equals_correct,List.mem_range]
    have ht : SchurRawC.one.value = (1,0) := by simp [SchurRawC.one,SchurRawC.value]; rfl
    rw [ht]
    exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  have hherm : (∀ i ∈ List.range m, ∀ j ∈ List.range m,
      (M.entry i j).equals (M.entry j i).conj = true) ↔
      (ratMatrixRealize (M.value m)).IsHermitian := by
    constructor
    · intro h
      apply Matrix.IsHermitian.ext
      intro i j
      have he := (SchurRawC.equals_correct _ _).mp (h i.val (List.mem_range.mpr i.isLt)
        j.val (List.mem_range.mpr j.isLt))
      simpa [ratMatrixRealize,value,SchurRawRat.value_negated] using
        (congrArg SchurRatComplex.realize he).symm
    · intro h i hi j hj
      have he := h.apply ⟨i,List.mem_range.mp hi⟩ ⟨j,List.mem_range.mp hj⟩
      apply (SchurRawC.equals_correct _ _).mpr
      have hR := congrArg Complex.re he
      have hI := congrArg Complex.im he
      apply Prod.ext
      · have hRt : ((M.entry i j).1.value : ℝ) = ((M.entry j i).1.value : ℝ) := hR.symm
        exact Rat.cast_injective hRt
      · have hIt : ((M.entry i j).2.value : ℝ) = -((M.entry j i).2.value : ℝ) := hI.symm
        have hI' : (M.entry i j).2.value = -((M.entry j i).2.value) := by exact_mod_cast hIt
        simpa [SchurRawC.value,SchurRawC.conj] using hI' 
  simp only [valid,Bool.and_eq_true,List.all_eq_true,hdiag,hherm,posDef_reflect]
  constructor
  · rintro ⟨⟨hd,hh⟩,ht⟩
    exact ⟨(schurPDTest_correct m (M.value m) hh).mp ht,hd⟩
  · rintro ⟨ht,hd⟩
    exact ⟨⟨hd,ht.isHermitian⟩,(schurPDTest_correct m (M.value m) ht.isHermitian).mpr ht⟩

theorem valid_prim : Primrec₂ valid := by
  let P := ℕ × SchurRawMatrix
  have hR : Primrec (fun p : P => List.range p.1) := Primrec.list_range.comp Primrec.fst
  have hdiagEntry : Primrec (fun p : P × ℕ => p.1.2.entry p.2 p.2) :=
    entry_prim.comp ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair Primrec.snd))
  have hD : Primrec₂ (fun p : P => fun i : ℕ => (p.2.entry i i).equals SchurRawC.one) :=
    (SchurRawC.equals_prim.comp hdiagEntry (Primrec.const _)).to₂
  have hd : Primrec (fun p : P => (List.range p.1).all fun i => (p.2.entry i i).equals
      SchurRawC.one) :=
    (primrec_all_flags.comp (Primrec.list_map hR hD)).of_eq (fun _ => by simp)
  let T := (P × ℕ) × ℕ
  have hM : Primrec (fun p : T => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun p : T => p.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun p : T => p.2) := Primrec.snd
  have hr : Primrec₂ (fun p : P × ℕ => fun j : ℕ =>
      (p.1.2.entry p.2 j).equals (p.1.2.entry j p.2).conj) :=
    (SchurRawC.equals_prim.comp (entry_prim.comp (hM.pair (hi.pair hj)))
      (SchurRawC.conj_prim.comp (entry_prim.comp (hM.pair (hj.pair hi))))).to₂
  have hₛ : Primrec (fun p : P × ℕ =>
      (List.range p.1.1).all fun j => (p.1.2.entry p.2 j).equals (p.1.2.entry j p.2).conj) :=
    (primrec_all_flags.comp (Primrec.list_map (hR.comp Primrec.fst) hr)).of_eq
      (fun _ => by simp)
  have hs : Primrec₂ (fun p : P => fun i : ℕ =>
      (List.range p.1).all fun j => (p.2.entry i j).equals (p.2.entry j i).conj) := hₛ.to₂
  have hh : Primrec (fun p : P => (List.range p.1).all fun i =>
      (List.range p.1).all fun j => (p.2.entry i j).equals (p.2.entry j i).conj) :=
    (primrec_all_flags.comp (Primrec.list_map hR hs)).of_eq (fun _ => by simp)
  exact Primrec.and.comp (Primrec.and.comp hd hh) (posDef_prim.comp Primrec.fst Primrec.snd)

end SchurRawMatrix

noncomputable def totalizeOracle {A B : Type} (p : A →. B) (v : A → Bool)
    (h : ∀ a, v a = true → (p a).Dom) (d : B) (a : A) : B :=
  if h' : v a = true then (p a).get (h a h') else d

theorem totalizeOracle_computable {A B : Type} [Primcodable A] [Primcodable B]
    (p : A →. B) (v : A → Bool) (h : ∀ a, v a = true → (p a).Dom) (d : B)
    (hp : Partrec p) (hv : Computable v) :
    Computable (totalizeOracle p v h d) := by
  apply (Partrec.cond hv hp (Computable.const d).partrec).of_eq
  intro a
  unfold totalizeOracle
  by_cases ha : v a = true
  · simp [ha,Part.some_get]
  · simp [ha,Bool.eq_false_iff.mpr ha]

theorem totalizeOracle_mem {A B : Type} (p : A →. B) (v : A → Bool)
    (h : ∀ a, v a = true → (p a).Dom) (d : B) (a : A) (ha : v a = true) :
    totalizeOracle p v h d a ∈ p a := by
  simp only [totalizeOracle,dif_pos ha]
  exact (Part.get_eq_iff_mem _).mp rfl

theorem SchurCodeGame.rawGrid_valid (g : SchurCodeGame) (n : ℕ) (M : SchurRawMatrix)
    (hm : M ∈ SchurRawGame.gridLevel g.questions g.answers n) :
    M.valid g.labelSize = true := by
  have hp := g.rawGrid_channel_valid n M hm
  simp only at hp
  obtain ⟨hP,hdiag,_⟩ := hp
  apply (SchurRawMatrix.valid_iff g.labelSize M).mpr
  constructor
  · convert hP.submatrix g.labelEquiv.injective using 1
    ext i j
    change (M.value g.labelSize i j).realize =
      schurRatRealize (g.reflectRawMatrix M) (g.labelEquiv i,g.labelEquiv j)
    simp [schurRatRealize,SchurCodeGame.reflectRawMatrix,SchurRatComplex.realize]
  · intro i
    have h := hdiag (g.labelEquiv i)
    simp only [schurRatRealize,SchurCodeGame.reflectRawMatrix,Equiv.symm_apply_apply] at h
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    apply Prod.ext
    · change ((M.value g.labelSize i i).1 : ℝ) = 1 at h₁
      change (M.value g.labelSize i i).1 = 1
      exact_mod_cast h₁
    · change ((M.value g.labelSize i i).2 : ℝ) = 0 at h₂
      change (M.value g.labelSize i i).2 = 0
      exact_mod_cast h₂

def workInputValid (p : RawWorkInput) : Bool :=
  SchurRawRat.zero.lt p.2.1 && p.2.2.valid p.1

theorem workInputValid_prim : Primrec workInputValid :=
  Primrec.and.comp (SchurRawRat.lt_prim.comp (Primrec.const (SchurRawRat.zero))
    (Primrec.fst.comp Primrec.snd))
    (SchurRawMatrix.valid_prim.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem SchurCodeGame.rawWorkInputValid (g : SchurCodeGame) (n : ℕ) (M : SchurRawMatrix)
    (hm : M ∈ SchurRawGame.gridLevel g.questions g.answers n) :
    workInputValid (g.labelSize,SchurRawGame.toleranceRaw n,M) = true := by
  rw [workInputValid,Bool.and_eq_true,SchurRawRat.lt_correct,SchurRawRat.value_zero,
    SchurRawGame.toleranceRaw_value]
  exact ⟨by positivity,g.rawGrid_valid n M hm⟩

/-- Contract for a partial algorithm: correctness is demanded only for
answers on the relevant rational grid queries. -/
def RawWorkPartialAccurate (p : RawWorkInput →. SchurRawRat) : Prop :=
  ∀ (g : SchurCodeGame) n M, M ∈ SchurRawGame.gridLevel g.questions g.answers n →
    ∀ z ∈ p (g.labelSize,SchurRawGame.toleranceRaw n,M),
    |(z.value : ℝ) - schurPhysicalInfimum (schurRatRealize (g.reflectRawMatrix M))| ≤
      schurCoverTolerance n

def RawZeroPartialAccurate (infimum : Bool) (p : RawZeroInput →. Bool) : Prop :=
  ∀ (g : SchurCodeGame) n M, M ∈ SchurRawGame.gridLevel g.questions g.answers n →
    ∀ z ∈ p (g.labelSize,M), (z = true ↔ if infimum then
      schurPhysicalInfimum (schurRatRealize (g.reflectRawMatrix M)) = 0 else
      Nonempty (SchurPhysicalBudget g.L (schurPhysicalChoi
        (schurRatRealize (g.reflectRawMatrix M))) 0))

namespace SchurEffectiveGameSource
open Nat.Partrec (Code)
variable {D : Type} [Primcodable D]

/-- An approximation procedure cannot evade the contradiction by diverging
off the promised rational correlation input domain. -/
theorem no_partial_work_estimate (E : SchurEffectiveGameSource D)
    (input : ℕ) (code : Code → D) (he : Computable code)
    (hpos : ∀ c, (Code.eval c input).Dom → (E.game (code c)).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (E.game (code c)).NonhaltingCase)
    (p : RawWorkInput →. SchurRawRat) (hp : Partrec p)
    (ht : ∀ a, workInputValid a = true → (p a).Dom)
    (ha : RawWorkPartialAccurate p) : False := by
  let f := totalizeOracle p workInputValid ht SchurRawRat.zero
  have hfc := totalizeOracle_computable p workInputValid ht SchurRawRat.zero hp workInputValid_prim.to_comp
  apply E.no_raw_work_estimate input code he hpos hneg f hfc
  intro g n M h
  exact ha g n M h _ (totalizeOracle_mem p workInputValid ht _ _ (g.rawWorkInputValid n M h))

theorem no_partial_zero_test (infimum : Bool) (E : SchurEffectiveGameSource D)
    (input : ℕ) (code : Code → D) (he : Computable code)
    (hpos : ∀ c, (Code.eval c input).Dom → (E.game (code c)).HaltingCase)
    (hneg : ∀ c, ¬ (Code.eval c input).Dom → (E.game (code c)).NonhaltingCase)
    (p : RawZeroInput →. Bool) (hp : Partrec p)
    (ht : ∀ a, a.2.valid a.1 = true → (p a).Dom)
    (ha : RawZeroPartialAccurate infimum p) : False := by
  let v : RawZeroInput → Bool := fun a => a.2.valid a.1
  let f := totalizeOracle p v ht false
  have hv : Computable v :=
    (SchurRawMatrix.valid_prim.comp Primrec.fst Primrec.snd).to_comp
  have hfc := totalizeOracle_computable p v ht false hp hv
  apply E.no_raw_zero_test infimum input code he hpos hneg f hfc
  intro g n M h
  exact ha g n M h _ (totalizeOracle_mem p v ht _ _ (g.rawGrid_valid n M h))

#print axioms Vienna46.SchurEffectiveGameSource.no_partial_work_estimate
#print axioms Vienna46.SchurEffectiveGameSource.no_partial_zero_test
end SchurEffectiveGameSource
#print axioms Vienna46.SchurRawMatrix.valid_prim
#print axioms Vienna46.totalizeOracle_computable
end Vienna46
