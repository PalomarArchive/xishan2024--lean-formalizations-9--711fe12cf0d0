module
public import Vienna46.ClockRootSyntax

@[expose] public section
namespace Vienna46

variable {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq ι]

/-- Ordered input lists for every finite axis of the certificate. -/
structure ClockSyntaxDomains (ι L : Type) [Fintype ι] where
  levels : List L
  energies : List ι
  env : List (ClockEnvLabel ι L)
  factors : List (FactorColumn ι)
  pairs : List (ι × ι)
  atoms : List (ClockAtom ι L)

def ListComplete {A : Type} (xs : List A) : Prop := ∀ a, a ∈ xs

def ListExact {A : Type} (xs : List A) : Prop := xs.Nodup ∧ ListComplete xs

def ClockSyntaxDomains.Exact (D : ClockSyntaxDomains ι L) : Prop :=
  ListExact D.levels ∧ ListExact D.energies ∧ ListExact D.env ∧
    ListExact D.factors ∧ ListComplete D.pairs ∧ ListComplete D.atoms

noncomputable def ClockSyntaxDomains.canonical : ClockSyntaxDomains ι L where
  levels := Finset.univ.toList
  energies := Finset.univ.toList
  env := Finset.univ.toList
  factors := Finset.univ.toList
  pairs := Finset.univ.toList
  atoms := clockAtomList Finset.univ.toList Finset.univ.toList Finset.univ.toList
    Finset.univ.toList Finset.univ.toList Finset.univ.toList Finset.univ.toList Finset.univ.toList

omit [DecidableEq ι] in
theorem ClockSyntaxDomains.exact_canonical :
    (ClockSyntaxDomains.canonical : ClockSyntaxDomains ι L).Exact := by
  have hc (A : Type) [Fintype A] : ListComplete (Finset.univ.toList : List A) := by
    intro a
    simp
  have hx (A : Type) [Fintype A] : ListExact (Finset.univ.toList : List A) :=
    ⟨Finset.nodup_toList _,hc A⟩
  refine ⟨hx _, hx _, hx _, hx _, hc _,fun z => ?_⟩
  exact clockAtomList_complete _ _ _ _ _ _ _ _ (hc _) (hc _) (hc _) (hc _)
    (hc _) (hc _) (hc _) (hc _) z

def clockAtomSign : ClockAtom ι L → ClockSign
  | .nonnegativePopulation _ => .nonnegative
  | _ => .zero

omit [Fintype ι] [Fintype L] [DecidableEq ι] in
theorem clockAtomSign_accepts (z : ClockAtom ι L) (x : ℝ) :
    (clockAtomSign z).accepts x ↔ clockAtomRelation z x := by
  cases z <;> rfl

def clockJointSyntax (D : ClockSyntaxDomains ι L)
    (de : ι → ClockRootListCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (n : ℕ) (w : L → ClockWord ι n) : List (ClockSign × ClockRingExpr (ClockSymbol ι L)) :=
  D.energies.flatMap (fun i => (de i).tests (.energy i)) ++
    ([false,true].flatMap fun b => D.pairs.flatMap fun x =>
      D.pairs.flatMap fun y => (dJ b x y).tests (.choi b x y)) ++
    (D.levels.map fun l => (.zero,wordLevelSyntax n w l)) ++
    (D.atoms.map fun z => (clockAtomSign z,clockAtomSyntax D.levels D.env D.energies D.factors z))

def clockSyntaxAccepts (xs : List (ClockSign × ClockRingExpr (ClockSymbol ι L)))
    (v : ClockSymbol ι L → ℝ) : Prop :=
  ∀ t ∈ xs, t.1.accepts (t.2.eval v)

theorem clockJointSyntax_accepts (D : ClockSyntaxDomains ι L) (hD : D.Exact)
    (de : ι → ClockRootListCode) (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (n : ℕ) (w : L → ClockWord ι n) (v : ClockSymbol ι L → ℝ) :
    clockSyntaxAccepts (clockJointSyntax D de dJ n w) v ↔
    WordClockIntegerTests (fun i => (de i).meaning) (fun b x y => (dJ b x y).meaning) n w v := by
  obtain ⟨⟨hln,hl⟩,⟨hin,hi⟩,⟨hen,he⟩,⟨hkn,hk⟩,hp,ha⟩ := hD
  have hb (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have h (z : ClockAtom ι L) :
      (clockAtomSign z).accepts
        ((clockAtomSyntax D.levels D.env D.energies D.factors z).eval v) ↔
      clockAtomRelation z (MvPolynomial.eval₂ (Int.castRingHom ℝ) v (clockAtomPolynomial z)) := by
    rw [clockAtomSyntax_eval_complete v _ _ _ _ hln hl hen he hin hi hkn hk,
      clockAtomPolynomial_eval,clockAtomSign_accepts]
  simp only [clockSyntaxAccepts,clockJointSyntax,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,WordClockIntegerTests]
  simp only [ListComplete] at hl hi hp ha
  simp only [hl,hi,hp,ha,hb,true_implies,wordLevelSyntax_eval,
    h,ClockRootListCode.tests_iff_integerRootTests, and_assoc]
  simp only [ClockSign.accepts]

#print axioms ClockSyntaxDomains.exact_canonical
#print axioms clockJointSyntax_accepts
end Vienna46
