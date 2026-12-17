module
public import Vienna46.ClockJointSyntax
public import Vienna46.ClockDimensionPhysicalIff

@[expose] public section
namespace Vienna46

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def boundedClockWordTuples (gs : List (GapDifferenceLabel ι)) (r : ℕ) :
    List (Σ m : ℕ, Fin m → ClockWord ι (r-1)) :=
  (List.range (r+1)).flatMap fun m =>
    (clockTupleList (clockWordList gs (r-1)) m).map fun w => ⟨m,w⟩

theorem boundedClockWordTuples_member (gs : List (GapDifferenceLabel ι))
    (hgs : ListComplete gs) (r : ℕ) (t : Σ m : ℕ, Fin m → ClockWord ι (r-1)) :
    t ∈ boundedClockWordTuples gs r ↔ t.1 ≤ r := by
  constructor
  · intro h
    obtain ⟨m,hm,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact Nat.lt_succ_iff.mp (List.mem_range.mp hm)
  · rcases t with ⟨m,w⟩
    intro hm
    exact List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (Nat.lt_succ_of_le hm),
      List.mem_map.mpr ⟨w,clockTupleList_complete _ (clockWordList_complete gs hgs _) _ _,rfl⟩⟩

abbrev ClockSystemSyntax (ι : Type) [Fintype ι] (m : ℕ) :=
  List (ClockSign × ClockRingExpr (ClockSymbol ι (Fin m)))

def boundedClockSystemList (gs : List (GapDifferenceLabel ι)) (r : ℕ)
    (domains : (m : ℕ) → ClockSyntaxDomains ι (Fin m))
    (de : ι → ClockRootListCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode) :
    List (Σ m : ℕ, ClockSystemSyntax ι m) :=
  (boundedClockWordTuples gs r).map fun t =>
    ⟨t.1,clockJointSyntax (domains t.1) de dJ (r-1) t.2⟩

theorem boundedPhysicalClock_iff_syntaxFamily
    (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (gs : List (GapDifferenceLabel ι)) (hgs : ListComplete gs)
    (domains : (m : ℕ) → ClockSyntaxDomains ι (Fin m)) (hD : ∀ m, (domains m).Exact)
    (de : ι → ClockRootListCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (he : ∀ i x, (de i).meaning.Accepts x ↔ x = e i)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y))
    (r : ℕ) :
    BoundedPhysicalClock e J r ↔
      ∃ t ∈ boundedClockSystemList gs r domains de dJ, ∃ v, clockSyntaxAccepts t.2 v := by
  rw [boundedPhysicalClock_iff_sdp,dimensionSDP_iff_wordClockIntegerTests e J
    (fun i => (de i).meaning) (fun b x y => (dJ b x y).meaning) he hJ]
  constructor
  · rintro ⟨m,hm,w,v,hv⟩
    refine ⟨⟨m,clockJointSyntax (domains m) de dJ (r-1) w⟩,?_,v,?_⟩
    · exact List.mem_map.mpr ⟨⟨m,w⟩,(boundedClockWordTuples_member gs hgs r _).mpr hm,rfl⟩
    · exact (clockJointSyntax_accepts _ (hD m) de dJ _ w v).mpr hv
  · rintro ⟨t,ht,v,hv⟩
    obtain ⟨⟨m,w⟩,hw,rfl⟩ := List.mem_map.mp ht
    exact ⟨m,(boundedClockWordTuples_member gs hgs r _).mp hw,w,v,
      (clockJointSyntax_accepts _ (hD m) de dJ _ w v).mp hv⟩

/-- Executable enumeration and packaging. The supplied Boolean solver is
separate: the completeness theorem below makes that obligation explicit. -/
def boundedClockSyntaxSearch
    (gs : List (GapDifferenceLabel ι)) (r : ℕ)
    (domains : (m : ℕ) → ClockSyntaxDomains ι (Fin m))
    (de : ι → ClockRootListCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (solve : (m : ℕ) → ClockSystemSyntax ι m → Bool) : Bool :=
  (boundedClockSystemList gs r domains de dJ).any fun t => solve t.1 t.2

theorem boundedClockSyntaxSearch_correct
    (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ)
    (gs : List (GapDifferenceLabel ι)) (hgs : ListComplete gs)
    (domains : (m : ℕ) → ClockSyntaxDomains ι (Fin m)) (hD : ∀ m, (domains m).Exact)
    (de : ι → ClockRootListCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (he : ∀ i x, (de i).meaning.Accepts x ↔ x = e i)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y))
    (solve : (m : ℕ) → ClockSystemSyntax ι m → Bool)
    (hsolve : ∀ m p, solve m p = true ↔ ∃ v, clockSyntaxAccepts p v) (r : ℕ) :
    boundedClockSyntaxSearch gs r domains de dJ solve = true ↔ BoundedPhysicalClock e J r := by
  rw [boundedPhysicalClock_iff_syntaxFamily e J gs hgs domains hD de dJ he hJ,
    boundedClockSyntaxSearch,List.any_eq_true]
  simp only [hsolve]

#print axioms boundedPhysicalClock_iff_syntaxFamily
#print axioms boundedClockSyntaxSearch_correct
end Vienna46
