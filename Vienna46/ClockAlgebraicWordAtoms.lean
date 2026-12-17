module
public import Vienna46.ClockIntegerAtomComplete
public import Vienna46.ClockTupleEnumeration
public import Vienna46.AlgebraicRootCode

@[expose] public section
namespace Vienna46

variable {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq ι]

def clockWordRing {R : Type} [Add R] [Sub R] [Zero R] (e : ι → R) :
    (n : ℕ) → ClockWord ι n → R
  | 0, _ => 0
  | _n+1, .inl _ => 0
  | n+1, .inr (x,w) =>
    (e x.1.1 - e x.1.2) - (e x.2.1 - e x.2.2) + clockWordRing e n w

omit [Fintype ι] [DecidableEq ι] in
theorem clockWordRing_map {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (e : ι → R) : ∀ n w, f (clockWordRing e n w) = clockWordRing (f ∘ e) n w
  | 0, _ => map_zero f
  | n+1, .inl _ => map_zero f
  | n+1, .inr (x,w) => by
    simp [clockWordRing, clockWordRing_map f e n w, Function.comp_def]

omit [Fintype ι] [DecidableEq ι] in
theorem clockWordRing_real (e : ι → ℝ) :
    ∀ n w, clockWordRing e n w = evalClockWord e n w
  | 0, _ => rfl
  | n+1, .inl _ => rfl
  | n+1, .inr (x,w) => by
    simp only [clockWordRing, evalClockWord, bohrGap, clockWordRing_real e n w]

noncomputable def wordLevelPolynomial (n : ℕ) (w : L → ClockWord ι n) (l : L) :
    MvPolynomial (ClockSymbol ι L) ℤ :=
  MvPolynomial.X (.level l) - clockWordRing (fun i => MvPolynomial.X (.energy i)) n (w l)

omit [Fintype L] in
theorem wordLevelPolynomial_eval (n : ℕ) (w : L → ClockWord ι n)
    (v : ClockSymbol ι L → ℝ) (l : L) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) v (wordLevelPolynomial n w l) =
    v (.level l) - evalClockWord (fun i => v (.energy i)) n (w l) := by
  rw [wordLevelPolynomial, ← MvPolynomial.coe_eval₂Hom, map_sub, clockWordRing_map,
    clockWordRing_real]
  simp [Function.comp_def]

def integerRootTests (d : AlgebraicRootCode) (x : ℝ) : Prop :=
  0 < Polynomial.eval₂ (Int.castRingHom ℝ) x d.lowerTest ∧
    0 < Polynomial.eval₂ (Int.castRingHom ℝ) x d.upperTest ∧
    Polynomial.eval₂ (Int.castRingHom ℝ) x d.polynomial = 0

def WordClockIntegerTests (de : ι → AlgebraicRootCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → AlgebraicRootCode)
    (n : ℕ) (w : L → ClockWord ι n) (v : ClockSymbol ι L → ℝ) : Prop :=
  (∀ i, integerRootTests (de i) (v (.energy i))) ∧
  (∀ b x y, integerRootTests (dJ b x y) (v (.choi b x y))) ∧
  (∀ l, MvPolynomial.eval₂ (Int.castRingHom ℝ) v (wordLevelPolynomial n w l) = 0) ∧
  (∀ z, clockAtomRelation z (MvPolynomial.eval₂ (Int.castRingHom ℝ) v (clockAtomPolynomial z)))

theorem wordClockIntegerTests_iff (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (de : ι → AlgebraicRootCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → AlgebraicRootCode)
    (he : ∀ i x, (de i).Accepts x ↔ x = e i)
    (hJ : ∀ b x y u, (dJ b x y).Accepts u ↔ u = clockRealPart b (J x y))
    (n : ℕ) (w : L → ClockWord ι n) :
    (∃ v, WordClockIntegerTests de dJ n w v) ↔
      Nonempty (FactoredSelectorClockSDP e (fun l => evalClockWord e n (w l)) J) := by
  rw [factoredClockSDP_iff_integerAtoms]
  constructor
  · rintro ⟨v, E, C, W, A⟩
    have hE (i : ι) : v (.energy i) = e i :=
      (he i _).mp ((de i).accepts_iff_integer_tests _ |>.mpr (E i))
    have hs : (fun i => v (.energy i)) = e := funext hE
    refine ⟨v, ⟨hE, ?_, ?_⟩, A⟩
    · intro l
      simpa [wordLevelPolynomial_eval, hs, sub_eq_zero] using W l
    · intro b x y
      exact (hJ b x y _).mp ((dJ b x y).accepts_iff_integer_tests _ |>.mpr (C b x y))
  · rintro ⟨v, ⟨E,W,C⟩, A⟩
    refine ⟨v, ?_, ?_, ?_, A⟩
    · intro i
      exact (de i).accepts_iff_integer_tests _ |>.mp ((he i _).mpr (E i))
    · intro b x y
      exact (dJ b x y).accepts_iff_integer_tests _ |>.mp ((hJ b x y _).mpr (C b x y))
    · intro l
      have hs : (fun i => v (.energy i)) = e := funext E
      simp [wordLevelPolynomial_eval, hs, W l]

omit [Fintype L] in
theorem dimensionSDP_iff_wordClockIntegerTests (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (de : ι → AlgebraicRootCode)
    (dJ : Bool → (ι × ι) → (ι × ι) → AlgebraicRootCode)
    (he : ∀ i x, (de i).Accepts x ↔ x = e i)
    (hJ : ∀ b x y u, (dJ b x y).Accepts u ↔ u = clockRealPart b (J x y))
    (r : ℕ) :
    (∃ A ∈ clockDimensionCandidates e r, Nonempty (FixedClockSDP e A J)) ↔
      ∃ m ≤ r, ∃ w : Fin m → ClockWord ι (r-1),
        ∃ v, WordClockIntegerTests de dJ (r-1) w v := by
  simp only [dimension_sdp_iff_factored_word_union, wordClockIntegerTests_iff e J de dJ he hJ]


omit [Fintype L] in
theorem exists_clockIntegerTestFamily_of_algebraic (e : ι → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (he : ∀ i, IsAlgebraic ℚ (e i))
    (hJ : ∀ b x y, IsAlgebraic ℚ (clockRealPart b (J x y))) :
    ∃ (de : ι → AlgebraicRootCode)
      (dJ : Bool → (ι × ι) → (ι × ι) → AlgebraicRootCode),
      ∀ r : ℕ,
        (∃ A ∈ clockDimensionCandidates e r, Nonempty (FixedClockSDP e A J)) ↔
          ∃ m ≤ r, ∃ w : Fin m → ClockWord ι (r-1),
            ∃ v, WordClockIntegerTests de dJ (r-1) w v := by
  classical
  choose de hde using fun i => exists_integer_root_code (he i)
  choose dJ hdJ using fun b x y => exists_integer_root_code (hJ b x y)
  exact ⟨de,dJ,dimensionSDP_iff_wordClockIntegerTests e J de dJ hde hdJ⟩

#print axioms dimensionSDP_iff_wordClockIntegerTests
#print axioms exists_clockIntegerTestFamily_of_algebraic
end Vienna46
