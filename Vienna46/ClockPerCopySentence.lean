module
public import Vienna46.ClockPerCopyAtoms

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable [DecidableEq ι] [DecidableEq T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

def clockCopyIsometryTests (G : ClockCopyGridData ι A T) (L : ClockCopyLists ι A T)
    (M m : ℕ) : List (ClockSign × ClockRingExpr (ClockCopySyntaxVar ι A M m)) :=
  [false,true].flatMap fun b => L.total.flatMap fun t =>
    L.sys.flatMap fun i => L.sys.flatMap fun j =>
      (clockCopyExponents G L M m).map fun n => (.zero,clockCopyIsometryExpr G L M m b t i j n)

def clockCopyChannelTests (L : ClockCopyLists ι A T) (m : ℕ) :
    List (ClockSign × ClockRingExpr (ClockCopySyntaxVar ι A M m)) :=
  [false,true].flatMap fun b =>
    (L.sys.product L.sys).flatMap fun x => (L.sys.product L.sys).map fun y =>
      (.zero,clockCopyChannelExpr L m b x y)

theorem clockCopyIsometryTests_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (v : ClockCopySyntaxVar ι A M m → ℝ) :
    (∀ t ∈ clockCopyIsometryTests (.ofGrid Q P) L M m, t.1.accepts (t.2.eval v)) ↔
      ∀ t i j n, n ∈ clockBinExponentSupport Q P m →
        clockBinLeft Q P m (clockCopyFactoredBins m (clockCopyFactorsOfVal m v)) t i j n =
          clockBinRight Q P m t i j n := by
  simp only [clockCopyIsometryTests,List.forall_mem_flatMap,List.forall_mem_map,ClockSign.accepts,
    clockCopyIsometryExpr_eval Q P L hL,clockCopyExponents_mem Q P L hL]
  have hf : (2:ℝ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h t i j n hn
    have hR := (mul_eq_zero.mp (h false (by simp) t (hL.2.2 t) i (hL.1.2 i) j (hL.1.2 j) n hn)).resolve_left hf
    have hI := (mul_eq_zero.mp (h true (by simp) t (hL.2.2 t) i (hL.1.2 i) j (hL.1.2 j) n hn)).resolve_left hf
    exact Complex.ext (by simpa [clockRealPart,sub_eq_zero] using hR)
      (by simpa [clockRealPart,sub_eq_zero] using hI)
  · intro h b _ t _ i _ j _ n hn
    simp [h t i j n hn,clockRealPart]

theorem clockCopyChannelTests_iff (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (v : ClockCopySyntaxVar ι A M m → ℝ)
    (hv : ∀ b x y, v (clockCopyJvar b x y) = clockRealPart b (J x y)) :
    (∀ t ∈ clockCopyChannelTests L m, t.1.accepts (t.2.eval v)) ↔
      ∀ x y, (∑ a, clockCopyFactoredBins m (clockCopyFactorsOfVal m v) a
        (row x.1 () () x.2) (row y.1 () () y.2)) = J x y := by
  simp only [clockCopyChannelTests,List.forall_mem_flatMap,List.forall_mem_map,ClockSign.accepts,
    clockCopyChannelExpr_eval L hL,hv,sub_eq_zero]
  have hp (x : ι × ι) : x ∈ L.sys.product L.sys := by
    rcases x with ⟨i,j⟩
    simp [hL.1.2 i,hL.1.2 j]
  constructor
  · intro h x y
    exact Complex.ext (by simpa [clockRealPart] using h false (by simp) x (hp x) y (hp y))
      (by simpa [clockRealPart] using h true (by simp) x (hp x) y (hp y))
  · intro h b _ x _ y _
    rw [h x y]

def clockCopySystem (G : ClockCopyGridData ι A T) (L : ClockCopyLists ι A T) (M m : ℕ)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode) :
    List (ClockSign × ClockRingExpr (ClockCopySyntaxVar ι A M m)) :=
  clockCopyPinTests L m dJ ++ (clockCopyIsometryTests G L M m ++ clockCopyChannelTests L m)

theorem clockCopySystem_correct (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y)) :
    (∃ v : ClockCopySyntaxVar ι A M m → ℝ, ∀ t ∈ clockCopySystem (.ofGrid Q P) L M m dJ,
      t.1.accepts (t.2.eval v)) ↔ ClockFiniteCopyRingTest Q P m J := by
  rw [finiteCopyRingTest_iff_factors]
  simp only [clockCopySystem,List.forall_mem_append]
  constructor
  · rintro ⟨v,hpin,his,hch⟩
    have hv := (clockCopyPinTests_iff L hL m dJ J hJ v).mp hpin
    exact ⟨clockCopyFactorsOfVal m v,(clockCopyIsometryTests_iff Q P L hL m v).mp his,
      (clockCopyChannelTests_iff L hL m J v hv).mp hch⟩
  · rintro ⟨F,his,hch⟩
    let v : ClockCopySyntaxVar ι A M m → ℝ
      | .inl (b,a,i,k) => clockRealPart b (F a i k)
      | .inr (b,x,y) => clockRealPart b (J x y)
    have hv : ∀ b x y, v (clockCopyJvar b x y) = clockRealPart b (J x y) := fun _ _ _ => rfl
    have he : clockCopyFactorsOfVal m v = F := by
      funext a i k
      exact Complex.ext rfl rfl
    refine ⟨v,(clockCopyPinTests_iff L hL m dJ J hJ v).mpr hv,
      (clockCopyIsometryTests_iff Q P L hL m v).mpr ?_,
      (clockCopyChannelTests_iff L hL m J v hv).mpr ?_⟩
    · rw [he]
      exact his
    · rw [he]
      exact hch

def clockCopySentence (G : ClockCopyGridData ι A T) (L : ClockCopyLists ι A T) (M m : ℕ)
    {p : ℕ} (index : ClockCopySyntaxVar ι A M m ≃ Fin p)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode) : ClockRingFormula 0 :=
  ClockRingFormula.compileExistential index (clockCopySystem G L M m dJ)

theorem clockCopySentence_correct (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (L : ClockCopyLists ι A T) (hL : L.Exact) (m : ℕ)
    {p : ℕ} (index : ClockCopySyntaxVar ι A M m ≃ Fin p)
    (dJ : Bool → (ι × ι) → (ι × ι) → ClockRootListCode)
    (J : Matrix (ι × ι) (ι × ι) ℂ)
    (hJ : ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y)) :
    (clockCopySentence (.ofGrid Q P) L M m index dJ).Holds Fin.elim0 ↔
      ClockFiniteCopyRingTest Q P m J := by
  rw [clockCopySentence,ClockRingFormula.compileExistential_holds]
  exact clockCopySystem_correct Q P L hL m dJ J hJ

#print axioms clockCopySentence_correct
end Vienna46
