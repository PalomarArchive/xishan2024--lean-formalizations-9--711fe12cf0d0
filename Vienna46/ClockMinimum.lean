module
public import Vienna46.ClockAllCopySentence
public import Vienna46.ClockLeastSentenceIntegration
public import Vienna46.ClockPerCopyDecision

@[expose] public section
namespace Vienna46
open ClockFinitePencilSyntax
open scoped Matrix

variable {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

def clockLists (ι A T : Type) [FinEnum ι] [FinEnum A] [FinEnum T] : ClockCopyLists ι A T :=
  ⟨FinEnum.toList ι, FinEnum.toList A, FinEnum.toList T⟩

theorem clockLists_exact : (clockLists ι A T).Exact :=
  ⟨⟨FinEnum.nodup_toList,FinEnum.mem_toList⟩,⟨FinEnum.nodup_toList,FinEnum.mem_toList⟩,
    FinEnum.mem_toList⟩

def clockDecideAnyCopy (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι) : Bool :=
  clockDecideClosedRealFast (sentence G M dJ)

theorem clockDecideAnyCopy_correct (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (hΔ : 0 < Δ) (J : Matrix (ι×ι) (ι×ι) ℂ) (dJ : ClockChoiCode ι) (hJ : dJ.Represents J) :
    clockDecideAnyCopy (.ofGrid Q P) M dJ = true ↔ ∃ m, PlusClockFeasible e J m Δ :=
  (clockDecideClosedRealFast_correct _).trans ((sentence_iff Q P dJ J hJ).trans
    (plusClock_iff_fixedGapRingTest Q P hΔ J).symm)

def ClockCopyGridData.Valid (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι) : Prop :=
  ∃ (e : ι → ℝ) (Δ : ℝ) (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ), 0 < Δ ∧ G = .ofGrid Q P ∧ dJ.Represents J

theorem clockMinimum_terminates (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι)
    (hv : G.Valid M dJ) : clockDecideAnyCopy G M dJ = true →
      ∃ m, clockDecidePerCopy G (clockLists ι A T) clockLists_exact M m dJ = true := by
  obtain ⟨e,Δ,Q,P,J,hΔ,rfl,hJ⟩ := hv
  intro h
  obtain ⟨m,hm⟩ := (clockDecideAnyCopy_correct Q P hΔ J dJ hJ).mp h
  exact ⟨m,(clockDecidePerCopy_physical Q P hΔ _ clockLists_exact m dJ J hJ).mpr hm⟩

def clockMinimum (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι)
    (hv : G.Valid M dJ) : Option ℕ :=
  leastPlusClockCopy (clockDecideAnyCopy G M dJ)
    (fun m => clockDecidePerCopy G (clockLists ι A T) clockLists_exact M m dJ)
    (clockMinimum_terminates G M dJ hv)

theorem clockMinimum_correct (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (hΔ : 0 < Δ) (J : Matrix (ι×ι) (ι×ι) ℂ) (dJ : ClockChoiCode ι) (hJ : dJ.Represents J) :
    let ans := clockMinimum (.ofGrid Q P) M dJ ⟨e,Δ,Q,P,J,hΔ,rfl,hJ⟩
    (ans = none ↔ ∀ n, ¬ PlusClockFeasible e J n Δ) ∧
      ∀ n, ans = some n ↔ PlusClockFeasible e J n Δ ∧
        ∀ m < n, ¬ PlusClockFeasible e J m Δ :=
  leastPlusClockCopy_correct (fun m => PlusClockFeasible e J m Δ)
    (clockDecideAnyCopy (.ofGrid Q P) M dJ)
    (fun m => clockDecidePerCopy (.ofGrid Q P) (clockLists ι A T) clockLists_exact M m dJ)
    (clockDecideAnyCopy_correct Q P hΔ J dJ hJ)
    (fun m => clockDecidePerCopy_physical Q P hΔ _ clockLists_exact m dJ J hJ)

theorem fixedGap_algebraic_minimum (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (hΔ : 0 < Δ) (J : Matrix (ι×ι) (ι×ι) ℂ)
    (h : ∀ b x y, IsAlgebraic ℚ (clockRealPart b (J x y))) :
    (∃ dJ : ClockChoiCode ι, dJ.Represents J) ∧
    ∀ (dJ : ClockChoiCode ι) (hJ : dJ.Represents J),
      let ans := clockMinimum (.ofGrid Q P) M dJ ⟨e,Δ,Q,P,J,hΔ,rfl,hJ⟩
      (ans = none ↔ ∀ n, ¬ PlusClockFeasible e J n Δ) ∧
        ∀ n, ans = some n ↔ PlusClockFeasible e J n Δ ∧
          ∀ m < n, ¬ PlusClockFeasible e J m Δ :=
  ⟨clockChoiCode_exists J h,clockMinimum_correct Q P hΔ J⟩

end Vienna46
