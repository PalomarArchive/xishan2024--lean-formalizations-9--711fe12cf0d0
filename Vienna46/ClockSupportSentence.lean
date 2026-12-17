module
public import Vienna46.ClockPencilSentence

@[expose] public section
namespace Vienna46.ClockFinitePencilSyntax
open ClockRingFormula
open scoped Matrix

variable {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T] {s : A → ℕ}
variable {e : ι → ℝ} {Δ : ℝ} {M n : ℕ}

abbrev FrameVars (ι A : Type) (s : A → ℕ) :=
  Σ a, ClockRow ι × Fin (s a) × Bool

def frame (ι A : Type) (s : A → ℕ) [FinEnum ι] [FinEnum A] (n : ℕ) :
    Frame ι A s (n + FinEnum.card (FrameVars ι A s)) :=
  fun a i j => (arr FinEnum.equiv ⟨a,i,j,false⟩,arr FinEnum.equiv ⟨a,i,j,true⟩)

def readFrame (w : FrameVars ι A s → ℝ) : ∀ a, ClockRealMatrix (ClockRow ι) (Fin (s a)) :=
  fun a i j => (w ⟨a,i,j,false⟩,w ⟨a,i,j,true⟩)

def support (G : ClockCopyGridData ι A T) (M d : ℕ) (s : A → ℕ)
    (h t : ClockRingExpr (Fin n)) (J : Choi ι n) : ClockRingFormula n :=
  let m := FinEnum.card (FrameVars ι A s)
  let L := Fintype.card (CRD ι A s)*d
  let D := Fintype.card (CPS A s)*(1+L)
  let f : Fin n → Fin (n+m) := freeIdx m
  let W := frame ι A s n
  extend true m (.conj (orthogonal W)
    (pencil G M d L D (h.rename f) (t.rename f) W (ClockComplexExpr.matReName f J)))

def Supported (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (d : ℕ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W₀ : ∀ a, ClockRealMatrix (ClockRow ι) (Fin (s a))) : Prop :=
  let L := Fintype.card (CRD ι A s)*d
  let D := Fintype.card (CPS A s)*(1+L)
  let W := fun a => clockMatrixFromReIm (W₀ a)
  (∀ a, (W a)ᴴ * W a = 1) ∧
    FinitePencilRingTests clockPathBasis (clockRealPencil Q P J W) clockScalarCoord d L D

theorem support_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) (d : ℕ) (s : A → ℕ)
    (h t : ClockRingExpr (Fin n)) (J : Choi ι n)
    (v : Fin n → ℝ) (hh : h.eval v = 1/2) (ht : t.eval v = 1/4^M) :
    (support (.ofGrid Q P) M d s h t J).Holds v ↔
      ∃ W : ∀ a, ClockRealMatrix (ClockRow ι) (Fin (s a)),
        Supported Q P d (ClockComplexExpr.evalMat v J) W := by
  let addr := FinEnum.equiv (α := FrameVars ι A s)
  let m := FinEnum.card (FrameVars ι A s)
  let f : Fin n → Fin (n+m) := freeIdx m
  let R (w : FrameVars ι A s → ℝ) := Supported Q P d (ClockComplexExpr.evalMat v J) (readFrame w)
  unfold support
  refine (exists_extend_iff_array addr _ v R (fun w => ?_)).trans ?_
  · let v' := pack m w v
    have hf : v' ∘ f = v := by funext i; simp [v',f]
    have hJ : ClockComplexExpr.evalMat v' (ClockComplexExpr.matReName f J) =
        ClockComplexExpr.evalMat v J := by
      apply Matrix.ext; intro i j
      simp only [ClockComplexExpr.evalMat,ClockComplexExpr.matReName,ClockComplexExpr.eval_rename,hf]
    have hW : evalFrame v' (frame ι A s n) =
        (fun a => clockMatrixFromReIm (readFrame (w ∘ addr) a)) := by
      funext a i j
      apply Complex.ext <;> simp [evalFrame,v',frame,clockMatrixFromReIm,ClockComplexExpr.eval,readFrame,addr,m]
    rw [Holds,orthogonal_iff,pencil_iff Q P _ _ _ _ _ _ _ v'
      (by rw [ClockRingExpr.eval_rename,hf,hh]) (by rw [ClockRingExpr.eval_rename,hf,ht]),hJ,hW]
    rfl
  · constructor
    · rintro ⟨w,hw⟩
      exact ⟨readFrame w,hw⟩
    · rintro ⟨W,hW⟩
      let w : FrameVars ι A s → ℝ := fun ⟨a,i,j,b⟩ => if b then (W a i j).2 else (W a i j).1
      exact ⟨w,hW⟩

def allSupports (G : ClockCopyGridData ι A T) (M : ℕ)
    (h t : ClockRingExpr (Fin n)) (J : Choi ι n) : ClockRingFormula n :=
  someOf fun s : A → Fin (Fintype.card (ClockRow ι)+1) =>
    support G M (2*clearing G + 2*M + 1) (fun a => (s a).val) h t J

theorem allSupports_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (h t : ClockRingExpr (Fin n)) (J : Choi ι n)
    (v : Fin n → ℝ) (hh : h.eval v = 1/2) (ht : t.eval v = 1/4^M) :
    (allSupports (.ofGrid Q P) M h t J).Holds v ↔
      ClockFixedGapRingTest Q P (ClockComplexExpr.evalMat v J) := by
  unfold allSupports ClockFixedGapRingTest
  rw [someOf_iff]
  apply exists_congr; intro s
  rw [support_iff Q P _ (fun a => (s a).val) h t J v hh ht]
  apply exists_congr; intro W
  unfold Supported
  refine and_congr Iff.rfl ?_
  apply iff_of_eq
  congr 1

end Vienna46.ClockFinitePencilSyntax
