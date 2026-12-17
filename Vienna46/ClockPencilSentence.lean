module
public import Vienna46.ClockKernelSentence

@[expose] public section
namespace Vienna46.ClockFinitePencilSyntax
open ClockRingFormula ClockComplexPolyExpr
open scoped Matrix BigOperators

variable {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T] {s : A → ℕ}
variable {e : ι → ℝ} {Δ : ℝ} {M n : ℕ}

abbrev Vectors (ι A : Type) (s : A → ℕ) (k L : ℕ) :=
  Fin k × CRD ι A s × Fin (L+1)

def vectors (G : ClockCopyGridData ι A T) (M d L B D k : ℕ)
    (h t : ClockRingExpr (Fin n)) (W : Frame ι A s n) (J : Choi ι n) : ClockRingFormula n :=
  let m := FinEnum.card (Vectors ι A s k L)
  let addr := FinEnum.equiv (α := Vectors ι A s k L)
  let f : Fin n → Fin (n+m) := freeIdx m
  extend true m (conditions G M d L B D (h.rename f) (t.rename f)
    (fun a i j => (W a i j).rename f) (ClockComplexExpr.matReName f J)
    (fun q i => ofRealArray L (fun l => arr addr (q,i,l))))

theorem vectors_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (d L B D k : ℕ) (h t : ClockRingExpr (Fin n)) (W : Frame ι A s n) (J : Choi ι n)
    (v : Fin n → ℝ) (hh : h.eval v = 1/2) (ht : t.eval v = 1/4^M) :
    (vectors (.ofGrid Q P) M d L B D k h t W J).Holds v ↔
      ∃ z : Fin k → CRD ι A s → Fin (L+1) → ℝ,
        Test (clockRealPencil Q P (ClockComplexExpr.evalMat v J) (evalFrame v W)) d L B D
          (fun q i => clockPolyOf L (z q i)) := by
  let m := FinEnum.card (Vectors ι A s k L)
  let addr := FinEnum.equiv (α := Vectors ι A s k L)
  let f : Fin n → Fin (n+m) := freeIdx m
  let R (w : Vectors ι A s k L → ℝ) :=
    Test (clockRealPencil Q P (ClockComplexExpr.evalMat v J) (evalFrame v W)) d L B D
      (fun q i => clockPolyOf L (fun l => w (q,i,l)))
  unfold vectors
  refine (exists_extend_iff_array addr _ v R (fun w => ?_)).trans ?_
  · let v' := pack m w v
    have hf : v' ∘ f = v := by funext i; simp [v',f]
    let W' : Frame ι A s (n+m) := fun a i j => (W a i j).rename f
    let J' := ClockComplexExpr.matReName f J
    have hW : evalFrame v' W' = evalFrame v W := by
      funext a i j
      simp only [evalFrame,W',ClockComplexExpr.eval_rename,hf]
    have hJ : ClockComplexExpr.evalMat v' J' = ClockComplexExpr.evalMat v J := by
      apply Matrix.ext; intro i j
      simp only [ClockComplexExpr.evalMat,J',ClockComplexExpr.matReName,ClockComplexExpr.eval_rename,hf]
    let z := fun (q : Fin k) (i : CRD ι A s) (l : Fin (L+1)) => w (addr (q,i,l))
    let g : Fin k → CRD ι A s → ClockComplexPolyExpr (Fin (n+m)) :=
      fun q i => ofRealArray L (fun l => arr addr (q,i,l))
    have hg (q i) : Represents v' (g q i) ((clockPolyOf L (z q i)).map Complex.ofRealHom) := by
      simpa only [v',arr_eval] using represents_ofRealArray v' L (fun l => arr addr (q,i,l))
    have hc := conditions_iff Q P d L B D (h.rename f) (t.rename f) W' J' g v'
      (by rw [ClockRingExpr.eval_rename,hf,hh]) (by rw [ClockRingExpr.eval_rename,hf,ht])
      (fun q i => clockPolyOf L (z q i)) hg (fun _ _ => clockPolyOf_degree ..)
    rw [hW,hJ] at hc
    exact hc
  · exact ⟨fun ⟨w,hw⟩ => ⟨fun q i l => w (q,i,l),hw⟩,
      fun ⟨z,hz⟩ => ⟨fun x => z x.1 x.2.1 x.2.2,hz⟩⟩

def pencil (G : ClockCopyGridData ι A T) (M d L D : ℕ)
    (h t : ClockRingExpr (Fin n)) (W : Frame ι A s n) (J : Choi ι n) : ClockRingFormula n :=
  let K := Fintype.card (CRD ι A s)*(L+1)
  someOf fun k : Fin (K+1) => vectors G M d L (K*(L+1)) D k.val h t W J

theorem pencil_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (d L D : ℕ) (h t : ClockRingExpr (Fin n)) (W : Frame ι A s n) (J : Choi ι n)
    (v : Fin n → ℝ) (hh : h.eval v = 1/2) (ht : t.eval v = 1/4^M) :
    (pencil (.ofGrid Q P) M d L D h t W J).Holds v ↔
      FinitePencilRingTests clockPathBasis (clockRealPencil Q P (ClockComplexExpr.evalMat v J)
        (evalFrame v W)) clockScalarCoord d L D := by
  unfold pencil FinitePencilRingTests
  rw [someOf_iff]
  exact exists_congr fun k => vectors_iff Q P d L _ D k.val h t W J v hh ht

def orthogonal (W : Frame ι A s n) : ClockRingFormula n :=
  every fun a : A => every fun i : Fin (s a) => every fun j : Fin (s a) =>
    ClockComplexExpr.eq
      (ClockComplexExpr.sum (FinEnum.toList (ClockRow ι)) fun x => (W a x i).star.mul (W a x j))
      (if i=j then .one else .zero)

theorem orthogonal_iff (W : Frame ι A s n) (v : Fin n → ℝ) :
    (orthogonal W).Holds v ↔ ∀ a, (evalFrame v W a)ᴴ * evalFrame v W a = 1 := by
  unfold orthogonal
  simp only [every_iff,ClockComplexExpr.eq_holds]
  apply forall_congr'; intro a
  rw [← Matrix.ext_iff]
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  rw [ClockComplexExpr.eval_sum_complete _ FinEnum.nodup_toList FinEnum.mem_toList,
    Matrix.mul_apply,Matrix.one_apply]
  split <;> simp [evalFrame]

end Vienna46.ClockFinitePencilSyntax
