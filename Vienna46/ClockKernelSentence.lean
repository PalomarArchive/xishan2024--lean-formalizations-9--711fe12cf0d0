module
public import Vienna46.ClockFinitePencilSyntax
public import Vienna46.ClockPerCopyIndex
public import Mathlib.Data.FinEnum

@[expose] public section
namespace Vienna46.ClockFinitePencilSyntax
open Polynomial ClockRingFormula ClockComplexPolyExpr ClockPathSyntax ClockClockResidualSyntax
open scoped BigOperators Matrix

scoped instance boolEnum : FinEnum Bool :=
  FinEnum.ofList [false,true] (by intro b; cases b <;> simp)

scoped instance optEnum {I : Type} [FinEnum I] : FinEnum (Option I) :=
  FinEnum.ofList (none :: (FinEnum.toList I).map some) (by intro a; cases a <;> simp)

def indices (I : Type) [FinEnum I] : ClockIndexList I :=
  ⟨FinEnum.toList I, FinEnum.nodup_toList, FinEnum.mem_toList⟩

def every {n : ℕ} {I : Type} [FinEnum I] (p : I → ClockRingFormula n) : ClockRingFormula n :=
  allList (FinEnum.toList I) p

def someOf {n : ℕ} {I : Type} [FinEnum I] (p : I → ClockRingFormula n) : ClockRingFormula n :=
  anyList (FinEnum.toList I) p

theorem every_iff {n : ℕ} {I : Type} [FinEnum I] (p : I → ClockRingFormula n)
    (v : Fin n → ℝ) : (every p).Holds v ↔ ∀ i, (p i).Holds v := by
  simp only [every,allList_holds,FinEnum.mem_toList,true_implies]

theorem someOf_iff {n : ℕ} {I : Type} [FinEnum I] (p : I → ClockRingFormula n)
    (v : Fin n → ℝ) : (someOf p).Holds v ↔ ∃ i, (p i).Holds v := by
  simp only [someOf,anyList_holds,FinEnum.mem_toList,true_and]

variable {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T] {s : A → ℕ}
variable {e : ι → ℝ} {Δ : ℝ} {M n k : ℕ}

abbrev Frame (ι A : Type) (s : A → ℕ) (n : ℕ) :=
  ∀ a, Matrix (ClockRow ι) (Fin (s a)) (ClockComplexExpr (Fin n))

abbrev Choi (ι : Type) (n : ℕ) :=
  Matrix (ι × ι) (ι × ι) (ClockComplexExpr (Fin n))

def evalFrame (v : Fin n → ℝ) (W : Frame ι A s n) :
    ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ :=
  fun a i j => (W a i j).eval v

def clearing (G : ClockCopyGridData ι A T) : ℕ :=
  max (Finset.univ.sup fun a : A × ι => (G.outQuot a.1 a.2).natAbs)
    (Finset.univ.sup fun i => (G.inQuot i).natAbs)

def kernel (G : ClockCopyGridData ι A T) (M b : ℕ) (h t : ClockRingExpr (Fin n))
    (W : Frame ι A s n) (J : Choi ι n) (g : CRD ι A s → ClockComplexPolyExpr (Fin n)) :
    ClockRingFormula n :=
  every fun r : ClockEquation ι T =>
    let R := residual (M:=M) (indices ι) (indices A) (fun _ => indices _)
      (clearing G) G.outLoc G.inLoc G.outQuot G.inQuot h t W J g r
    every fun j : Fin b => ClockComplexExpr.eq (R j.val) .zero

theorem kernel_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (b : ℕ) (h t : ClockRingExpr (Fin n)) (W : Frame ι A s n) (J : Choi ι n)
    (g : CRD ι A s → ClockComplexPolyExpr (Fin n)) (v : Fin n → ℝ)
    (hh : h.eval v = 1/2) (ht : t.eval v = 1/4^M)
    (p : CRD ι A s → ℝ[X]) (hp : ∀ i, Represents v (g i) ((p i).map Complex.ofRealHom)) :
    (kernel (.ofGrid Q P) M b h t W J g).Holds v ↔
    ∀ a (j : Fin b), ((clockRealPencil Q P (ClockComplexExpr.evalMat v J) (evalFrame v W) *ᵥ p) a).coeff j.val = 0 := by
  refine Iff.trans ?_ (residual_coeff_zero_iff Q P _ _ p b)
  unfold kernel
  simp only [every_iff,ClockComplexExpr.eq_holds,ClockComplexExpr.eval_zero]
  apply forall_congr'; intro r
  have he := residual_represents v (indices ι) (indices A) (fun a => indices (ClockHermCoord (Fin (s a))))
    Q P h t hh ht W J g (clockPencilRealify p) hp r
  exact ⟨fun H j hj => (he j).symm.trans (H ⟨j,hj⟩), fun H j => (he j.val).trans (H j.val j.isLt)⟩

def conditions (G : ClockCopyGridData ι A T) (M d L B D : ℕ)
    (h t : ClockRingExpr (Fin n)) (W : Frame ι A s n) (J : Choi ι n)
    (g : Fin k → CRD ι A s → ClockComplexPolyExpr (Fin n)) : ClockRingFormula n :=
  let ks := fun a => indices (ClockHermCoord (Fin (s a)))
  let jl := indices (CPS A s)
  let jc := FinEnum.equiv (α := CPS A s × Bool)
  let ja := FinEnum.equiv (α := EndpointVars (CPS A s) k D)
  let js := List.Pi.enum (fun _ : CPS A s => Fin (D+1))
  .conj (every fun q => kernel G M (d+L+1) h t W J (g q))
    (.conj (normalizer L B clockScalarCoord FinEnum.equiv g)
      (.conj (interior L ks jl jc h g)
        (.conj (endpoint L D false ks jl jc ja js h g) (endpoint L D true ks jl jc ja js h g))))

def Test (T : Matrix (ClockRealEquation ι T) (CRD ι A s) ℝ[X]) (d L B D : ℕ)
    (g : Fin k → CRD ι A s → ℝ[X]) : Prop :=
    (∀ q a (j : Fin (d+L+1)), ((T *ᵥ g q) a).coeff j.val = 0) ∧
    (∃ C : Fin k → Fin (B+1) → ℝ,
      ∀ j : Fin (B+L+1), (pencilPolyCombo g (fun q => clockPolyOf B (C q)) clockScalarCoord).coeff j.val =
        if j.val = 0 then 1 else 0) ∧
    (∀ t : ℝ, 0<t → t<1 → ∃ c : Fin k → ℝ,
      ClockMatrixRealPositive
        (matrixPolyEval (polynomialHermitianPencil clockPathBasis (pencilPolyCombo g (fun q=>Polynomial.C (c q)))) t)) ∧
    (∃ (C : Fin k → Fin (D+1) → ℝ) (U V : ClockRealMatrix (CPS A s) (CPS A s)) (ord : CPS A s → Fin (D+1)),
      let c := fun q => clockPolyOf D (C q)
      0<(pencilPolyCombo g c clockScalarCoord).eval 0 ∧
      ClockRealEndpointTest (matrixPolyTaylor (polynomialHermitianPencil clockPathBasis (pencilPolyCombo g c)))
        D (clockMatrixFromReIm U) (clockMatrixFromReIm V) ord) ∧
    (∃ (C : Fin k → Fin (D+1) → ℝ) (U V : ClockRealMatrix (CPS A s) (CPS A s)) (ord : CPS A s → Fin (D+1)),
      let c := fun q => clockPolyOf D (C q)
      0<(pencilPolyCombo g c clockScalarCoord).eval 1 ∧
      ClockRealEndpointTest (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil clockPathBasis (pencilPolyCombo g c))))
        D (clockMatrixFromReIm U) (clockMatrixFromReIm V) ord)

theorem conditions_iff (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (d L B D : ℕ) (h t : ClockRingExpr (Fin n)) (W : Frame ι A s n) (J : Choi ι n)
    (g : Fin k → CRD ι A s → ClockComplexPolyExpr (Fin n)) (v : Fin n → ℝ)
    (hh : h.eval v = 1/2) (ht : t.eval v = 1/4^M)
    (p : Fin k → CRD ι A s → ℝ[X]) (hp : ∀ q i, Represents v (g q i) ((p q i).map Complex.ofRealHom))
    (hdeg : ∀ q i, (p q i).natDegree ≤ L) :
    (conditions (.ofGrid Q P) M d L B D h t W J g).Holds v ↔
      Test (clockRealPencil Q P (ClockComplexExpr.evalMat v J) (evalFrame v W)) d L B D p := by
  unfold conditions Test
  simp only [Holds,every_iff]
  refine and_congr (forall_congr' fun q => kernel_iff Q P _ h t W J _ v hh ht _ (hp q)) ?_
  refine and_congr (normalizer_holds L B _ _ g v p hp) ?_
  refine and_congr (interior_holds L _ _ _ h g v hh p hp hdeg) ?_
  exact and_congr
    (endpoint_holds L D false _ _ _ _ _ List.Pi.mem_enum h g v hh p hp hdeg)
    (endpoint_holds L D true _ _ _ _ _ List.Pi.mem_enum h g v hh p hp hdeg)

end Vienna46.ClockFinitePencilSyntax
