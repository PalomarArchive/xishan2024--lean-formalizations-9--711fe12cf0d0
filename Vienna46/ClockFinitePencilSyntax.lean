module
public import Vienna46.ClockPathSyntax

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
open Polynomial ClockRingFormula ClockComplexPolyExpr ClockPathSyntax

namespace ClockFinitePencilSyntax
variable {I J A : Type}

def arr {n k : ℕ} (addr : I ≃ Fin k) (i : I) : ClockRingExpr (Fin (n+k)) :=
  .variable (boundIdx k (addr i))

@[simp] theorem arr_eval {n k : ℕ} (addr : I ≃ Fin k) (i : I) (w : Fin k → ℝ) (v : Fin n → ℝ) :
    (arr addr i).eval (pack k w v) = w (addr i) := by simp [arr]

theorem exists_extend_iff_array {n k : ℕ} (addr : I ≃ Fin k) (a : ClockRingFormula (n+k))
    (v : Fin n → ℝ) (P : (I → ℝ) → Prop)
    (h : ∀ w, a.Holds (pack k w v) ↔ P (w ∘ addr)) :
    (extend true k a).Holds v ↔ ∃ w, P w := by
  rw [exists_extend_holds]
  simp_rw [h]
  constructor
  · exact fun ⟨w,hw⟩ => ⟨w ∘ addr,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w ∘ addr.symm,by simpa [Function.comp_def] using hw⟩

@[simp] theorem rename_eval_pack {n k : ℕ} (v : Fin n → ℝ) (w : Fin k → ℝ) (z : ClockRingExpr (Fin n)) :
    (z.rename (freeIdx k)).eval (pack k w v) = z.eval v := by simp [ClockRingExpr.eval_rename,Function.comp_def]

def normalizer {n k t : ℕ} (L B : ℕ) (i₀ : I)
    (addr : Fin k × Fin (B+1) ≃ Fin t) (g : Fin k → I → ClockComplexPolyExpr (Fin n)) :
    ClockRingFormula n :=
  extend true t
    (let b := fun q => ofRealArray B (fun j => arr addr (q,j))
     let G := fun q i => rename (freeIdx t) (g q i)
     allList (List.finRange (B+L+1)) fun j =>
       ClockComplexExpr.eq (combo G b i₀ j.val) (if j.val=0 then .one else .zero))

theorem normalizer_holds {n k t : ℕ} (L B : ℕ) (i₀ : I)
    (addr : Fin k × Fin (B+1) ≃ Fin t) (g : Fin k → I → ClockComplexPolyExpr (Fin n))
    (v : Fin n → ℝ) (G : Fin k → I → ℝ[X])
    (hg : ∀ q i, Represents v (g q i) ((G q i).map Complex.ofRealHom)) :
    (normalizer L B i₀ addr g).Holds v ↔
    ∃ C : Fin k → Fin (B+1) → ℝ, ∀ j : Fin (B+L+1),
      (pencilPolyCombo G (fun q => clockPolyOf B (C q)) i₀).coeff j.val =
        if j.val=0 then 1 else 0 := by
  let P (w : Fin k × Fin (B+1) → ℝ) : Prop := ∀ j : Fin (B+L+1),
    (pencilPolyCombo G (fun q => clockPolyOf B (fun i => w (q,i))) i₀).coeff j.val =
      if j.val=0 then 1 else 0
  unfold normalizer
  refine (exists_extend_iff_array addr _ v P (fun w => ?_)).trans ?_
  · have hG (q i) : Represents (pack t w v) (rename (freeIdx t) (g q i)) ((G q i).map Complex.ofRealHom) := by
      apply Represents.rename
      simpa [Function.comp_def] using hg q i
    have hb (q) := represents_ofRealArray (pack t w v) B (fun j => arr addr (q,j))
    simp only [arr_eval] at hb
    have he := combo_represents _ _ _ _ _ hG hb i₀
    simp only [P,allList_holds,List.mem_finRange,true_implies,ClockComplexExpr.eq_holds]
    apply forall_congr'; intro j
    rw [he j.val, coeff_map]
    by_cases hj : j.val=0 <;> simp [hj]
  · exact ⟨fun ⟨w,hw⟩ => ⟨fun q i => w (q,i),hw⟩,fun ⟨C,hC⟩ => ⟨fun a => C a.1 a.2,hC⟩⟩

section PathData
variable {ι A : Type} {s : A → ℕ} [DecidableEq A]
abbrev CRD (ι A : Type) (s : A → ℕ) := ClockPencilCoord ι A s
abbrev CPS (A : Type) (s : A → ℕ) := ClockPencilSupport A s

def interior {n k kt : ℕ} (L : ℕ)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (jl : ClockIndexList (CPS A s)) (jc : CPS A s × Bool ≃ Fin kt)
    (h : ClockRingExpr (Fin n)) (g : Fin k → CRD ι A s → ClockComplexPolyExpr (Fin n)) :
    ClockRingFormula n :=
  forallVar
    (implication (.conj (.sign .positive (.variable 0)) (.sign .positive (1-(.variable 0))))
      (extend true k
        (let f : Fin n → Fin (n+1+k) := fun i => freeIdx k i.succ
         let c' := fun q => c (ClockComplexExpr.real (.variable (boundIdx k q)))
         let G := fun q i => rename f (g q i)
         let H := path ks (h.rename f) (combo G c')
         let t := ClockComplexExpr.real (.variable (freeIdx k 0))
         ClockComplexExpr.matrixPositive jl.items jc (fun i j => evalAt L (H i j) t))))

theorem interior_holds [Fintype ι] [Fintype A] {n k kt : ℕ} (L : ℕ)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (jl : ClockIndexList (CPS A s)) (jc : CPS A s × Bool ≃ Fin kt)
    (h : ClockRingExpr (Fin n)) (g : Fin k → CRD ι A s → ClockComplexPolyExpr (Fin n))
    (v : Fin n → ℝ) (hh : h.eval v = 1/2) (G : Fin k → CRD ι A s → ℝ[X])
    (hg : ∀ q i, Represents v (g q i) ((G q i).map Complex.ofRealHom))
    (hdeg : ∀ q i, (G q i).natDegree ≤ L) :
    (interior L ks jl jc h g).Holds v ↔
      ∀ t : ℝ, 0<t → t<1 → ∃ C : Fin k → ℝ, ClockMatrixRealPositive
        (matrixPolyEval (polynomialHermitianPencil clockPathBasis (pencilPolyCombo G (fun q => Polynomial.C (C q)))) t) := by
  classical
  have huniv (a : ClockRingFormula (n+1)) :
      a.forallVar.Holds v ↔ ∀ t, a.Holds (Fin.cons t v) := by
    simp only [← holdsInReal_eq,forallVar_holdsIn]
  have himp (a b : ClockRingFormula (n+1)) (w : Fin (n+1) → ℝ) :
      (implication a b).Holds w ↔ (a.Holds w → b.Holds w) := by
    simp only [← holdsInReal_eq,implication_holdsIn]
  unfold interior
  simp only [huniv,himp,Holds,ClockSign.accepts,ClockRingExpr.eval_sub,ClockRingExpr.eval_one,ClockRingExpr.eval_variable,
    Fin.cons_zero,sub_pos,and_imp,exists_extend_holds]
  apply forall_congr'; intro t
  apply imp_congr_right; intro ht
  apply imp_congr_right; intro ht'
  apply exists_congr; intro w
  let v' := pack k w (Fin.cons t v)
  let f : Fin n → Fin (n+1+k) := fun i => freeIdx k i.succ
  have hf : v' ∘ f = v := by funext i; simp [v',f]
  have hG (q i) : Represents v' (rename f (g q i)) ((G q i).map Complex.ofRealHom) := by
    apply Represents.rename
    rw [hf]; exact hg q i
  let c' : Fin k → ClockComplexPolyExpr (Fin (n+1+k)) := fun q => c (ClockComplexExpr.real (.variable (boundIdx k q)))
  have hc (q : Fin k) : Represents v' (c' q) ((Polynomial.C (w q)).map Complex.ofRealHom) := by
    simpa [c',v',map_C] using represents_c v' (ClockComplexExpr.real (.variable (boundIdx k q)))
  have hhh : (h.rename f).eval v' = 1/2 := by rw [ClockRingExpr.eval_rename,hf,hh]
  let H := path ks (h.rename f) (combo (fun q i => rename f (g q i)) c')
  let r := polynomialHermitianPencil clockPathBasis (pencilPolyCombo G fun q => Polynomial.C (w q))
  have hH (i j) : Represents v' (H i j) (r i j) :=
    path_represents v' ks _ hhh _ _ (combo_represents v' _ _ G _ hG hc) i j
  have hD (i j) : (r i j).natDegree ≤ L := by
    apply pencil_natDegree
    intro a
    simpa using combo_natDegree (D := 0) G (fun q => Polynomial.C (w q)) hdeg (by simp) a
  let t' : ClockComplexExpr (Fin (n+1+k)) := ClockComplexExpr.real (.variable (freeIdx k 0))
  let Ht : Matrix (CPS A s) (CPS A s) (ClockComplexExpr (Fin (n+1+k))) := fun i j => evalAt L (H i j) t'
  change (ClockComplexExpr.matrixPositive jl.items jc Ht).Holds v' ↔
    ClockMatrixRealPositive (matrixPolyEval r t)
  rw [ClockComplexExpr.matrixPositive_holds jl.items jl.nodup jl.complete jc Ht v']
  suffices ClockComplexExpr.evalMat v' Ht = matrixPolyEval r t by rw [this]
  apply Matrix.ext; intro i j
  change (evalAt L (H i j) t').eval v' = (r i j).eval (t:ℂ)
  rw [represents_evalAt L (hH i j) (hD i j)]
  simp [t',v']

abbrev EndpointVars (J : Type) (k D : ℕ) :=
  (Fin k × Fin (D+1)) ⊕ (Bool × J × J × Bool)

def endpoint {n k kt km : ℕ} (L D : ℕ) (right : Bool)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (jl : ClockIndexList (CPS A s)) (jc : CPS A s × Bool ≃ Fin kt)
    (ja : EndpointVars (CPS A s) k D ≃ Fin km)
    (js : List (CPS A s → Fin (D+1)))
    (h : ClockRingExpr (Fin n)) (g : Fin k → CRD ι A s → ClockComplexPolyExpr (Fin n)) :
    ClockRingFormula n :=
  extend true km
    (let f : Fin n → Fin (n+km) := freeIdx km
     let c' := fun q => ofRealArray D (fun j => arr ja (.inl (q,j)))
     let G := combo (fun q i => rename f (g q i)) c'
     let H := path ks (h.rename f) G
     let M : Bool → Matrix (CPS A s) (CPS A s) (ClockComplexExpr (Fin (n+km))) :=
       fun b i j => (arr ja (.inr (b,i,j,false)),arr ja (.inr (b,i,j,true)))
     let T := fun i j =>
       if right then truncSubst (L+D) (H i j) (sub (c .one) x) else H i j
     let w := evalAt (L+D) (G clockScalarCoord) (if right then .one else .zero)
     .conj (.sign .positive w.1)
       (anyList js fun rd => ClockComplexExpr.matrixEndpoint jl.items jc
         (fun d i j => T i j d) D (M false) (M true) rd))

theorem endpoint_holds [Fintype ι] [Fintype A] {n k kt km : ℕ} (L D : ℕ) (right : Bool)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (jl : ClockIndexList (CPS A s)) (jc : CPS A s × Bool ≃ Fin kt)
    (ja : EndpointVars (CPS A s) k D ≃ Fin km)
    (js : List (CPS A s → Fin (D+1))) (hjs : ListComplete js)
    (h : ClockRingExpr (Fin n)) (g : Fin k → CRD ι A s → ClockComplexPolyExpr (Fin n))
    (v : Fin n → ℝ) (hh : h.eval v = 1/2) (G : Fin k → CRD ι A s → ℝ[X])
    (hg : ∀ q i, Represents v (g q i) ((G q i).map Complex.ofRealHom))
    (hdeg : ∀ q i, (G q i).natDegree ≤ L) :
    (endpoint L D right ks jl jc ja js h g).Holds v ↔
      ∃ (C : Fin k → Fin (D+1) → ℝ) (U V : ClockRealMatrix (CPS A s) (CPS A s))
        (ord : CPS A s → Fin (D+1)),
        let cc := fun q => clockPolyOf D (C q)
        let H := polynomialHermitianPencil clockPathBasis (pencilPolyCombo G cc)
        0 < (pencilPolyCombo G cc clockScalarCoord).eval (if right then 1 else 0) ∧
        ClockRealEndpointTest (matrixPolyTaylor (if right then matrixPolyFlip H else H))
          D (clockMatrixFromReIm U) (clockMatrixFromReIm V) ord := by
  classical
  let re (w : EndpointVars (CPS A s) k D → ℝ) : Bool → ClockRealMatrix (CPS A s) (CPS A s) :=
    fun b i j => (w (.inr (b,i,j,false)),w (.inr (b,i,j,true)))
  let co (w : EndpointVars (CPS A s) k D → ℝ) := fun q => clockPolyOf D (fun i => w (.inl (q,i)))
  let Psi (w : EndpointVars (CPS A s) k D → ℝ) :=
    let H := polynomialHermitianPencil clockPathBasis (pencilPolyCombo G (co w))
    0 < (pencilPolyCombo G (co w) clockScalarCoord).eval (if right then 1 else 0) ∧
    ∃ ord, ClockRealEndpointTest (matrixPolyTaylor (if right then matrixPolyFlip H else H))
      D (clockMatrixFromReIm (re w false)) (clockMatrixFromReIm (re w true)) ord
  unfold endpoint
  refine (exists_extend_iff_array ja _ v Psi (fun w => ?_)).trans ?_
  · let v' := pack km w v
    let f : Fin n → Fin (n+km) := freeIdx km
    have hv : v' ∘ f = v := by funext i; simp [v',f]
    let c' : Fin k → ClockComplexPolyExpr (Fin (n+km)) :=
      fun q => ofRealArray D (fun j => arr ja (.inl (q,j)))
    let M : Bool → Matrix (CPS A s) (CPS A s) (ClockComplexExpr (Fin (n+km))) :=
      fun b i j => (arr ja (.inr (b,i,j,false)),arr ja (.inr (b,i,j,true)))
    have hM (b : Bool) : ClockComplexExpr.evalMat v' (M b) = clockMatrixFromReIm (re (w ∘ ja) b) := by
      apply Matrix.ext; intro i j
      apply Complex.ext <;> simp [ClockComplexExpr.evalMat,ClockComplexExpr.eval,M,v',clockMatrixFromReIm,re]
    have hG (q i) : Represents v' (rename f (g q i)) ((G q i).map Complex.ofRealHom) := by
      apply Represents.rename
      rw [hv]; exact hg q i
    have hc (q : Fin k) : Represents v' (c' q) ((co (w ∘ ja) q).map Complex.ofRealHom) := by
      simpa [c',v',co,Function.comp_def] using
        represents_ofRealArray v' D (fun j => arr ja (.inl (q,j)))
    have hhh : (h.rename f).eval v' = 1/2 := by rw [ClockRingExpr.eval_rename,hv,hh]
    let combo' := combo (fun q i => rename f (g q i)) c'
    let H := path ks (h.rename f) combo'
    let pol := pencilPolyCombo G (co (w ∘ ja))
    let r := polynomialHermitianPencil clockPathBasis pol
    have hco (i) : Represents v' (combo' i) ((pol i).map Complex.ofRealHom) :=
      combo_represents v' _ _ G _ hG hc i
    have hH (i j) : Represents v' (H i j) (r i j) :=
      path_represents v' ks _ hhh _ _ hco i j
    have hpD (i) : (pol i).natDegree ≤ L+D :=
      combo_natDegree G _ hdeg (fun _ => clockPolyOf_degree ..) i
    have hD (i j) : (r i j).natDegree ≤ L+D := pencil_natDegree _ _ _ hpD i j
    let flipZ : ClockComplexPolyExpr (Fin (n+km)) := sub (c .one) x
    have hflip : Represents v' flipZ (1-X) := (ClockClockResidualSyntax.represents_one v').sub (represents_x v')
    let T : ℕ → Matrix (CPS A s) (CPS A s) (ClockComplexExpr (Fin (n+km))) :=
      fun j i i' => (if right then truncSubst (L+D) (H i i') flipZ else H i i') j
    let z : ClockComplexExpr (Fin (n+km)) := if right then .one else .zero
    let ww := evalAt (L+D) (combo' clockScalarCoord) z
    have hT (j) : ClockComplexExpr.evalMat v' (T j) =
        matrixPolyTaylor (if right then matrixPolyFlip r else r) j := by
      apply Matrix.ext; intro i i'
      cases right
      · exact hH i i' j
      · exact represents_truncSubst (L+D) (hH i i') hflip (hD i i') j
    have hz : z.eval v' = ((if right then 1 else 0 : ℝ):ℂ) := by cases right <;> simp [z]
    have hw : (ww.eval v').re = (pol clockScalarCoord).eval (if right then 1 else 0) := by
      have hh' := represents_evalAt (L+D) (hco clockScalarCoord)
        (natDegree_map_le.trans (hpD _)) z
      change ww.eval v' = _ at hh'
      rw [hh',hz]
      change (((pol clockScalarCoord).map Complex.ofRealHom).eval (Complex.ofRealHom (if right then 1 else 0))).re = _
      rw [eval_map_apply]
      rfl
    change (.conj (.sign .positive ww.1)
      (anyList js fun rd => ClockComplexExpr.matrixEndpoint jl.items jc T D (M false) (M true) rd) :
      ClockRingFormula (n+km)).Holds v' ↔ _
    rw [Holds, anyList_holds]
    have hsingle (d : CPS A s → Fin (D+1)) :=
      ClockComplexExpr.matrixEndpoint_holds jl.items jl.nodup jl.complete jc T D (M false) (M true) d v'
    simp only [hsingle,hM,hT,Psi]
    have hj : ∀ d, d ∈ js := hjs
    simp only [hj,true_and,Holds,ClockSign.accepts]
    change (0 < (ww.eval v').re ∧ _) ↔ _
    rw [hw]
  · constructor
    · rintro ⟨w,hp,d,hd⟩
      exact ⟨fun q j => w (.inl (q,j)),re w false,re w true,d,hp,hd⟩
    · rintro ⟨C,U,V,d,hp,hd⟩
      let w : EndpointVars (CPS A s) k D → ℝ
        | .inl (q,i) => C q i
        | .inr (b,i,j,t) => if t then (if b then V else U) i j |>.2
          else (if b then V else U) i j |>.1
      have hr (b) : re w b = if b then V else U := by
        apply Matrix.ext; intro i j
        rfl
      exact ⟨w,hp,d,by simpa only [hr,Bool.false_eq_true,ite_false,ite_true] using hd⟩

end PathData
end ClockFinitePencilSyntax
end Vienna46
