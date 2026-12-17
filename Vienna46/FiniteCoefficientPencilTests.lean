module
public import Vienna46.FinitePencilEndpointTests
public import Vienna46.FiniteKernelCombination
public import Vienna46.ScalarBezoutDegree

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
open Polynomial
variable {I J A K : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]

noncomputable def pencilPolyCombo [Fintype K] (g : K → I → ℝ[X]) (c : K → ℝ[X]) : I → ℝ[X] :=
  ∑ k, c k • g k

omit [Fintype I] [Fintype J] [Fintype A] [DecidableEq J] in
theorem pencilPolyCombo_apply [Fintype K] (g : K → I → ℝ[X]) (c : K → ℝ[X]) (x : I) :
    pencilPolyCombo g c x = ∑ k, c k*g k x := by
  simp only [pencilPolyCombo,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit [Fintype I] [Fintype A] in
theorem bernsteinEndpointFlag_jet_congr (H H' : ℕ → Matrix J J ℂ) (D : ℕ)
    (U V : Matrix J J ℂ) (d : J → ℕ) (hEq : ∀ n≤D, H n=H' n)
    (h : bernsteinEndpointFlag H D U V d) :
    bernsteinEndpointFlag H' D U V d := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro n x y hn
    rw [← hEq n (hn.le.trans (max_le (h.2.1 x) (h.2.1 y)))]
    exact h.2.2.1 n x y hn
  · have HE : endpointLeadingEntry (fun j=>Uᴴ*H j*U) d =
        endpointLeadingEntry (fun j=>Uᴴ*H' j*U) d := by
      funext x y
      simp only [endpointLeadingEntry,hEq _ (h.2.1 x)]
    rw [← HE]
    exact h.2.2.2

omit [Fintype A] in
theorem bounded_pencil_left_generator [Fintype K] (E : I → Matrix J J ℂ)
    (g : K → I → ℝ[X]) (w : I → ℝ[X]) (D : ℕ) (i₀ : I)
    (U V : Matrix J J ℂ) (d : J → ℕ)
    (h : bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E w)) D U V d)
    (hw : w∈Submodule.span ℝ[X] (Set.range g)) (hp : 0<(w i₀).eval 0) :
    ∃ c : K → ℝ[X], (∀ k, (c k).natDegree≤D) ∧ 0<(pencilPolyCombo g c i₀).eval 0 ∧
      bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E (pencilPolyCombo g c))) D U V d := by
  obtain ⟨c,hc,hjet⟩ := polynomialKernel_generator_jets g w D hw
  have H (x : I) (j : ℕ) (hj : j≤D) : (pencilPolyCombo g c x).coeff j=(w x).coeff j := by
    rw [pencilPolyCombo_apply]
    exact hjet x j hj
  refine ⟨c,hc,?_,?_⟩
  · rw [← coeff_zero_eq_eval_zero,H _ _ (Nat.zero_le _),coeff_zero_eq_eval_zero]; exact hp
  · apply bernsteinEndpointFlag_jet_congr _ _ D U V d _ h
    intro n hn
    rw [matrixPolyTaylor_pencil,matrixPolyTaylor_pencil]
    simp only [H _ _ hn]

omit [Fintype A] in
theorem bounded_pencil_right_generator [Fintype K] (E : I → Matrix J J ℂ)
    (g : K → I → ℝ[X]) (w : I → ℝ[X]) (D : ℕ) (i₀ : I)
    (U V : Matrix J J ℂ) (d : J → ℕ)
    (h : bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E w))) D U V d)
    (hw : w∈Submodule.span ℝ[X] (Set.range g)) (hp : 0<(w i₀).eval 1) :
    ∃ c : K → ℝ[X], (∀ k, (c k).natDegree≤D) ∧ 0<(pencilPolyCombo g c i₀).eval 1 ∧
      bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E (pencilPolyCombo g c)))) D U V d := by
  classical
  let g' (k : K) (x : I) := (g k x).comp (1-X)
  let w' (x : I) := (w x).comp (1-X)
  have wEq (c : K → ℝ[X]) (x : I) :
      (pencilPolyCombo g c x).comp (1-X) =
        pencilPolyCombo g' (fun k=>(c k).comp (1-X)) x := by
    simp [pencilPolyCombo_apply,Polynomial.sum_comp,mul_comp,g']
  have hw' : w'∈Submodule.span ℝ[X] (Set.range g') := by
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ[X]).1 hw
    refine (Submodule.mem_span_range_iff_exists_fun ℝ[X]).2 ⟨fun k=>(a k).comp (1-X),?_⟩
    funext x
    change pencilPolyCombo g' (fun k=>(a k).comp (1-X)) x = _
    rw [← wEq]
    exact congrArg (fun p : ℝ[X] => p.comp (1-X)) (congrFun ha x)
  rw [matrixPolyFlip_pencil] at h
  have hp' : 0<(w' i₀).eval 0 := by simpa [w',eval_comp] using hp
  obtain ⟨c,hc,hpos,hflag⟩ := bounded_pencil_left_generator E g' w' D i₀ U V d h hw' hp'
  let a (k : K) := (c k).comp (1-X)
  have ha (k : K) : (a k).natDegree≤D := by
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (hc k)
      ((natDegree_sub_le (p:=1) (q:=X)).trans (by simp))).trans_eq (mul_one _))
  have HE : (fun x=>(pencilPolyCombo g a x).comp (1-X))=pencilPolyCombo g' c := by
    funext x
    rw [wEq]
    simp only [a,polynomial_inward_reflection_involution]
  have HP := congrArg (fun v : I → ℝ[X] => (v i₀).eval 0) HE
  change ((pencilPolyCombo g a i₀).comp (1-X)).eval 0=(pencilPolyCombo g' c i₀).eval 0 at HP
  simp [eval_comp] at HP
  refine ⟨a,ha,by rwa [HP],?_⟩
  rw [matrixPolyFlip_pencil,HE]
  exact hflag

/-- Only bounded real coefficient vectors, bounded polynomial coefficient
vectors, basis matrices, and a finite set of labels enter this test. -/
def FiniteCoefficientPencilTests (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (L D : ℕ) : Prop :=
  ∃ k≤Fintype.card I*(L+1), ∃ g : Fin k → I → ℝ[X],
    (∀ q x, (g q x).natDegree≤L) ∧ (∀ q, T *ᵥ (g q)=0) ∧
    (∃ c : Fin k → ℝ[X], (∀ q, (c q).natDegree≤Fintype.card I*(L+1)*(L+1)) ∧
      pencilPolyCombo g c i₀=1) ∧
    (∀ t : ℝ, 0<t → t<1 → ∃ c : Fin k → ℝ,
      (matrixPolyEval (polynomialHermitianPencil E (pencilPolyCombo g (fun q=>C (c q)))) t).PosDef) ∧
    (∃ (c : Fin k → ℝ[X]) (U V : Matrix J J ℂ) (d : J → ℕ),
      (∀ q, (c q).natDegree≤D) ∧ 0<(pencilPolyCombo g c i₀).eval 0 ∧
      bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E (pencilPolyCombo g c))) D U V d) ∧
    (∃ (c : Fin k → ℝ[X]) (U V : Matrix J J ℂ) (d : J → ℕ),
      (∀ q, (c q).natDegree≤D) ∧ 0<(pencilPolyCombo g c i₀).eval 1 ∧
      bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E (pencilPolyCombo g c)))) D U V d)

theorem finiteCoefficientPencilTests_iff (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (d D : ℕ) (hD : ∀ a x, (T a x).natDegree≤d) :
    FiniteCoefficientPencilTests E T i₀ (Fintype.card I*d) D ↔ FinitePencilEndpointTests E T i₀ D := by
  classical
  constructor
  · rintro ⟨k,_,g,_,hg,⟨c,_,hc⟩,hInt,⟨cL,UL,VL,dL,_,hL,HL⟩,⟨cR,UR,VR,dR,_,hR,HR⟩⟩
    have Hker (a : Fin k → ℝ[X]) : T *ᵥ pencilPolyCombo g a=0 := by
      have H : pencilPolyCombo g a ∈ polynomialMatrixKernel T :=
        Submodule.sum_mem _ (fun q _=>Submodule.smul_mem _ _ (show g q∈polynomialMatrixKernel T from hg q))
      exact H
    refine ⟨⟨pencilPolyCombo g c,Hker _,hc⟩,?_,
      ⟨pencilPolyCombo g cL,UL,VL,dL,Hker _,hL,HL⟩,⟨pencilPolyCombo g cR,UR,VR,dR,Hker _,hR,HR⟩⟩
    intro t ht ht'
    obtain ⟨a,ha⟩ := hInt t ht ht'
    exact ⟨_,Hker _,ha⟩
  · rintro ⟨⟨w,hw,hi⟩,hInt,⟨wL,UL,VL,dL,hwL,hpL,hL⟩,⟨wR,UR,VR,dR,hwR,hpR,hR⟩⟩
    obtain ⟨k,hk,g,hdeg,hgen⟩ := polynomialMatrixKernel_finite_generators T d hD
    have hg (q : Fin k) : T *ᵥ g q=0 := by
      have H : g q∈polynomialMatrixKernel T := hgen ▸ Submodule.subset_span ⟨q,rfl⟩
      exact H
    have Hmem (v : I → ℝ[X]) (hv : T *ᵥ v=0) : v∈Submodule.span ℝ[X] (Set.range g) :=
      hgen ▸ (show v∈polynomialMatrixKernel T from hv)
    have hsc : ∃ a : Fin k → ℝ[X], ∑ q, a q*g q i₀=1 := by
      obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ[X]).1 (Hmem w hw)
      have H : pencilPolyCombo g a i₀ = w i₀ := congrFun ha i₀
      rw [pencilPolyCombo_apply,hi] at H
      exact ⟨a,H⟩
    obtain ⟨c,hc,hcd⟩ := scalar_unit_row_manuscript_bound (fun q=>g q i₀)
      (by simpa using hk) (fun q=>hdeg q i₀) hsc
    obtain ⟨cL,hcL,hpL',hL'⟩ := bounded_pencil_left_generator E g wL D i₀ UL VL dL hL (Hmem wL hwL) hpL
    obtain ⟨cR,hcR,hpR',hR'⟩ := bounded_pencil_right_generator E g wR D i₀ UR VR dR hR (Hmem wR hwR) hpR
    refine ⟨k,hk,g,hdeg,hg,⟨c,hcd,by rw [pencilPolyCombo_apply]; exact hc⟩,?_,
      ⟨cL,UL,VL,dL,hcL,hpL',hL'⟩,⟨cR,UR,VR,dR,hcR,hpR',hR'⟩⟩
    intro t ht ht'
    obtain ⟨v,hv,hPD⟩ := hInt t ht ht'
    obtain ⟨a,ha⟩ := polynomialKernel_generator_values g v t (Hmem v hv)
    refine ⟨a,?_⟩
    rw [polynomialHermitianPencil_eval,show (fun x=>(pencilPolyCombo g (fun q=>C (a q)) x).eval t) =
      (fun x=>(v x).eval t) from funext (fun x=>by
        simpa only [pencilPolyCombo_apply,eval_finsetSum,eval_mul,eval_C] using ha x)]
    rwa [← polynomialHermitianPencil_eval]

#print axioms Vienna46.finiteCoefficientPencilTests_iff
end Vienna46

