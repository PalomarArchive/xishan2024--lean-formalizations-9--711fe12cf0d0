module
public import Vienna46.MatrixPencilGluing
public import Vienna46.FinitePencilEndpointTests
public import Vienna46.MatrixBernsteinEventualPSD

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
open Polynomial Filter Topology
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]

omit [DecidableEq J] [Fintype A] [Fintype J] in
theorem polynomialPencil_taylor_isHermitian (E : I → Matrix J J ℂ)
    (hE : ∀ i, (E i).IsHermitian) (w : I → ℝ[X]) (n : ℕ) :
    (matrixPolyTaylor (polynomialHermitianPencil E w) n).IsHermitian := by
  rw [polynomialHermitianPencil_taylor]
  exact hermitianPencil_isHermitian _ hE _

omit [DecidableEq J] [Fintype A] [Fintype J] in
theorem polynomialPencil_eval_isHermitian (E : I → Matrix J J ℂ)
    (hE : ∀ i, (E i).IsHermitian) (w : I → ℝ[X]) (t : ℝ) :
    (matrixPolyEval (polynomialHermitianPencil E w) t).IsHermitian := by
  rw [polynomialHermitianPencil_eval]
  exact hermitianPencil_isHermitian _ hE _

omit [Fintype A] [DecidableEq J] in
theorem polynomialPencil_posDef_near (E : I → Matrix J J ℂ)
    (hE : ∀ i, (E i).IsHermitian) (w : I → ℝ[X]) (x : ℝ)
    (hX : (matrixPolyEval (polynomialHermitianPencil E w) x).PosDef) :
    ∃ r>0, ∀ t, |t-x|<r → (matrixPolyEval (polynomialHermitianPencil E w) t).PosDef := by
  classical
  let F := matrixPolyEval (polynomialHermitianPencil E w)
  have hcont (i j : J) : Continuous (fun t : ℝ=>F t i j) := by
    change Continuous (fun t : ℝ=>(polynomialHermitianPencil E w i j).eval (t:ℂ))
    exact (Polynomial.continuous _).comp Complex.continuous_ofReal
  obtain ⟨ε,hε,hmargin⟩ := matrixPosDef_compact_family_margin F {x} isCompact_singleton
    (Set.singleton_nonempty x) hcont (by simpa)
  have ho (i j : J) : IsOpen {t : ℝ | ‖F t i j-F x i j‖<ε} :=
    isOpen_lt (((hcont i j).sub continuous_const).norm) continuous_const
  have hO : IsOpen (⋂ i : J, ⋂ j : J, {t : ℝ | ‖F t i j-F x i j‖<ε}) :=
    isOpen_iInter_of_finite (fun i=>isOpen_iInter_of_finite (ho i))
  have hXO : x∈ (⋂ i : J, ⋂ j : J, {t : ℝ | ‖F t i j-F x i j‖<ε}) := by simp [hε]
  obtain ⟨r,hr,H⟩ := Metric.isOpen_iff.1 hO x hXO
  refine ⟨r,hr,fun t ht=>hmargin x (by simp) (F t) (polynomialPencil_eval_isHermitian E hE w t) ?_⟩
  intro i j
  have hB := H (show t∈Metric.ball x r from by simpa [Metric.mem_ball,Real.dist_eq] using ht)
  exact ((Set.mem_iInter.1 ((Set.mem_iInter.1 hB) i)) j).le

omit [Fintype I] [Fintype J] [Fintype A] [DecidableEq J] in
theorem positivePoly_near (p : ℝ[X]) (x : ℝ) (hx : 0<p.eval x) :
    ∃ r>0, ∀ t, |t-x|<r → 0<p.eval t := by
  have ho : IsOpen {t : ℝ | 0<p.eval t} := isOpen_lt continuous_const (Polynomial.continuous _)
  obtain ⟨r,hr,H⟩ := Metric.isOpen_iff.1 ho x hx
  exact ⟨r,hr,fun t ht=>H (by simpa [Metric.mem_ball,Real.dist_eq] using ht)⟩

#print axioms Vienna46.polynomialPencil_posDef_near

theorem polynomialPencil_endpoint_left_near (E : I → Matrix J J ℂ)
    (hE : ∀ i, (E i).IsHermitian) (w : I → ℝ[X]) (D : ℕ)
    (U V : Matrix J J ℂ) (d : J → ℕ)
    (hL : bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E w)) D U V d) :
    ∃ r>0, ∀ t, 0<t → t<r → (matrixPolyEval (polynomialHermitianPencil E w) t).PosDef := by
  classical
  let F := polynomialHermitianPencil E w
  let D' := D+Finset.univ.sup (fun x : J×J=>(F x.1 x.2).natDegree)
  have hD (i j : J) : (F i j).natDegree≤D' :=
    (Finset.le_sup (f:=fun x : J×J=>(F x.1 x.2).natDegree) (Finset.mem_univ (i,j))).trans (Nat.le_add_left _ _)
  obtain ⟨r,hr,H⟩ := hL.eval_near D' (D+1) hD (by dsimp [D']; omega) (fun x=>Nat.lt_succ_of_le (hL.2.1 x))
  refine ⟨r,hr,fun t ht htr=>H t ht htr.le _ (polynomialPencil_eval_isHermitian E hE w t) ?_⟩
  intro i j
  simp [pow_nonneg ht.le]

theorem polynomialPencil_endpoint_right_near (E : I → Matrix J J ℂ)
    (hE : ∀ i, (E i).IsHermitian) (w : I → ℝ[X]) (D : ℕ)
    (U V : Matrix J J ℂ) (d : J → ℕ)
    (hR : bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E w))) D U V d) :
    ∃ r>0, ∀ t, t<1 → 1-t<r → (matrixPolyEval (polynomialHermitianPencil E w) t).PosDef := by
  rw [polynomialHermitianPencil_flip] at hR
  obtain ⟨r,hr,H⟩ := polynomialPencil_endpoint_left_near E hE _ D U V d hR
  refine ⟨r,hr,fun t ht htr=>?_⟩
  have h := H (1-t) (sub_pos.mpr ht) htr
  rw [← polynomialHermitianPencil_flip,matrixPolyEval_flip,sub_sub_cancel] at h
  exact h

/-- The bounded endpoint tests and pointwise interior tests give a single
normalized polynomial kernel vector with definite interior and the same
bounded flags at both endpoints. -/
theorem normalized_pencil_of_finite_tests (E : I → Matrix J J ℂ)
    (hE : ∀ i, (E i).IsHermitian) (T : Matrix A I ℝ[X]) (i₀ : I) (D : ℕ)
    (j₀ : J)
    (hScalar : ∀ (w : I → ℝ[X]) (t : ℝ),
      matrixPolyEval (polynomialHermitianPencil E w) t j₀ j₀ = (((w i₀).eval t : ℝ) : ℂ))
    (hTests : FinitePencilEndpointTests E T i₀ D) :
    ∃ w : I → ℝ[X], T *ᵥ w=0 ∧ w i₀=1 ∧
      (∀ t : ℝ, 0<t → t<1 → (matrixPolyEval (polynomialHermitianPencil E w) t).PosDef) ∧
      ∃ (UL VL UR VR : Matrix J J ℂ) (dL dR : J → ℕ),
        bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E w)) D UL VL dL ∧
        bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E w))) D UR VR dR := by
  classical
  let z₀ := intervalCenterZero
  let z₁ := intervalCenterOne
  have hz : z₀≠z₁ := by
    intro H
    have h : (0:ℝ)=1 := congrArg Subtype.val H
    norm_num at h
  obtain ⟨⟨w₀,hw₀,hs₀⟩,hInt,⟨wL,UL,VL,dL,hwL,hpL,hL⟩,⟨wR,UR,VR,dR,hwR,hpR,hR⟩⟩ := hTests
  obtain ⟨a,ha,HL⟩ := polynomialPencil_endpoint_left_near E hE wL D UL VL dL hL
  obtain ⟨b,hb,HR⟩ := polynomialPencil_endpoint_right_near E hE wR D UR VR dR hR
  have hx₀ (x : UnitIntervalCenter) (h : x≠z₀) : 0<x.val :=
    lt_of_le_of_ne x.property.1 (fun H=>h (Subtype.ext H.symm))
  have hx₁ (x : UnitIntervalCenter) (h : x≠z₁) : x.val<1 :=
    lt_of_le_of_ne x.property.2 (fun H=>h (Subtype.ext H))
  have fam (x : UnitIntervalCenter) :
      ∃ (w : I → ℝ[X]) (r : ℝ), 0<r ∧ T *ᵥ w=0 ∧
        (x=z₀ → w=wL) ∧ (x=z₁ → w=wR) ∧
        (∀ t, |t-x.val|<r → 0<(w i₀).eval t) ∧
        (∀ t, |t-x.val|<r → 0<t → t<1 →
          (matrixPolyEval (polynomialHermitianPencil E w) t).PosDef) := by
    by_cases x0 : x=z₀
    · subst x
      obtain ⟨ρ,hρ,Hρ⟩ := positivePoly_near (wL i₀) 0 hpL
      refine ⟨wL,min a ρ,lt_min ha hρ,hwL,fun _=>rfl,fun h=>(hz h).elim,?_,?_⟩
      · exact fun t ht=>Hρ t (ht.trans_le (min_le_right _ _))
      · intro t ht ht0 _
        apply HL t ht0
        have H := ht.trans_le (min_le_left a ρ)
        change |t-0|<a at H
        exact lt_of_le_of_lt (by simpa using le_abs_self t) H
    · by_cases x1 : x=z₁
      · subst x
        obtain ⟨ρ,hρ,Hρ⟩ := positivePoly_near (wR i₀) 1 hpR
        refine ⟨wR,min b ρ,lt_min hb hρ,hwR,fun h=>(x0 h).elim,fun _=>rfl,?_,?_⟩
        · exact fun t ht=>Hρ t (ht.trans_le (min_le_right _ _))
        · intro t ht _ ht1
          apply HR t ht1
          have H := ht.trans_le (min_le_left b ρ)
          change |t-1|<b at H
          rwa [abs_of_neg (sub_neg.mpr ht1),neg_sub] at H
      · obtain ⟨w,hw,hP⟩ := hInt x.val (hx₀ x x0) (hx₁ x x1)
        have hPos : 0<(w i₀).eval x.val := by
          have H := hP.diag_pos (i:=j₀)
          rw [hScalar] at H
          exact_mod_cast H
        obtain ⟨ρ,hρ,Hρ⟩ := positivePoly_near (w i₀) x.val hPos
        obtain ⟨δ,hδ,Hδ⟩ := polynomialPencil_posDef_near E hE w x.val hP
        exact ⟨w,min δ ρ,lt_min hδ hρ,hw,fun h=>(x0 h).elim,fun h=>(x1 h).elim,
          fun t ht=>Hρ t (ht.trans_le (min_le_right _ _)),
          fun t ht _ _=>Hδ t (ht.trans_le (min_le_left _ _))⟩
  choose w ρ hρ hw hAtL hAtR hp hNear using fam
  let r (x : UnitIntervalCenter) : ℝ :=
    min (ρ x/2) (min (if x=z₀ then 1 else |0-x.val|/2) (if x=z₁ then 1 else |1-x.val|/2))
  have hr (x : UnitIntervalCenter) : 0<r x := by
    apply lt_min (by linarith [hρ x])
    apply lt_min
    · by_cases H : x=z₀
      · simp [H]
      · rw [ite_eq_right H]
        exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (hx₀ x H).ne))
    · by_cases H : x=z₁
      · simp [H]
      · rw [ite_eq_right H]
        exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (hx₁ x H).ne'))
  have hrρ (x : UnitIntervalCenter) : r x<ρ x := by
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hρ x])
  have hr0 (x : UnitIntervalCenter) (hx : x≠z₀) : r x < |0-x.val| := by
    have H : 0 < |0-x.val| := abs_pos.mpr (sub_ne_zero.mpr (hx₀ x hx).ne)
    have HH : r x ≤ |0-x.val|/2 := (min_le_right _ _).trans (by rw [ite_eq_right hx]; exact min_le_left _ _)
    linarith
  have hr1 (x : UnitIntervalCenter) (hx : x≠z₁) : r x < |1-x.val| := by
    have H : 0 < |1-x.val| := abs_pos.mpr (sub_ne_zero.mpr (hx₁ x hx).ne')
    have HH : r x ≤ |1-x.val|/2 := (min_le_right _ _).trans (by rw [ite_eq_right hx]; exact min_le_right _ _)
    linarith
  have hL' : bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E (w z₀))) D UL VL dL := by
    rw [hAtL z₀ rfl]; exact hL
  have hR' : bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E (w z₁)))) D UR VR dR := by
    rw [hAtR z₁ rfl]; exact hR
  obtain ⟨v,hv,hvs,hPD,hvL,hvR⟩ := matrixPencil_gluing (polynomialMatrixKernel T) i₀ w₀ w
    hw₀ hs₀ hw r hr hr0 hr1 (fun x t ht=>hp x t (ht.trans_lt (hrρ x))) E hE
    (fun x t ht h0 h1=>hNear x t (ht.trans (hrρ x)) h0 h1) D (D+1) (Nat.succ_pos D)
    UL VL UR VR dL dR hL' hR' (fun i=>Nat.lt_succ_of_le (hL'.2.1 i)) (fun i=>Nat.lt_succ_of_le (hR'.2.1 i))
  exact ⟨v,hv,hvs,hPD,UL,VL,UR,VR,dL,dR,hvL,hvR⟩

#print axioms Vienna46.normalized_pencil_of_finite_tests


theorem psd_bernstein_pencil_of_finite_tests (E : I → Matrix J J ℂ)
    (hE : ∀ i, (E i).IsHermitian) (T : Matrix A I ℝ[X]) (i₀ : I) (D : ℕ)
    (j₀ : J)
    (hScalar : ∀ (w : I → ℝ[X]) (t : ℝ),
      matrixPolyEval (polynomialHermitianPencil E w) t j₀ j₀ = (((w i₀).eval t:ℝ):ℂ))
    (hTests : FinitePencilEndpointTests E T i₀ D) :
    ∃ (w : I → ℝ[X]) (B N₀ : ℕ), T *ᵥ w=0 ∧ w i₀=1 ∧ B<N₀ ∧
      (∀ i j, (polynomialHermitianPencil E w i j).natDegree≤B) ∧
      ∀ N≥N₀, ∀ k≤N,
        (endpointBernMatrix (matrixPolyTaylor (polynomialHermitianPencil E w)) B N k).PosSemidef := by
  classical
  obtain ⟨w,hw,hs,hInterior,UL,VL,UR,VR,dL,dR,hL,hR⟩ :=
    normalized_pencil_of_finite_tests E hE T i₀ D j₀ hScalar hTests
  let F := polynomialHermitianPencil E w
  let B := D+Finset.univ.sup (fun x : J×J=>(F x.1 x.2).natDegree)
  have hB (i j : J) : (F i j).natDegree≤B :=
    (Finset.le_sup (f:=fun x : J×J=>(F x.1 x.2).natDegree) (Finset.mem_univ (i,j))).trans (Nat.le_add_left _ _)
  have hH := polynomialPencil_taylor_isHermitian E hE w
  have hHR : ∀ n, (matrixPolyTaylor (matrixPolyFlip F) n).IsHermitian := by
    dsimp [F]
    rw [polynomialHermitianPencil_flip]
    exact polynomialPencil_taylor_isHermitian E hE _
  have hL' : bernsteinEndpointFlag (matrixPolyTaylor F) B UL VL dL :=
    ⟨hL.1,fun i=>(hL.2.1 i).trans (Nat.le_add_right _ _),hL.2.2⟩
  have hR' : bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip F)) B UR VR dR :=
    ⟨hR.1,fun i=>(hR.2.1 i).trans (Nat.le_add_right _ _),hR.2.2⟩
  obtain ⟨N₀,hB₀,hPSD⟩ := matrixPolyBernstein_eventually_psd F B hB hH hHR hInterior
    UL VL UR VR dL dR hL' hR'
  exact ⟨w,B,N₀,hw,hs,hB₀,hB,hPSD⟩

#print axioms Vienna46.psd_bernstein_pencil_of_finite_tests

end Vienna46

