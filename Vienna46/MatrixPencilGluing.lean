module
public import Vienna46.EndpointGluingAlgebra
public import Vienna46.MatrixCompactMarginOn

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial Filter Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

local notation "K₁" => Set.Icc (0:ℝ) 1
local notation "z₀" => intervalCenterZero
local notation "z₁" => intervalCenterOne

omit [DecidableEq J] in
theorem weighted_coordinate_bound {A : Type} [Fintype A] (R : A → I → ℝ[X])
    (E : I → Matrix J J ℂ) :
    ∃ K≥0, ∀ t∈K₁, ∀ j j',
      (∑ i, (∑ a, |(R a i).eval t|)*‖E i j j'‖)≤K := by
  classical
  have H (j j' : J) : ∃ B≥0, ∀ t∈K₁,
      (∑ i, (∑ a, |(R a i).eval t|)*‖E i j j'‖)≤B := by
    let g (t : ℝ) := ∑ i, (∑ a, |(R a i).eval t|)*‖E i j j'‖
    have hcont : Continuous g := by unfold g; fun_prop
    obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0,by norm_num⟩ : (K₁).Nonempty) hcont.continuousOn
    exact ⟨g x,by unfold g; positivity,fun _ ht=> hmax ht⟩
  choose B hB hBx using H
  refine ⟨∑ j : J, ∑ j' : J, B j j',Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun i' _ => hB i i')),?_⟩
  intro t ht j j'
  exact (hBx j j' t ht).trans <|
    (Finset.single_le_sum (f := B j) (fun i _ => hB j i) (Finset.mem_univ j')).trans <|
    (Finset.single_le_sum (f := fun i : J => ∑ i' : J, B i i')
      (fun i _ => Finset.sum_nonneg fun i' _ => hB i i') (Finset.mem_univ j))

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem unitIntervalPoly_bound (p : ℝ[X]) : ∃ b>0, ∀ t∈K₁, p.eval t≤b := by
  obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0,by norm_num⟩ : (K₁).Nonempty) p.continuous.continuousOn
  exact ⟨|p.eval x|+1,by positivity,fun t ht => (hmax ht).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

omit [Fintype I] [DecidableEq J] in
theorem polynomial_scaled_perturbation (U M S : Matrix J J ℂ) (p B e x y : ℝ)
    (hp : 0<p) (_hB : 0≤B) (_he : 0≤e) (hx : 0≤x) (hxy : x≤y)
    (hl : p*(e*B)≤1)
    (h : ∀ i j, ‖(Uᴴ*(M-S)*U) i j‖≤e*x*B) :
    ∀ i j, ‖(Uᴴ*((p • M)-(p • S))*U) i j‖≤y := by
  intro i j
  rw [← smul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos hp]
  calc
    _ ≤ p*(e*x*B) := mul_le_mul_of_nonneg_left (h i j) hp.le
    _ = (p*(e*B))*x := by ring
    _ ≤ 1*y := mul_le_mul hl hxy hx zero_le_one
    _ = _ := one_mul _

theorem matrixPencil_gluing (C : Submodule ℝ[X] (I → ℝ[X])) (i₀ : I)
    (v₀ : I → ℝ[X]) (v : UnitIntervalCenter → I → ℝ[X])
    (hv₀ : v₀∈C) (hUnit : v₀ i₀=1) (hv : ∀ x, v x∈C)
    (r : UnitIntervalCenter → ℝ) (hr : ∀ x, 0<r x)
    (h0 : ∀ x ≠ z₀, r x < |0-x.val|) (h1 : ∀ x ≠ z₁, r x < |1-x.val|)
    (hp : ∀ x t, |t-x.val|≤r x → 0<(v x i₀).eval t)
    (E : I → Matrix J J ℂ) (hE : ∀ i, (E i).IsHermitian)
    (hLocal : ∀ x t, |t-x.val|<r x → 0<t → t<1 →
      (matrixPolyEval (polynomialHermitianPencil E (v x)) t).PosDef)
    (D n : ℕ) (hn : 0<n) (U₀ V₀ U₁ V₁ : Matrix J J ℂ) (d₀ d₁ : J → ℕ)
    (hL : bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E (v z₀))) D U₀ V₀ d₀)
    (hR : bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E (v z₁)))) D U₁ V₁ d₁)
    (hn₀ : ∀ i, d₀ i<n) (hn₁ : ∀ i, d₁ i<n) :
    ∃ w : I → ℝ[X], w∈C ∧ w i₀=1 ∧
      (∀ t : ℝ, 0<t → t<1 → (matrixPolyEval (polynomialHermitianPencil E w) t).PosDef) ∧
      bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E w)) D U₀ V₀ d₀ ∧
      bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E w))) D U₁ V₁ d₁ := by
  classical
  let p (x : UnitIntervalCenter) := v x i₀
  let F (x : UnitIntervalCenter) := polynomialHermitianPencil E (v x)
  obtain ⟨S,f,hfN,hfS,hSum,hf,hEv₀,hEv₁,H⟩ :=
    normalized_kernel_splice_uniform C i₀ v₀ v r hr h0 h1 hv₀ hUnit hv hp n hn
  let g (t : ℝ) (i : I) := ∑ a : {x // x∈S}, f a t*(v a.val i).eval t
  let smooth (t : ℝ) := hermitianPencil E (g t)
  have hsmooth (t : ℝ) : smooth t=∑ a : {x // x∈S}, f a t • matrixPolyEval (F a.val) t := by
    simp only [smooth,g,F,polynomialHermitianPencil_eval,hermitianPencil_combination]
  have hsP (t : ℝ) (ht : 0<t) (ht' : t<1) : (smooth t).PosDef := by
    rw [hsmooth]
    apply posDef_of_pos_weighted_sum _ _ (fun a => hfN a t)
    · intro a ha
      exact hLocal a.val t (hfS a t ha.ne') ht ht'
    · by_contra! H
      have HZ (a : {x // x∈S}) : f a t=0 := le_antisymm (H a) (hfN a t)
      have HS := hSum t ⟨ht.le,ht'.le⟩
      simp [HZ] at HS
  have hsCont (i j : J) : ContinuousOn (fun t => smooth t i j) K₁ := by
    simp only [hsmooth,F,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,polynomialHermitianPencil_eval,
      hermitianPencil,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
    exact continuousOn_finsetSum _ fun a _ => (Complex.continuous_ofReal.comp_continuousOn (hf a)).mul
      (continuousOn_finsetSum _ fun l _ =>
        (Complex.continuous_ofReal.comp (v a.val l).continuous).continuousOn.mul continuousOn_const)
  let D₀ := max D (Finset.univ.sup fun z : J × J => (F z₀ z.1 z.2).natDegree)
  let D₁ := max D (Finset.univ.sup fun z : J × J => (matrixPolyFlip (F z₁) z.1 z.2).natDegree)
  have hd₀ (i j : J) : (F z₀ i j).natDegree≤D₀ :=
    (Finset.le_sup (f := fun z : J × J => (F z₀ z.1 z.2).natDegree) (Finset.mem_univ (i,j))).trans (le_max_right _ _)
  have hd₁ (i j : J) : (matrixPolyFlip (F z₁) i j).natDegree≤D₁ :=
    (Finset.le_sup (f := fun z : J × J => (matrixPolyFlip (F z₁) z.1 z.2).natDegree) (Finset.mem_univ (i,j))).trans (le_max_right _ _)
  obtain ⟨δ₀,hδ₀,Hnear₀⟩ := hL.eval_near D₀ n hd₀ (le_max_left _ _) hn₀
  obtain ⟨δ₁,hδ₁,Hnear₁⟩ := hR.eval_near D₁ n hd₁ (le_max_left _ _) hn₁
  obtain ⟨g₀,hg₀,hgerm₀⟩ := Metric.mem_nhds_iff.mp hEv₀
  obtain ⟨g₁,hg₁,hgerm₁⟩ := Metric.mem_nhds_iff.mp hEv₁
  let δ := min (min (1/4:ℝ) (min (r z₀/2) (r z₁/2))) (min (min δ₀ δ₁) (min (g₀/2) (g₁/2)))
  have hδ : 0<δ := lt_min (lt_min (by norm_num) (lt_min (by positivity [hr z₀]) (by positivity [hr z₁])))
    (lt_min (lt_min hδ₀ hδ₁) (lt_min (by positivity) (by positivity)))
  have hδ4 : δ≤1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ≤min (r z₀/2) (r z₁/2) := (min_le_left _ _).trans (min_le_right _ _)
  have hδg : δ≤min (g₀/2) (g₁/2) := (min_le_right _ _).trans (min_le_right _ _)
  have hδd : δ≤min δ₀ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  let Mid := Set.Icc δ (1-δ)
  have hMid : Mid⊆K₁ := fun t ht=>⟨hδ.le.trans ht.1,ht.2.trans (by linarith)⟩
  have hMidNE : Mid.Nonempty := ⟨1/2,⟨by linarith,by linarith⟩⟩
  obtain ⟨η,hη,HM⟩ := matrixPosDef_compact_family_margin_on smooth Mid isCompact_Icc hMidNE
    (fun i j => (hsCont i j).mono hMid)
    (fun t ht => hsP t (hδ.trans_le ht.1) (by have := ht.2; linarith))
  let R (a : {x // x∈S}) := normalizedLocalJet v₀ v i₀ a.val
  obtain ⟨B,hB,HB⟩ := weighted_coordinate_bound R E
  obtain ⟨B₀,hB₀,HB₀⟩ := weighted_coordinate_bound R (fun i=>U₀ᴴ * E i * U₀)
  obtain ⟨B₁,hB₁,HB₁⟩ := weighted_coordinate_bound R (fun i=>U₁ᴴ * E i * U₁)
  obtain ⟨P₀,hP₀,Pb₀⟩ := unitIntervalPoly_bound (p z₀)
  obtain ⟨P₁,hP₁,Pb₁⟩ := unitIntervalPoly_bound (p z₁)
  let ε := min (η/(B+1)) (min ((P₀*(B₀+1))⁻¹) ((P₁*(B₁+1))⁻¹))
  have hε : 0<ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have Hε : ε*B≤η := by
    have HE : ε≤η/(B+1) := min_le_left _ _
    have HB' := (le_div_iff₀ (by positivity : 0<B+1)).mp HE
    nlinarith
  have Hε₀ : P₀*(ε*B₀)≤1 := by
    have HE : ε≤(P₀*(B₀+1))⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    rw [← one_div] at HE
    have HB' := (le_div_iff₀ (by positivity : 0<P₀*(B₀+1))).mp HE
    nlinarith [mul_nonneg hε.le hP₀.le]
  have Hε₁ : P₁*(ε*B₁)≤1 := by
    have HE : ε≤(P₁*(B₁+1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    rw [← one_div] at HE
    have HB' := (le_div_iff₀ (by positivity : 0<P₁*(B₁+1))).mp HE
    nlinarith [mul_nonneg hε.le hP₁.le]
  obtain ⟨w,hw,hScalar,hJ₀,hJ₁,herr⟩ := H ε hε
  let W := polynomialHermitianPencil E w
  have hWE (t : ℝ) : matrixPolyEval W t = hermitianPencil E (fun i => (w i).eval t) :=
    polynomialHermitianPencil_eval E w t
  have hwH (t : ℝ) : (matrixPolyEval W t).IsHermitian := by
    rw [hWE]
    exact hermitianPencil_isHermitian E hE _
  have hwErr (E' : I → Matrix J J ℂ) (t : ℝ) (ht : t∈K₁) (j j' : J)
      (K : ℝ) (hK : (∑ i, (∑ a, |(R a i).eval t|)*‖E' i j j'‖)≤K) :
      ‖hermitianPencil E' (fun i=>(w i).eval t) j j' - hermitianPencil E' (g t) j j'‖≤
        ε*(t*(1-t))^n*K :=
    (hermitianPencil_error E' _ _ _ _ (fun i => herr i t ht) j j').trans
      (mul_le_mul_of_nonneg_left hK (mul_nonneg hε.le (pow_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) _)))
  have htProd (t : ℝ) (ht : t∈K₁) : 0≤t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have htL (t : ℝ) (ht : t∈K₁) : (t*(1-t))^n≤t^n :=
    pow_le_pow_left₀ (htProd t ht) (mul_le_of_le_one_right ht.1 (by linarith [ht.1])) n
  have htR (t : ℝ) (ht : t∈K₁) : (t*(1-t))^n≤(1-t)^n :=
    pow_le_pow_left₀ (htProd t ht) (mul_le_of_le_one_left (sub_nonneg.mpr ht.2) ht.2) n
  refine ⟨w,hw,hScalar,?_,?_,?_⟩
  · intro t ht ht'
    have htK : t∈K₁ := ⟨ht.le,ht'.le⟩
    by_cases hl : t≤δ
    · have htg : t∈Metric.ball (0:ℝ) g₀ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
        have HH := hl.trans (hδg.trans (min_le_left _ _))
        linarith
      have hp0t : 0<(p z₀).eval t := hp _ _ (by
        change |t-0|≤r z₀
        rw [sub_zero,abs_of_pos ht]
        have HH := hl.trans (hδr.trans (min_le_left _ _))
        linarith [hr z₀])
      have HG : g t = fun i => (v z₀ i).eval t/(p z₀).eval t := funext (hgerm₀ htg)
      have Hsmooth : (p z₀).eval t • smooth t = matrixPolyEval (F z₀) t := by
        simp only [smooth,HG,hermitianPencil_div,F,polynomialHermitianPencil_eval,smul_inv_smul₀ hp0t.ne']
      have Hpd : ((p z₀).eval t • matrixPolyEval W t).PosDef := by
        apply Hnear₀ t ht (hl.trans (hδd.trans (min_le_left _ _))) _ ((hwH t).smul (IsSelfAdjoint.all _))
        rw [show matrixPolyEval (polynomialHermitianPencil E (v z₀)) t = _ from Hsmooth.symm]
        apply polynomial_scaled_perturbation _ _ _ _ B₀ ε ((t*(1-t))^n) _ hp0t hB₀ hε.le
          (pow_nonneg (htProd t htK) _) (htL t htK)
          ((mul_le_mul_of_nonneg_right (Pb₀ t htK) (mul_nonneg hε.le hB₀)).trans Hε₀)
        intro i j
        rw [Matrix.mul_sub,Matrix.sub_mul,hWE]
        dsimp only [smooth]
        rw [hermitianPencil_congruence,hermitianPencil_congruence]
        exact hwErr _ t htK i j _ (HB₀ t htK i j)
      simpa only [inv_smul_smul₀ hp0t.ne'] using Hpd.smul (inv_pos.mpr hp0t)
    · by_cases hr' : 1-t≤δ
      · have htg : t∈Metric.ball (1:ℝ) g₁ := by
          rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht'.le),neg_sub]
          have HH := hr'.trans (hδg.trans (min_le_right _ _))
          linarith
        have hp1t : 0<(p z₁).eval t := hp _ _ (by
          change |t-1|≤r z₁
          rw [abs_of_nonpos (sub_nonpos.mpr ht'.le),neg_sub]
          have HH := hr'.trans (hδr.trans (min_le_right _ _))
          linarith [hr z₁])
        have HG : g t = fun i => (v z₁ i).eval t/(p z₁).eval t := funext (hgerm₁ htg)
        have Hsmooth : (p z₁).eval t • smooth t = matrixPolyEval (F z₁) t := by
          simp only [smooth,HG,hermitianPencil_div,F,polynomialHermitianPencil_eval,smul_inv_smul₀ hp1t.ne']
        have hflip : matrixPolyEval (matrixPolyFlip (F z₁)) (1-t)=matrixPolyEval (F z₁) t := by
          rw [matrixPolyEval_flip,sub_sub_cancel]
        have Hpd : ((p z₁).eval t • matrixPolyEval W t).PosDef := by
          apply Hnear₁ (1-t) (sub_pos.mpr ht') (hr'.trans (hδd.trans (min_le_right _ _))) _
            ((hwH t).smul (IsSelfAdjoint.all _))
          rw [show matrixPolyEval (matrixPolyFlip (polynomialHermitianPencil E (v z₁))) (1-t) = _ from hflip.trans Hsmooth.symm]
          apply polynomial_scaled_perturbation _ _ _ _ B₁ ε ((t*(1-t))^n) _ hp1t hB₁ hε.le
            (pow_nonneg (htProd t htK) _) (htR t htK)
            ((mul_le_mul_of_nonneg_right (Pb₁ t htK) (mul_nonneg hε.le hB₁)).trans Hε₁)
          intro i j
          rw [Matrix.mul_sub,Matrix.sub_mul,hWE]
          dsimp only [smooth]
          rw [hermitianPencil_congruence,hermitianPencil_congruence]
          exact hwErr _ t htK i j _ (HB₁ t htK i j)
        simpa only [inv_smul_smul₀ hp1t.ne'] using Hpd.smul (inv_pos.mpr hp1t)
      · have hmid : t∈Mid := ⟨(lt_of_not_ge hl).le,by linarith [lt_of_not_ge hr']⟩
        apply HM t hmid _ (hwH t)
        intro i j
        rw [hWE]
        change ‖hermitianPencil E (fun i => (w i).eval t) i j - hermitianPencil E (g t) i j‖≤η
        have hpow : (t*(1-t))^n≤1 := (htL t htK).trans (pow_le_one₀ ht.le ht'.le)
        exact (hwErr E t htK i j B (HB t htK i j)).trans <|
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hε.le) hB).trans (by simpa using Hε)
  · have hp0 : 0<((p z₀).map Complex.ofRealHom).eval 0 := by
      have H0 : 0<(p z₀).eval 0 := hp _ _ (by simpa [intervalCenterZero] using (hr z₀).le)
      rw [eval_map]
      change 0<eval₂ Complex.ofRealHom (Complex.ofRealHom 0) (p z₀)
      rw [eval₂_at_apply]
      change 0<(((p z₀).eval 0 : ℝ):ℂ)
      exact_mod_cast H0
    apply bernsteinEndpointFlag_normalize hL hn₀ hL.2.1 hp0
    intro i j
    simpa only [Complex.ofReal_zero,C_0,sub_zero] using polynomialHermitianPencil_jet E (v z₀) w (p z₀) 0 n hJ₀ i j
  · let pp := (p z₁).map Complex.ofRealHom
    have hp1 : 0<(pp.comp (1-X)).eval 0 := by
      have H1 : 0<(p z₁).eval 1 := hp _ _ (by simpa [intervalCenterOne] using (hr z₁).le)
      rw [eval_comp]
      simp only [eval_sub,eval_one,eval_X,sub_zero,pp,eval_map]
      change 0<eval₂ Complex.ofRealHom (Complex.ofRealHom 1) (p z₁)
      rw [eval₂_at_apply]
      change 0<(((p z₁).eval 1 : ℝ):ℂ)
      exact_mod_cast H1
    apply bernsteinEndpointFlag_normalize hR hn₁ hR.2.1 hp1
    intro i j
    obtain ⟨q,hq⟩ := polynomialHermitianPencil_jet E (v z₁) w (p z₁) 1 n hJ₁ i j
    refine ⟨(-1)^n*q.comp (1-X),?_⟩
    have HQ := congrArg (fun Q : ℂ[X] => Q.comp (1-X)) hq
    simp only [sub_comp,mul_comp,pow_comp,X_comp,one_comp,Complex.ofReal_one,C_1] at HQ
    simp only [matrixPolyFlip,Matrix.of_apply,pp]
    rw [HQ,show (1-X:ℂ[X])-1 = (-1)*X by ring,mul_pow]
    ring

#print axioms Vienna46.matrixPencil_gluing
end Vienna46

