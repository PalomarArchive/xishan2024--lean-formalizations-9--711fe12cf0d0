module
public import Vienna46.BernsteinEndpointPolynomial

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {I : Type} [Fintype I]

noncomputable def endpointEvalSeries (H : ℕ → Matrix I I ℂ) (D : ℕ) (t : ℝ) : Matrix I I ℂ :=
  ∑ j ∈ Finset.range (D+1), (t^j) • H j

theorem powerNormalized_sq (t : ℝ) (ht : 0<t) (a b j : ℕ) (ha : a≤j) (hb : b≤j) :
    (t^j/(Real.sqrt (t^a)*Real.sqrt (t^b)))^2=t^((j-a)+(j-b)) := by
  have H1 : t^j=t^a*t^(j-a) := by rw [←pow_add,Nat.add_sub_of_le ha]
  have H2 : t^j=t^b*t^(j-b) := by rw [←pow_add,Nat.add_sub_of_le hb]
  rw [div_pow,mul_pow,Real.sq_sqrt (pow_nonneg ht.le _),Real.sq_sqrt (pow_nonneg ht.le _),pow_add,sq]
  nth_rw 1 [H1]
  nth_rw 1 [H2]
  field_simp

theorem powerNormalized_le_sqrt (t : ℝ) (ht : 0<t) (ht' : t≤1)
    (a b j : ℕ) (ha : a≤j) (hb : b≤j) (h : a≠b ∨ a<j) :
    t^j/(Real.sqrt (t^a)*Real.sqrt (t^b))≤Real.sqrt t := by
  have H : 1≤(j-a)+(j-b) := by omega
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [powerNormalized_sq t ht a b j ha hb,Real.sq_sqrt ht.le]
  simpa using pow_le_pow_of_le_one ht.le ht' H

theorem powerNormalized_higher_le (t : ℝ) (ht : 0<t) (ht' : t≤1)
    (a b n : ℕ) (ha : a<n) (hb : b<n) :
    t^n/(Real.sqrt (t^a)*Real.sqrt (t^b))≤t := by
  apply (sq_le_sq₀ (by positivity) ht.le).mp
  rw [powerNormalized_sq t ht a b n ha.le hb.le]
  exact pow_le_pow_of_le_one ht.le ht' (by omega)

noncomputable def endpointPowerNormalizedEntry (H : ℕ → Matrix I I ℂ) (d : I → ℕ)
    (D : ℕ) (t : ℝ) (i i' : I) : ℂ :=
  endpointEvalSeries H D t i i' / ((Real.sqrt (t^d i)*Real.sqrt (t^d i') : ℝ):ℂ)

omit [Fintype I] in
theorem endpointPowerNormalized_error (H : ℕ → Matrix I I ℂ) (d : I → ℕ)
    (hv : ∀ j i i', j < max (d i) (d i') → H j i i'=0)
    (D : ℕ) (t : ℝ) (ht : 0<t) (ht' : t≤1) (i i' : I) (hD : d i≤D) :
    ‖endpointPowerNormalizedEntry H d D t i i'-endpointLeadingEntry H d i i'‖ ≤
      Real.sqrt t * ∑ j ∈ Finset.range (D+1), ‖H j i i'‖ := by
  classical
  let s : ℝ := Real.sqrt (t^d i)*Real.sqrt (t^d i')
  have hs : 0<s := by dsimp [s]; positivity
  let E (j : ℕ) : ℂ := if d i=d i' ∧ j=d i then 0 else ((t^j/s:ℝ):ℂ)*H j i i'
  have hE : endpointPowerNormalizedEntry H d D t i i' - endpointLeadingEntry H d i i' =
      ∑ j ∈ Finset.range (D+1), E j := by
    simp only [endpointPowerNormalizedEntry,endpointLeadingEntry,endpointEvalSeries,Matrix.sum_apply,
      Matrix.smul_apply,Complex.real_smul,Finset.sum_div]
    have HE (j : ℕ) : ((t^j : ℝ) : ℂ) * H j i i' /
          ((Real.sqrt (t^d i)*Real.sqrt (t^d i') : ℝ):ℂ) =
        ((t^j/s : ℝ):ℂ)*H j i i' := by
      simp only [Complex.ofReal_div,s]
      ring
    simp_rw [HE]
    by_cases h : d i=d i'
    · have HM : d i ∈ Finset.range (D+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hD)
      have hsame : t^d i/s = 1 := by
        dsimp [s]; rw [← h,Real.mul_self_sqrt (pow_nonneg ht.le _),div_self (pow_ne_zero _ ht.ne')]
      rw [ite_eq_left h,← Finset.sum_erase_add _ _ HM,hsame,Complex.ofReal_one,one_mul,add_sub_cancel_right]
      rw [← Finset.sum_erase_add _ _ HM]
      simp only [E,h,true_and,ite_true,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    · simp [E,h]
  rw [hE,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  by_cases hj : j<max (d i) (d i')
  · simp [E,hv j i i' hj]
  · have HA := le_of_not_gt hj
    by_cases h : d i=d i' ∧ j=d i
    · simp [E,h]
      positivity
    · simp only [E,ite_eq_right h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (pow_nonneg ht.le _) hs.le)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact powerNormalized_le_sqrt t ht ht' (d i) (d i') j
        ((le_max_left _ _).trans HA) ((le_max_right _ _).trans HA) (by omega)

#print axioms Vienna46.endpointPowerNormalized_error
/-- Perturbing the endpoint Taylor polynomial by an entrywise O(t^n)
error, at order strictly above every leading block, does not destroy
positive definiteness for all sufficiently small positive t. -/
theorem endpointEvalSeries_robust_pd (H : ℕ → Matrix I I ℂ) (d : I → ℕ) (D n : ℕ)
    (hv : ∀ j i i', j < max (d i) (d i') → H j i i'=0)
    (hD : ∀ i, d i≤D) (hn : ∀ i, d i<n)
    (hLead : (Matrix.of (endpointLeadingEntry H d)).PosDef) :
    ∃ δ>0, ∀ t, 0<t → t≤δ → ∀ C : Matrix I I ℂ, C.IsHermitian →
      (∀ i i', ‖C i i'-endpointEvalSeries H D t i i'‖≤t^n) → C.PosDef := by
  classical
  let L := Matrix.of (endpointLeadingEntry H d)
  obtain ⟨ε,hε,hmargin⟩ := matrixPosDef_entry_margin L hLead
  let S := ∑ i : I, ∑ i' : I, ∑ j ∈ Finset.range (D+1), ‖H j i i'‖
  have hS : 0≤S := by dsimp [S]; positivity
  let δ := min (min 1 (ε/2)) ((ε/(2*(S+1)))^2)
  have hδ : 0<δ := by
    dsimp [δ]
    exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ C hC hclose
  have ht' : t≤1 := htδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htε : t≤ε/2 := htδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hSmall : Real.sqrt t≤ε/(2*(S+1)) := (Real.sqrt_le_iff).2 ⟨by positivity,htδ.trans (min_le_right _ _)⟩
  let G : Matrix I I ℂ := Matrix.of fun i i' =>
    C i i' / ((Real.sqrt (t^d i)*Real.sqrt (t^d i') : ℝ):ℂ)
  have hG : G.IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i i'
    simp only [G,Matrix.of_apply,Complex.star_def,map_div₀,Complex.conj_ofReal]
    rw [← Complex.star_def,hC.apply i i',mul_comm (Real.sqrt (t^d i'))]
  have hGE (i i' : I) : ‖G i i'-L i i'‖≤ε := by
    have HB : (∑ j ∈ Finset.range (D+1), ‖H j i i'‖)≤S := by
      apply le_trans (Finset.single_le_sum (f := fun a => ∑ j ∈ Finset.range (D+1), ‖H j i a‖)
        (fun a _ => by positivity) (Finset.mem_univ i'))
      exact Finset.single_le_sum (f := fun a : I => ∑ b : I, ∑ j ∈ Finset.range (D+1), ‖H j a b‖)
        (fun a _ => by positivity) (Finset.mem_univ i)
    let P₀ := endpointPowerNormalizedEntry H d D t i i'
    have H1 : ‖P₀ - L i i'‖≤ε/2 := by
      apply (endpointPowerNormalized_error H d hv D t ht ht' i i' (hD i)).trans
      apply (mul_le_mul hSmall HB (by positivity) (by positivity)).trans
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith
    have H2 : ‖G i i'-P₀‖≤ε/2 := by
      simp only [G,Matrix.of_apply,P₀,endpointPowerNormalizedEntry,← sub_div,norm_div,
        Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      exact ((div_le_div_of_nonneg_right (hclose i i') (by positivity)).trans
        (powerNormalized_higher_le t ht ht' (d i) (d i') n (hn i) (hn i'))).trans htε
    calc
      _ = ‖(G i i'-P₀)+(P₀-L i i')‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖G i i'-P₀‖+‖P₀-L i i'‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have HP := hmargin G hG hGE
  let a (i : I) : ℂ := (Real.sqrt (t^d i) : ℂ)
  let B := Matrix.diagonal a
  have ha (i : I) : a i≠0 := by
    change (Real.sqrt (t^d i):ℂ)≠0
    exact_mod_cast (Real.sqrt_pos.2 (pow_pos ht (d i))).ne'
  have hB : Bᴴ=B := by
    dsimp only [B]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [a]
  have hEq : C=Bᴴ*G*B := by
    ext i i'
    rw [hB]
    dsimp only [B]
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp only [G,Matrix.of_apply,Complex.ofReal_mul,a]
    field_simp [show (Real.sqrt (t^d i):ℂ)≠0 from ha i,show (Real.sqrt (t^d i'):ℂ)≠0 from ha i']
  have hInj : Function.Injective B.mulVec := by
    intro x y h
    funext i
    have H := congrFun h i
    change (Matrix.diagonal a).mulVec x i=(Matrix.diagonal a).mulVec y i at H
    rw [Matrix.mulVec_diagonal,Matrix.mulVec_diagonal] at H
    exact mul_left_cancel₀ (ha i) H
  rw [hEq]
  exact HP.conjTranspose_mul_mul_same hInj

#print axioms Vienna46.endpointEvalSeries_robust_pd
end Vienna46

