module
public import Vienna46.EndpointCompression
public import Vienna46.PencilResidualCorrection

@[expose] public section

namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

omit [Fintype J] in
theorem polynomialHermitianPencil_mul_add (E : I → Matrix J J ℂ) (w v : I → ℝ[X])
    (p : ℝ[X]) (x y : J) :
    polynomialHermitianPencil E (w+p • v) x y =
      polynomialHermitianPencil E w x y + p.map Complex.ofRealHom*polynomialHermitianPencil E v x y := by
  simp only [polynomialHermitianPencil,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Polynomial.map_add,Polynomial.map_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem polynomialPencil_compress_gap (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X]) (w : I → ℝ[X])
    (d i j : ℕ) (hd : ∀ a z, (T a z).natDegree ≤ d) (hw : T *ᵥ w = 0)
    (drop : J → ℕ) (hF : adaptedEndpointPattern (polynomialHermitianPencil E w) drop)
    (hgap : i+1+Fintype.card I*d<j) (hsplit : ∀ x, drop x ≤ i ∨ j ≤ drop x) :
    ∃ k>0, ∃ w' : I → ℝ[X], T *ᵥ w'=0 ∧ (∀ z, (w' z).eval 0=(w z).eval 0) ∧
      adaptedEndpointPattern (polynomialHermitianPencil E w') (compressedDrop i j k drop) := by
  classical
  let F := polynomialHermitianPencil E w
  let R (x y : J) := j≤max (drop x) (drop y)
  have hquot (x y : J) : R x y → ∃ Q, F x y=X^j*Q := by
    intro H
    exact (pow_dvd_pow X H).trans (hF.1 x y)
  have hquot' (x y : J) : ∃ Q, R x y → F x y=X^j*Q := by
    by_cases H : R x y
    · obtain ⟨Q,hQ⟩ := hquot x y H
      exact ⟨Q,fun _=>hQ⟩
    · exact ⟨0,fun h=>(H h).elim⟩
  choose G hG using hquot'
  obtain ⟨δ,hδ,hdeg,v,hv,hV⟩ := polynomialPencil_residual_correction E T w d j hd hw R G hG
  obtain ⟨l,hl,η,hη,s,_,hs⟩ := trailing_factor_positive δ hδ
  have hg : i+1+l<j := by omega
  let p := (X:ℝ[X])^(i+1)*C s
  let w' := w + p • v
  refine ⟨j-(i+1+l),Nat.sub_pos_of_lt hg,w',?_,?_,?_⟩
  · rw [Matrix.mulVec_add,Matrix.mulVec_smul,hw,hv,smul_zero,add_zero]
  · intro z
    simp [w',p,zero_pow (Nat.succ_ne_zero i)]
  have hp : p.map Complex.ofRealHom = X^(i+1)*C (s:ℂ) := by simp [p]
  have hs' : C (s:ℂ) * δ.map Complex.ofRealHom = X^l * η.map Complex.ofRealHom := by
    change C (Complex.ofRealHom s) * δ.map Complex.ofRealHom = _
    simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C] using
      congrArg (Polynomial.map Complex.ofRealHom) hs
  have hη' : 0 < (η.map Complex.ofRealHom).eval 0 := by
    have H : (η.map Complex.ofRealHom).eval 0 = ((η.eval 0 : ℝ):ℂ) := by
      rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero]; rfl
    rw [H]
    exact_mod_cast hη
  apply adaptedEndpointPattern_compress F (polynomialHermitianPencil E w') drop i j l
    (η.map Complex.ofRealHom) hη' hg hsplit hF
  · intro x y
    change X^(i+1)∣polynomialHermitianPencil E (w+p • v) x y-polynomialHermitianPencil E w x y
    rw [polynomialHermitianPencil_mul_add,hp,add_sub_cancel_left,mul_assoc]
    exact dvd_mul_right _ _
  · intro x y H
    refine ⟨G x y,hG x y H,?_⟩
    change polynomialHermitianPencil E (w+p • v) x y = _
    have hG' : polynomialHermitianPencil E w x y=X^j*G x y := hG x y H
    rw [polynomialHermitianPencil_mul_add,hp,hV x y H,hG']
    calc
      _ = X^j*G x y + X^(i+1)*(C (s:ℂ)*δ.map Complex.ofRealHom)*G x y := by ring
      _ = _ := by rw [hs']; ring

#print axioms Vienna46.polynomialPencil_compress_gap
end Vienna46

namespace Vienna46
open scoped BigOperators
variable {J : Type} [Fintype J]

theorem drop_orders_bound (d : J → ℕ) (B : ℕ) (hzero : ∃ z, d z=0)
    (hgap : ∀ j>0, (∃ x, d x=j) → ∀ i<j, (∃ x, d x=i) →
      (∀ x, d x≤ i ∨ j≤ d x) → j≤ i+B) :
    ∀ x, d x ≤ Fintype.card J*B := by
  classical
  let S := Finset.univ.image d
  have hz : 0∈S := by
    obtain ⟨x,hx⟩ := hzero
    exact Finset.mem_image.2 ⟨x,Finset.mem_univ _,hx⟩
  have H (j : ℕ) (hj : j∈S) : j ≤ (S.filter (·≤ j)).card*B := by
    induction j using Nat.strong_induction_on with
    | h j IH =>
      by_cases hj0 : j=0
      · simp [hj0]
      have hjp : 0<j := Nat.pos_of_ne_zero hj0
      let i := Nat.findGreatest (·∈S) (j-1)
      have hi : i ≤ j-1 := Nat.findGreatest_le _
      have his : i∈S := Nat.findGreatest_spec (m:=0) (Nat.zero_le _) hz
      have hij : i<j := by omega
      have hsplit (x : J) : d x ≤ i ∨ j ≤ d x := by
        by_cases Hx : j≤ d x
        · exact Or.inr Hx
        · exact Or.inl (Nat.le_findGreatest (by omega : d x≤ j-1) (Finset.mem_image.2 ⟨x,Finset.mem_univ _,rfl⟩))
      have hJ := hgap j hjp (by simpa [S] using hj) i hij (by simpa [S] using his) hsplit
      have hs : S.filter (·≤ i) ⊂ S.filter (·≤ j) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
        · intro k hk
          obtain ⟨hks,hki⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_filter.mpr ⟨hks,hki.trans hij.le⟩
        · intro Heq
          have Hx : j∈ S.filter (·≤ i) := Heq ▸ Finset.mem_filter.mpr ⟨hj,le_rfl⟩
          exact (not_le_of_gt hij) (Finset.mem_filter.mp Hx).2
      have hc := Finset.card_lt_card hs
      calc
        j ≤ i+B := hJ
        _ ≤ (S.filter (·≤ i)).card*B+B := Nat.add_le_add_right (IH i hij his) _
        _ ≤ (S.filter (·≤ j)).card*B := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right B hc
  intro x
  have hC : (S.filter (·≤ d x)).card ≤ Fintype.card J :=
    (Finset.card_filter_le _ _).trans (by simpa [S] using Finset.card_image_le (f:=d) (s:=Finset.univ))
  exact (H _ (Finset.mem_image.2 ⟨x,Finset.mem_univ _,rfl⟩)).trans (Nat.mul_le_mul_right B hC)

#print axioms Vienna46.drop_orders_bound

open scoped Matrix ComplexOrder
open Polynomial
variable {I A : Type} [Fintype I] [Fintype A]

theorem boundedAdaptedEndpointPattern
    (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X]) (w : I → ℝ[X])
    (d : ℕ) (hd : ∀ a z, (T a z).natDegree ≤ d) (hw : T *ᵥ w = 0)
    (drop : J → ℕ) (hF : adaptedEndpointPattern (polynomialHermitianPencil E w) drop)
    (hzero : ∃ z, drop z=0) :
    ∃ (w' : I → ℝ[X]) (drop' : J → ℕ),
      T *ᵥ w'=0 ∧ (∀ z, (w' z).eval 0=(w z).eval 0) ∧
      adaptedEndpointPattern (polynomialHermitianPencil E w') drop' ∧
      (∃ z, drop' z=0) ∧
      ∀ x, drop' x ≤ Fintype.card J * (1+Fintype.card I*d) := by
  classical
  let P (n : ℕ) := ∃ (v : I → ℝ[X]) (e : J → ℕ),
    T *ᵥ v = 0 ∧ (∀ z,(v z).eval 0=(w z).eval 0) ∧
    adaptedEndpointPattern (polynomialHermitianPencil E v) e ∧ (∃ z,e z=0) ∧ (∑ x,e x)=n
  have hex : ∃ n,P n := ⟨_,w,drop,hw,fun _=>rfl,hF,hzero,rfl⟩
  obtain ⟨v,e,hv,h0,hp,hz,hn⟩ := Nat.find_spec hex
  refine ⟨v,e,hv,h0,hp,hz,?_⟩
  apply drop_orders_bound e (1+Fintype.card I*d) hz
  intro j hj hjex i hij _ hsplit
  by_contra! H
  have H' : i+1+Fintype.card I*d<j := by omega
  obtain ⟨k,hk,V,hV,hV0,hVpat⟩ := polynomialPencil_compress_gap E T v d i j hd hv e hp H' hsplit
  let e' := compressedDrop i j k e
  have h0' : ∃ z,e' z=0 := by
    obtain ⟨z,hzz⟩ := hz
    exact ⟨z,by simp [e',compressedDrop,hzz]⟩
  have hlt : (∑ x,e' x) < ∑ x,e x := by
    refine Finset.sum_lt_sum (fun x _=>?_) ?_
    · unfold e' compressedDrop
      split <;> omega
    · obtain ⟨x,hx⟩ := hjex
      exact ⟨x,Finset.mem_univ _,by simp [e',compressedDrop,hx]; omega⟩
  have hm : P (∑ x,e' x) := ⟨V,e',hV,fun z=>(hV0 z).trans (h0 z),hVpat,h0',rfl⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' hex hm)) (hn ▸ hlt)

#print axioms Vienna46.boundedAdaptedEndpointPattern

end Vienna46

