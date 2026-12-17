module
public import Vienna46.NormalizeEndpointFlag

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial
variable {I : Type} [Fintype I]

def adaptedEndpointPattern (F : Matrix I I ℂ[X]) (d : I → ℕ) : Prop :=
  (∀ i j, X^(max (d i) (d j)) ∣ F i j) ∧
    (Matrix.of (endpointLeadingEntry (matrixPolyTaylor F) d)).PosDef

def compressedDrop (_u j k : ℕ) (d : I → ℕ) (x : I) : ℕ :=
  if j≤d x then d x-k else d x

theorem endpoint_compress_entry (F F' η : ℂ[X]) (i j l s : ℕ)
    (hg : i+1+l<j) (hs : j≤s)
    (hF : X^s∣F)
    (hF' : ∃ G, F=X^j*G ∧ F'=(X^j+X^(i+1)*(X^l*η))*G) :
    let k := j-(i+1+l)
    X^(s-k)∣F' ∧ F'.coeff (s-k)=η.eval 0*F.coeff s := by
  dsimp only
  let k := j-(i+1+l)
  have hk : 0<k := Nat.sub_pos_of_lt hg
  obtain ⟨Q,hQ⟩ := hF
  obtain ⟨G,hG,hG'⟩ := hF'
  have Hs : X^s=(X:ℂ[X])^j*X^(s-j) := by rw [←pow_add,Nat.add_sub_of_le hs]
  rw [hG,Hs,mul_assoc] at hQ
  have Hq : G=X^(s-j)*Q := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hQ
  have H : F'=X^(s-k)*((η+X^k)*Q) := by
    rw [hG',Hq]
    have Hj : (X:ℂ[X])^j = X^(i+1+l)*X^k := by
      rw [← pow_add]; congr 1; dsimp [k]; omega
    have Hs' : (X:ℂ[X])^(s-k)=X^(i+1+l)*X^(s-j) := by
      rw [← pow_add]; congr 1; dsimp [k]; omega
    rw [Hj,Hs',pow_add X (i+1) l]
    ring
  refine ⟨⟨_,H⟩,?_⟩
  change F'.coeff (s-k)=η.eval 0*F.coeff s
  have HF : F=X^s*Q := by rw [hG,Hq,← mul_assoc,← Hs]
  rw [H,HF]
  simp [coeff_X_pow_mul',coeff_zero_eq_eval_zero,zero_pow hk.ne']
  
omit [Fintype I] in
theorem compressedDrop_labels {d : I → ℕ} {i j l : ℕ}
    (hg : i+1+l<j) (hsplit : ∀ x, d x ≤ i ∨ j ≤ d x) (x y : I) :
    let k := j-(i+1+l)
    let d' := compressedDrop i j k d
    (d' x=d' y ↔ d x=d y) ∧
      (if j≤max (d x) (d y) then max (d' x) (d' y)=max (d x) (d y)-k
        else max (d' x) (d' y)=max (d x) (d y)) := by
  dsimp only
  unfold compressedDrop
  have Hx := hsplit x
  have Hy := hsplit y
  by_cases hx : j≤d x <;> by_cases hy : j≤d y <;>
    simp only [hx,hy,ite_true,ite_false]
  · have H : j≤max (d x) (d y) := le_max_left _ _ |>.trans' hx
    rw [ite_eq_left H]
    omega
  · have H : j≤max (d x) (d y) := le_max_left _ _ |>.trans' hx
    rw [ite_eq_left H]
    omega
  · have H : j≤max (d x) (d y) := le_max_right _ _ |>.trans' hy
    rw [ite_eq_left H]
    omega
  · have H : ¬ j≤max (d x) (d y) := by omega
    rw [ite_eq_right H]
    simp

/-- Quantitative endpoint gap compression in a fixed adapted basis.
The supplied correction has the exact Cramer form on the residual
columns and changes all earlier coefficients only above the last drop. -/
theorem adaptedEndpointPattern_compress [DecidableEq I] (F F' : Matrix I I ℂ[X])
    (d : I → ℕ) (i j l : ℕ) (η : ℂ[X]) (hη : 0<η.eval 0) (hg : i+1+l<j)
    (hsplit : ∀ x, d x ≤ i ∨ j ≤ d x)
    (hF : adaptedEndpointPattern F d)
    (hEarlier : ∀ x y, X^(i+1)∣F' x y-F x y)
    (hLater : ∀ x y, j≤max (d x) (d y) → ∃ G,
      F x y=X^j*G ∧ F' x y=(X^j+X^(i+1)*(X^l*η))*G) :
    adaptedEndpointPattern F' (compressedDrop i j (j-(i+1+l)) d) := by
  classical
  let k := j-(i+1+l)
  let d' := compressedDrop i j k d
  have HH (x y : I) : (d' x=d' y ↔ d x=d y) ∧
      (if j≤max (d x) (d y) then max (d' x) (d' y)=max (d x) (d y)-k
        else max (d' x) (d' y)=max (d x) (d y)) :=
    compressedDrop_labels hg hsplit x y
  have hE (x y : I) (h : ¬j≤max (d x) (d y)) :
      X^(max (d' x) (d' y))∣F' x y ∧ (F' x y).coeff (max (d' x) (d' y)) =
        (F x y).coeff (max (d x) (d y)) := by
    have Hmax : max (d x) (d y) ≤ i := by
      have Hx:=hsplit x
      have Hy:=hsplit y
      omega
    have Q := (HH x y).2
    rw [ite_eq_right h] at Q
    rw [Q]
    constructor
    · have HD := (pow_dvd_pow X (show max (d x) (d y) ≤ i+1 by omega)).trans (hEarlier x y)
      have HE := dvd_add HD (hF.1 x y)
      simpa only [sub_add_cancel] using HE
    · have H := X_pow_dvd_iff.mp (hEarlier x y) _ (show max (d x) (d y) < i+1 by omega)
      rwa [coeff_sub,sub_eq_zero] at H
  have hL (x y : I) (h : j≤max (d x) (d y)) :
      X^(max (d' x) (d' y))∣F' x y ∧ (F' x y).coeff (max (d' x) (d' y)) =
        η.eval 0 * (F x y).coeff (max (d x) (d y)) := by
    have Q := (HH x y).2
    rw [ite_eq_left h] at Q
    rw [Q]
    exact endpoint_compress_entry _ _ _ _ _ _ _ hg h (hF.1 x y) (hLater x y h)
  refine ⟨fun x y => ?_,?_⟩
  · by_cases h : j≤max (d x) (d y)
    · exact (hL x y h).1
    · exact (hE x y h).1
  · let L := Matrix.of (endpointLeadingEntry (matrixPolyTaylor F) d)
    let L' := Matrix.of (endpointLeadingEntry (matrixPolyTaylor F') d')
    let a (x : I) : ℂ := if j≤d x then (Real.sqrt (η.eval 0).re : ℂ) else 1
    let B := Matrix.diagonal a
    have hη' := (Complex.pos_iff.mp hη).1
    have hc : (((η.eval 0).re : ℝ):ℂ) = η.eval 0 := by
      apply Complex.ext
      · simp
      · simpa using (Complex.pos_iff.mp hη).2
    have ha (x : I) : a x≠0 := by
      by_cases h : j≤d x
      · simp only [a,ite_eq_left h,Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.mpr hη').ne'
      · simp [a,h]
    have hB : Bᴴ=B := by
      dsimp only [B]
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext x
      by_cases h : j≤d x <;> simp [a,h]
    have HL : L'= Bᴴ*L*B := by
      ext x y
      rw [hB]
      dsimp only [B]
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
      have heq := (HH x y).1
      by_cases h : d x=d y
      · have h' := heq.mpr h
        by_cases hx : j≤d x
        · have hy : j≤d y := h ▸ hx
          have Hmax : j≤max (d x) (d y) := by simpa [h] using hy
          have Hc := (hL x y Hmax).2
          rw [max_eq_left h'.ge,max_eq_left h.ge] at Hc
          simp only [L,L',a,Matrix.of_apply,endpointLeadingEntry,ite_eq_left h,ite_eq_left h',
            matrixPolyTaylor,ite_eq_left hx,ite_eq_left hy]
          rw [Hc, mul_assoc, mul_comm ((F x y).coeff (d x)),← mul_assoc,← Complex.ofReal_mul,
            Real.mul_self_sqrt hη'.le,hc]
        · have hy : ¬j≤d y := h ▸ hx
          have Hmax : ¬j≤max (d x) (d y) := by simpa [h] using hy
          have Hc := (hE x y Hmax).2
          rw [max_eq_left h'.ge,max_eq_left h.ge] at Hc
          simpa [L,L',a,h,h',hy,endpointLeadingEntry,matrixPolyTaylor] using Hc
      · have h' : ¬d' x=d' y := fun H=>h (heq.mp H)
        simp [L,L',endpointLeadingEntry,h,h']
    change L'.PosDef
    rw [HL]
    apply hF.2.conjTranspose_mul_mul_same
    intro x y hxy
    funext i
    have H := congrFun hxy i
    change (Matrix.diagonal a).mulVec x i=(Matrix.diagonal a).mulVec y i at H
    rw [Matrix.mulVec_diagonal,Matrix.mulVec_diagonal] at H
    exact mul_left_cancel₀ (ha i) H

#print axioms Vienna46.adaptedEndpointPattern_compress
end Vienna46

