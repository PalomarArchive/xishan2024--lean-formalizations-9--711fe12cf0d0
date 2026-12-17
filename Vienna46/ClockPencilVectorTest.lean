module
public import Vienna46.ClockUniformGapTest

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
open Polynomial

noncomputable def clockPolyOf (D : ℕ) (v : Fin (D+1) → ℝ) : ℝ[X] :=
  ∑ i, monomial i.val (v i)

theorem clockPolyOf_degree (D : ℕ) (v : Fin (D+1) → ℝ) : (clockPolyOf D v).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

theorem clockPolyOf_coeff (D : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ D) :
    clockPolyOf D (fun i => p.coeff i.val) = p := by
  unfold clockPolyOf
  rw [← Finset.sum_range (fun i : ℕ => monomial i (p.coeff i))]
  exact (p.as_sum_range' (D+1) (Nat.lt_succ_of_le hp)).symm

theorem clockPolynomial_eq_iff_boundedCoeffs (p q : ℝ[X]) (D : ℕ)
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D) :
    p = q ↔ ∀ i : Fin (D+1), p.coeff i.val = q.coeff i.val := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    rw [← clockPolyOf_coeff D p hp,← clockPolyOf_coeff D q hq]
    exact congrArg (clockPolyOf D) (funext h)

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]

/-- The bounded test with each unknown polynomial replaced by a real vector.
The remaining scalar parameter and matrix entries are ordinary real/complex
variables, with complex entries available as coordinates in two real axes. -/
def FinitePencilVectorTests (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (L D : ℕ) : Prop :=
  let K := Fintype.card I*(L+1)
  let B := K*(L+1)
  ∃ k≤K, ∃ G : Fin k → I → Fin (L+1) → ℝ,
    let g := fun a x => clockPolyOf L (G a x)
    (∀ q, T *ᵥ g q = 0) ∧
    (∃ C : Fin k → Fin (B+1) → ℝ,
      pencilPolyCombo g (fun q => clockPolyOf B (C q)) i₀ = 1) ∧
    (∀ t : ℝ, 0<t → t<1 → ∃ c : Fin k → ℝ,
      (matrixPolyEval (polynomialHermitianPencil E (pencilPolyCombo g (fun q=>Polynomial.C (c q)))) t).PosDef) ∧
    (∃ (C : Fin k → Fin (D+1) → ℝ) (U V : Matrix J J ℂ) (ord : J → Fin (D+1)),
      let c := fun q => clockPolyOf D (C q)
      0<(pencilPolyCombo g c i₀).eval 0 ∧
      bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E (pencilPolyCombo g c)))
        D U V (fun j => (ord j).val)) ∧
    (∃ (C : Fin k → Fin (D+1) → ℝ) (U V : Matrix J J ℂ) (ord : J → Fin (D+1)),
      let c := fun q => clockPolyOf D (C q)
      0<(pencilPolyCombo g c i₀).eval 1 ∧
      bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E (pencilPolyCombo g c))))
        D U V (fun j => (ord j).val))

omit [Fintype A] in
theorem finitePencilVectorTests_iff (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (L D : ℕ) :
    FinitePencilVectorTests E T i₀ L D ↔ FiniteCoefficientPencilTests E T i₀ L D := by
  classical
  let K := Fintype.card I*(L+1)
  let B := K*(L+1)
  constructor
  · rintro ⟨k,hk,G,hG,⟨C,hC⟩,hInt,⟨CL,U,V,dL,cpL,fL⟩,⟨CR,U',V',dR,cpR,fR⟩⟩
    let g := fun a x => clockPolyOf L (G a x)
    refine ⟨k,hk,g,fun _ _ => clockPolyOf_degree _ _,hG,
      ⟨fun q => clockPolyOf B (C q),fun _ => clockPolyOf_degree _ _,hC⟩,hInt,?_,?_⟩
    · exact ⟨fun q => clockPolyOf D (CL q),U,V,fun j => (dL j).val,
        fun _ => clockPolyOf_degree _ _,cpL,fL⟩
    · exact ⟨fun q => clockPolyOf D (CR q),U',V',fun j => (dR j).val,
        fun _ => clockPolyOf_degree _ _,cpR,fR⟩
  · rintro ⟨k,hk,g,dG,hG,⟨c,dc,hC⟩,hInt,⟨cL,U,V,oL,dL,cpL,fL⟩,⟨cR,U',V',oR,dR,cpR,fR⟩⟩
    let G (q : Fin k) (x : I) (j : Fin (L+1)) := (g q x).coeff j.val
    have hG' : (fun q x => clockPolyOf L (G q x)) = g :=
      funext fun q => funext fun x => clockPolyOf_coeff L (g q x) (dG q x)
    refine ⟨k,hk,G,?_⟩
    change ((∀ q, T *ᵥ (fun a x => clockPolyOf L (G a x)) q = 0) ∧ _) 
    rw [hG']
    refine ⟨hG,?_,hInt,?_,?_⟩
    · let C (q : Fin k) (j : Fin (B+1)) := (c q).coeff j.val
      have hC' : (fun q => clockPolyOf B (C q)) = c :=
        funext fun q => clockPolyOf_coeff B (c q) (dc q)
      exact ⟨C,hC' ▸ hC⟩
    · let C (q : Fin k) (j : Fin (D+1)) := (cL q).coeff j.val
      have hC' : (fun q => clockPolyOf D (C q)) = cL :=
        funext fun q => clockPolyOf_coeff D (cL q) (dL q)
      let d (j : J) : Fin (D+1) := ⟨oL j,Nat.lt_succ_of_le (fL.2.1 j)⟩
      refine ⟨C,U,V,d,?_,?_⟩
      · simpa only [hC'] using cpL
      · simpa only [hC'] using fL
    · let C (q : Fin k) (j : Fin (D+1)) := (cR q).coeff j.val
      have hC' : (fun q => clockPolyOf D (C q)) = cR :=
        funext fun q => clockPolyOf_coeff D (cR q) (dR q)
      let d (j : J) : Fin (D+1) := ⟨oR j,Nat.lt_succ_of_le (fR.2.1 j)⟩
      refine ⟨C,U',V',d,?_,?_⟩
      · simpa only [hC'] using cpR
      · simpa only [hC'] using fR

#print axioms finitePencilVectorTests_iff
end Vienna46
