module
public import Vienna46.ClockResidualSyntax
public import Vienna46.ClockMatrixEndpointSyntax

@[expose] public section
namespace Vienna46
open Polynomial
open scoped Matrix BigOperators
open ClockClockResidualSyntax ClockComplexPolyExpr

namespace ClockPathSyntax
variable {Y ι A : Type} {s : A → ℕ}

def path (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    [DecidableEq A] (h : ClockRingExpr Y) (G : ClockPencilCoord ι A s → ClockComplexPolyExpr Y) :
    Matrix (ClockPencilSupport A s) (ClockPencilSupport A s) (ClockComplexPolyExpr Y) :=
  fun i j => match i,j with
  | .inl _, .inl _ => G clockScalarCoord
  | .inr ⟨a,i⟩, .inr ⟨b,j⟩ =>
    if e : b=a then supportedPoly ks h G a i (e ▸ j) else c .zero
  | _,_ => c .zero

theorem path_represents [Fintype ι] [Fintype A] [DecidableEq A] (v : Y → ℝ)
    (ks : ∀ a, ClockIndexList (ClockHermCoord (Fin (s a))))
    (h : ClockRingExpr Y) (hh : h.eval v = 1/2)
    (G : ClockPencilCoord ι A s → ClockComplexPolyExpr Y) (g : ClockPencilCoord ι A s → ℝ[X])
    (hg : ∀ z, Represents v (G z) ((g z).map Complex.ofRealHom))
    (i j : ClockPencilSupport A s) :
    Represents v (path ks h G i j) (polynomialHermitianPencil clockPathBasis g i j) := by
  rcases i with ⟨⟩|⟨a,i⟩ <;> rcases j with ⟨⟩|⟨b,j⟩
  · rw [clockPath_scalar]; exact hg _
  · rw [(clockPath_off_scalar_block g () b j).1]
    exact represents_zero v
  · rw [(clockPath_off_scalar_block g () a i).2]
    exact represents_zero v
  · by_cases e : b=a
    · subst b
      rw [clockPath_supported]
      simp only [path]
      exact supportedPoly_represents v ks h hh G _ hg a i j
    · rw [clockPath_off_supported g (Ne.symm e)]
      simp only [path,dite_eq_right e]
      exact represents_zero v

def combo {I : Type} {k : ℕ}
    (g : Fin k → I → ClockComplexPolyExpr Y) (b : Fin k → ClockComplexPolyExpr Y) :
    I → ClockComplexPolyExpr Y :=
  fun i => sum (List.finRange k) fun q => mul (b q) (g q i)

theorem combo_represents {I : Type} {k : ℕ} (v : Y → ℝ)
    (g : Fin k → I → ClockComplexPolyExpr Y) (b : Fin k → ClockComplexPolyExpr Y)
    (G : Fin k → I → ℝ[X]) (B : Fin k → ℝ[X])
    (hg : ∀ q i, Represents v (g q i) ((G q i).map Complex.ofRealHom))
    (hb : ∀ q, Represents v (b q) ((B q).map Complex.ofRealHom)) (i : I) :
    Represents v (combo g b i) ((pencilPolyCombo G B i).map Complex.ofRealHom) := by
  simp only [pencilPolyCombo_apply,Polynomial.map_sum]
  apply represents_sum _ (List.nodup_finRange _) (fun _ => List.mem_finRange _)
  intro j
  rw [Polynomial.map_mul]
  exact (hb j).mul (hg j i)

theorem combo_natDegree {I : Type} {k L D : ℕ}
    (g : Fin k → I → ℝ[X]) (b : Fin k → ℝ[X])
    (hg : ∀ q i, (g q i).natDegree ≤ L) (hb : ∀ q, (b q).natDegree ≤ D) (i : I) :
    (pencilPolyCombo g b i).natDegree ≤ L+D := by
  rw [pencilPolyCombo_apply]
  apply natDegree_sum_le_of_forall_le
  intro q _
  exact natDegree_mul_le.trans (Nat.add_le_add (hb q) (hg q i) |>.trans_eq (Nat.add_comm ..))

theorem pencil_natDegree {I J : Type} [Fintype I] (E : I → Matrix J J ℂ) (g : I → ℝ[X])
    (D : ℕ) (hg : ∀ i, (g i).natDegree ≤ D) (x y : J) :
    (polynomialHermitianPencil E g x y).natDegree ≤ D := by
  unfold polynomialHermitianPencil
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hg i))

theorem residual_coeff_zero_iff [Fintype ι] [Fintype A] [Fintype T]
    {e : ι → ℝ} {Δ : ℝ} {M : ℕ} (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (g : ClockPencilCoord ι A s → ℝ[X]) (d : ℕ) :
    (∀ r j : _, ∀ _ : j < d, (clockPencilResidual Q P J W r (clockPencilRealify g)).coeff j = 0) ↔
    (∀ (a : ClockRealEquation ι T) (j : Fin d), ((clockRealPencil Q P J W *ᵥ g) a).coeff j.val = 0) := by
  simp only [clockRealPencil_apply,clockPolyPart_coeff]
  constructor
  · intro h a j
    rw [h a.1 j.val j.isLt,clockPart_zero]
  · intro h r j hj
    apply Complex.ext
    · simpa [clockPart] using h (r,false) ⟨j,hj⟩
    · simpa [clockPart] using h (r,true) ⟨j,hj⟩

end ClockPathSyntax
end Vienna46
