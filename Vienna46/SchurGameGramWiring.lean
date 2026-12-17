module
public import Vienna46.SchurCorrelationHull
public import Vienna46.SchurGameReverseRoundScore
@[expose] public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

omit [Fintype I] in
theorem schurGame_gauge_unitary (U : I → Matrix D D ℂ) (h : ∀ i, (U i)ᴴ*U i=1) (i₀ : I) :
    (U i₀)ᴴ*U i₀ = 1 ∧
    (∀ i, ((U i₀)ᴴ*U i)ᴴ*((U i₀)ᴴ*U i)=1) ∧
    (∀ i j, schurBlockCorrelation ((U i₀)ᴴ*U i) ((U i₀)ᴴ*U j) =
      schurBlockCorrelation (U i) (U j)) := by
  have hh (i j : I) : ((U i₀)ᴴ*U i)ᴴ*((U i₀)ᴴ*U j)=(U i)ᴴ*U j := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = (U i)ᴴ*(U i₀*(U i₀)ᴴ)*U j := by noncomm_ring
      _ = _ := by rw [mul_eq_one_comm.mp (h i₀),mul_one]
  exact ⟨h _,fun i => (hh i i).trans (h i), fun i j => by
    simp only [schur_block_correlation_eq_trace,Matrix.star_eq_conjTranspose,hh]⟩

noncomputable def schurGameGramPair (F : I×I → ℂ) (c d : I → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * d j * F (i,j)

omit [DecidableEq D] in
theorem schurGameGramPair_trace (U : I → Matrix D D ℂ) (c d : I → ℂ) :
    schurGameGramPair (fun ij => schurBlockCorrelation (U ij.1) (U ij.2)) c d =
      (((∑ i, c i • U i)ᴴ) * (∑ j,d j • U j)).trace / (Fintype.card D : ℂ) := by
  simp only [schurGameGramPair,schur_block_correlation_eq_trace,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul, Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
    Finset.sum_div,← mul_div_assoc]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem schurGameGramPair_continuous (c d : I → ℂ) :
    Continuous (fun F => schurGameGramPair F c d) := by
  unfold schurGameGramPair
  fun_prop

theorem schurGameGramPair_residual_sq (U : I → Matrix D D ℂ) (c : I → ℂ) :
    (schurGameGramPair (fun ij => schurBlockCorrelation (U ij.1) (U ij.2)) c c).re =
        ‖∑ i, c i • U i‖^2 / (Fintype.card D : ℝ) := by
  rw [schurGameGramPair_trace, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
    ← schurGame_frobenius_sq_trace]

end Vienna46
