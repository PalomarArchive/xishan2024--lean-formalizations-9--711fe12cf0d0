module

public import Vienna46.Gram
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
namespace Vienna46

/-- A positive semidefinite complex matrix is the Gram matrix of exactly one
column for each nonzero spectral direction. -/
theorem exists_rank_gram_factor {n : Type} [Fintype n] (G : Matrix n n ℂ)
    (h : G.PosSemidef) :
    ∃ (k : Type) (_ : Fintype k) (B : Matrix n k ℂ),
      Fintype.card k = G.rank ∧ B * Bᴴ = G := by
  classical
  let H := h.isHermitian
  let e := H.eigenvalues
  let U : Matrix n n ℂ := H.eigenvectorUnitary
  let K := {j : n // e j ≠ 0}
  let B : Matrix n K ℂ := fun i j => U i j * (Real.sqrt (e j) : ℂ)
  refine ⟨K, inferInstance, B, H.rank_eq_card_non_zero_eigs.symm, ?_⟩
  have hspec : G = U * Matrix.diagonal (fun j => (e j : ℂ)) * Uᴴ := by
    rw [H.spectral_theorem]
    rfl
  ext i j
  rw [Matrix.mul_apply, hspec, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.mul_diagonal]
  let f : n → ℂ := fun l => (U i l * (Real.sqrt (e l) : ℂ)) *
    star (U j l * (Real.sqrt (e l) : ℂ))
  change (∑ l : {l : n // e l ≠ 0}, f l.1) =
    ∑ l, (U i l * (e l : ℂ)) * star (U j l)
  have hf : (∑ l ∈ (Finset.univ.filter fun l : n => e l ≠ 0), f l) =
      ∑ l : {l : n // e l ≠ 0}, f l.1 :=
    Finset.sum_subtype _ (by simp) f
  rw [← hf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : e l = 0
  · simp [hl]
  · rw [ite_eq_left hl]
    have hs : (Real.sqrt (e l) : ℂ) * (Real.sqrt (e l) : ℂ) = (e l : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (h.eigenvalues_nonneg l)
    change f l = _
    dsimp only [f]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← hs]
    ring

/-- Zero-padding a Gram factor along an injection leaves the Gram matrix unchanged. -/
theorem gram_extend_columns {n k l : Type} [Fintype k] [Fintype l]
    (B : Matrix n k ℂ) (e : k ↪ l) :
    let C : Matrix n l ℂ := fun i j => Function.extend e (B i) (fun _ => 0) j
    C * Cᴴ = B * Bᴴ := by
  classical
  dsimp only
  let C : Matrix n l ℂ := fun i j => Function.extend e (B i) (fun _ => 0) j
  change C * Cᴴ = B * Bᴴ
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  let f : l → ℂ := fun a => C i a * star (C j a)
  change (∑ a, f a) = ∑ a, B i a * star (B j a)
  calc
    _ = ∑ a ∈ Finset.univ.map e, f a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hn : ¬ ∃ b, e b = a := by simpa using ha
      simp [f, C, Function.extend_apply' _ _ _ hn]
    _ = _ := by
      rw [Finset.sum_map]
      simp [f, C, e.injective.extend_apply]

theorem exists_gram_factor_width {n : Type} [Fintype n] (G : Matrix n n ℂ)
    (h : G.PosSemidef) (d : ℕ) (hd : G.rank ≤ d) :
    ∃ B : Matrix n (Fin d) ℂ, B * Bᴴ = G := by
  classical
  obtain ⟨k, hk, B, hcard, hgram⟩ := exists_rank_gram_factor G h
  let : Fintype k := hk
  let e := (Fintype.equivFin k).toEmbedding.trans (Fin.castLEEmb (hcard ▸ hd))
  exact ⟨_, (gram_extend_columns B e).trans hgram⟩

variable {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]

/-- Sectorwise PSD Gram data with the rank cap yield amplitudes satisfying
both exact equations. Off-support amplitudes are chosen to be zero. -/
theorem GramCertificate.exists_amplitudes {d : GramData ι κ η}
    {support : Finset ℝ} {dim : ℝ → ℕ} (G : GramCertificate d support dim) :
    ∃ A : AmplitudeCertificate d support dim, amplitudeGram A.amplitude = G.family := by
  classical
  choose B hB using fun z => exists_gram_factor_width (G.family z) (G.positive z) (dim z) (G.rank_le z)
  let A : Amplitudes ι κ η dim := fun z => if z ∈ support then B z else 0
  have hg : amplitudeGram A = G.family := by
    funext z
    by_cases hz : z ∈ support
    · simpa only [amplitudeGram, A, ite_eq_left hz] using hB z
    · simp [amplitudeGram, A, hz, G.offSupport z hz]
  refine ⟨⟨A, fun z hz => ite_eq_right hz, ?_, ?_⟩, hg⟩
  · intro g r r'
    simpa only [← amplitudeGram_apply, hg] using G.isometry g r r'
  · intro x y
    simpa only [← amplitudeGram_apply, hg, outputChoi] using congrFun (congrFun G.channel x) y

end Vienna46

#print axioms Vienna46.exists_rank_gram_factor

#print axioms Vienna46.GramCertificate.exists_amplitudes
