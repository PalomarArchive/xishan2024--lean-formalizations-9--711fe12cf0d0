module
public import Vienna46.SchurCorrelationHull
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
set_option linter.style.haveILetI false
namespace Vienna46
open scoped Matrix BigOperators
variable {I D E : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem schurGame_reindex_tracial {E : Type} [Fintype E] [DecidableEq E] (e : D ≃ E)
    (A B : Matrix D D ℂ) :
    schurBlockCorrelation (Matrix.reindex e e A) (Matrix.reindex e e B) =
      schurBlockCorrelation A B := by
  unfold schurBlockCorrelation
  rw [Fintype.card_congr e]
  congr 1
  apply Fintype.sum_equiv e.symm
  intro i
  apply Fintype.sum_equiv e.symm
  intro j
  rfl

theorem schurGame_generator_any_index [Nonempty D]
    (U : I → Matrix D D ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1) :
    (fun ij : I×I => schurBlockCorrelation (U ij.1) (U ij.2)) ∈ schurTracialGenerators I := by
  let e := Fintype.equivFin D
  refine ⟨Fintype.card D, Fintype.card_pos, fun i => Matrix.reindex e e (U i), ?_,?_⟩
  · intro i
    change (Matrix.reindex e e (U i))ᴴ * Matrix.reindex e e (U i) = 1
    have he : (Matrix.reindex e e (U i))ᴴ = Matrix.reindex e e (U i)ᴴ := rfl
    rw [he]
    change (Matrix.reindexAlgEquiv ℂ ℂ e ((U i)ᴴ)) * (Matrix.reindexAlgEquiv ℂ ℂ e (U i))=1
    rw [← map_mul,hU,map_one]
  · intro ij
    exact (schurGame_reindex_tracial e _ _).symm

private def gameBlocks (m n d e : ℕ) (j : Fin (m*e) ⊕ Fin (n*d)) : Type :=
  Sum.elim (fun _ => Fin d) (fun _ => Fin e) j

private instance gameBlocksFintype (m n d e : ℕ) (j : Fin (m*e) ⊕ Fin (n*d)) :
    Fintype (gameBlocks m n d e j) := by
  cases j <;> exact inferInstanceAs (Fintype (Fin _))

private instance gameBlocksDecEq (m n d e : ℕ) (j : Fin (m*e) ⊕ Fin (n*d)) :
    DecidableEq (gameBlocks m n d e j) := by
  cases j <;> exact inferInstanceAs (DecidableEq (Fin _))

theorem schurGame_rational_weight_generators (F G : I×I → ℂ)
    (hF : F ∈ schurTracialGenerators I) (hG : G ∈ schurTracialGenerators I)
    (m n : ℕ) (hmn : 0 < m+n) :
    ((m : ℝ)/(m+n)) • F + ((n : ℝ)/(m+n)) • G ∈ schurTracialGenerators I := by
  obtain ⟨d,hd,U,hu,hrelU⟩ := hF
  obtain ⟨e,he,V,hv,hrelV⟩ := hG
  let J := Fin (m*e) ⊕ Fin (n*d)
  let B : J → Type := gameBlocks m n d e
  let : ∀ j, Fintype (B j) := gameBlocksFintype m n d e
  letI : ∀ j, DecidableEq (B j) := gameBlocksDecEq m n d e
  let W (i : I) (j : J) : Matrix (B j) (B j) ℂ := Sum.rec (fun _ => U i) (fun _ => V i) j
  have hcard : Fintype.card (Σ j, B j) = (m+n)*d*e := by
    rw [Fintype.card_sigma,Fintype.sum_sum_type]
    change (∑ _ : Fin (m*e), Fintype.card (Fin d)) + (∑ _ : Fin (n*d), Fintype.card (Fin e)) = _
    simp only [Fintype.card_fin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simpa only [Nat.cast_id] using (by ring : (m*e)*d+(n*d)*e=(m+n)*d*e)
  letI : Nonempty (Σ j, B j) := Fintype.card_pos_iff.mp (hcard ▸ Nat.mul_pos (Nat.mul_pos hmn hd) he)
  have hW (i : I) : (Matrix.blockDiagonal' (W i))ᴴ * Matrix.blockDiagonal' (W i)=1 := by
    rw [Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_one]
    congr 1
    funext j
    rcases j with j|j
    · exact hu i
    · exact hv i
  have hend := schurGame_generator_any_index (fun i => Matrix.blockDiagonal' (W i)) hW
  convert hend using 1
  funext ij
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply,hrelU,hrelV,
    schur_block_correlation_eq_trace,schur_block_correlation_eq_trace,schur_block_correlation_eq_trace,
    show star (Matrix.blockDiagonal' (W ij.1)) = (Matrix.blockDiagonal' (W ij.1))ᴴ by rfl,
    Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
    Matrix.trace_blockDiagonal', Fintype.sum_sum_type,hcard]
  change _ = ((∑ _ : Fin (m*e), ((U ij.1)ᴴ*U ij.2).trace) +
    (∑ _ : Fin (n*d), ((V ij.1)ᴴ*V ij.2).trace)) / _
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Matrix.star_eq_conjTranspose, Complex.real_smul, Nat.cast_add,Nat.cast_mul]
  push_cast
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he' : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have ht : ((m:ℂ)+(n:ℂ)) ≠ 0 := by exact_mod_cast hmn.ne'
  field_simp

theorem schurGame_rat_mix_generators (F G : I×I → ℂ)
    (hF : F ∈ schurTracialGenerators I) (hG : G ∈ schurTracialGenerators I)
    (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (q : ℝ) • F + (1-(q : ℝ)) • G ∈ schurTracialGenerators I := by
  let m := q.num.toNat
  let n := q.den - m
  have hnum : (m:ℤ)=q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hqeq : (q:ℝ) = (m:ℝ)/q.den := by
    rw [Rat.cast_def, ← hnum, Int.cast_natCast]
  have hd : (q.den:ℝ)>0 := by exact_mod_cast q.den_pos
  have hm : m ≤ q.den := by
    have hh : (q:ℝ) ≤ 1 := by exact_mod_cast hq'
    rw [hqeq,div_le_iff₀ hd, one_mul] at hh
    exact_mod_cast hh
  have hmn : m+n=q.den := Nat.add_sub_of_le hm
  have hmn' : (m : ℝ)+(n : ℝ)=q.den := by exact_mod_cast hmn
  have hn : 1-(q:ℝ) = (n:ℝ)/q.den := by
    rw [hqeq]
    field_simp
    linarith
  rw [hn, hqeq, ← hmn']
  exact schurGame_rational_weight_generators F G hF hG m n (by rw [hmn]; exact q.den_pos)

theorem schurGame_convex_closure_generators [Fintype I] :
    Convex ℝ (closure (schurTracialGenerators I)) := by
  intro F hF G hG a b ha hb hab
  let S := schurTracialGenerators I
  let f : ℝ → (I×I → ℂ) := fun t => t • F + (1-t) • G
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hclosed : IsClosed (f ⁻¹' closure S) := isClosed_closure.preimage hf
  have hrat : (fun q : ℚ => (q:ℝ)) '' {q : ℚ | 0 ≤ q ∧ q ≤ 1} ⊆ f ⁻¹' closure S := by
    rintro _ ⟨q, ⟨hq,hq'⟩, rfl⟩
    let g : ((I×I → ℂ) × (I×I → ℂ)) → (I×I → ℂ) :=
      fun p => (q:ℝ) • p.1+(1-(q:ℝ)) • p.2
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hc : S ×ˢ S ⊆ g ⁻¹' closure S := by
      rintro ⟨F',G'⟩ ⟨h₁,h₂⟩
      exact subset_closure (schurGame_rat_mix_generators F' G' h₁ h₂ q hq hq')
    have hh := closure_minimal hc (isClosed_closure.preimage hg)
    exact hh (a := (F,G)) (by rw [closure_prod_eq]; exact ⟨hF,hG⟩)
  have hh := closure_minimal hrat hclosed
  have hset : (fun q : ℚ => (q:ℝ)) '' {q : ℚ | 0 ≤ q ∧ q ≤ 1} =
      Set.Icc (0:ℝ) 1 ∩ Set.range Rat.cast := by
    ext t
    constructor
    · rintro ⟨q,⟨h₁,h₂⟩,rfl⟩
      exact ⟨⟨by change (0:ℝ) ≤ (q:ℝ); exact_mod_cast h₁,
        by change (q:ℝ) ≤ (1:ℝ); exact_mod_cast h₂⟩,q,rfl⟩
    · rintro ⟨⟨h₁,h₂⟩,q,rfl⟩
      exact ⟨q,⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,rfl⟩
  have hnt : (Set.Icc (0:ℝ) 1).Nontrivial :=
    ⟨0,⟨le_rfl,by norm_num⟩,1,⟨by norm_num,le_rfl⟩,by norm_num⟩
  rw [hset,closure_ordConnected_inter_rat Set.ordConnected_Icc hnt,isClosed_Icc.closure_eq] at hh
  have hres := hh (show (0:ℝ) ≤ a ∧ a ≤ 1 from ⟨ha,by linarith⟩)
  have hb' : 1-a=b := by linarith
  simpa [f,hb'] using hres

theorem schurGame_closed_generators_eq_hull [Fintype I] :
    closure (schurTracialGenerators I) = schurCorrelationHull I := by
  apply le_antisymm
  · exact closure_mono (subset_convexHull ℝ _)
  · exact closure_minimal (convexHull_min subset_closure schurGame_convex_closure_generators)
      isClosed_closure
end Vienna46
