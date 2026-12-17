module
public import Vienna46.SchurHullGeometry
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def schurSign (b : Bool) : ℂ := if b then 1 else -1

noncomputable def schurFlip (i : I) : (I → Bool) ≃ (I → Bool) :=
  let g (s : I → Bool) := Function.update s i (!(s i))
  have h : Function.Involutive g := by
    intro s
    funext j
    by_cases hj : j = i
    · subst j; simp [g]
    · simp [g,Function.update_of_ne hj]
  ⟨g,g,h,h⟩

theorem schur_sign_average (i j : I) :
    (∑ s : I → Bool, schurSign (s i) * schurSign (s j)) =
      if i = j then (Fintype.card (I → Bool) : ℂ) else 0 := by
  classical
  by_cases h : i = j
  · subst j
    have hs (s : I → Bool) : schurSign (s i) * schurSign (s i) = 1 := by
      cases s i <;> simp [schurSign]
    simp [hs]
  · simp only [ite_eq_right h]
    let f (s : I → Bool) := schurSign (s i) * schurSign (s j)
    have hf (s : I → Bool) : f (schurFlip i s) = -f s := by
      have hh (b : Bool) : schurSign (!b) = -schurSign b := by cases b <;> simp [schurSign]
      change schurSign (Function.update s i (!(s i)) i) * schurSign (Function.update s i (!(s i)) j) = _
      simp [f,Function.update_of_ne (Ne.symm h),hh,neg_mul]
    have he := Equiv.sum_comp (schurFlip i) f
    simp_rw [hf] at he
    rw [Finset.sum_neg_distrib] at he
    change (∑ s, f s) = 0
    linear_combination -(1 / 2 : ℂ) * he

/-- An elementary scalar-sign diagonal tuple has block correlations equal
to its prescribed phase product exactly when the chosen source labels agree. -/
theorem schur_scalar_partition_generator (f : I → I) (z : I → ℂ)
    (hz : ∀ i, star (z i) * z i = 1) :
    (fun ij : I × I => if f ij.1 = f ij.2 then star (z ij.1) * z ij.2 else 0)
      ∈ schurTracialGenerators I := by
  classical
  let d := Fintype.card (I → Bool)
  let e := (Fintype.equivFin (I → Bool)).symm
  let U (i : I) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun a => z i * schurSign (e a (f i)))
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨fun _ => true⟩
  refine ⟨d,hd,U,?_,?_⟩
  · intro i
    rw [Matrix.star_eq_conjTranspose]
    simp only [U,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b
    · subst b
      have hs : star (schurSign (e a (f i))) * schurSign (e a (f i)) = 1 := by
        cases e a (f i) <;> simp [schurSign]
      simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.star_apply,star_mul]
      rw [show star (schurSign (e a (f i))) * star (z i) * (z i * schurSign (e a (f i))) =
        (star (z i) * z i) * (star (schurSign (e a (f i))) * schurSign (e a (f i))) by ring]
      rw [hz,hs,mul_one]
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  · intro ij
    rw [schurBlockCorrelation]
    simp only [U, Fintype.card_fin]
    have hsum (a : Fin d) :
        (∑ b, star (Matrix.diagonal (fun b => z ij.1 * schurSign (e b (f ij.1))) b a) *
          Matrix.diagonal (fun b => z ij.2 * schurSign (e b (f ij.2))) b a) =
          (star (z ij.1) * z ij.2) * (schurSign (e a (f ij.1)) * schurSign (e a (f ij.2))) := by
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.diagonal_apply_eq,star_mul]
        have hs : star (schurSign (e a (f ij.1))) = schurSign (e a (f ij.1)) := by
          cases e a (f ij.1) <;> simp [schurSign]
        rw [hs]
        ring
      · intro b _ hb
        simp [Matrix.diagonal_apply_ne _ hb]
      · simp
    rw [Finset.sum_congr rfl (fun a _ => hsum a)]
    rw [← Finset.mul_sum, Equiv.sum_comp e (fun s => schurSign (s (f ij.1)) * schurSign (s (f ij.2))),schur_sign_average]
    by_cases hh : f ij.1 = f ij.2 <;> simp [hh, d]

def schurIdentity (ij : I × I) : ℂ := if ij.1 = ij.2 then 1 else 0

def schurPairDelta (a b : I) (z : ℂ) (ij : I × I) : ℂ :=
  if ij.1 = a ∧ ij.2 = b then z
  else if ij.1 = b ∧ ij.2 = a then star z else 0

theorem schur_identity_generator :
    (schurIdentity : I × I → ℂ) ∈ schurTracialGenerators I := by
  have h := schur_scalar_partition_generator (id : I → I) (fun _ => 1) (fun _ => by simp)
  convert h using 1
  funext ij
  simp [schurIdentity]

theorem schur_pair_generator (a b : I) (hab : a ≠ b)
    (z : ℂ) (hz : star z * z = 1) :
    schurIdentity + schurPairDelta a b z ∈ schurTracialGenerators I := by
  classical
  let f (x : I) := if x = b then a else x
  let phase (x : I) : ℂ := if x = b then z else 1
  have hp (i : I) : star (phase i) * phase i = 1 := by
    by_cases hi : i = b
    · simpa only [phase,ite_eq_left hi] using hz
    · simp [phase,hi]
  convert schur_scalar_partition_generator f phase hp using 1
  funext ⟨i,j⟩
  by_cases hi : i = b <;> by_cases hj : j = b
  · subst i; subst j
    have hzz : (starRingEnd ℂ) z * z = 1 := hz
    simp [schurIdentity,schurPairDelta,f,phase,Pi.add_apply,Ne.symm hab,hzz]
  · subst i
    simp [schurIdentity,schurPairDelta,f,phase,Pi.add_apply,Ne.symm hab,hj,Ne.symm hj,eq_comm]
  · subst j
    simp [schurIdentity,schurPairDelta,f,phase,Pi.add_apply,Ne.symm hab,hi,Ne.symm hi,eq_comm]
  · simp [schurIdentity,schurPairDelta,f,phase,Pi.add_apply,hi,hj]

#print axioms Vienna46.schur_pair_generator
#print axioms Vienna46.schur_scalar_partition_generator
end Vienna46

