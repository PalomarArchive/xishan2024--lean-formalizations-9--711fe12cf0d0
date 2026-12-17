module
public import Vienna46.ClearedPivotSolution

@[expose] public section
namespace Vienna46
open scoped Matrix
variable {I J R : Type} [Fintype I] [Fintype J] [CommRing R] [Nontrivial R]

def extendMinor {I : Type} {n : ℕ} (f : Fin n ↪ I) (x : I) (hx : x∉Set.range f) : Fin n ⊕ Unit ↪ I :=
  ⟨Sum.elim f (fun _ => x),by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (f.injective h)
      | inr b => exact False.elim (hx ⟨a,h⟩)
    | inr a =>
      cases b with
      | inl b => exact False.elim (hx ⟨b,h.symm⟩)
      | inr b => cases a; cases b; rfl⟩

noncomputable def minorComplEquiv {I : Type} {n : ℕ} (f : Fin n ↪ I) :
    Fin n ⊕ {i : I // i∉Set.range f} ≃ I := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun i => i∈Set.range f))

theorem minorComplEquiv_inl {I : Type} {n : ℕ} (f : Fin n ↪ I) (i : Fin n) :
    minorComplEquiv f (Sum.inl i)=f i := rfl

theorem minorComplEquiv_inr {I : Type} {n : ℕ} (f : Fin n ↪ I) (i : {i : I // i∉Set.range f}) :
    minorComplEquiv f (Sum.inr i)=i.val := rfl

/-- A maximal polynomial minor exists, with the empty minor used when the
coefficient matrix is zero. Every one-row/one-column border vanishes. -/
theorem exists_maximal_bordered_minor (T : Matrix I J R) :
    ∃ (m : ℕ) (a : Fin m ↪ I) (b : Fin m ↪ J),
      m≤Fintype.card J ∧ (T.submatrix a b).det≠0 ∧
      ∀ (i : I) (j : J) (hi : i∉Set.range a) (hj : j∉Set.range b),
        (T.submatrix (extendMinor a i hi) (extendMinor b j hj)).det=0 := by
  classical
  let P (n : ℕ) := ∃ (a : Fin n ↪ I) (b : Fin n ↪ J), (T.submatrix a b).det≠0
  have H0 : P 0 := by
    let a : Fin 0 ↪ I := ⟨fun x => Fin.elim0 x,fun x=>Fin.elim0 x⟩
    let b : Fin 0 ↪ J := ⟨fun x => Fin.elim0 x,fun x=>Fin.elim0 x⟩
    exact ⟨a,b,by simp [Matrix.det_isEmpty]⟩
  let m := Nat.findGreatest P (Fintype.card J)
  obtain ⟨a,b,hdet⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card J)) H0
  refine ⟨m,a,b,Nat.findGreatest_le _,hdet,?_⟩
  intro i j hi hj
  let a' := extendMinor a i hi
  let b' := extendMinor b j hj
  by_contra hn
  let e : Fin m ⊕ Unit ≃ Fin (m+1) := (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp))).trans finSumFinEquiv
  let a'' := (e.symm.toEmbedding).trans a'
  let b'' := (e.symm.toEmbedding).trans b'
  have Hd : (T.submatrix a'' b'').det = (T.submatrix a' b').det :=
    Matrix.det_submatrix_equiv_self e.symm (T.submatrix a' b')
  have Hcard := Fintype.card_le_of_injective b'' b''.injective
  rw [Fintype.card_fin] at Hcard
  have hm := Nat.le_findGreatest Hcard (show P (m+1) from ⟨a'',b'',by rw [Hd]; exact hn⟩)
  exact (Nat.not_succ_le_self m) hm

#print axioms Vienna46.exists_maximal_bordered_minor
end Vienna46

