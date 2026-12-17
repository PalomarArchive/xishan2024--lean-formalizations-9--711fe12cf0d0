module
public import Vienna16.AllocatedLookupPhase
public import Mathlib.Order.Fin.Tuple
@[expose] public section
namespace Vienna16

theorem lexGreater_ofFn_iff {n : ℕ} (x y : Bits n) :
    lexGreater (List.ofFn (fun i => (x i,y i))) = true ↔ toLex y < toLex x := by
  induction n with
  | zero =>
    change _ ↔ Pi.Lex (· < ·) (· < ·) y x
    simp [lexGreater,Pi.Lex]
  | succ n ih =>
    rw [List.ofFn_succ]
    change lexGreater ((x 0,y 0)::List.ofFn (fun i : Fin n => (x i.succ,y i.succ))) = true ↔
      Pi.Lex (· < ·) (· < ·) y x
    have hh : Pi.Lex (· < ·) (· < ·) y x ↔
        y 0 < x 0 ∨ y 0 = x 0 ∧ Pi.Lex (· < ·) (· < ·)
          (fun i : Fin n => y i.succ) (fun i : Fin n => x i.succ) := by
      have he := @Fin.pi_lex_lt_cons_cons n (fun _ => Bool) (y 0) (x 0)
        (fun i : Fin n => y i.succ) (fun i : Fin n => x i.succ) (fun {_} => (· < ·))
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y] at ⊢
      exact he
    rw [hh,lexGreater]
    have htail := ih (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)
    change lexGreater (List.ofFn (fun i : Fin n => (x i.succ,y i.succ))) = true ↔
      Pi.Lex (· < ·) (· < ·) (fun i : Fin n => y i.succ) (fun i : Fin n => x i.succ) at htail
    cases hx : x 0 <;> cases hy : y 0 <;> simp [htail,Bool.lt_iff]

abbrev LookupAddress (h : ℕ) := Lex (Bits h)

def lookupAddress {h : ℕ} (v : Bits (h+3)) : LookupAddress h :=
  toLex (fun i : Fin h => v (Fin.castAdd 3 i))

def lookupFlag (h : ℕ) : Fin (h+3) := Fin.natAdd h (0 : Fin 3)
def lookupData (h : ℕ) : Fin (h+3) := Fin.natAdd h (1 : Fin 3)
def lookupOut (h : ℕ) : Fin (h+3) := Fin.natAdd h (2 : Fin 3)

theorem lookupFlag_ne_data (h : ℕ) : lookupFlag h ≠ lookupData h := by
  intro he
  have hh := congrArg Fin.val he
  simp [lookupFlag,lookupData] at hh
theorem lookupFlag_ne_out (h : ℕ) : lookupFlag h ≠ lookupOut h := by
  intro he
  have hh := congrArg Fin.val he
  simp [lookupFlag,lookupOut] at hh
theorem lookupData_ne_out (h : ℕ) : lookupData h ≠ lookupOut h := by
  intro he
  have hh := congrArg Fin.val he
  simp [lookupData,lookupOut] at hh

theorem decodeLookupRecord_order_of_lex {h : ℕ} (x y : Bits (h+3)) (hxy : toLex x ≤ toLex y) :
    lookupOrder (decodeLookupRecord lookupAddress (lookupFlag h) (lookupData h) x)
      (decodeLookupRecord lookupAddress (lookupFlag h) (lookupData h) y) := by
  have hA (v : Bits (h+3)) :
      (decodeLookupRecord lookupAddress (lookupFlag h) (lookupData h) v).address =
        lookupAddress v := by unfold decodeLookupRecord; split <;> rfl
  have hF (v : Bits (h+3)) :
      (decodeLookupRecord lookupAddress (lookupFlag h) (lookupData h) v).isQueryNat =
        if v (lookupFlag h) then 1 else 0 := by unfold decodeLookupRecord; split <;> rfl
  unfold lookupOrder
  rw [hA,hA,hF,hF]
  rcases lt_or_eq_of_le hxy with hh | hh
  · change Pi.Lex (· < ·) (· < ·) x y at hh
    obtain ⟨j,hAgree,hDiff⟩ := hh
    by_cases hr : j.val < h
    · left
      let i : Fin h := ⟨j.val,hr⟩
      have hj : Fin.castAdd 3 i = j := Fin.ext rfl
      change Pi.Lex (· < ·) (· < ·) (fun i : Fin h => x (Fin.castAdd 3 i))
        (fun i : Fin h => y (Fin.castAdd 3 i))
      refine ⟨i,?_ ,?_⟩
      · intro k hk
        exact hAgree (Fin.castAdd 3 k) hk
      · change x (Fin.castAdd 3 i) < y (Fin.castAdd 3 i)
        rwa [hj]
    · right
      have hhead : (fun i : Fin h => x (Fin.castAdd 3 i)) = (fun i => y (Fin.castAdd 3 i)) := by
        funext i
        exact hAgree _ (show (Fin.castAdd 3 i).val < j.val from lt_of_lt_of_le i.isLt (le_of_not_gt hr))
      refine ⟨congrArg toLex hhead,?_⟩
      have hf : x (lookupFlag h) ≤ y (lookupFlag h) := by
        by_cases hj : j.val = h
        · have hJ : j = lookupFlag h := Fin.ext (by simpa [lookupFlag] using hj)
          simpa [hJ] using hDiff.le
        · have hJ : lookupFlag h < j := by change h+0 < j.val; omega
          rw [hAgree (lookupFlag h) hJ]
      cases hx : x (lookupFlag h) <;> cases hy : y (lookupFlag h) <;> simp_all
      exact (by decide : ¬(true:Bool) ≤ false) hf
  · have he : x=y := toLex.injective hh
    subst y
    exact Or.inr ⟨rfl,le_rfl⟩

/-- Classical sorting contract. No asymptotic existence claim is built in. -/
def LexSortingCertificate {N w L : ℕ} (net : Fin L → Fin N × Fin N) : Prop :=
  ∀ v : Fin N → Bits w,
    (List.ofFn (fun i => toLex (evalNetwork (allocatedNetwork net) v i))).Pairwise (· ≤ ·)

theorem LexSortingCertificate.decoded_sorted {N h L : ℕ} {net : Fin L → Fin N × Fin N}
    (H : LexSortingCertificate (w := h+3) net) (v : Fin N → Bits (h+3)) :
    (List.ofFn (fun i => decodeLookupRecord lookupAddress (lookupFlag h) (lookupData h)
      (evalNetwork (allocatedNetwork net) v i))).Pairwise lookupOrder := by
  rw [List.pairwise_ofFn]
  have hh := List.pairwise_ofFn.mp (H v)
  intro i j hij
  exact decodeLookupRecord_order_of_lex _ _ (hh hij)

end Vienna16


