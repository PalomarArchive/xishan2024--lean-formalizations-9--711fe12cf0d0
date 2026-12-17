module
public import Vienna16.ExactCubicCost
@[expose] public section
namespace Vienna16
open scoped BigOperators

section Contraction
variable {R : Type*} [NormedRing R] [NormOneClass R]

theorem list_prod_norm_le_one (l : List R) (h : ∀ a ∈ l, ‖a‖ ≤ 1) :
    ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.prod_cons]
      calc
        ‖a*l.prod‖ ≤ ‖a‖ * ‖l.prod‖ := norm_mul_le _ _
        _ ≤ 1*1 := mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
          (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _

theorem list_prod_two_contracting_errors {α : Type*} (l : List α) (f g : α → R)
    (hf : ∀ a ∈ l, ‖f a‖ ≤ 1) (hg : ∀ a ∈ l, ‖g a‖ ≤ 1) :
    ‖(l.map f).prod - (l.map g).prod‖ ≤ (l.map (fun a => ‖f a-g a‖)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hf' (b : α) (hb : b ∈ l) := hf b (by simp [hb])
      have hg' (b : α) (hb : b ∈ l) := hg b (by simp [hb])
      have hnorm : ‖(l.map g).prod‖ ≤ 1 :=
        list_prod_norm_le_one _ (fun b hb => by
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
          exact hg' q hq)
      let F := (l.map f).prod
      let G := (l.map g).prod
      change ‖f a * F - g a * G‖ ≤ _
      rw [show f a * F - g a * G = (f a-g a)*G + f a*(F-G) by noncomm_ring]
      calc
        _ ≤ ‖(f a-g a)*G‖ + ‖f a*(F-G)‖ := norm_add_le _ _
        _ ≤ ‖f a-g a‖ * ‖G‖ + ‖f a‖ * ‖F-G‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖f a-g a‖ + (l.map (fun a => ‖f a-g a‖)).sum := by
          apply add_le_add
          · simpa using mul_le_mul_of_nonneg_left hnorm (norm_nonneg (f a-g a))
          · exact (show ‖f a‖*‖F-G‖ ≤ ‖F-G‖ by
              simpa using mul_le_mul_of_nonneg_right (hf a (by simp)) (norm_nonneg (F-G)))
                |>.trans (ih hf' hg')

/-- Products of the exact slice evolutions and mean replacements are within Kε
if each slice has error at most ε. The bound does not depend on internal gate counts. -/
theorem list_prod_contracting_uniform_error {α : Type*} (l : List α) (f g : α → R)
    (hf : ∀ a ∈ l, ‖f a‖ ≤ 1) (hg : ∀ a ∈ l, ‖g a‖ ≤ 1)
    (ε : ℝ) (he : ∀ a ∈ l, ‖f a-g a‖ ≤ ε) :
    ‖(l.map f).prod - (l.map g).prod‖ ≤ l.length * ε := by
  refine (list_prod_two_contracting_errors l f g hf hg).trans ?_
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hi := ih (fun b hb => hf b (by simp [hb])) (fun b hb => hg b (by simp [hb]))
        (fun b hb => he b (by simp [hb]))
      linarith [he a (by simp)]

omit [NormOneClass R] in
theorem list_sum_norm_control {α : Type*} (l : List α) (A : α → R) (d : α → ℝ)
    (hA : ∀ a ∈ l, ‖A a‖ ≤ d a) : ‖(l.map A).sum‖ ≤ (l.map d).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (hA a (by simp)) (ih fun b hb => hA b (by simp [hb])))

omit [NormOneClass R] in
/-- First-order linearization of a short slice. Each pulse has linear
coefficient A, radius d, and quadratic scalar remainder d²/2; the slice's
remainder is the square of its total cost divided by two. -/
theorem list_prod_first_order_control {α : Type*} (l : List α) (U A : α → R) (d : α → ℝ)
    (hU : ∀ a ∈ l, ‖U a‖ ≤ 1)
    (hD : ∀ a ∈ l, ‖U a-1‖ ≤ d a)
    (hA : ∀ a ∈ l, ‖A a‖ ≤ d a)
    (hQ : ∀ a ∈ l, ‖U a-1-A a‖ ≤ (d a)^2/2) :
    ‖(l.map U).prod - 1 - (l.map A).sum‖ ≤ ((l.map d).sum)^2/2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    let P := (l.map U).prod
    let S := (l.map A).sum
    let D := (l.map d).sum
    change ‖U a * P - 1 - (A a + S)‖ ≤ (d a + D)^2 / 2
    have hmem (b : α) (hb : b ∈ l) : b ∈ a::l := List.mem_cons_of_mem _ hb
    have hi : ‖P-1-S‖ ≤ D^2/2 := ih (fun b hb => hU b (hmem b hb))
      (fun b hb => hD b (hmem b hb)) (fun b hb => hA b (hmem b hb)) (fun b hb => hQ b (hmem b hb))
    have hs : ‖S‖ ≤ D := list_sum_norm_control l A d fun b hb => hA b (hmem b hb)
    have hd0 : 0 ≤ d a := (norm_nonneg _).trans (hD a (by simp))
    have hD0 : 0 ≤ D := (norm_nonneg _).trans hs
    rw [show U a * P-1-(A a+S) = (U a*(P-1-S)+(U a-1-A a))+(U a-1)*S by noncomm_ring]
    calc
      _ ≤ (‖U a*(P-1-S)‖ + ‖U a-1-A a‖) + ‖(U a-1)*S‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((D^2/2) + (d a)^2/2) + d a*D := by
        apply add_le_add
        · apply add_le_add _ (hQ a (by simp))
          exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
            (hU a (by simp)) (norm_nonneg _)).trans (by simpa using hi))
        · exact (norm_mul_le _ _).trans (mul_le_mul (hD a (by simp)) hs (norm_nonneg _) hd0)
      _ = _ := by ring

end Contraction
end Vienna16
#print axioms Vienna16.list_prod_first_order_control

