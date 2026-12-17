module
public import Vienna46.ClockSDP

@[expose] public section
namespace Vienna46

/-- No real decision procedure appears in the syntax of the two polynomial
constraints. The second unknown is an inverse witness off the equality locus. -/
theorem energy_selector_iff (x y b : ℝ) :
    (∃ u : ℝ, (x-y)*b = 0 ∧ (x-y)*u = 1-b) ↔
      b = (by classical exact if x = y then 1 else 0) := by
  classical
  by_cases h : x = y
  · subst y
    simp only [sub_self,zero_mul,true_and,exists_const,ite_true]
    constructor <;> intro hz <;> linarith
  · have hs : x-y ≠ 0 := sub_ne_zero.mpr h
    simp only [h,ite_false]
    constructor
    · rintro ⟨u,hu,_⟩
      exact (mul_eq_zero.mp hu).resolve_left hs
    · rintro rfl
      exact ⟨(x-y)⁻¹,by simp,by simp [hs]⟩

theorem energy_selectors_exist {L : Type*} (x y : L → ℝ) :
    ∃ b u : L → ℝ, ∀ a, (x a-y a)*b a = 0 ∧ (x a-y a)*u a = 1-b a := by
  classical
  let b a : ℝ := if x a = y a then 1 else 0
  have h a := (energy_selector_iff (x a) (y a) (b a)).2 rfl
  choose u hu using h
  exact ⟨b,u,hu⟩

#print axioms energy_selector_iff
#print axioms energy_selectors_exist

end Vienna46
