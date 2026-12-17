module
public import Vienna46.ClockRouteBound

@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {ι : Type} [Fintype ι]

def clockComponentSetoid (e : ι → ℝ) (A : Finset ℝ) : Setoid {z // z ∈ A} where
  r := Relation.ReflTransGen (clockAdjacent e A)
  iseqv :=
    { refl := fun _ => Relation.ReflTransGen.refl
      symm := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih => exact (Relation.ReflTransGen.single ((clockAdjacent_symm e A).symm _ _ hstep)).trans ih
      trans := fun h k => h.trans k }

abbrev ClockComponent (e : ι → ℝ) (A : Finset ℝ) := Quotient (clockComponentSetoid e A)

noncomputable instance (e : ι → ℝ) (A : Finset ℝ) : Fintype (ClockComponent e A) := by
  classical
  exact Quotient.fintype _

noncomputable def componentTag (e : ι → ℝ) (A : Finset ℝ) (a : ℝ) :
    Option (ClockComponent e A) := by
  classical
  exact if h : a ∈ A then some (Quotient.mk _ ⟨a,h⟩) else none

noncomputable def componentRoot (e : ι → ℝ) (A : Finset ℝ) : Option (ClockComponent e A) → ℝ
  | none => 0
  | some q => q.out.val

omit [Fintype ι] in
theorem componentTag_local (e : ι → ℝ) (A : Finset ℝ) (p : ℝ → ℝ)
    (hpop : ∀ a ∉ A, p a = 0) :
    componentLocal e p (componentTag e A) := by
  classical
  intro a b ha hb hab
  have hA : a ∈ A := by by_contra h; exact ha (hpop a h)
  have hB : b ∈ A := by by_contra h; exact hb (hpop b h)
  simp only [componentTag, dite_eq_left hA, dite_eq_left hB, Option.some.injEq]
  apply Quotient.sound
  exact Relation.ReflTransGen.single hab

theorem translate_into_boundedClockSums (e : ι → ℝ) (A : Finset ℝ) (r : ℕ) (hr : A.card ≤ r) :
    translatedPopulationSupport A (componentTag e A) (componentRoot e A) ⊆
      boundedClockSums e (r-1) := by
  classical
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  let q : ClockComponent e A := Quotient.mk _ ⟨a,ha⟩
  have H : Relation.ReflTransGen (clockAdjacent e A) q.out ⟨a,ha⟩ :=
    Quotient.exact q.out_eq
  simpa only [componentTag, dite_eq_left ha,componentRoot,q] using reachable_energy_difference e A r hr H

/-- Any probability table of dimension at most r with exact finite-work
Gram feasibility has an equally small representative supported on the
finite candidate energy set. -/
theorem finite_clock_support_reduction (e : ι → ℝ)
    (p : ℝ → ℝ) (A : Finset ℝ) (r : ℕ) (hr : A.card ≤ r)
    (hp : ∀ a, 0 ≤ p a) (hA : ∀ a ∉ A, p a = 0) (hn : (∑ a ∈ A, p a)=1)
    (J : Matrix (ι × ι) (ι × ι) ℂ) {S : Finset ℝ} {dim : ℝ → ℕ}
    (G : GramCertificate (oneLevelClock e p J) S dim) :
    ∃ A' : Finset ℝ, ∃ p' : ℝ → ℝ,
      A'.card ≤ r ∧ A' ⊆ boundedClockSums e (r-1) ∧
      (∀ a, 0 ≤ p' a) ∧ (∀ a ∉ A', p' a = 0) ∧ (∑ a ∈ A', p' a)=1 ∧
      ∃ S' dim', Nonempty (GramCertificate (oneLevelClock e p' J) S' dim') := by
  classical
  let tag := componentTag e A
  let shift := componentRoot e A
  refine ⟨translatedPopulationSupport A tag shift, componentTranslatePop p tag shift,
    (translatedPopulationSupport_card A tag shift).trans hr, translate_into_boundedClockSums e A r hr,
    translatedPopulation_nonneg p tag shift hp, translatedPopulation_offSupport A p tag shift hA,
    (translatedPopulation_normalized A p tag shift hA).trans hn,
    _,_,⟨componentTranslateCertificate e p tag (componentTag_local e A p hA) shift J G⟩⟩

#print axioms Vienna46.finite_clock_support_reduction
end Vienna46

