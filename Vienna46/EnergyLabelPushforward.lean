module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace Vienna46
open scoped BigOperators

variable {L E V : Type*} [Fintype L] [AddCommMonoid V]

noncomputable def labelImage (e : L → E) : Finset E := by
  classical
  exact Finset.univ.image e

noncomputable def labelPush (e : L → E) (v : L → V) (x : E) : V := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => e a = x), v a

theorem mem_labelImage (e : L → E) (x : E) : x ∈ labelImage e ↔ ∃ a, e a = x := by
  classical
  simp [labelImage]

theorem labelPush_eq_sum_ite (e : L → E) (v : L → V) (x : E) :
    labelPush e v x = (by classical exact ∑ a, if e a = x then v a else 0) := by
  classical
  exact Finset.sum_filter _ _

theorem labelPush_off (e : L → E) (v : L → V) {x : E} (hx : x ∉ labelImage e) :
    labelPush e v x = 0 := by
  classical
  rw [labelPush_eq_sum_ite]
  apply Finset.sum_eq_zero
  intro a _
  rw [ite_eq_right fun he => hx ((mem_labelImage e x).2 ⟨a,he⟩)]

theorem labelPush_total (e : L → E) (v : L → V) :
    (∑ x ∈ labelImage e, labelPush e v x) = ∑ a, v a := by
  classical
  exact Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset L)) (t := labelImage e) (g := e)
    (fun a _ => (mem_labelImage e _).2 ⟨a,rfl⟩) v

theorem labelImage_card_le (e : L → E) : (labelImage e).card ≤ Fintype.card L := by
  classical
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- A preimage by selecting one representative per value. Choice belongs
only to completeness of the mathematical encoding, not the formula. -/
noncomputable def labelRepresentative (e : L → E) (x : E) (h : x ∈ labelImage e) : L :=
  Classical.choose ((mem_labelImage e x).1 h)

theorem labelRepresentative_spec (e : L → E) (x : E) (h : x ∈ labelImage e) :
    e (labelRepresentative e x h) = x :=
  Classical.choose_spec ((mem_labelImage e x).1 h)

noncomputable def labelLift (e : L → E) (g : E → V) (a : L) : V := by
  classical
  exact if a = labelRepresentative e (e a) ((mem_labelImage e (e a)).2 ⟨a,rfl⟩)
    then g (e a) else 0

theorem labelPush_lift (e : L → E) (g : E → V)
    (hg : ∀ x ∉ labelImage e, g x = 0) (x : E) : labelPush e (labelLift e g) x = g x := by
  classical
  by_cases h : x ∈ labelImage e
  · let a := labelRepresentative e x h
    have ha : e a = x := labelRepresentative_spec e x h
    unfold labelPush
    rw [Finset.sum_eq_single a]
    · unfold labelLift
      have hre : labelRepresentative e (e a) ((mem_labelImage e (e a)).2 ⟨a,rfl⟩) = a := by
        simp only [ha]
        rfl
      rw [ite_eq_left hre.symm,ha]
    · intro b hb hne
      have hbe : e b = x := (Finset.mem_filter.mp hb).2
      unfold labelLift
      have hre : labelRepresentative e (e b) ((mem_labelImage e (e b)).2 ⟨b,rfl⟩) = a := by
        simp only [hbe]
        rfl
      simp [hre,hne]
    · intro hz
      exact (hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)).elim
  · rw [labelPush_off e _ h, hg x h]

#print axioms labelPush_total
#print axioms labelPush_lift

end Vienna46
