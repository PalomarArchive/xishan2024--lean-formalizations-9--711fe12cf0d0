module
public import Vienna46.ConcreteClockGrids
public import Vienna46.ClockFixedGapRingTest

@[expose] public section
namespace Vienna46

structure ExactClockQuotients {U : Type} (f : U → ℝ) (Δ : ℝ) where
  lookup : U → U → Option ℤ
  some_iff : ∀ x y n, lookup x y = some n ↔ f x-f y=(n:ℝ)*Δ

namespace ExactClockQuotients
variable {U : Type} {f : U → ℝ} {Δ : ℝ}

/-- No comparisons of real numbers occur in the ordered search. -/
def repr (D : ExactClockQuotients f Δ) (xs : List U) (x : U) : U :=
  (xs.find? fun y => (D.lookup x y).isSome).getD x

theorem isSome_iff_congruent (D : ExactClockQuotients f Δ) (x y : U) :
    (D.lookup x y).isSome = true ↔ ∃ n : ℤ, f x - f y = (n:ℝ)*Δ := by
  rw [Option.isSome_iff_exists]
  simp_rw [D.some_iff]

theorem repr_congruent (D : ExactClockQuotients f Δ) (xs : List U)
    (hx : x ∈ xs) :
    (D.lookup x (D.repr xs x)).isSome = true := by
  have hXX : (D.lookup x x).isSome = true := (D.isSome_iff_congruent _ _).mpr ⟨0,by simp⟩
  have h : (xs.find? fun y => (D.lookup x y).isSome).isSome = true :=
    List.find?_isSome.mpr ⟨x,hx,hXX⟩
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h
  exact (show (D.lookup x (D.repr xs x)).isSome = true by
    rw [repr,hy,Option.getD_some]
    exact List.find?_some (p := fun z => (D.lookup x z).isSome) hy)

theorem repr_eq_of_congruent (D : ExactClockQuotients f Δ) (xs : List U)
    (x y : U) (hx : ∃ n : ℤ, f x-f y=(n:ℝ)*Δ) (hm : x∈xs) :
    D.repr xs x = D.repr xs y := by
  have e (z : U) : (D.lookup x z).isSome = (D.lookup y z).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [D.isSome_iff_congruent,D.isSome_iff_congruent]
    exact ⟨(clockCongruenceSetoid f Δ).iseqv.trans ((clockCongruenceSetoid f Δ).iseqv.symm hx),
      (clockCongruenceSetoid f Δ).iseqv.trans hx⟩
  have hF := List.find?_congr (l := xs) (fun z _ => e z)
  have hXX : (D.lookup x x).isSome = true := (D.isSome_iff_congruent _ _).mpr ⟨0,by simp⟩
  have h : (xs.find? fun z => (D.lookup x z).isSome).isSome = true :=
    List.find?_isSome.mpr ⟨x,hm,hXX⟩
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
  simp [repr, hz, ← hF]

def quotient (D : ExactClockQuotients f Δ) (xs : List U) (x : U) : ℤ :=
  (D.lookup x (D.repr xs x)).getD 0

theorem quotient_value (D : ExactClockQuotients f Δ) (xs : List U) (hx : x∈xs) :
    f x = f (D.repr xs x) + (D.quotient xs x : ℝ)*Δ := by
  obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (D.repr_congruent xs hx)
  have h := (D.some_iff _ _ _).mp hn
  rw [quotient,hn,Option.getD_some]
  linarith

def Reps (D : ExactClockQuotients f Δ) (xs : List U) : Type :=
  {x : U // D.repr xs x = x}

instance [Fintype U] [DecidableEq U] (D : ExactClockQuotients f Δ) (xs : List U) :
    Fintype (D.Reps xs) := inferInstanceAs (Fintype {x : U // D.repr xs x = x})

def loc (D : ExactClockQuotients f Δ) (xs : List U) (hx : ∀ x, x ∈ xs) (x : U) :
    D.Reps xs :=
  ⟨D.repr xs x,(D.repr_eq_of_congruent xs _ _
    ((D.isSome_iff_congruent _ _).mp (D.repr_congruent xs (hx x))) (hx x)).symm⟩

theorem distinct (D : ExactClockQuotients f Δ) (xs : List U) (hx : ∀ x, x∈xs)
    (a b : D.Reps xs)
    (hab : ∃ n : ℤ, f a.val - f b.val = (n:ℝ)*Δ) : a=b := by
  apply Subtype.ext
  have h := D.repr_eq_of_congruent xs a.val b.val hab (hx _)
  rw [a.property,b.property] at h
  exact h
end ExactClockQuotients

open scoped BigOperators Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → ℝ} {Δ : ℝ}

def exactClockPadding (D : ExactClockQuotients (concreteClockGapValue e) Δ)
    (xs : List (ι × ι)) : ℕ := Finset.univ.sup fun x => (D.quotient xs x).natAbs

def exactClockGrid (D : ExactClockQuotients (concreteClockGapValue e) Δ)
    (xs : List (ι × ι)) (hx : ∀ x, x∈xs) :
    ClockGrid e Δ (D.Reps xs) (exactClockPadding D xs) where
  rep := fun x => concreteClockGapValue e x.val
  loc := D.loc xs hx
  quot := D.quotient xs
  represented x := D.quotient_value xs (hx x)
  bounded x := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup
      (f := fun y : ι×ι => (D.quotient xs y).natAbs) (Finset.mem_univ x))
  distinct := D.distinct xs hx

def exactTotalClockGrid {A : Type} [Fintype A] {M : ℕ} (Q : ClockGrid e Δ A M)
    (D : ExactClockQuotients (concreteTotalClockValue Q) Δ)
    (xs : List ((A × ι) ⊕ ι)) (hx : ∀ x, x∈xs) :
    TotalClockGrid e Δ Q (D.Reps xs) where
  rep := fun x => concreteTotalClockValue Q x.val
  outLoc a i := D.loc xs hx (.inl (a,i))
  inLoc i := D.loc xs hx (.inr i)
  outQuot a i := D.quotient xs (.inl (a,i))
  inQuot i := D.quotient xs (.inr i)
  outRep a i := D.quotient_value xs (hx (.inl (a,i)))
  inRep i := D.quotient_value xs (hx (.inr i))
  distinct := D.distinct xs hx

#print axioms exactClockGrid
#print axioms exactTotalClockGrid
end Vienna46
