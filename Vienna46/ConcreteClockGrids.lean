module
public import Vienna46.ClockSeries

@[expose] public section
namespace Vienna46
open scoped BigOperators
variable {U : Type}

def clockCongruenceSetoid (f : U → ℝ) (Δ : ℝ) : Setoid U where
  r := fun x y => ∃ n : ℤ, f x - f y = (n:ℝ)*Δ
  iseqv := by
    refine ⟨fun x=>⟨0,by simp⟩,?_,?_⟩
    · intro x y h
      obtain ⟨n,hn⟩ := h
      refine ⟨-n,?_⟩
      push_cast
      linarith
    · intro x y z h h'
      obtain ⟨n,hn⟩ := h
      obtain ⟨m,hm⟩ := h'
      refine ⟨n+m,?_⟩
      push_cast
      rw [add_mul]
      linarith

def ClockCongruenceClass (f : U → ℝ) (Δ : ℝ) : Type :=
  Quotient (clockCongruenceSetoid f Δ)

noncomputable instance clockCongruenceClass_fintype [Fintype U] (f : U → ℝ) (Δ : ℝ) :
    Fintype (ClockCongruenceClass f Δ) := by
  letI : Finite (ClockCongruenceClass f Δ) :=
    Finite.of_surjective (Quotient.mk (clockCongruenceSetoid f Δ)) Quotient.mk_surjective
  exact Fintype.ofFinite _

def clockClassLoc (f : U → ℝ) (Δ : ℝ) (x : U) : ClockCongruenceClass f Δ :=
  Quotient.mk (clockCongruenceSetoid f Δ) x

noncomputable def clockClassRep (f : U → ℝ) (Δ : ℝ) (a : ClockCongruenceClass f Δ) : ℝ :=
  f (Quotient.out a)

theorem clockClassRep_exists_quotient (f : U → ℝ) (Δ : ℝ) (x : U) :
    ∃ n : ℤ, f x - clockClassRep f Δ (clockClassLoc f Δ x) = (n:ℝ)*Δ := by
  have H := (Quotient.out_eq (clockClassLoc f Δ x)).symm
  exact @Quotient.exact U (clockCongruenceSetoid f Δ) x (Quotient.out (clockClassLoc f Δ x)) H

noncomputable def clockClassQuot (f : U → ℝ) (Δ : ℝ) (x : U) : ℤ :=
  (clockClassRep_exists_quotient f Δ x).choose

theorem clockClassRepresented (f : U → ℝ) (Δ : ℝ) (x : U) :
    f x = clockClassRep f Δ (clockClassLoc f Δ x) + (clockClassQuot f Δ x : ℝ)*Δ := by
  have H := (clockClassRep_exists_quotient f Δ x).choose_spec
  exact sub_eq_iff_eq_add.mp H |>.trans (add_comm _ _)

theorem clockClassDistinct (f : U → ℝ) (Δ : ℝ) (a b : ClockCongruenceClass f Δ)
    (h : ∃ n : ℤ, clockClassRep f Δ a-clockClassRep f Δ b=(n:ℝ)*Δ) : a=b := by
  have H : Quotient.mk (clockCongruenceSetoid f Δ) (Quotient.out a) =
      Quotient.mk (clockCongruenceSetoid f Δ) (Quotient.out b) := Quotient.sound h
  exact (Quotient.out_eq a).symm.trans (H.trans (Quotient.out_eq b))

theorem clockCongruenceClass_card_le [Fintype U] (f : U → ℝ) (Δ : ℝ) :
    Fintype.card (ClockCongruenceClass f Δ) ≤ Fintype.card U :=
  Fintype.card_le_of_surjective (clockClassLoc f Δ) Quotient.mk_surjective

variable {ι A : Type} [Fintype ι] [Fintype A]

def concreteClockGapValue (e : ι → ℝ) (x : ι×ι) : ℝ := e x.1-e x.2

abbrev ConcreteClockClasses (e : ι → ℝ) (Δ : ℝ) : Type :=
  ClockCongruenceClass (concreteClockGapValue e) Δ

noncomputable def concreteClockPadding (e : ι → ℝ) (Δ : ℝ) : ℕ :=
  Finset.univ.sup fun x : ι × ι => (clockClassQuot (concreteClockGapValue e) Δ x).natAbs

/-- Construct the finite Bohr-gap congruence grid for arbitrary finite
energy input, with exactly one chosen representative per class. -/
noncomputable def concreteClockGrid (e : ι → ℝ) (Δ : ℝ) :
    ClockGrid e Δ (ConcreteClockClasses e Δ) (concreteClockPadding e Δ) where
  rep := clockClassRep (concreteClockGapValue e) Δ
  loc := clockClassLoc (concreteClockGapValue e) Δ
  quot := clockClassQuot (concreteClockGapValue e) Δ
  represented := clockClassRepresented (concreteClockGapValue e) Δ
  bounded := by
    intro x
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.le_sup
      (f:=fun y : ι×ι=>(clockClassQuot (concreteClockGapValue e) Δ y).natAbs)
      (Finset.mem_univ x)
  distinct := clockClassDistinct (concreteClockGapValue e) Δ

variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}

def concreteTotalClockValue (Q : ClockGrid e Δ A M) : ((A × ι) ⊕ ι) → ℝ :=
  Sum.elim (fun x => Q.rep x.1 + e x.2) e

abbrev ConcreteTotalClockClasses (Q : ClockGrid e Δ A M) : Type :=
  ClockCongruenceClass (concreteTotalClockValue Q) Δ

/-- The total-energy congruence grid for all input energies and shifted
output representatives. -/
noncomputable def concreteTotalClockGrid (Q : ClockGrid e Δ A M) :
    TotalClockGrid e Δ Q (ConcreteTotalClockClasses Q) where
  rep := clockClassRep (concreteTotalClockValue Q) Δ
  outLoc a j := clockClassLoc (concreteTotalClockValue Q) Δ (Sum.inl (a,j))
  outQuot a j := clockClassQuot (concreteTotalClockValue Q) Δ (Sum.inl (a,j))
  inLoc i := clockClassLoc (concreteTotalClockValue Q) Δ (Sum.inr i)
  inQuot i := clockClassQuot (concreteTotalClockValue Q) Δ (Sum.inr i)
  outRep a j := clockClassRepresented (concreteTotalClockValue Q) Δ (Sum.inl (a,j))
  inRep i := clockClassRepresented (concreteTotalClockValue Q) Δ (Sum.inr i)
  distinct := clockClassDistinct (concreteTotalClockValue Q) Δ

#print axioms Vienna46.concreteClockGrid
#print axioms Vienna46.concreteTotalClockGrid
end Vienna46

