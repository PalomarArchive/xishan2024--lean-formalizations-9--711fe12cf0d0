module
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
@[expose] public section
open scoped Matrix ComplexOrder BigOperators Polynomial
open Set Polynomial Filter Topology
open scoped Asymptotics
namespace Vienna16
abbrev Bits (m : ℕ) := Fin m → Bool
abbrev State (m : ℕ) := Bits m → ℂ
inductive Axis where
  | id | x | y | z
  deriving DecidableEq, Inhabited
def Axis.flip : Axis → Bool → Bool
  | .id, b => b
  | .x, b => !b
  | .y, b => !b
  | .z, b => b
theorem Axis.flip_flip (p : Axis) (b : Bool) : p.flip (p.flip b) = b := by
  cases p <;> cases b <;> rfl
noncomputable def Axis.phase : Axis → Bool → ℂ
  | .id, _ => 1
  | .x, _ => 1
  | .y, false => Complex.I
  | .y, true => -Complex.I
  | .z, false => 1
  | .z, true => -1
abbrev PauliWord (m : ℕ) := Fin m → Axis
def flipWord {m : ℕ} (P : PauliWord m) : Bits m ≃ Bits m where
  toFun b i := (P i).flip (b i)
  invFun b i := (P i).flip (b i)
  left_inv b := funext fun i => (P i).flip_flip (b i)
  right_inv b := funext fun i => (P i).flip_flip (b i)
noncomputable def wordPhase {m : ℕ} (P : PauliWord m) (b : Bits m) : ℂ :=
  ∏ i, (P i).phase (b i)
noncomputable def pauli {m : ℕ} (P : PauliWord m) (v : State m) : State m :=
  fun b => wordPhase P (flipWord P b) * v (flipWord P b)
noncomputable def pulse {m : ℕ} (P : PauliWord m) (θ : ℝ) (v : State m) : State m :=
  fun b => (Real.cos θ : ℂ) * v b + Complex.I * (Real.sin θ : ℂ) * pauli P v b
abbrev Gate (m : ℕ) := PauliWord m × ℝ
abbrev Circuit (m : ℕ) := List (Gate m)
noncomputable def run {m : ℕ} : Circuit m → State m → State m
  | [], v => v
  | g :: gs, v => run gs (pulse g.1 g.2 v)
noncomputable def circuitCost {m : ℕ} (c : Circuit m) : ℝ :=
  (c.map fun g => |g.2|).sum
noncomputable def basis {m : ℕ} (a : Bits m) : State m :=
  fun b => if a = b then 1 else 0
noncomputable def zeroKet (m : ℕ) : State m := basis (fun _ => false)
def sameRay {m : ℕ} (u v : State m) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ b, u b = z * v b
def attainableCosts {m : ℕ} (v : State m) : Set ℝ :=
  {a | ∃ c : Circuit m, sameRay (run c (zeroKet m)) v ∧ a = circuitCost c}
noncomputable def prepCost {m : ℕ} (v : State m) : ℝ :=
  sInf (attainableCosts v)
def splitBits (m n : ℕ) : Bits (m + n) ≃ Bits m × Bits n where
  toFun b := (fun i => b (Fin.castAdd n i), fun j => b (Fin.natAdd m j))
  invFun p := Fin.addCases p.1 p.2
  left_inv b := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp
    · intro j
      simp
  right_inv p := by
    apply Prod.ext
    · funext i
      simp
    · funext j
      simp
noncomputable def tensor {m n : ℕ} (v : State m) (w : State n) : State (m + n) :=
  fun b => v (splitBits m n b).1 * w (splitBits m n b).2
def castState {m n : ℕ} (h : m = n) (v : State m) : State n := h ▸ v
noncomputable def copies {m : ℕ} (v : State m) : (n : ℕ) → State (n * m)
  | 0 => castState (Nat.zero_mul m).symm (zeroKet 0)
  | n + 1 => castState (Nat.succ_mul n m).symm (tensor (copies v n) v)
noncomputable def energy {m : ℕ} (v : State m) : ℝ :=
  ∑ b, Complex.normSq (v b)
noncomputable def copyRate (C : ℕ → ℝ) : ℝ :=
  sInf ((fun n : ℕ => C n / (n : ℝ)) '' Ici 1)
noncomputable def stateCopyRate {m : ℕ} (v : State m) : ℝ :=
  copyRate (fun n => prepCost (copies v n))
def ratesAtCost (c : ℝ) : Set ℝ :=
  {x | ∃ (m : ℕ) (v : State m), 0 < m ∧ energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x}
def RatesOnLargeRegisters (c x : ℝ) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ v : State m,
    energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x
noncomputable def separationRateCoefficient (A : ℝ) : ℝ :=
  121*(27+256*A)*Real.pi
def aksComparatorConstant : ℕ := 705 * 10 ^ 61
noncomputable def amplitudeOne {m : ℕ} (v : State m) : ℝ := ∑ b, ‖v b‖
def costsAt (n : ℕ) (c : ℝ) : Set ℝ :=
  {r | ∃ (m : ℕ) (v : State m), 0 < m ∧ energy v = 1 ∧ prepCost v = c ∧
    r = prepCost (copies v n)}
end Vienna16
namespace Vienna46
abbrev Branch (ι κ η : Type) := ι × κ × η
abbrev Row (ι κ η : Type) := Branch ι κ η × ι
def row {ι κ η : Type} (i : ι) (l : κ) (h : η) (j : ι) : Row ι κ η :=
  ((i,l,h),j)
structure GramData (ι κ η : Type) where
  systemEnergy : ι → ℝ
  auxiliaryEnergy : η → ℝ
  clockOverlap : ℝ → κ → κ → ℂ
  clockWeight : κ → ℝ
  auxiliaryWeight : η → ℝ
  choi : Matrix (ι × ι) (ι × ι) ℂ
section
variable {ι κ η ε : Type} [Fintype ι] [Fintype κ] [Fintype η]
noncomputable def spectralOverlap [Fintype ε] (energy : ε → ℝ)
    (clockVector : κ → ε → ℂ) (a : ℝ) (l l' : κ) : ℂ :=
  ∑ q, if energy q = a then clockVector l q * star (clockVector l' q) else 0
noncomputable def projectedInputGram (d : GramData ι κ η) (g : ℝ)
    (r r' : Branch ι κ η) : ℂ := by
  classical
  exact
  if r.1 = r'.1 ∧ r.2.2 = r'.2.2 then
    d.clockOverlap (g - d.systemEnergy r.1 - d.auxiliaryEnergy r.2.2) r.2.1 r'.2.1
  else 0
abbrev GramFamily (ι κ η : Type) := ℝ → Matrix (Row ι κ η) (Row ι κ η) ℂ
def IsometryEquation (d : GramData ι κ η) (G : GramFamily ι κ η) : Prop :=
  ∀ (g : ℝ) (r r' : Branch ι κ η),
    (∑ j, G (g - d.systemEnergy j) (r,j) (r',j)) = projectedInputGram d g r r'
noncomputable def outputChoi (d : GramData ι κ η) (support : Finset ℝ)
    (G : GramFamily ι κ η) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun x y => ∑ z ∈ support, ∑ l, ∑ h,
    ((d.clockWeight l * d.auxiliaryWeight h : ℝ) : ℂ) *
      G z (row x.1 l h x.2) (row y.1 l h y.2)
structure GramCertificate (d : GramData ι κ η) (support : Finset ℝ)
    (dim : ℝ → ℕ) where
  family : GramFamily ι κ η
  offSupport : ∀ z ∉ support, family z = 0
  positive : ∀ z, (family z).PosSemidef
  rank_le : ∀ z, (family z).rank ≤ dim z
  isometry : IsometryEquation d family
  channel : outputChoi d support family = d.choi
end
section
variable {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]
structure ThermalTarget (ι κ : Type) where
  systemEnergy : ι → ℝ
  clockOverlap : ℝ → κ → κ → ℂ
  clockWeight : κ → ℝ
  choi : Matrix (ι × ι) (ι × ι) ℂ
def ThermalTarget.matches {η : Type} (T : ThermalTarget ι κ) (d : GramData ι κ η) : Prop :=
  d.systemEnergy = T.systemEnergy ∧ d.clockOverlap = T.clockOverlap ∧
  d.clockWeight = T.clockWeight ∧ d.choi = T.choi
end
section
variable {ι κ η ε q : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype ε]
  [Nonempty ε] [Fintype q] [DecidableEq q]
def ThermalTarget.unitData (T : ThermalTarget ι κ) : GramData ι κ Unit where
  systemEnergy := T.systemEnergy
  clockOverlap := T.clockOverlap
  clockWeight := T.clockWeight
  choi := T.choi
  auxiliaryEnergy := fun _ => 0
  auxiliaryWeight := fun _ => 1
end
section
variable {ι q : Type} [Fintype ι] [Fintype q]
noncomputable def clockChoiInputTrace :
    Matrix (ι×ι) (ι×ι) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun C := Matrix.of fun i j => ∑ k, C (i,k) (j,k)
  map_add' A B := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' a A := by ext i j; simp [Finset.mul_sum]
def ClockChoiChannels (ι : Type) [Fintype ι] :
    Set (Matrix (ι×ι) (ι×ι) ℂ) := by
  classical
  exact {C | C.PosSemidef ∧ clockChoiInputTrace C=1}
def ClockChoiExtreme (J : Matrix (ι×ι) (ι×ι) ℂ) : Prop :=
  J∈ClockChoiChannels ι ∧
    ∀ A∈ClockChoiChannels ι, ∀ B∈ClockChoiChannels ι, ∀ a b : ℝ,
      0<a → 0<b → a+b=1 → a • A + b • B=J → A=J ∧ B=J
end
abbrev EnergyTable := AddMonoidAlgebra ℝ ℝ
noncomputable def boltzmannChar (β : ℝ) : Multiplicative ℝ →* ℝ where
  toFun x := Real.exp (-β * x.toAdd)
  map_one' := by change Real.exp (-β * 0) = 1; simp
  map_mul' x y := by
    change Real.exp (-β * (x.toAdd + y.toAdd)) =
      Real.exp (-β * x.toAdd) * Real.exp (-β * y.toAdd)
    rw [mul_add, Real.exp_add]
noncomputable def partition (β : ℝ) : EnergyTable →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℝ (boltzmannChar β)
noncomputable def eigenbasisTable {I : Type*} [Fintype I] (e : I → ℝ) :
    EnergyTable := ∑ i, AddMonoidAlgebra.single (e i) 1
section
variable {D η A : Type} [Fintype D]
noncomputable def occupiedPopulation (occ : η ↪ D) (p : η → ℝ) : D → ℝ :=
  Function.extend occ p 0
noncomputable def gibbsPopulation (β : ℝ) (b : D → ℝ) (j : D) : ℝ :=
  Real.exp (-β * b j) / partition β (eigenbasisTable b)
end
section
variable {ι κ η ε D : Type} [Fintype ε] [Fintype D]
noncomputable def physicalEnvSupport (a : ε → ℝ) (b : D → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun x : ε × D => a x.1 + b x.2)
end
section
variable {ι κ η ε D : Type} [Fintype ι] [Fintype ε] [Fintype D]
noncomputable def jointEnvDim (a : ε → ℝ) (b : D → ℝ) (z : ℝ) : ℕ := by
  classical
  exact Fintype.card {x : ε × D // a x.1 + b x.2 = z}
end
section
variable {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]
def PhysicalBudget (T : ThermalTarget ι κ) (a : ε → ℝ) (β c : ℝ) : Prop :=
  ∃ (η D : Type) (_ : Fintype η) (_ : Fintype D) (_ : Nonempty η) (_ : Nonempty D)
    (d : GramData ι κ η) (b : D → ℝ) (occ : η ↪ D),
    T.matches d ∧ (∀ h, b (occ h) = d.auxiliaryEnergy h) ∧
    (∀ h, 0 < d.auxiliaryWeight h) ∧ (∑ h, d.auxiliaryWeight h) = 1 ∧
    (∀ j, occupiedPopulation occ d.auxiliaryWeight j ≤ c*gibbsPopulation β b j) ∧
    Nonempty (GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b))
end
section
variable {ι κ η ε : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype ε]
noncomputable def gramRankPartition (β : ℝ) (G : GramFamily ι κ η) (S : Finset ℝ) : ℝ :=
  ∑ z ∈ S, (G z).rank * Real.exp (-β * z)
def ThermalRatio (T : ThermalTarget ι κ) (a : ε → ℝ) (β t : ℝ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : Nonempty η) (d : GramData ι κ η)
    (G : GramFamily ι κ η) (S : Finset ℝ),
    T.matches d ∧ d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy ∧
    (∀ z ∉ S, G z = 0) ∧ (∀ z, (G z).PosSemidef) ∧
    IsometryEquation d G ∧ outputChoi d S G = d.choi ∧
    t = gramRankPartition β G S /
      (partition β (eigenbasisTable a)*partition β (eigenbasisTable d.auxiliaryEnergy))
def ThermalSaturated (T : ThermalTarget ι κ) (a : ε → ℝ) (β c : ℝ) : Prop :=
  ∃ (η D : Type) (_ : Fintype η) (_ : Fintype D) (_ : Nonempty η) (_ : Nonempty D)
    (d : GramData ι κ η) (G : GramFamily ι κ η) (S : Finset ℝ) (b : D → ℝ) (occ : η ↪ D),
    T.matches d ∧ (∀ h, b (occ h) = d.auxiliaryEnergy h) ∧
    d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy ∧
    (∀ z ∉ S, G z = 0) ∧ (∀ z, (G z).PosSemidef) ∧
    IsometryEquation d G ∧ outputChoi d S G = d.choi ∧
    (∀ z, (G z).rank = jointEnvDim a b z) ∧
    gramRankPartition β G S =
      partition β (eigenbasisTable a)*partition β (eigenbasisTable d.auxiliaryEnergy)*c
end
abbrev RationalEnergyTable := AddMonoidAlgebra ℚ ℝ
noncomputable def rationalCastTable : RationalEnergyTable →+* EnergyTable :=
  AddMonoidAlgebra.mapRingHom ℝ (algebraMap ℚ ℝ)
section
variable {ι κ η ε : Type} [Fintype ι] [Fintype κ] [Fintype η]
noncomputable def rationalRankTable (G : GramFamily ι κ η) (S : Finset ℝ) :
    RationalEnergyTable :=
  ∑ z ∈ S, AddMonoidAlgebra.single z (↑(G z).rank : ℚ)
end
section
variable {ι κ η ε D : Type} [Fintype ι] [Fintype κ] [Fintype η]
  [Fintype ε] [Fintype D] [Nonempty ε]
noncomputable def extremeRankEnergyTable (G : GramFamily ι κ η) (S : Finset ℝ) : EnergyTable :=
  rationalCastTable (rationalRankTable G S)
end
abbrev EndpointEnergySupport (f : EnergyTable) := {z // z ∈ f.coeff.support}
def endpointHomog {n : ℕ} (a : Fin n → ℤ) : Fin (n+1) → ℤ := Fin.cons 1 a
noncomputable def endpointExposedIndexSets {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) : Finset (Finset I) := by
  classical
  exact (Finset.univ : Finset (Finset I)).filter fun F =>
    F.Nonempty ∧ ∃ L : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ,
      (∀ i, 0 ≤ L (fun d => endpointHomog (a i) d)) ∧
      ∀ i, i ∈ F ↔ L (fun d => endpointHomog (a i) d)=0
def EndpointNewtonFiniteTest (f : EnergyTable) : Prop :=
  f=0 ∨ ∃ n : ℕ, ∃ E : (Fin n → ℚ) →ₗ[ℚ] ℝ, Function.Injective E ∧
    ∃ a : EndpointEnergySupport f → Fin n → ℤ,
      (∀ i, E (fun j => a i j) = i.val) ∧
      ∀ F ∈ endpointExposedIndexSets a, ∀ x : Fin n → ℝ, (∀ j, 0<x j) →
        0 < ∑ i ∈ F, f.coeff i.val * ∏ j, x j ^ (a i j)
section
variable {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]
noncomputable def extremeEndpointSignedTable (β : ℝ) (R H : EnergyTable) : EnergyTable :=
  if partition β H / partition β R ≤ 1 then R-H else H-R
end
section
variable {ι : Type} [Fintype ι]
noncomputable def oneLevelClock (e : ι → ℝ) (p : ℝ → ℝ)
    (J : Matrix (ι × ι) (ι × ι) ℂ) : GramData ι Unit Unit where
  systemEnergy := e
  auxiliaryEnergy := fun _ => 0
  clockOverlap := fun a _ _ => (p a : ℂ)
  clockWeight := fun _ => 1
  auxiliaryWeight := fun _ => 1
  choi := J
end
abbrev PlusBasis (m : ℕ) := Finset (Fin m)
noncomputable def plusEnergy {m : ℕ} (Δ : ℝ) (x : PlusBasis m) : ℝ :=
  (x.card : ℝ) * Δ
noncomputable def plusState (m : ℕ) : Unit → PlusBasis m → ℂ :=
  fun _ _ => ((1 / Real.sqrt (2^m) : ℝ) : ℂ)
section
variable {ι : Type} [Fintype ι]
noncomputable def plusPop (m : ℕ) (Δ a : ℝ) : ℝ :=
  (spectralOverlap (plusEnergy (m := m) Δ) (plusState m) a () ()).re
abbrev PlusClockFeasible (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) (m : ℕ) (Δ : ℝ) : Prop :=
  ∃ S dim, Nonempty (GramCertificate (oneLevelClock e (plusPop m Δ) J) S dim)
def bohrGap (e : ι → ℝ) (x : ι × ι) : ℝ := e x.1 - e x.2
def requiredGapDiff (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) : Set ℝ :=
  {v | ∃ x y, J x y ≠ 0 ∧ v = bohrGap e x - bohrGap e y}
def requiredGapGroup (e : ι → ℝ) (J : Matrix (ι × ι) (ι × ι) ℂ) : AddSubgroup ℝ :=
  AddSubgroup.closure (requiredGapDiff e J)
def energyLattice (Δ : ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ n : ℤ, x = (n : ℝ)*Δ}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨n+m,by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨n,rfl⟩
    exact ⟨-n,by push_cast; ring⟩
end
section
variable {ι A : Type} [Fintype ι] [Fintype A]
structure ClockGrid (e : ι → ℝ) (Δ : ℝ) (A : Type) (M : ℕ) where
  rep : A → ℝ
  loc : ι × ι → A
  quot : ι × ι → ℤ
  represented : ∀ ij, e ij.1 - e ij.2 = rep (loc ij) + (quot ij : ℝ) * Δ
  bounded : ∀ ij, |quot ij| ≤ (M : ℤ)
  distinct : ∀ a b, (∃ n : ℤ, rep a - rep b = (n : ℝ) * Δ) → a = b
end
section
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
variable {ι A : Type} [Fintype ι] [Fintype A]
def concreteClockGapValue (e : ι → ℝ) (x : ι×ι) : ℝ := e x.1-e x.2
end
section
variable {U : Type}
variable {ι A : Type} [Fintype ι] [Fintype A]
abbrev ConcreteClockClasses (e : ι → ℝ) (Δ : ℝ) : Type :=
  ClockCongruenceClass (concreteClockGapValue e) Δ
end
section
variable {U : Type}
noncomputable def clockClassRep (f : U → ℝ) (Δ : ℝ) (a : ClockCongruenceClass f Δ) : ℝ :=
  f (Quotient.out a)
def clockClassLoc (f : U → ℝ) (Δ : ℝ) (x : U) : ClockCongruenceClass f Δ :=
  Quotient.mk (clockCongruenceSetoid f Δ) x
theorem clockClassRep_exists_quotient (f : U → ℝ) (Δ : ℝ) (x : U) :
    ∃ n : ℤ, f x - clockClassRep f Δ (clockClassLoc f Δ x) = (n:ℝ)*Δ := by
  have H := (Quotient.out_eq (clockClassLoc f Δ x)).symm
  exact @Quotient.exact U (clockCongruenceSetoid f Δ) x (Quotient.out (clockClassLoc f Δ x)) H
noncomputable def clockClassQuot (f : U → ℝ) (Δ : ℝ) (x : U) : ℤ :=
  (clockClassRep_exists_quotient f Δ x).choose
variable {ι A : Type} [Fintype ι] [Fintype A]
noncomputable def concreteClockPadding (e : ι → ℝ) (Δ : ℝ) : ℕ :=
  Finset.univ.sup fun x : ι × ι => (clockClassQuot (concreteClockGapValue e) Δ x).natAbs
end
section
variable {U : Type}
theorem clockClassRepresented (f : U → ℝ) (Δ : ℝ) (x : U) :
    f x = clockClassRep f Δ (clockClassLoc f Δ x) + (clockClassQuot f Δ x : ℝ)*Δ := by
  have H := (clockClassRep_exists_quotient f Δ x).choose_spec
  exact sub_eq_iff_eq_add.mp H |>.trans (add_comm _ _)
theorem clockClassDistinct (f : U → ℝ) (Δ : ℝ) (a b : ClockCongruenceClass f Δ)
    (h : ∃ n : ℤ, clockClassRep f Δ a-clockClassRep f Δ b=(n:ℝ)*Δ) : a=b := by
  have H : Quotient.mk (clockCongruenceSetoid f Δ) (Quotient.out a) =
      Quotient.mk (clockCongruenceSetoid f Δ) (Quotient.out b) := Quotient.sound h
  exact (Quotient.out_eq a).symm.trans (H.trans (Quotient.out_eq b))
variable {ι A : Type} [Fintype ι] [Fintype A]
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
end
section
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
structure TotalClockGrid (e : ι → ℝ) (Δ : ℝ) {M : ℕ}
    (Q : ClockGrid e Δ A M) (T : Type) where
  rep : T → ℝ
  outLoc : A → ι → T
  outQuot : A → ι → ℤ
  inLoc : ι → T
  inQuot : ι → ℤ
  outRep : ∀ a j, Q.rep a + e j = rep (outLoc a j) + (outQuot a j : ℝ)*Δ
  inRep : ∀ i, e i = rep (inLoc i) + (inQuot i : ℝ)*Δ
  distinct : ∀ a b, (∃ n : ℤ, rep a - rep b = (n : ℝ)*Δ) → a = b
end
section
variable {U : Type}
variable {ι A : Type} [Fintype ι] [Fintype A]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
def concreteTotalClockValue (Q : ClockGrid e Δ A M) : ((A × ι) ⊕ ι) → ℝ :=
  Sum.elim (fun x => Q.rep x.1 + e x.2) e
abbrev ConcreteTotalClockClasses (Q : ClockGrid e Δ A M) : Type :=
  ClockCongruenceClass (concreteTotalClockValue Q) Δ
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
end
section
variable {ι : Type} [Fintype ι]
abbrev ClockRow (ι : Type) := Row ι Unit Unit
end
abbrev ClockHermCoord (J : Type) := J × J × Bool
abbrev ClockHermSupport (A : Type) (s : A → ℕ) := Σ a : A, ClockHermCoord (Fin (s a))
abbrev ClockTailCoord (ι : Type) := (ι×ι) × (ι×ι) × Bool
abbrev ClockPencilCoord (ι A : Type) (s : A → ℕ) :=
  Option (ClockHermSupport A s) ⊕ ClockTailCoord ι
section
variable {ι A : Type} [Fintype ι] [Fintype A] {s : A → ℕ}
abbrev ClockPencilSupport (A : Type) (s : A → ℕ) := Unit ⊕ (Σ a : A, Fin (s a))
end
section
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ} {s : A → ℕ}
noncomputable def polynomialPencilDegree {R C : Type} [Fintype R] [Fintype C]
    (M : Matrix R C ℝ[X]) : ℕ :=
  Finset.univ.sup (fun z : R × C => (M z.1 z.2).natDegree)
end
abbrev ClockEquation (ι T : Type) := (T × ι × ι) ⊕ ((ι×ι) × (ι×ι))
section
variable {ι A T : Type} [Fintype ι] [Fintype A] {s : A → ℕ}
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
abbrev ClockRealEquation (ι T : Type) := ClockEquation ι T × Bool
end
noncomputable def clockPart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re
noncomputable def clockPolyPart (b : Bool) (p : ℂ[X]) : ℝ[X] :=
  ∑ n ∈ Finset.range (p.natDegree+1), monomial n (clockPart b (p.coeff n))
section
variable {ι A T : Type} [Fintype ι] [Fintype A]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
abbrev ClockPolyMatrix (ι A : Type) := A → ClockRow ι → ClockRow ι → ℂ[X]
noncomputable def clockClearingTerm (B : ℕ) (q : ℤ) : ℂ[X] :=
  X^((B:ℤ)+q).toNat*(1-X)^((B:ℤ)-q).toNat
noncomputable def clockClearedLHS (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (B : ℕ) (F : ClockPolyMatrix ι A) (τ : T) (i i' : ι) : ℂ[X] := by
  classical
  exact ∑ j, ∑ a, if P.outLoc a j=τ then
    clockClearingTerm B (P.outQuot a j) * F a (row i () () j) (row i' () () j) else 0
noncomputable def clockClearingBound (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) : ℕ :=
  max (Finset.univ.sup fun a : A × ι => (P.outQuot a.1 a.2).natAbs)
    (Finset.univ.sup fun i => (P.inQuot i).natAbs)
end
section
variable {I J : Type} [Fintype I] [Fintype J]
noncomputable def matrixPolyLift (V : Matrix I J ℂ) (F : Matrix J J ℂ[X]) : Matrix I I ℂ[X] :=
  V.map C * F * Vᴴ.map C
end
noncomputable def clockHermAlpha (b : Bool) : ℂ := if b then Complex.I/((2:ℕ):ℂ) else 1/((2:ℕ):ℂ)
noncomputable def clockHermBasis {J : Type} [DecidableEq J] (k : ClockHermCoord J) : Matrix J J ℂ :=
  Matrix.of fun i j =>
    (if i=k.1 ∧ j=k.2.1 then clockHermAlpha k.2.2 else 0)
    +(if j=k.1 ∧ i=k.2.1 then star (clockHermAlpha k.2.2) else 0)
def clockBlockCoord {ι A : Type} {s : A → ℕ} (a : A) (k : ClockHermCoord (Fin (s a))) :
    ClockPencilCoord ι A s := Sum.inl (some ⟨a,k⟩)
noncomputable def clockSupportedPoly {ι A : Type} {s : A → ℕ}
    (v : ClockPencilCoord ι A s → ℂ[X]) (a : A) : Matrix (Fin (s a)) (Fin (s a)) ℂ[X] :=
  Matrix.of fun i j => ∑ k, C (clockHermBasis k i j)*v (clockBlockCoord a k)
noncomputable def clockPencilLift {ι A : Type} {s : A → ℕ} (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
    (v : ClockPencilCoord ι A s → ℂ[X]) : ClockPolyMatrix ι A :=
  fun a => matrixPolyLift (W a) (clockSupportedPoly v a)
def clockScalarCoord {ι A : Type} {s : A → ℕ} : ClockPencilCoord ι A s := Sum.inl none
section
variable {ι A T : Type} [Fintype ι] [Fintype A]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
noncomputable def clockClearedRHS (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (B : ℕ) (τ : T) (i i' : ι) : ℂ[X] := by
  classical
  exact if i=i' ∧ P.inLoc i=τ then clockClearingTerm B (P.inQuot i) * X^M*(1-X)^M else 0
end
def clockTailIndex {ι A : Type} {s : A → ℕ} (x y : ι×ι) (b : Bool) :
    ClockPencilCoord ι A s := Sum.inr (x,y,b)
noncomputable def clockPencilTail {ι A : Type} {s : A → ℕ}
    (v : ClockPencilCoord ι A s → ℂ[X]) (x y : ι×ι) : ℂ[X] :=
  v (clockTailIndex x y false) + C Complex.I*v (clockTailIndex x y true)
section
variable {ι A T : Type} [Fintype ι] [Fintype A] {s : A → ℕ}
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
variable (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
variable (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ)
noncomputable def clockPencilResidual (r : ClockEquation ι T)
    (v : ClockPencilCoord ι A s → ℂ[X]) : ℂ[X] :=
  match r with
  | Sum.inl (τ,i,i') =>
    clockClearedLHS Q P (clockClearingBound Q P) (clockPencilLift W v) τ i i' -
      v clockScalarCoord * clockClearedRHS Q P (clockClearingBound Q P) τ i i'
  | Sum.inr (x,y) =>
    (∑ a, clockPencilLift W v a (row x.1 () () x.2) (row y.1 () () y.2)) -
      C (((1/(4^M) : ℝ):ℂ) * J x y)*v clockScalarCoord -
      (X-C (1/((2:ℕ):ℂ)))*clockPencilTail v x y
omit [Fintype ι] [Fintype A] in
theorem clockSupportedPoly_add (v w : ClockPencilCoord ι A s → ℂ[X]) (a : A) :
    clockSupportedPoly (v+w) a = clockSupportedPoly v a + clockSupportedPoly w a := by
  ext i j
  simp [clockSupportedPoly,mul_add,Finset.sum_add_distrib]
omit [Fintype ι] [Fintype A] in
theorem clockSupportedPoly_smul (b : ℂ[X]) (v : ClockPencilCoord ι A s → ℂ[X]) (a : A) :
    clockSupportedPoly (b • v) a = b • clockSupportedPoly v a := by
  apply Matrix.ext
  intro i j
  simp only [clockSupportedPoly,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)
omit [Fintype ι] [Fintype A] in
theorem clockPencilLift_add (v w : ClockPencilCoord ι A s → ℂ[X]) (a : A) :
    clockPencilLift W (v+w) a = clockPencilLift W v a + clockPencilLift W w a := by
  simp [clockPencilLift,clockSupportedPoly_add,matrixPolyLift,Matrix.mul_add,Matrix.add_mul] <;> rfl
omit [Fintype ι] [Fintype A] in
theorem clockPencilLift_smul (b : ℂ[X]) (v : ClockPencilCoord ι A s → ℂ[X]) (a : A) :
    clockPencilLift W (b • v) a = b • clockPencilLift W v a := by
  simp [clockPencilLift,clockSupportedPoly_smul,matrixPolyLift,Matrix.mul_smul,Matrix.smul_mul] <;> rfl
theorem clock_ite_distrib {R : Type*} [AddZeroClass R] {p : Prop} [Decidable p] (x y : R) :
    (if p then x+y else 0)=(if p then x else 0)+(if p then y else 0) := by
  by_cases h : p <;> simp [h]
theorem clockPencilResidual_add (r : ClockEquation ι T) (v w : ClockPencilCoord ι A s → ℂ[X]) :
    clockPencilResidual Q P J W r (v+w) = clockPencilResidual Q P J W r v +
      clockPencilResidual Q P J W r w := by
  classical
  rcases r with ⟨τ,i,i'⟩|⟨x,y⟩ <;>
    simp only [clockPencilResidual,clockPencilLift_add,clockPencilTail,clockClearedLHS,
      Pi.add_apply,mul_add,add_mul,clock_ite_distrib,Finset.sum_add_distrib] <;> ring
theorem clockPencilResidual_smul (r : ClockEquation ι T) (b : ℂ[X]) (v : ClockPencilCoord ι A s → ℂ[X]) :
    clockPencilResidual Q P J W r (b • v) = b * clockPencilResidual Q P J W r v := by
  classical
  have H (b d p : ℂ[X]) : b*(d*p) = d*(b*p) := by ring
  rcases r with ⟨τ,i,i'⟩|⟨x,y⟩ <;>
    simp only [clockPencilResidual,clockPencilLift_smul,clockPencilTail,clockClearedLHS,
      Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_sub,mul_add,mul_ite,mul_zero] <;>
    try simp only [H] <;> ring_nf
noncomputable def clockPencilResidualLinear (r : ClockEquation ι T) :
    (ClockPencilCoord ι A s → ℂ[X]) →ₗ[ℂ[X]] ℂ[X] where
  toFun := clockPencilResidual Q P J W r
  map_add' v w := clockPencilResidual_add Q P J W r v w
  map_smul' a v := clockPencilResidual_smul Q P J W r a v
noncomputable def clockPencilComplex (r : ClockEquation ι T) (k : ClockPencilCoord ι A s) : ℂ[X] := by
  classical
  exact clockPencilResidualLinear Q P J W r (Pi.single k 1)
end
section
variable {ι A T : Type} [Fintype ι] [Fintype A] {s : A → ℕ}
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
noncomputable def clockRealPencil (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) :
    Matrix (ClockRealEquation ι T) (ClockPencilCoord ι A s) ℝ[X] :=
  Matrix.of fun r k => clockPolyPart r.2 (clockPencilComplex Q P J W r.1 k)
end
section
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ} {s : A → ℕ}
noncomputable def clockRealPencilDegree (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) : ℕ :=
  polynomialPencilDegree (clockRealPencil Q P J W)
end
section
variable {I J A K : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]
noncomputable def pencilPolyCombo [Fintype K] (g : K → I → ℝ[X]) (c : K → ℝ[X]) : I → ℝ[X] :=
  ∑ k, c k • g k
end
section
variable {I : Type} [Fintype I]
noncomputable def matrixPolyEval (F : Matrix I I ℂ[X]) (t : ℝ) : Matrix I I ℂ :=
  Matrix.of fun i i' => (F i i').eval (t:ℂ)
end
section
variable {I J : Type} [Fintype I]
noncomputable def polynomialHermitianPencil (E : I → Matrix J J ℂ)
    (v : I → ℝ[X]) : Matrix J J ℂ[X] :=
  Matrix.of fun j j' => ∑ i, C (E i j j')*(v i).map Complex.ofRealHom
end
section
variable {I : Type} [Fintype I]
noncomputable def endpointLeadingEntry (H : ℕ → Matrix I I ℂ) (d : I → ℕ) (i i' : I) : ℂ :=
  if d i=d i' then H (d i) i i' else 0
variable [DecidableEq I] in
def bernsteinEndpointFlag (H : ℕ → Matrix I I ℂ) (D : ℕ) (U V : Matrix I I ℂ)
    (d : I → ℕ) : Prop :=
  U*V=1 ∧ (∀ i, d i≤D) ∧
  (∀ j i i', j<max (d i) (d i') → (Uᴴ*H j*U) i i'=0) ∧
  (Matrix.of (endpointLeadingEntry (fun j => Uᴴ*H j*U) d)).PosDef
end
section
variable {I : Type} [Fintype I]
noncomputable def matrixPolyTaylor (F : Matrix I I ℂ[X]) (j : ℕ) : Matrix I I ℂ :=
  Matrix.of fun i i' => (F i i').coeff j
noncomputable def matrixPolyFlip (F : Matrix I I ℂ[X]) : Matrix I I ℂ[X] :=
  Matrix.of fun i i' => (F i i').comp (1-X)
end
section
variable {I J A K : Type} [Fintype I] [Fintype J] [Fintype A] [DecidableEq J]
def FiniteCoefficientPencilTests (E : I → Matrix J J ℂ) (T : Matrix A I ℝ[X])
    (i₀ : I) (L D : ℕ) : Prop :=
  ∃ k≤Fintype.card I*(L+1), ∃ g : Fin k → I → ℝ[X],
    (∀ q x, (g q x).natDegree≤L) ∧ (∀ q, T *ᵥ (g q)=0) ∧
    (∃ c : Fin k → ℝ[X], (∀ q, (c q).natDegree≤Fintype.card I*(L+1)*(L+1)) ∧
      pencilPolyCombo g c i₀=1) ∧
    (∀ t : ℝ, 0<t → t<1 → ∃ c : Fin k → ℝ,
      (matrixPolyEval (polynomialHermitianPencil E (pencilPolyCombo g (fun q=>C (c q)))) t).PosDef) ∧
    (∃ (c : Fin k → ℝ[X]) (U V : Matrix J J ℂ) (d : J → ℕ),
      (∀ q, (c q).natDegree≤D) ∧ 0<(pencilPolyCombo g c i₀).eval 0 ∧
      bernsteinEndpointFlag (matrixPolyTaylor (polynomialHermitianPencil E (pencilPolyCombo g c))) D U V d) ∧
    (∃ (c : Fin k → ℝ[X]) (U V : Matrix J J ℂ) (d : J → ℕ),
      (∀ q, (c q).natDegree≤D) ∧ 0<(pencilPolyCombo g c i₀).eval 1 ∧
      bernsteinEndpointFlag (matrixPolyTaylor (matrixPolyFlip (polynomialHermitianPencil E (pencilPolyCombo g c)))) D U V d)
end
section
variable {I J : Type} [Fintype I]
noncomputable def hermitianPencil (E : I → Matrix J J ℂ) (x : I → ℝ) : Matrix J J ℂ :=
  ∑ i, x i • E i
end
section
variable {ι A : Type} [Fintype ι] [Fintype A] {s : A → ℕ}
noncomputable def clockLocalPathBasis (k : ClockPencilCoord ι A s) (a : A) :
    Matrix (Fin (s a)) (Fin (s a)) ℂ := by
  classical
  exact hermitianPencil clockHermBasis (fun l => if k=clockBlockCoord a l then 1 else 0)
noncomputable def clockPathBasis (k : ClockPencilCoord ι A s) :
    Matrix (ClockPencilSupport A s) (ClockPencilSupport A s) ℂ := by
  classical
  exact Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => if k=clockScalarCoord then 1 else 0)
    0 0 (Matrix.blockDiagonal' (clockLocalPathBasis k))
end
section
variable {ι A T : Type} [Fintype ι] [Fintype A] [Fintype T]
variable {e : ι → ℝ} {Δ : ℝ} {M : ℕ} {s : A → ℕ}
def ClockFixedGapFiniteCoefficientTest (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ) : Prop := by
  classical
  let n := Fintype.card (ClockPencilCoord ι A s)
  let r := Fintype.card (ClockPencilSupport A s)
  let L := n*clockRealPencilDegree Q P J W
  exact FiniteCoefficientPencilTests clockPathBasis (clockRealPencil Q P J W) clockScalarCoord L
    (r*(1+L))
end
section
variable {U : Type}
noncomputable instance clockCongruenceClass_fintype [Fintype U] (f : U → ℝ) (Δ : ℝ) :
    Fintype (ClockCongruenceClass f Δ) := by
  letI : Finite (ClockCongruenceClass f Δ) :=
    Finite.of_surjective (Quotient.mk (clockCongruenceSetoid f Δ)) Quotient.mk_surjective
  exact Fintype.ofFinite _
end
section
variable {ι : Type} [Fintype ι]
def CanonicalClockFiniteCoefficientTest (e : ι → ℝ) (J : Matrix (ι×ι) (ι×ι) ℂ) (Δ : ℝ) : Prop :=
  let Q := concreteClockGrid e Δ
  let P := concreteTotalClockGrid Q
  ∃ (s : ConcreteClockClasses e Δ → ℕ) (W : ∀ a, Matrix (ClockRow ι) (Fin (s a)) ℂ),
    (∀ a, s a≤Fintype.card (ClockRow ι)) ∧ (∀ a, (W a)ᴴ * W a=1) ∧
      ClockFixedGapFiniteCoefficientTest Q P J W
end
end Vienna46
namespace Vienna16.Palomar
theorem copy_growth :
    (∀ (m n : ℕ) (v : State m), energy v = 1 → 0 < n →
      (n : ℝ) * Real.log (amplitudeOne v) ≤ prepCost (copies v n) ∧
        prepCost (copies v n) ≤ (n : ℝ) * prepCost v) ∧
    (∀ (m n : ℕ), prepCost (copies (zeroKet m) n) = 0) ∧
    (∀ (m n : ℕ) (a : Bits m), (a ≠ fun _ => false) → 0 < n →
      prepCost (copies (basis a) n) = Real.pi / 2) ∧
    (∀ (m : ℕ) (v : State m), energy v = 1 →
      (∃ p q : Bits m, p ≠ q ∧ v p ≠ 0 ∧ v q ≠ 0) →
      0 < Real.log (amplitudeOne v) ∧
      Real.log (amplitudeOne v) ≤ stateCopyRate v ∧ stateCopyRate v ≤ prepCost v ∧
      (fun n : ℕ => prepCost (copies v n) - (n : ℝ) * stateCopyRate v)
        =o[atTop] (fun n : ℕ => (n : ℝ))) := by
  sorry
theorem basis_ray_copy_cost (m n : ℕ) (a : Bits m) (z : ℂ)
    (hz : ‖z‖ = 1) (hn : 0 < n) :
    prepCost (copies (fun b => z * basis a b) n) =
      if a = (fun _ => false) then 0 else Real.pi / 2 := by
  sorry
theorem nonbasis_growth {m : ℕ} (v : State m) (hv : energy v = 1)
    (h : ¬ ∃ (a : Bits m) (z : ℂ), ‖z‖ = 1 ∧ v = fun b => z * basis a b) :
      0 < Real.log (amplitudeOne v) ∧
      Real.log (amplitudeOne v) ≤ stateCopyRate v ∧ stateCopyRate v ≤ prepCost v ∧
      (fun n : ℕ => prepCost (copies v n) - (n : ℝ) * stateCopyRate v)
        =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  sorry
theorem no_common_growth_profile (f : ℕ → ℕ → ℝ → ℝ) :
    ¬ ∀ (m : ℕ) (v : State m), energy v = 1 →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ N : ℕ, ∀ n ≥ N,
        A * f n m (prepCost v) ≤ prepCost (copies v n) ∧
        prepCost (copies v n) ≤ B * f n m (prepCost v) := by
  sorry
theorem exact_upper_envelope (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 0 < n) :
    sSup (costsAt n c) = (n : ℝ) * c := by
  sorry
theorem exact_lower_envelope (m n : ℕ) (v : State m) (hv : energy v = 1) :
    (n : ℝ) * Real.arsinh
      (min (prepCost v) |prepCost v - Real.pi / 2| / (Real.sqrt 2 * Real.pi))
      ≤ prepCost (copies v n) := by
  sorry
theorem fixed_cost_interval :
    (∀ c : ℝ, 0 < c → ∃ a : ℝ, a < c ∧
      (Real.pi/2 ≤ c → a = Real.log (1 + Real.exp c - Real.exp (Real.pi/2))) ∧
      ∀ x ∈ Set.Ioo a c, RatesOnLargeRegisters c x) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) (Real.pi/2), RatesOnLargeRegisters (Real.pi/2) x) ∧
    closure (ratesAtCost (Real.pi/2)) = Set.Icc 0 (Real.pi/2) := by
  sorry
theorem fixed_register_separation :
    ∃ A B c₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < c₀ ∧ ∀ c ≥ c₀,
      (∃ φ ψ : State (Nat.ceil (c^2)), energy φ = 1 ∧ energy ψ = 1 ∧
        prepCost φ = c ∧ prepCost ψ = c ∧ c - 1 ≤ stateCopyRate φ ∧
        stateCopyRate ψ ≤ A * (Real.log c)^2) ∧
      ∀ x ∈ Set.Ioo (A * (Real.log c)^2) (c - B),
        ∃ v : State (Nat.ceil (c^2)), energy v = 1 ∧ prepCost v = c ∧ stateCopyRate v = x := by
  sorry
end Vienna16.Palomar
namespace Vienna46.Palomar
variable {ι : Type} [Fintype ι]
theorem fixed_gap_clock (e : ι → ℝ)
    (J : Matrix (ι×ι) (ι×ι) ℂ) (Δ : ℝ) (hΔ : 0<Δ) :
    (∃ m, PlusClockFeasible e J m Δ) ↔ CanonicalClockFiniteCoefficientTest e J Δ := by
  sorry
theorem clock_gap_classification (e : ι → ℝ) (J : Matrix (ι×ι) (ι×ι) ℂ)
    (hJ : J.PosSemidef)
    (htr : by classical exact ∀ i i', (∑ j, J (i,j) (i',j)) = (if i=i' then 1 else 0)) :
    (∃ m Δ, 0<Δ ∧ PlusClockFeasible e J m Δ) ↔
      requiredGapGroup e J=⊥ ∨
        ∃ b>0, requiredGapGroup e J=energyLattice b ∧ CanonicalClockFiniteCoefficientTest e J b := by
  sorry
theorem extreme_thermal_endpoint
    {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Nonempty ε]
    (T : ThermalTarget ι κ) (a : ε → ℝ) (u : κ → ε → ℂ)
    (hu : T.clockOverlap=spectralOverlap a u) (β : ℝ) (hβ : β≠0)
    (hExt : ClockChoiExtreme T.choi) (hκ : ∀ h, 0<T.clockWeight h)
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀) :
    PhysicalBudget T a β (sInf {c | PhysicalBudget T a β c}) ↔
      EndpointNewtonFiniteTest (extremeEndpointSignedTable β (eigenbasisTable a)
        (extremeRankEnergyTable G₀.family S₀)) := by
  sorry
section
variable {κ ε : Type} [Fintype κ] [Fintype ε] [Nonempty ε]
theorem fixed_clock_work_and_endpoints (T : ThermalTarget ι κ)
    (a : ε → ℝ) (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    (β : ℝ) (hβ : 0 < β) :
    ({c | PhysicalBudget T a β c}.Nonempty ↔ {t | ThermalRatio T a β t}.Nonempty) ∧
    ({t | ThermalRatio T a β t}.Nonempty →
      sInf {c | PhysicalBudget T a β c} = max 1 (sInf {t | ThermalRatio T a β t})) ∧
    (PhysicalBudget T a β 1 ↔
      ∃ (η : Type) (_ : Fintype η) (_ : Nonempty η) (d : GramData ι κ η)
        (G : GramFamily ι κ η) (S : Finset ℝ),
        T.matches d ∧ d.auxiliaryWeight = gibbsPopulation β d.auxiliaryEnergy ∧
        (∀ z ∉ S, G z = 0) ∧ (∀ z, (G z).PosSemidef) ∧
        IsometryEquation d G ∧ outputChoi d S G = d.choi ∧
        ∀ z, (G z).rank ≤ jointEnvDim a d.auxiliaryEnergy z) ∧
    (∀ c, {t | ThermalRatio T a β t}.Nonempty →
      c = sInf {b | PhysicalBudget T a β b} → 1 < c →
      (PhysicalBudget T a β c ↔ ThermalSaturated T a β c)) ∧
    (∀ c, {t | ThermalRatio T a β t}.Nonempty →
      sInf {b | PhysicalBudget T a β b} < c → PhysicalBudget T a β c) := by
  sorry
theorem extreme_fixed_clock_work (T : ThermalTarget ι κ)
    (a : ε → ℝ) (u : κ → ε → ℂ) (hu : T.clockOverlap = spectralOverlap a u)
    (β : ℝ) (hβ : 0 < β) (hExt : ClockChoiExtreme T.choi)
    (hκ : ∀ l, 0 < T.clockWeight l) :
    ((∃ c, PhysicalBudget T a β c) ↔
      ∃ S dim, Nonempty (GramCertificate T.unitData S dim)) ∧
    (∀ S S' dim dim' (G : GramCertificate T.unitData S dim)
      (G' : GramCertificate T.unitData S' dim'), G.family = G'.family) ∧
    (∀ S dim (G : GramCertificate T.unitData S dim),
      sInf {c | PhysicalBudget T a β c} =
        max 1 (gramRankPartition β G.family S / partition β (eigenbasisTable a))) := by
  sorry
end
end Vienna46.Palomar

namespace Vienna46
def clockRealPart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re
structure AlgebraicRootCode where
  polynomial : Polynomial ℤ
  lo : ℚ
  hi : ℚ

def AlgebraicRootCode.Accepts (d : AlgebraicRootCode) (x : ℝ) : Prop :=
  (d.lo : ℝ) < x ∧ x < (d.hi : ℝ) ∧ Polynomial.eval₂ (Int.castRingHom ℝ) x d.polynomial = 0
structure ClockRootListCode where
  coeffs : List ℤ
  lo : ℚ
  hi : ℚ

noncomputable def ClockRootListCode.polynomialOf : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polynomialOf cs

noncomputable def ClockRootListCode.meaning (d : ClockRootListCode) : AlgebraicRootCode :=
  ⟨polynomialOf d.coeffs,d.lo,d.hi⟩
abbrev ClockChoiCode (ι : Type) := Bool → (ι × ι) → (ι × ι) → ClockRootListCode

def ClockChoiCode.Represents {ι : Type} (dJ : ClockChoiCode ι) (J : Matrix (ι×ι) (ι×ι) ℂ) : Prop :=
  ∀ b x y u, (dJ b x y).meaning.Accepts u ↔ u = clockRealPart b (J x y)
structure ClockCopyGridData (ι A T : Type) where
  outLoc : A → ι → T
  outQuot : A → ι → ℤ
  inLoc : ι → T
  inQuot : ι → ℤ
section
variable {ι A T : Type} {e : ι → ℝ} {Δ : ℝ} {M : ℕ}
def ClockCopyGridData.ofGrid (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T) :
    ClockCopyGridData ι A T :=
  ⟨P.outLoc,P.outQuot,P.inLoc,P.inQuot⟩
def ClockCopyGridData.Valid (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι) : Prop :=
  ∃ (e : ι → ℝ) (Δ : ℝ) (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
    (J : Matrix (ι×ι) (ι×ι) ℂ), 0 < Δ ∧ G = .ofGrid Q P ∧ dJ.Represents J
end
end Vienna46

namespace Vienna46.Palomar
theorem fixed_gap_minimum :
    ∃ solve : ∀ {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T]
      (G : ClockCopyGridData ι A T) (M : ℕ) (dJ : ClockChoiCode ι), G.Valid M dJ → Option ℕ,
    ∀ {ι A T : Type} [FinEnum ι] [FinEnum A] [FinEnum T]
      {e : ι → ℝ} {Δ : ℝ} {M : ℕ} (Q : ClockGrid e Δ A M) (P : TotalClockGrid e Δ Q T)
      (hΔ : 0 < Δ) (J : Matrix (ι×ι) (ι×ι) ℂ),
      (∀ b x y, IsAlgebraic ℚ (clockRealPart b (J x y))) →
      (∃ dJ : ClockChoiCode ι, dJ.Represents J) ∧
      ∀ (dJ : ClockChoiCode ι) (hJ : dJ.Represents J),
        let ans := solve (.ofGrid Q P) M dJ ⟨e,Δ,Q,P,J,hΔ,rfl,hJ⟩
        (ans = none ↔ ∀ n, ¬ PlusClockFeasible e J n Δ) ∧
          ∀ n, ans = some n ↔ PlusClockFeasible e J n Δ ∧
            ∀ m < n, ¬ PlusClockFeasible e J m Δ := by
  sorry
end Vienna46.Palomar

namespace Vienna46
open scoped ComplexOrder Matrix BigOperators
structure SchurPhysicalBudget (I : Type) [Fintype I]
    (J : Matrix (I × I) (I × I) ℂ) (w : ℝ) where
  Occupied : Type
  Physical : Type
  [occupied_finite : Fintype Occupied]
  [physical_finite : Fintype Physical]
  [physical_nonempty : Nonempty Physical]
  data : GramData I Unit Occupied
  system_zero : ∀ i, data.systemEnergy i = 0
  clock_zero : data.clockOverlap = spectralOverlap (fun _ : Unit => 0) (fun _ _ => 1)
  clock_weight : data.clockWeight () = 1
  target : data.choi = J
  energy : Physical → ℝ
  occ : Occupied ↪ Physical
  occupied_energy : ∀ h, energy (occ h) = data.auxiliaryEnergy h
  occupied_pos : ∀ h, 0 < data.auxiliaryWeight h
  occupied_sum : ∑ h, data.auxiliaryWeight h = 1
  work_nonneg : 0 ≤ w
  dominance : ∀ x, Real.exp (-w) * occupiedPopulation occ data.auxiliaryWeight x ≤ gibbsPopulation 1 energy x
  certificate : GramCertificate data (physicalEnvSupport (fun _ : Unit => 0) energy)
    (jointEnvDim (fun _ : Unit => 0) energy)
variable {I : Type} [Fintype I]
noncomputable def schurPhysicalChoi (F : I × I → ℂ) : Matrix (I × I) (I × I) ℂ := by
  classical
  exact fun x y => if x.1 = x.2 ∧ y.1 = y.2 then F (x.1,y.1) else 0
noncomputable def schurPhysicalInfimum (F : I × I → ℂ) : ℝ :=
  sInf {w | Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w)}
def SchurRatComplex := ℚ × ℚ

namespace SchurRatComplex
noncomputable def realize (z : SchurRatComplex) : ℂ := ⟨z.1,z.2⟩
end SchurRatComplex
abbrev SchurRatMatrix (n : ℕ) := Fin n → Fin n → SchurRatComplex

noncomputable def ratMatrixRealize (M : SchurRatMatrix n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (M i j).realize
abbrev SchurRawRat := ℕ × ℕ × ℕ

namespace SchurRawRat
def pos (x : SchurRawRat) := x.1
def neg (x : SchurRawRat) := x.2.1
def den (x : SchurRawRat) := x.2.2 + 1
def value (x : SchurRawRat) : ℚ := ((x.pos : ℚ) - (x.neg : ℚ)) / x.den

def zero : SchurRawRat := (0,0,0)
end SchurRawRat
abbrev SchurRawC := SchurRawRat × SchurRawRat

namespace SchurRawC
def value (z : SchurRawC) : SchurRatComplex := (z.1.value,z.2.value)
def zero : SchurRawC := (SchurRawRat.zero,SchurRawRat.zero)
end SchurRawC
abbrev SchurRawMatrix := List (List SchurRawC)

namespace SchurRawMatrix
def entry (M : SchurRawMatrix) (i j : ℕ) : SchurRawC :=
  (M.getD i []).getD j SchurRawC.zero
def value (n : ℕ) (M : SchurRawMatrix) : SchurRatMatrix n :=
  fun i j => (M.entry i.val j.val).value
end SchurRawMatrix
abbrev RawWorkInput := ℕ × SchurRawRat × SchurRawMatrix
abbrev RawZeroInput := ℕ × SchurRawMatrix
def RationalCorrelation (n : ℕ) (M : SchurRawMatrix) : Prop :=
  0 < n ∧ M.length = n ∧ (∀ r ∈ M, r.length = n) ∧
  (ratMatrixRealize (M.value n)).PosDef ∧ ∀ i : Fin n, M.value n i i = (1,0)

noncomputable def schurInput (n : ℕ) (M : SchurRawMatrix) : Fin n × Fin n → ℂ :=
  fun x => (M.value n x.1 x.2).realize

def RationalWorkProgram (p : RawWorkInput → Part SchurRawRat) : Prop :=
  ∀ (n : ℕ) (M : SchurRawMatrix), RationalCorrelation n M →
    ∀ (ε : SchurRawRat), 0 < ε.value →
      ∃ z ∈ p (n,ε,M), |(z.value : ℝ) - schurPhysicalInfimum (schurInput n M)| ≤ (ε.value : ℝ)

def RationalZeroProgram (infimum : Bool) (p : RawZeroInput → Part Bool) : Prop :=
  ∀ (n : ℕ) (M : SchurRawMatrix), RationalCorrelation n M →
    ∃ z ∈ p (n,M), (z = true ↔
      if infimum then schurPhysicalInfimum (schurInput n M) = 0
      else Nonempty (SchurPhysicalBudget (Fin n) (schurPhysicalChoi (schurInput n M)) 0))
end Vienna46

namespace Vienna46.Palomar
theorem no_clock_work_approximation :
    ¬ ∃ f : RawWorkInput → Part SchurRawRat, Partrec f ∧ RationalWorkProgram f := by
  sorry
theorem no_clock_zero_attainment :
    ¬ ∃ f : RawZeroInput → Part Bool, Partrec f ∧ RationalZeroProgram false f := by
  sorry
theorem no_clock_zero_infimum :
    ¬ ∃ f : RawZeroInput → Part Bool, Partrec f ∧ RationalZeroProgram true f := by
  sorry
end Vienna46.Palomar
