module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Vienna46

/-- Finite real-energy tables, with convolution as multiplication.
Rational multiplicities embed in this algebra; physical tables additionally
require nonnegative integer coefficients. -/
abbrev EnergyTable := AddMonoidAlgebra ℝ ℝ

/-- The Boltzmann character on energies under addition. -/
noncomputable def boltzmannChar (β : ℝ) : Multiplicative ℝ →* ℝ where
  toFun x := Real.exp (-β * x.toAdd)
  map_one' := by change Real.exp (-β * 0) = 1; simp
  map_mul' x y := by
    change Real.exp (-β * (x.toAdd + y.toAdd)) =
      Real.exp (-β * x.toAdd) * Real.exp (-β * y.toAdd)
    rw [mul_add, Real.exp_add]

/-- Thermal partition function of a table, extended multiplicatively
to signed or real-weighted finite tables for the algebraic argument. -/
noncomputable def partition (β : ℝ) : EnergyTable →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℝ (boltzmannChar β)

@[simp] theorem partition_single (β a r : ℝ) :
    partition β (AddMonoidAlgebra.single a r) = r * Real.exp (-β * a) := by
  rw [partition, AddMonoidAlgebra.lift_single]
  rfl

@[simp] theorem partition_convolution (β : ℝ) (D R : EnergyTable) :
    partition β (D * R) = partition β D * partition β R := map_mul _ _ _

@[simp] theorem partition_convolution_power (β : ℝ) (D : EnergyTable) (n : ℕ) :
    partition β (D ^ n) = partition β D ^ n := map_pow _ _ _

/-- Certificate in the upper bound for the infimal stationary work.
For \(X=aL\), its terms are \(X^{N-1-j}H^j\). -/
noncomputable def certificate (X H : EnergyTable) : ℕ → EnergyTable
  | 0 => 0
  | n+1 => X ^ n + H * certificate X H n

theorem certificate_telescope (X H : EnergyTable) (n : ℕ) :
    (X - H) * certificate X H n = X ^ n - H ^ n := by
  induction n with
  | zero => simp [certificate]
  | succ n ih =>
    rw [certificate, mul_add, mul_left_comm (X-H) H, ih, pow_succ, pow_succ]
    ring

theorem certificate_thermal_telescope (β : ℝ) (X H : EnergyTable) (n : ℕ) :
    (partition β X - partition β H) * partition β (certificate X H n) =
      partition β X ^ n - partition β H ^ n := by
  simpa only [map_mul, map_sub, map_pow] using congrArg (partition β) (certificate_telescope X H n)

end Vienna46

#print axioms Vienna46.partition_convolution
#print axioms Vienna46.certificate_telescope

