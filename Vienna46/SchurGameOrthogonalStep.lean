module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
@[expose] public section
namespace Vienna46

theorem schurGame_compression_error {R : Type*} [Ring R] (P S : R) :
    (1-S)*P*(1-S)-P = -(S*P+(1-S)*(P*S)) := by
  noncomm_ring

theorem schurGame_compression_idempotent_defect {R : Type*} [Ring R] (P C : R)
    (hP : P*P=P) (hC : C*C=C) :
    C*P*C - (C*P*C)*(C*P*C) = C*P*(1-C)*P*C := by
  have h : C*P*C*(C*P*C) = C*P*C*P*C := by
    calc
      _ = C*P*(C*C)*P*C := by noncomm_ring
      _ = _ := by rw [hC]
  rw [h]
  calc
    _ = C*(P*P)*C - C*P*C*P*C := by rw [hP]
    _ = _ := by noncomm_ring

theorem schurGame_complement_pvm_step {R : Type*} [Ring R]
    (S P : R) (hS : S*S=S) (hP : P*P=P) (hP₁ : (1-S)*P=P) (hP₂ : P*(1-S)=P) :
    S*P=0 ∧ P*S=0 ∧ (S+P)*(S+P)=S+P := by
  have h₁ : S*P=0 := by rw [sub_mul,one_mul,sub_eq_self] at hP₁; exact hP₁
  have h₂ : P*S=0 := by rw [mul_sub,mul_one,sub_eq_self] at hP₂; exact hP₂
  refine ⟨h₁,h₂,?_⟩
  rw [add_mul, mul_add, mul_add, h₁, h₂, hS, hP, add_zero, zero_add]

theorem schurGame_complement_last_error {R A : Type*} [Ring R] [Fintype A] (P Q : A → R)
    (pLast : R) :
    1-(∑ a, Q a)-pLast = (∑ a, (P a-Q a)) -
      ((∑ a, P a)+pLast-1) := by
  simp only [Finset.sum_sub_distrib]
  abel

end Vienna46
