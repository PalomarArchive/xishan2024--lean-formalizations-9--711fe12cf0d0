module
public import Vienna16.ShortcutExactPair
public import Vienna16.CubicTrigRemainder
@[expose] public section
namespace Vienna16
open scoped BigOperators Matrix

theorem exactPair_rotation_entry {m : ℕ} (P Q : PauliWord m) (a b r : ℝ)
    (hAnti : pauliGenerator P * pauliGenerator Q + pauliGenerator Q * pauliGenerator P = 0)
    (hr : r ≠ 0) (hsq : r^2=a^2+b^2) (i j : Bits m) :
    cubicRotation (normalizedPair P Q a b r) r i j =
      cubicEntry r (if i=j then 1 else 0) ((a:ℂ)*pauliMatrix P i j + (b:ℂ)*pauliMatrix Q i j) := by
  classical
  rw [cubicRotation,normalizedPair_sq P Q a b r hAnti hr hsq]
  simp only [normalizedPair,cubicEntry,Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,
    Matrix.one_apply,Complex.real_smul,pauliGenerator,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,Matrix.smul_apply,smul_eq_mul]
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp
  ring

theorem exactSingle_rotation_entry {m : ℕ} (P : PauliWord m) (r : ℝ)
    (hr : r ≠ 0) (i j : Bits m) :
    cubicRotation (pauliGenerator P) r i j =
      cubicEntry r (if i=j then 1 else 0) ((r:ℂ)*pauliMatrix P i j) := by
  classical
  rw [cubicRotation,pauliGenerator_sq]
  simp only [cubicEntry,Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,
    Matrix.one_apply,Complex.real_smul,pauliGenerator,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,Matrix.smul_apply,smul_eq_mul]
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp
  ring

end Vienna16

