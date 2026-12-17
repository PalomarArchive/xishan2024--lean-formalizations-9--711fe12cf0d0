module
public import Vienna46.ExtremeMomentEquation

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder

variable {n m L Z : Type} [Fintype n] [Fintype m]
  [Fintype L] [DecidableEq m]

def blockEmb (l : L) : n ↪ L × n := ⟨Prod.mk l, fun _ _ h => congrArg Prod.snd h⟩

/-- Positive weighting in the Choi sum propagates its kernel to every
full set of columns of each block Gram matrix. -/
theorem blockGram_kills_choi_kernel
    (S : Finset Z) (G : Z → Matrix (L × n) (L × n) ℂ)
    (hG : ∀ z ∈ S, (G z).PosSemidef) (w : L → ℝ) (hw : ∀ l, 0 < w l)
    (J : Matrix n n ℂ)
    (hJ : J = ∑ z ∈ S, ∑ l : L, (w l : ℂ) • (G z).submatrix (blockEmb l) (blockEmb l))
    (x : n → ℂ) (hx : J.mulVec x = 0) (z : Z) (hz : z ∈ S) (l : L) :
    (G z).mulVec (Function.extend (blockEmb l) x 0) = 0 := by
  classical
  have hh : (∑ p ∈ S ×ˢ (Finset.univ : Finset L),
        (w p.2 : ℂ) • (G p.1).submatrix (blockEmb p.2) (blockEmb p.2)).mulVec x = 0 := by
    rw [Finset.sum_product,← hJ]
    exact hx
  apply psd_principal_kernel_full_columns (G z) (hG z hz) (blockEmb l) x
  exact psd_weighted_sum_kernel (S ×ˢ Finset.univ)
    (fun p => (G p.1).submatrix (blockEmb p.2) (blockEmb p.2)) (fun p => w p.2)
    (fun p hp => (hG p.1 (Finset.mem_product.mp hp).1).submatrix _)
    (fun p _ => hw p.2) x hh (z,l) (Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩)

/-- If V has independent columns, every block supported on its column
subspace factors uniquely through V. This form exposes the exact kernel
conditions used for blocks of a positive Gram family. -/
theorem matrix_factor_on_columns (V : Matrix n m ℂ)
    (hV : Function.Injective V.mulVec)
    (A : Matrix n n ℂ)
    (hA : ∀ x, Vᴴ *ᵥ x = 0 → A *ᵥ x = 0)
    (hA' : ∀ x, Vᴴ *ᵥ x = 0 → Aᴴ *ᵥ x = 0) :
    ∃ T : Matrix m m ℂ, V*T*Vᴴ = A := by
  classical
  let C := Vᴴ*V
  have hC : Function.Injective C.mulVec := by
    intro x y hh
    have hz : C *ᵥ (x-y) = 0 := by rw [Matrix.mulVec_sub,hh,sub_self]
    have hz' := (Matrix.conjTranspose_mul_self_mulVec_eq_zero V (x-y)).mp hz
    exact sub_eq_zero.mp (hV (hz'.trans (Matrix.mulVec_zero _).symm))
  have hCu := Matrix.mulVec_injective_iff_isUnit.mp hC
  have hCd := (Matrix.isUnit_iff_isUnit_det C).mp hCu
  let W := C⁻¹*Vᴴ
  have hW : W*V = 1 := by
    change (C⁻¹*Vᴴ)*V = 1
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul C hCd
  have hW' : Vᴴ*Wᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hW, Matrix.conjTranspose_one]
  let P := Wᴴ*Vᴴ
  have hP : Vᴴ*(1-P) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one]
    change Vᴴ - Vᴴ * (Wᴴ*Vᴴ) = 0
    rw [← Matrix.mul_assoc,hW',Matrix.one_mul,sub_self]
  have rkill (B : Matrix n n ℂ) (hB : ∀ x, Vᴴ*ᵥx = 0 → B*ᵥx = 0) :
      B*P = B := by
    have hh : B*(1-P) = 0 := by
      ext i j
      have hk := congrArg (fun M : Matrix m n ℂ => M.col j) hP
      change Vᴴ *ᵥ ((1-P).col j) = 0 at hk
      have hz := congrFun (hB ((1-P).col j) hk) i
      exact hz
    rw [Matrix.mul_sub,Matrix.mul_one] at hh
    exact (sub_eq_zero.mp hh).symm
  have hright := rkill A hA
  have hleft : V*W*A = A := by
    have hh := congrArg Matrix.conjTranspose (rkill Aᴴ hA')
    simpa [P,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using hh
  refine ⟨W*A*Wᴴ, ?_⟩
  calc
    V * (W * A * Wᴴ) * Vᴴ = (V*W*A) * P := by simp [P,Matrix.mul_assoc]
    _ = A := by rw [hleft,hright]

#print axioms Vienna46.blockGram_kills_choi_kernel
#print axioms Vienna46.matrix_factor_on_columns

theorem blockGram_factor_on_Choi
    (S : Finset Z) (G : Z → Matrix (L × n) (L × n) ℂ)
    (hG : ∀ z ∈ S, (G z).PosSemidef) (w : L → ℝ) (hw : ∀ l, 0 < w l)
    (V : Matrix n m ℂ) (hV : Function.Injective V.mulVec)
    (hJ : V*Vᴴ = ∑ z ∈ S, ∑ l : L, (w l : ℂ) •
      (G z).submatrix (blockEmb l) (blockEmb l))
    {z : Z} (hz : z ∈ S) (l l' : L) :
    ∃ T : Matrix m m ℂ, V*T*Vᴴ = (G z).submatrix (blockEmb l) (blockEmb l') := by
  classical
  have kill (l₀ l₁ : L) (x : n → ℂ) (hx : Vᴴ *ᵥ x = 0) :
      (G z).submatrix (blockEmb l₀) (blockEmb l₁) *ᵥ x = 0 := by
    have hx' : (V*Vᴴ) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
    have hh := blockGram_kills_choi_kernel S G hG w hw (V*Vᴴ) hJ x hx' z hz l₁
    funext i
    have hcoord (j : n) : (Function.extend (blockEmb l₁) x 0) (l₁,j) = x j :=
      (blockEmb l₁).injective.extend_apply _ _ j
    have hzero (p : L × n) (hp : p.1 ≠ l₁) :
        (Function.extend (blockEmb l₁) x 0) p = 0 :=
      Function.extend_apply' _ _ _ (fun ⟨j,hj⟩ => hp (congrArg Prod.fst hj).symm)
    have he := congrFun hh (l₀,i)
    change (∑ p : L × n, G z (l₀,i) p * (Function.extend (blockEmb l₁) x 0) p) = 0 at he
    rw [Fintype.sum_prod_type] at he
    rw [Finset.sum_eq_single_of_mem l₁ (Finset.mem_univ _)] at he
    · change (∑ j : n, G z (l₀,i) (l₁,j) * x j) = 0
      simpa only [hcoord] using he
    · intro k _ hk
      exact Finset.sum_eq_zero fun j _ => by rw [hzero (k,j) hk,mul_zero]
  apply matrix_factor_on_columns V hV _ (kill l l')
  have hherm := (hG z hz).isHermitian
  intro x hx
  have hswap : ((G z).submatrix (blockEmb l) (blockEmb l'))ᴴ =
      (G z).submatrix (blockEmb l') (blockEmb l) := by
    ext i j
    exact congrFun (congrFun hherm (l',i)) (l,j)
  rw [hswap]
  exact kill l' l x hx

#print axioms Vienna46.blockGram_factor_on_Choi
end Vienna46
