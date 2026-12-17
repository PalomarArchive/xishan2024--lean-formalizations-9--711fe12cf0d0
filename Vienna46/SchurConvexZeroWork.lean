module
public import Vienna46.SchurThermalForward
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix
variable {I J : Type} [Fintype J] [DecidableEq J]
variable (d : J → ℕ)
local notation "D" => (Σ j, Fin (d j))

def schurBlockDiagonal (U : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ) : Matrix D D ℂ :=
  fun x y => if h : x.1 = y.1 then U y.1 (x.2.cast (congrArg d h)) y.2 else 0

theorem schurBlockDiagonal_unitary (U : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (hU : ∀ j, star (U j) * U j = 1) :
    star (schurBlockDiagonal d U) * schurBlockDiagonal d U = 1 := by
  classical
  ext ⟨x,a⟩ ⟨y,b⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_sigma]
  simp only [Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single x]
  · by_cases H : x = y
    · subst y
      have H := congrFun (congrFun (hU x) a) b
      rw [Matrix.star_eq_conjTranspose,Matrix.mul_apply] at H
      simpa [schurBlockDiagonal, Matrix.one_apply, Sigma.mk.injEq] using H
    · simp [schurBlockDiagonal,H,Sigma.mk.injEq]
  · intro z _ hz
    simp [schurBlockDiagonal,hz]
  · simp

omit [Fintype J] in
theorem schurBlockDiagonal_energy (U : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (e : J → ℝ) (x y : D) (h : e x.1 ≠ e y.1) :
    schurBlockDiagonal d U x y = 0 := by
  have hx : x.1 ≠ y.1 := fun he => h (congrArg e he)
  simp [schurBlockDiagonal,hx]

theorem schurBlockDiagonal_correlation (U V : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (w : J → ℝ) :
    (∑ h : D, (w h.1 : ℂ) * ∑ k : D, star (schurBlockDiagonal d U k h) *
      schurBlockDiagonal d V k h) =
    ∑ j, ∑ a, ∑ b, (w j : ℂ) * (star (U j b a) * V j b a) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp [schurBlockDiagonal]
  · intro z _ hz
    simp [schurBlockDiagonal,hz]
  · simp

variable [Fintype I]
theorem schur_positive_combination_zero_work
    (F : I × I → ℂ) (w : J → ℝ) (hd : ∀ j, 0 < d j)
    (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = 1)
    (U : ∀ j, I → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (hU : ∀ j i, star (U j i) * U j i = 1)
    (hF : ∀ ik, F ik = ∑ j, (w j : ℂ) *
      schurBlockCorrelation (U j ik.1) (U j ik.2)) :
    Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) 0) := by
  classical
  have jn : Nonempty J := by
    by_contra h
    let : IsEmpty J := not_nonempty_iff.mp h
    simp at hs
  let : Nonempty D := ⟨⟨Classical.choice jn,⟨0,hd _⟩⟩⟩
  let e (j : J) := -Real.log (w j / d j)
  let b (x : D) := e x.1
  have hexp (j : J) : Real.exp (-1 * e j) = w j / d j := by
    rw [neg_one_mul]
    have hdd : (0 : ℝ) < d j := by exact_mod_cast hd j
    simpa only [e,neg_neg] using Real.exp_log (div_pos (hw j) hdd)
  have hpart : partition 1 (eigenbasisTable b) = 1 := by
    rw [partition_eigenbasisTable,Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro j _
    change (∑ _ : Fin (d j), Real.exp (-1 * e j)) = w j
    rw [hexp,Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
    have hdd : (d j : ℝ) ≠ 0 := by exact_mod_cast (hd j).ne'
    field_simp
  have hg (x : D) : gibbsPopulation 1 b x = w x.1 / d x.1 := by
    simp only [gibbsPopulation,hpart,div_one,b,hexp]
  apply schur_thermal_zero_work b (fun i => schurBlockDiagonal d (fun j => U j i)) F
    (fun i => schurBlockDiagonal_unitary d _ (fun j => hU j i))
    (fun i x y h => schurBlockDiagonal_energy d _ e x y h)
  intro i k
  simp only [hg,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [hF (i,k)]
  symm
  have H := schurBlockDiagonal_correlation d (fun j => U j i) (fun j => U j k) (fun j => w j / d j)
  simp only [Complex.ofReal_div,Complex.ofReal_natCast] at H
  rw [H]
  simpa only [Fintype.card_fin] using schur_thermal_block_correlation w U i k

omit [Fintype J] [DecidableEq J] in
theorem schur_convex_hull_zero_work (F : I × I → ℂ)
    (hF : F ∈ convexHull ℝ (schurTracialGenerators I)) :
    Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) 0) := by
  classical
  obtain ⟨K,hK,w,C,hn,hs,hC,hFC⟩ := mem_convexHull_iff_exists_fintype.mp hF
  choose d hd U hU hU' using hC
  let K' := {k : K // 0 < w k}
  let _ : Fintype K' := inferInstanceAs (Fintype {k : K // 0 < w k})
  have hzero (k : K) (hk : ¬ 0 < w k) : w k = 0 := le_antisymm (le_of_not_gt hk) (hn k)
  have hres {A : Type} [AddCommMonoid A] (f : K → A) (hf : ∀ k, w k = 0 → f k = 0) :
      (∑ k : K', f k.val) = ∑ k : K, f k := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => 0 < w k) (fun k => by simp) f]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    exact hf k (hzero k (fun h => hk (by simp [h])))
  apply schur_positive_combination_zero_work (fun k : K' => d k.val) F (fun k => w k.val)
    (fun k => hd k.val) (fun k => k.property) ((hres w (fun _ h => h)).trans hs)
    (fun k => U k.val) (fun k => hU k.val)
  intro ik
  rw [hres (fun k => (w k : ℂ) * schurBlockCorrelation (U k ik.1) (U k ik.2)) (fun k h => by simp [h])]
  have hc := congrFun hFC ik
  simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul,hU'] at hc
  exact hc.symm

#print axioms Vienna46.schur_convex_hull_zero_work
#print axioms Vienna46.schurBlockDiagonal_unitary
#print axioms Vienna46.schurBlockDiagonal_correlation
end Vienna46

