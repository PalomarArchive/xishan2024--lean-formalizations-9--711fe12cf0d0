module
public import Vienna46.ExtremeWork

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι q : Type} [Fintype ι] [Fintype q] [DecidableEq q]

noncomputable def covariantClockData (e : ι → ℝ) (K : q → Matrix ι ι ℂ)
    (p : ℝ → ℝ) : GramData ι Unit Unit where
  systemEnergy := e
  auxiliaryEnergy := fun _ => 0
  clockWeight := fun _ => 1
  auxiliaryWeight := fun _ => 1
  clockOverlap := fun z _ _ => p z
  choi := choiKrausColumns K * (choiKrausColumns K)ᴴ

def pureBranchRow : Row ι Unit Unit ≃ ι × ι where
  toFun r := (r.1.1,r.2)
  invFun x := ((x.1,(),()),x.2)
  left_inv := by rintro ⟨⟨i,⟨⟩,⟨⟩⟩,j⟩; rfl
  right_inv := by rintro ⟨i,j⟩; rfl

noncomputable def covariantEnergyGram (K : q → Matrix ι ι ℂ) (ν : q → ℝ)
    (p : ℝ → ℝ) : GramFamily ι Unit Unit :=
  fun z => (choiKrausColumns K * Matrix.diagonal (fun a => (p (z+ν a) : ℂ)) *
    (choiKrausColumns K)ᴴ).submatrix pureBranchRow pureBranchRow

omit [Fintype ι] in
theorem covariantEnergyGram_apply (K : q → Matrix ι ι ℂ) (ν : q → ℝ)
    (p : ℝ → ℝ) (z : ℝ) (i i' j j' : ι) :
    covariantEnergyGram K ν p z ((i,(),()),j) ((i',(),()),j') =
      ∑ a : q, K a j i * (p (z+ν a) : ℂ) * star (K a j' i') := by
  rw [covariantEnergyGram,Matrix.submatrix_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  rfl

/-- Equal-frequency support and the usual Kraus trace-preserving identity
give the explicit diagonal solution for a pure clock. -/
theorem covariantEnergyGram_isometry (e : ι → ℝ) (K : q → Matrix ι ι ℂ)
    (ν : q → ℝ) (p : ℝ → ℝ)
    (hK : ∀ a j i, K a j i ≠ 0 → e j - e i = ν a)
    (htrace : ∀ i i', (∑ j : ι, ∑ a : q, K a j i * star (K a j i')) =
      (by classical exact if i=i' then 1 else 0)) :
    IsometryEquation (covariantClockData e K p) (covariantEnergyGram K ν p) := by
  classical
  rintro g ⟨i,⟨⟩,⟨⟩⟩ ⟨i',⟨⟩,⟨⟩⟩
  simp only [covariantEnergyGram_apply,covariantClockData,projectedInputGram,and_true,
    sub_zero]
  have h (j : ι) (a : q) :
      K a j i * (p (g-e j+ν a) : ℂ) * star (K a j i') =
      (p (g-e i) : ℂ) * (K a j i * star (K a j i')) := by
    by_cases hz : K a j i = 0
    · simp [hz]
    · have he := hK a j i hz
      rw [show g-e j+ν a = g-e i by linarith]
      ring
  simp_rw [h,← Finset.mul_sum,htrace]
  split <;> simp_all

theorem rank_sandwich_injective (V : Matrix (ι × ι) q ℂ)
    (hV : Function.Injective V.mulVec) (A : Matrix q q ℂ) :
    (V*A*Vᴴ).rank = A.rank := by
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
  have hrecover : W*(V*A*Vᴴ)*Wᴴ = A := by
    rw [← Matrix.mul_assoc W,← Matrix.mul_assoc W,hW,Matrix.one_mul,
      Matrix.mul_assoc,hW',Matrix.mul_one]
  have hl : (V*A*Vᴴ).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hr : (W*(V*A*Vᴴ)*Wᴴ).rank ≤ (V*A*Vᴴ).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [hrecover] at hr
  exact le_antisymm hl hr

theorem covariantEnergyGram_rank (K : q → Matrix ι ι ℂ) (ν : q → ℝ)
    (p : ℝ → ℝ) (z : ℝ) (hV : Function.Injective (choiKrausColumns K).mulVec) :
    (covariantEnergyGram K ν p z).rank =
      (Finset.univ.filter (fun a : q => p (z+ν a) ≠ 0)).card := by
  classical
  rw [covariantEnergyGram,Matrix.rank_submatrix,rank_sandwich_injective _ hV,Matrix.rank_diagonal]
  simpa only [Complex.ofReal_ne_zero] using
    (Fintype.card_subtype (fun a : q => p (z+ν a) ≠ 0))

#print axioms Vienna46.covariantEnergyGram_isometry
#print axioms Vienna46.covariantEnergyGram_rank

noncomputable def covariantSupport (S : Finset ℝ) (ν : q → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion (fun a => S.image (fun z => z-ν a))

omit [Fintype ι] in
theorem covariantEnergyGram_offSupport (K : q → Matrix ι ι ℂ) (ν : q → ℝ)
    (p : ℝ → ℝ) (S : Finset ℝ) (hS : ∀ z ∉ S, p z = 0)
    (z : ℝ) (hz : z ∉ covariantSupport S ν) :
    covariantEnergyGram K ν p z = 0 := by
  classical
  ext ⟨⟨i,⟨⟩,⟨⟩⟩,j⟩ ⟨⟨i',⟨⟩,⟨⟩⟩,j'⟩
  rw [covariantEnergyGram_apply]
  apply Finset.sum_eq_zero
  intro a _
  have ha : z+ν a ∉ S := fun hm => hz (Finset.mem_biUnion.mpr
    ⟨a,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,hm,add_sub_cancel_right _ _⟩⟩)
  simp [hS _ ha]

omit [Fintype ι] in
theorem covariantEnergyGram_channel (e : ι → ℝ) (K : q → Matrix ι ι ℂ)
    (ν : q → ℝ) (p : ℝ → ℝ) (S : Finset ℝ)
    (hS : ∀ z ∉ S, p z = 0) (hp : (∑ z ∈ S, p z) = 1) :
    outputChoi (covariantClockData e K p) (covariantSupport S ν) (covariantEnergyGram K ν p) =
       (covariantClockData e K p).choi := by
  classical
  ext x y
  simp only [outputChoi,Fintype.sum_unique,covariantClockData,mul_one,
    Complex.ofReal_one,one_mul,row,Matrix.mul_apply,
    Matrix.conjTranspose_apply,choiKrausColumns]
  change (∑ z ∈ covariantSupport S ν, covariantEnergyGram K ν p z
    ((x.1,(),()),x.2) ((y.1,(),()),y.2)) = _
  simp_rw [covariantEnergyGram_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have he : (∑ z ∈ covariantSupport S ν, p (z+ν a)) = 1 := by
    rw [← Finset.sum_subset (s₁ := S.image (fun c => c-ν a))]
    · rw [Finset.sum_image (fun x _ y _ h => by linarith)]
      simpa using hp
    · intro z hz
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hz⟩
    · intro z _ hz
      exact hS _ (fun hm => hz (Finset.mem_image.mpr ⟨_,hm,add_sub_cancel_right _ _⟩))
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, he, Complex.ofReal_one, mul_one]

theorem covariantEnergyGram_positive (K : q → Matrix ι ι ℂ)
    (ν : q → ℝ) (p : ℝ → ℝ) (hp : ∀ z, 0 ≤ p z) (z : ℝ) :
    (covariantEnergyGram K ν p z).PosSemidef := by
  classical
  have H : (Matrix.diagonal (fun a => (p (z+ν a) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun a => by
      change (0 : ℂ) ≤ (p (z+ν a) : ℂ)
      exact Complex.nonneg_iff.mpr ⟨hp _,by simp⟩
  have hh := H.conjTranspose_mul_mul_same ((choiKrausColumns K)ᴴ)
  rw [Matrix.conjTranspose_conjTranspose] at hh
  exact hh.submatrix pureBranchRow

/-- The explicit pure-clock covariant family is feasible and the rank
table is the convolution of occupied clock energies with Kraus shifts. -/
noncomputable def covariantClockCertificate (e : ι → ℝ) (K : q → Matrix ι ι ℂ)
    (ν : q → ℝ) (p : ℝ → ℝ) (S : Finset ℝ)
    (hS : ∀ z ∉ S, p z = 0) (hp : ∀ z, 0 ≤ p z) (hsum : (∑ z ∈ S, p z) = 1)
    (hK : ∀ a j i, K a j i ≠ 0 → e j-e i = ν a)
    (htrace : ∀ i i', (∑ j : ι, ∑ a : q, K a j i * star (K a j i')) =
      (by classical exact if i=i' then 1 else 0)) :
    GramCertificate (covariantClockData e K p) (covariantSupport S ν)
      (fun z => (covariantEnergyGram K ν p z).rank) where
  family := covariantEnergyGram K ν p
  offSupport := covariantEnergyGram_offSupport K ν p S hS
  positive := covariantEnergyGram_positive K ν p hp
  rank_le _ := le_rfl
  isometry := covariantEnergyGram_isometry e K ν p hK htrace
  channel := covariantEnergyGram_channel e K ν p S hS hsum

theorem covariantEnergyGram_convolution (K : q → Matrix ι ι ℂ)
    (ν : q → ℝ) (p : ℝ → ℝ) (S : Finset ℝ)
    (hs : ∀ z, z ∈ S ↔ p z ≠ 0)
    (hV : Function.Injective (choiKrausColumns K).mulVec) (z : ℝ) :
    ((covariantEnergyGram K ν p z).rank : ℝ) =
      (eigenbasisTable (fun a : (S : Set ℝ) => a.val) * eigenbasisTable (fun a => -ν a)).coeff z := by
  classical
  rw [covariantEnergyGram_rank K ν p z hV, coeff_mul_eigenbasisTable]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only [sub_neg_eq_add,eigenbasisTable_apply]
  by_cases hz : z+ν a ∈ S
  · have ht : p (z+ν a) ≠ 0 := (hs _).mp hz
    let : Unique {i : (S : Set ℝ) // i.val = z+ν a} :=
      ⟨⟨⟨⟨_,hz⟩,rfl⟩⟩,fun i => Subtype.ext (Subtype.ext i.property)⟩
    simp [ht,Fintype.card_unique]
  · have ht : ¬ p (z+ν a) ≠ 0 := fun h => hz ((hs _).mpr h)
    have : IsEmpty {i : (S : Set ℝ) // i.val = z+ν a} :=
      ⟨fun i => hz (i.property ▸ i.val.property)⟩
    simp [ht]

#print axioms Vienna46.covariantClockCertificate
#print axioms Vienna46.covariantEnergyGram_convolution

theorem covariantClock_rankPartition (β : ℝ) (K : q → Matrix ι ι ℂ)
    (ν : q → ℝ) (p : ℝ → ℝ) (S : Finset ℝ)
    (hs : ∀ z, z ∈ S ↔ p z ≠ 0)
    (hV : Function.Injective (choiKrausColumns K).mulVec) :
    gramRankPartition β (covariantEnergyGram K ν p) (covariantSupport S ν) =
      partition β (eigenbasisTable (fun a : (S : Set ℝ) => a.val)) *
        partition β (eigenbasisTable (fun a => -ν a)) := by
  classical
  have hS (z : ℝ) (hz : z ∉ S) : p z = 0 := by
    by_contra hh
    exact hz ((hs z).mpr hh)
  have hE :
    rationalCastTable (rationalRankTable (covariantEnergyGram K ν p) (covariantSupport S ν)) =
      eigenbasisTable (fun a : (S : Set ℝ) => a.val) * eigenbasisTable (fun a => -ν a) := by
    ext z
    rw [rationalRankTable_coeff _ _ (covariantEnergyGram_offSupport K ν p S hS)]
    exact covariantEnergyGram_convolution K ν p S hs hV z
  have h := congrArg (partition β) hE
  simpa only [rank_partition_eq_rational,map_mul] using h

#print axioms Vienna46.covariantClock_rankPartition
end Vienna46
