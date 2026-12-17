module
public import Vienna46.ExtremeBlock

@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {ι κ η q : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype q]
  [DecidableEq q]

def packedRow : ((κ × η) × (ι × ι)) ≃ Row ι κ η where
  toFun x := ((x.2.1,x.1.1,x.1.2),x.2.2)
  invFun x := ((x.1.2.1,x.1.2.2),(x.1.1,x.2))
  left_inv := by rintro ⟨⟨k,h⟩,⟨i,j⟩⟩; rfl
  right_inv := by rintro ⟨⟨i,k,h⟩,j⟩; rfl

def choiKrausColumns (K : q → Matrix ι ι ℂ) : Matrix (ι × ι) q ℂ :=
  fun x p => K p x.2 x.1

/-- Extract support-coordinate matrices of every clock-auxiliary block
from an admissible Gram family for an extreme channel. -/
theorem exists_supported_gram_coordinates
    (d : GramData ι κ η) (K : q → Matrix ι ι ℂ)
    (hV : Function.Injective (choiKrausColumns K).mulVec)
    (hChoi : choiKrausColumns K * (choiKrausColumns K)ᴴ = d.choi)
    (hκ : ∀ l, 0 < d.clockWeight l) (hη : ∀ h, 0 < d.auxiliaryWeight h)
    (S : Finset ℝ) (G : GramFamily ι κ η)
    (hS : ∀ z ∉ S, G z = 0) (hP : ∀ z, (G z).PosSemidef)
    (hJ : outputChoi d S G = d.choi) :
    ∃ T : ℝ → (κ × η) → (κ × η) → q × q → ℂ,
      (∀ z ∉ S, T z = 0) ∧
      ∀ z l l' i i' j j', G z ((i,l.1,l.2),j) ((i',l'.1,l'.2),j') =
        ∑ p : q × q, K p.1 j i * T z l l' p * star (K p.2 j' i') := by
  classical
  let V := choiKrausColumns K
  let GP (z : ℝ) := (G z).submatrix packedRow packedRow
  let w (l : κ × η) := d.clockWeight l.1 * d.auxiliaryWeight l.2
  have hGP z (_ : z ∈ S) : (GP z).PosSemidef := (hP z).submatrix packedRow
  have hw l : 0 < w l := mul_pos (hκ _) (hη _)
  have hJ' : V*Vᴴ = ∑ z ∈ S, ∑ l : κ × η,
      (w l : ℂ) • (GP z).submatrix (blockEmb l) (blockEmb l) := by
    rw [show V*Vᴴ = d.choi from hChoi, ← hJ]
    ext x y
    simp only [outputChoi,Matrix.sum_apply,Fintype.sum_prod_type,Matrix.smul_apply,
      Matrix.submatrix_apply,smul_eq_mul,w,GP,blockEmb,packedRow,
      Equiv.coe_fn_mk,row]
    rfl
  have hExists (z : ℝ) (l l' : κ × η) :
      ∃ M : Matrix q q ℂ, (z ∉ S → M = 0) ∧
        V*M*Vᴴ = (GP z).submatrix (blockEmb l) (blockEmb l') := by
    by_cases hz : z ∈ S
    · obtain ⟨M,hM⟩ := blockGram_factor_on_Choi S GP hGP w hw V hV hJ' hz l l'
      exact ⟨M,fun hn => (hn hz).elim,hM⟩
    · refine ⟨0,fun _ => rfl,?_⟩
      simp [GP,hS z hz]
  choose M hMzero hM using hExists
  refine ⟨fun z l l' p => M z l l' p.1 p.2, ?_, ?_⟩
  · intro z hz
    funext l l' p
    change M z l l' p.1 p.2 = 0
    rw [hMzero z l l' hz]
    rfl
  · intro z l l' i i' j j'
    have he := congrFun (congrFun (hM z l l') (i,j)) (i',j')
    symm
    calc
      (∑ p : q × q, K p.1 j i * M z l l' p.1 p.2 * star (K p.2 j' i')) =
          (V * M z l l' * Vᴴ) (i,j) (i',j') := by
        rw [Fintype.sum_prod_type,Matrix.mul_apply]
        simp_rw [Matrix.mul_apply,Matrix.conjTranspose_apply,V,choiKrausColumns,
          Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := he

/-- The original full Gram family is unique, with no unknown
support-coordinate assumptions left in the statement. -/
theorem extreme_gram_unique (d : GramData ι κ η) (K : q → Matrix ι ι ℂ)
    (hV : Function.Injective (choiKrausColumns K).mulVec)
    (hChoi : choiKrausColumns K * (choiKrausColumns K)ᴴ = d.choi)
    (hK : Function.Injective (krausMomentMatrix d.systemEnergy K 0).mulVec)
    (hκ : ∀ l, 0 < d.clockWeight l) (hη : ∀ h, 0 < d.auxiliaryWeight h)
    (S S' : Finset ℝ) (dim dim' : ℝ → ℕ)
    (G : GramCertificate d S dim) (G' : GramCertificate d S' dim') :
    G.family = G'.family := by
  classical
  obtain ⟨T,hT0,hT⟩ := exists_supported_gram_coordinates d K hV hChoi hκ hη
    S G.family G.offSupport G.positive G.channel
  obtain ⟨T',hT0',hT'⟩ := exists_supported_gram_coordinates d K hV hChoi hκ hη
    S' G'.family G'.offSupport G'.positive G'.channel
  have is_eq (l l' : κ × η) : (fun z => T z l l') = (fun z => T' z l l') := by
    apply supported_energy_family_unique d.systemEnergy K hK (S∪S') _ _
      (fun z hz => by rw [hT0 z (fun hh => hz (Finset.mem_union_left _ hh))]; rfl)
      (fun z hz => by rw [hT0' z (fun hh => hz (Finset.mem_union_right _ hh))]; rfl)
      (fun g i i' => projectedInputGram d g (i,l.1,l.2) (i',l'.1,l'.2))
    · intro g i i'
      simpa only [hT] using G.isometry g (i,l.1,l.2) (i',l'.1,l'.2)
    · intro g i i'
      simpa only [hT'] using G'.isometry g (i,l.1,l.2) (i',l'.1,l'.2)
  funext z
  ext ⟨⟨i,l,h⟩,j⟩ ⟨⟨i',l',h'⟩,j'⟩
  rw [hT z (l,h) (l',h'),hT' z (l,h) (l',h'),congrFun (is_eq (l,h) (l',h')) z]

#print axioms Vienna46.extreme_gram_unique
end Vienna46
