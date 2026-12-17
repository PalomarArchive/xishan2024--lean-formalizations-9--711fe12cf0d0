module
public import Vienna46.ExtremeWork
public import Vienna46.ExtremeCovariant
public import Vienna46.MatrixPosDefMargin

@[expose] public section
namespace Vienna46
open scoped Matrix ComplexOrder BigOperators
variable {ι q : Type} [Fintype ι] [Fintype q]

noncomputable def clockChoiInputTrace :
    Matrix (ι×ι) (ι×ι) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun C := Matrix.of fun i j => ∑ k, C (i,k) (j,k)
  map_add' A B := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' a A := by ext i j; simp [Finset.mul_sum]

theorem clockChoiInputTrace_adjoint (C : Matrix (ι×ι) (ι×ι) ℂ) :
    clockChoiInputTrace Cᴴ = (clockChoiInputTrace C)ᴴ := by
  ext i j
  simp [clockChoiInputTrace,star_sum]

def ClockChoiChannels (ι : Type) [Fintype ι] :
    Set (Matrix (ι×ι) (ι×ι) ℂ) := by
  classical
  exact {C | C.PosSemidef ∧ clockChoiInputTrace C=1}

noncomputable def choiSandwich (V : Matrix (ι×ι) q ℂ) :
    Matrix q q ℂ →ₗ[ℂ] Matrix (ι×ι) (ι×ι) ℂ where
  toFun H := V*H*Vᴴ
  map_add' X Y := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' a X := by simp [Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype ι] in
theorem choiSandwich_adjoint (V : Matrix (ι×ι) q ℂ) (H : Matrix q q ℂ) :
    choiSandwich V Hᴴ = (choiSandwich V H)ᴴ := by
  simp [choiSandwich,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem choiPartialTrace_krausMoment (e : ι → ℝ) (K : q → Matrix ι ι ℂ) (H : Matrix q q ℂ) :
    (krausMomentMatrix e K 0) *ᵥ (fun p=>H p.1 p.2) =
      fun i => clockChoiInputTrace (choiSandwich (choiKrausColumns K) H) i.1 i.2 := by
  funext i
  simp only [krausMomentMatrix,Matrix.mulVec,dotProduct,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,
    clockChoiInputTrace,choiSandwich,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,choiKrausColumns]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring


theorem choiSandwich_injective (V : Matrix (ι×ι) q ℂ) (hV : Function.Injective V.mulVec) :
    Function.Injective (choiSandwich V) := by
  classical
  let C := Vᴴ*V
  have hC : Function.Injective C.mulVec :=
    (Matrix.posDef_iff_posSemidef_and_mulVec_injective.mp (Matrix.PosDef.conjTranspose_mul_self V hV)).2
  have hCd := (Matrix.isUnit_iff_isUnit_det C).mp (Matrix.mulVec_injective_iff_isUnit.mp hC)
  let W := C⁻¹*Vᴴ
  have hW : W*V=1 := by
    change (C⁻¹*Vᴴ)*V=1
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul C hCd
  have hW' : Vᴴ*Wᴴ=1 := by rw [← Matrix.conjTranspose_mul,hW,Matrix.conjTranspose_one]
  have Hrecover (X : Matrix q q ℂ) : W * choiSandwich V X * Wᴴ = X := by
    change W*(V*X*Vᴴ)*Wᴴ=X
    calc
      _ = (W*V)*X*(Vᴴ*Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hW,hW',Matrix.one_mul,Matrix.mul_one]
  intro X Y H
  rw [← Hrecover X,← Hrecover Y,H]

/-- Extremality in the real convex set of all positive trace-preserving Choi matrices. -/
def ClockChoiExtreme (J : Matrix (ι×ι) (ι×ι) ℂ) : Prop :=
  J∈ClockChoiChannels ι ∧
    ∀ A∈ClockChoiChannels ι, ∀ B∈ClockChoiChannels ι, ∀ a b : ℝ,
      0<a → 0<b → a+b=1 → a • A + b • B=J → A=J ∧ B=J

theorem hermitian_unit_positive_perturbation [DecidableEq q] (H : Matrix q q ℂ) (hH : H.IsHermitian) :
    ∃ (ε : ℝ), 0<ε ∧ (1+ε • H).PosDef ∧ (1-ε • H).PosDef := by
  classical
  obtain ⟨δ,hδ,hBall⟩ := matrixPosDef_entry_margin (1 : Matrix q q ℂ) Matrix.PosDef.one
  let B : ℝ := 1+∑ x : q×q, ‖H x.1 x.2‖
  have hB : 0<B := by dsimp [B]; positivity
  let ε := δ/B
  have hε : 0<ε := div_pos hδ hB
  have hδ' : ∀ i j, ε*‖H i j‖≤δ := by
    intro i j
    have hB' : ‖H i j‖≤B := (Finset.single_le_sum (f:=fun x : q×q=>‖H x.1 x.2‖)
      (fun _ _=>norm_nonneg _) (Finset.mem_univ (i,j))).trans (le_add_of_nonneg_left zero_le_one)
    have H := mul_le_mul_of_nonneg_left hB' hε.le
    rw [div_mul_cancel₀ _ hB.ne'] at H
    exact H
  have hp : (ε • H).IsHermitian := hH.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint ε)
  refine ⟨ε,hε,hBall _ (Matrix.isHermitian_one.add hp) ?_,hBall _ (Matrix.isHermitian_one.sub hp) ?_⟩
  · intro i j
    simpa only [Matrix.add_apply,Matrix.smul_apply,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
      using hδ' i j
  · intro i j
    have Hq : (1 : Matrix q q ℂ) i j - (ε • H) i j - (1 : Matrix q q ℂ) i j = -(ε • H) i j := by ring
    rw [Matrix.sub_apply,Hq,norm_neg]
    simpa only [Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hε] using hδ' i j

theorem choiExtreme_no_hermitian_perturbation (J : Matrix (ι×ι) (ι×ι) ℂ)
    (hJ : ClockChoiExtreme J) (V : Matrix (ι×ι) q ℂ)
    (hV : Function.Injective V.mulVec) (hF : V*Vᴴ=J)
    (H : Matrix q q ℂ) (hH : H.IsHermitian) (hT : clockChoiInputTrace (choiSandwich V H)=0) :
    H=0 := by
  classical
  obtain ⟨ε,hε,hP,hM⟩ := hermitian_unit_positive_perturbation H hH
  let A := choiSandwich V (1+ε • H)
  let B := choiSandwich V (1-ε • H)
  have hI : choiSandwich V (1 : Matrix q q ℂ)=J := by
    change V*(1 : Matrix q q ℂ)*Vᴴ=J
    rwa [Matrix.mul_one]
  have hcast (r : ℝ) (X : Matrix q q ℂ) : r • X = (r:ℂ) • X := by
    ext i j
    simp [Complex.real_smul]
  have hTA : A∈ClockChoiChannels ι := by
    refine ⟨hP.posSemidef.mul_mul_conjTranspose_same V,?_⟩
    change clockChoiInputTrace (choiSandwich V (1+ε • H))=1
    rw [map_add,hcast,map_smul,hI,map_add,map_smul,hT,smul_zero,add_zero]
    exact hJ.1.2
  have hTB : B∈ClockChoiChannels ι := by
    refine ⟨hM.posSemidef.mul_mul_conjTranspose_same V,?_⟩
    change clockChoiInputTrace (choiSandwich V (1-ε • H))=1
    rw [map_sub,hcast,map_smul,hI,map_sub,map_smul,hT,smul_zero,sub_zero]
    exact hJ.1.2
  have hMid : (1/2:ℝ) • A+(1/2:ℝ) • B=J := by
    change (1/2:ℝ) • choiSandwich V (1+ε • H)+(1/2:ℝ) • choiSandwich V (1-ε • H)=J
    rw [map_add,map_sub,hI]
    module
  have hEq : A=J := (hJ.2 A hTA B hTB (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) hMid).1
  have hX : (1+ε • H : Matrix q q ℂ)=1 :=
    choiSandwich_injective V hV (hEq.trans hI.symm)
  have hZ : ε • H=0 := by
    apply (add_left_cancel (a:=(1:Matrix q q ℂ)))
    simpa using hX
  exact (smul_eq_zero.mp hZ).resolve_left hε.ne'

theorem extreme_choi_kraus_moment_injective (J : Matrix (ι×ι) (ι×ι) ℂ)
    (hJ : ClockChoiExtreme J) (e : ι → ℝ) (K : q → Matrix ι ι ℂ)
    (hV : Function.Injective (choiKrausColumns K).mulVec)
    (hF : choiKrausColumns K * (choiKrausColumns K)ᴴ=J) :
    Function.Injective (krausMomentMatrix e K 0).mulVec := by
  classical
  let V := choiKrausColumns K
  intro x y he
  let Z : Matrix q q ℂ := Matrix.of fun a b => x (a,b)-y (a,b)
  have hZ : clockChoiInputTrace (choiSandwich V Z)=0 := by
    have h := choiPartialTrace_krausMoment e K Z
    have hZ' : (fun p : q×q=>Z p.1 p.2)=x-y := rfl
    rw [hZ',Matrix.mulVec_sub,he,sub_self] at h
    ext i j
    exact (congrFun h (i,j)).symm
  have hZH : clockChoiInputTrace (choiSandwich V Zᴴ)=0 := by
    rw [choiSandwich_adjoint,clockChoiInputTrace_adjoint,hZ,Matrix.conjTranspose_zero]
  have h₁ : Z+Zᴴ=0 := by
    apply choiExtreme_no_hermitian_perturbation J hJ V hV hF
    · change (Z+Zᴴ)ᴴ=Z+Zᴴ
      simp [Matrix.conjTranspose_add,add_comm]
    · simp [map_add,hZ,hZH]
  have h₂ : Complex.I • (Z-Zᴴ)=0 := by
    apply choiExtreme_no_hermitian_perturbation J hJ V hV hF
    · change (Complex.I • (Z-Zᴴ))ᴴ=_
      simp only [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]
    · simp [map_smul,map_sub,hZ,hZH]
  have hEq : Z=Zᴴ := sub_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero)
  have hzero : Z=0 := by
    rw [← hEq,← two_smul ℂ] at h₁
    exact (smul_eq_zero.mp h₁).resolve_left (by norm_num)
  funext p
  exact sub_eq_zero.mp (congrFun (congrFun hzero p.1) p.2)

/-- A rank-sized Choi Gram factor gives the minimal Kraus columns, so no
choice of a documented Kraus list is an extra premise of extremality. -/
theorem exists_minimal_choi_kraus (J : Matrix (ι×ι) (ι×ι) ℂ) (hJ : J.PosSemidef) :
    ∃ (q : Type) (_ : Fintype q) (K : q → Matrix ι ι ℂ),
      Fintype.card q=J.rank ∧ Function.Injective (choiKrausColumns K).mulVec ∧
        choiKrausColumns K * (choiKrausColumns K)ᴴ=J := by
  classical
  obtain ⟨q,iq,V,hq,hV⟩ := exists_rank_gram_factor J hJ
  let : Fintype q := iq
  let K (k : q) : Matrix ι ι ℂ := Matrix.of fun j i=>V (i,j) k
  have hK : choiKrausColumns K = V := rfl
  refine ⟨q,iq,K,hq,?_,?_⟩
  · rw [hK,← matrix_rank_full_iff]
    apply le_antisymm (Matrix.rank_le_card_width _)
    rw [hq,← hV]
    exact Matrix.rank_mul_le_left _ _
  · rw [hK]; exact hV

#print axioms Vienna46.extreme_choi_kraus_moment_injective
#print axioms Vienna46.exists_minimal_choi_kraus

theorem choiExtreme_iff_kraus_moment_injective (J : Matrix (ι×ι) (ι×ι) ℂ)
    (hJ : J∈ClockChoiChannels ι) (e : ι → ℝ) (K : q → Matrix ι ι ℂ)
    (hV : Function.Injective (choiKrausColumns K).mulVec)
    (hF : choiKrausColumns K * (choiKrausColumns K)ᴴ=J) :
    ClockChoiExtreme J ↔ Function.Injective (krausMomentMatrix e K 0).mulVec := by
  classical
  refine ⟨fun H=>extreme_choi_kraus_moment_injective J H e K hV hF,fun hInj=>⟨hJ,?_⟩⟩
  intro A hA B hB a b ha hb _ hMix
  let V := choiKrausColumns K
  let P (i : Bool) : Matrix (ι×ι) (ι×ι) ℂ := if i then B else A
  let w (i : Bool) : ℝ := if i then b else a
  have hReal (r : ℝ) (X : Matrix (ι×ι) (ι×ι) ℂ) : r • X=(r:ℂ) • X := by
    ext i j
    simp [Complex.real_smul]
  have hsum : ∑ i : Bool, (w i:ℂ) • P i = J := by
    rw [Fintype.sum_bool,← hReal,← hReal]
    simpa [P,w,add_comm] using hMix
  have hP (i : Bool) : (P i).PosSemidef := by cases i <;> simp [P,hA.1,hB.1]
  have hW (i : Bool) : 0<w i := by cases i <;> simp [w,ha,hb]
  have hJker (z : (ι×ι) → ℂ) (hz : Vᴴ *ᵥ z=0) : J *ᵥ z=0 := by
    rw [← hF,← Matrix.mulVec_mulVec]
    exact (congrArg V.mulVec hz).trans (Matrix.mulVec_zero _)
  have hKer (i : Bool) (z : (ι×ι) → ℂ) (hz : Vᴴ *ᵥ z=0) : P i *ᵥ z=0 := by
    have H := hJker z hz
    rw [← hsum] at H
    exact psd_weighted_sum_kernel Finset.univ P w
      (fun j _=>hP j) (fun j _=>hW j) z H i (Finset.mem_univ _)
  have hOne : choiSandwich V (1 : Matrix q q ℂ)=J := by
    change V*(1 : Matrix q q ℂ)*Vᴴ=J
    rwa [Matrix.mul_one]
  suffices hp : ∀ i : Bool, P i ∈ ClockChoiChannels ι → P i=J by
    exact ⟨hp false hA,hp true hB⟩
  intro i hl
  have hPH (z : (ι×ι) → ℂ) (hz : Vᴴ *ᵥ z=0) : (P i)ᴴ *ᵥ z=0 := by
    rw [(hP i).isHermitian.eq]
    exact hKer i z hz
  obtain ⟨H,hH⟩ := matrix_factor_on_columns V hV (P i) (hKer i) hPH
  change choiSandwich V H = P i at hH
  have hT : clockChoiInputTrace (choiSandwich V (H-1))=0 := by
    rw [map_sub,map_sub,hH,hOne,hl.2,hJ.2,sub_self]
  have Hx := choiPartialTrace_krausMoment e K (H-1)
  rw [hT] at Hx
  have Hb : (fun p : q×q=>(H-1) p.1 p.2)=0 := hInj (Hx.trans (Matrix.mulVec_zero _).symm)
  have HI : H=1 := by
    apply sub_eq_zero.mp
    apply Matrix.ext
    intro i j
    exact congrFun Hb (i,j)
  simpa [HI,hOne] using hH.symm

section Physical
variable {κ η ε : Type} [Fintype κ] [Fintype η] [Fintype ε] [Nonempty ε]

/-- The uniqueness theorem using only intrinsic Choi extremality and
positive weights on the occupied physical input labels. -/
theorem intrinsic_extreme_gram_unique (d : GramData ι κ η)
    (hExt : ClockChoiExtreme d.choi)
    (hκ : ∀ l, 0<d.clockWeight l) (hη : ∀ h, 0<d.auxiliaryWeight h)
    (S S' : Finset ℝ) (dim dim' : ℝ → ℕ)
    (G : GramCertificate d S dim) (G' : GramCertificate d S' dim') :
    G.family=G'.family := by
  classical
  obtain ⟨q,iq,K,_,hV,hF⟩ := exists_minimal_choi_kraus d.choi hExt.1.1
  let : Fintype q := iq
  exact extreme_gram_unique d K hV hF
    (extreme_choi_kraus_moment_injective _ hExt _ K hV hF) hκ hη S S' dim dim' G G'

/-- The manuscript's physical work-infimum formula for an intrinsically
extreme Choi channel, without a supplied Kraus decomposition. -/
theorem intrinsic_extreme_work_infimum (T : ThermalTarget ι κ)
    (a : ε → ℝ) (u : κ → ε → ℂ) (hu : T.clockOverlap=spectralOverlap a u)
    (hExt : ClockChoiExtreme T.choi) (hκ : ∀ l, 0<T.clockWeight l)
    (β : ℝ) (hβ : β≠0)
    (S₀ : Finset ℝ) (dim₀ : ℝ → ℕ) (G₀ : GramCertificate T.unitData S₀ dim₀) :
    sInf {c | PhysicalBudget T a β c} =
      max 1 (gramRankPartition β G₀.family S₀ / partition β (eigenbasisTable a)) := by
  classical
  obtain ⟨q,iq,K,_,hV,hF⟩ := exists_minimal_choi_kraus T.choi hExt.1.1
  let : Fintype q := iq
  exact extreme_work_infimum T a u hu K hV hF
    (extreme_choi_kraus_moment_injective _ hExt _ K hV hF) hκ β hβ S₀ dim₀ G₀

#print axioms Vienna46.choiExtreme_iff_kraus_moment_injective
#print axioms Vienna46.intrinsic_extreme_gram_unique
#print axioms Vienna46.intrinsic_extreme_work_infimum
end Physical

end Vienna46

