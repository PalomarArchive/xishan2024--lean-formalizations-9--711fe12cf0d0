module
public import Vienna46.SchurRationalOuterCover
public import Vienna46.ZeroClock
@[expose] public section
namespace Vienna46
open scoped BigOperators Matrix ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I]

theorem schurPhysicalChoi_posSemidef (F : I × I → ℂ) (hF : (schurMatrix F).PosSemidef) :
    (schurPhysicalChoi F).PosSemidef := by
  classical
  let B : Matrix (I × I) I ℂ := fun x i => if x = (i,i) then 1 else 0
  have eq : B * schurMatrix F * Bᴴ = schurPhysicalChoi F := by
    ext x y
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
    have hx (m : I) : B (i,j) m = if i = j then if m = i then 1 else 0 else 0 := by
      by_cases hij : i = j
      · subst j; simp [B,eq_comm]
      · simp [B,hij,show ¬ (i = m ∧ j = m) from fun ⟨h₁,h₂⟩ => hij (h₁.trans h₂.symm)]
    have hy (m : I) : B (k,l) m = if k = l then if m = k then 1 else 0 else 0 := by
      by_cases hkl : k = l
      · subst l; simp [B,eq_comm]
      · simp [B,hkl,show ¬ (k = m ∧ l = m) from fun ⟨h₁,h₂⟩ => hkl (h₁.trans h₂.symm)]
    simp_rw [hx,hy]
    by_cases hij : i = j <;> by_cases hkl : k = l <;>
      simp [schurPhysicalChoi,hij,hkl,ite_mul,mul_ite,schurMatrix]
    rfl
  rw [← eq]
  exact hF.mul_mul_conjTranspose_same B

theorem schurPhysicalChoi_tracePreserving (F : I × I → ℂ)
    (hF : ∀ i, F (i,i) = 1) :
    ∀ i i' : I, (∑ j, schurPhysicalChoi F (i,j) (i',j)) = if i = i' then 1 else 0 := by
  classical
  intro i k
  rw [Finset.sum_eq_single i]
  · by_cases h : i = k
    · subst k; simp [schurPhysicalChoi,hF]
    · simp [schurPhysicalChoi,h,Ne.symm h]
  · intro j _ hj
    simp [schurPhysicalChoi,Ne.symm hj]
  · simp

theorem no_clock_zero_H_finite_pure_work
    (J : Matrix (I × I) (I × I) ℂ) (hJ : J.PosSemidef)
    (htr : by classical exact ∀ i i' : I, (∑ j, J (i,j) (i',j)) = if i = i' then 1 else 0) :
    Nonempty (SchurPhysicalBudget I J (Real.log (Fintype.card (ClockRow I) + 1))) := by
  classical
  let n := Fintype.card (ClockRow I) + 1
  let D := Fin n
  let z (_ : I) : ℝ := 0
  let a (_ : Unit) : ℝ := 0
  let b (_ : D) : ℝ := 0
  let d := oneLevelClock z zeroClockPop J
  have hn : 0 < n := by dsimp [n]; omega
  let : Nonempty D := ⟨⟨0,hn⟩⟩
  let occ : Unit ↪ D := ⟨fun _ => ⟨0,hn⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  have hsupport : physicalEnvSupport a b = {0} := by
    ext x
    simp [physicalEnvSupport,a,b,eq_comm]
  have hdim : jointEnvDim a b 0 = n := by
    unfold jointEnvDim
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x : Unit × D => by simp [a,b])),
      Fintype.card_prod,Fintype.card_unique,one_mul]
    simp [D]
  have hcov : ∀ x y : I × I, z x.1 - z x.2 ≠ z y.1 - z y.2 → J x y = 0 := by simp [z]
  let G := zeroClockFamily z J
  have hoff (x : ℝ) (hx : x ≠ 0) : G x = 0 := by
    ext r s
    simp [G,zeroClockFamily,zeroClockMask,z,Ne.symm hx]
  have hg (x : D) : gibbsPopulation 1 b x = 1 / (n : ℝ) := by
    unfold gibbsPopulation
    rw [partition_eigenbasisTable]
    simp [b,D]
  have hh : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnd : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (Fintype.card (ClockRow I) : ℝ) + 1 = (n : ℝ) by simp [n]]
  refine ⟨{ Occupied := Unit
            Physical := D
            data := d
            system_zero := fun _ => rfl
            clock_zero := ?_
            clock_weight := rfl
            target := rfl
            energy := b
            occ := occ
            occupied_energy := fun _ => rfl
            occupied_pos := fun _ => zero_lt_one
            occupied_sum := by simp [d,oneLevelClock]
            work_nonneg := Real.log_nonneg hh
            dominance := ?_
            certificate := {
              family := G
              offSupport := ?_
              positive := zeroClockFamily_psd z J hJ
              rank_le := ?_
              isometry := zeroClockFamily_isometry z J hcov (fun i j => by
                by_cases h : i = j <;> simpa [h] using htr i j)
              channel := ?_ } }⟩
  · funext v x y
    by_cases hv : v = 0 <;> simp [d,oneLevelClock,zeroClockPop,spectralOverlap,hv,eq_comm]
  · intro x
    rw [hg,Real.exp_neg,Real.exp_log hnd]
    by_cases hx : x ∈ Set.range occ
    · obtain ⟨u,rfl⟩ := hx
      rw [occupiedPopulation_apply]
      simp [d,oneLevelClock,one_div]
    · rw [occupiedPopulation_zero occ d.auxiliaryWeight x hx]
      rw [mul_zero]
      positivity
  · intro x hx
    change x ∉ physicalEnvSupport a b at hx
    exact hoff x (by simpa [hsupport] using hx)
  · intro x
    by_cases hx : x = 0
    · subst x
      rw [hdim]
      exact (Matrix.rank_le_card_width _).trans (Nat.le_succ _)
    · rw [hoff x hx,Matrix.rank_zero]
      exact Nat.zero_le _
  · ext x y
    have hz : bohrGaps z = {0} := by
      ext g
      simp only [bohrGaps,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton,z,sub_self]
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨x,h.symm⟩⟩
    change outputChoi d (physicalEnvSupport a b) G x y = J x y
    simpa only [hsupport, ← hz] using congrFun (congrFun (zeroClockFamily_choi z J hcov) x) y

theorem schur_finite_pure_work (F : I × I → ℂ) (hF : (schurMatrix F).PosSemidef)
    (hdiag : ∀ i, F (i,i) = 1) :
    ({w | Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w)} : Set ℝ).Nonempty :=
  ⟨Real.log (Fintype.card (ClockRow I) + 1), no_clock_zero_H_finite_pure_work _ (schurPhysicalChoi_posSemidef F hF)
    (schurPhysicalChoi_tracePreserving F hdiag)⟩

theorem schur_grid_finite_work (N : ℕ) (F : I × I → ℂ) (hF : F ∈ schurPDGrid I N) :
    ({w | Nonempty (SchurPhysicalBudget I (schurPhysicalChoi F) w)} : Set ℝ).Nonempty := by
  classical
  simp only [schurPDGrid,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at hF
  obtain ⟨k,hpd,rfl⟩ := hF
  exact schur_finite_pure_work _ hpd.posSemidef (schur_mesh_diag N k)

#print axioms Vienna46.schur_grid_finite_work
#print axioms Vienna46.schur_finite_pure_work
end Vienna46

