module
public import Vienna46.PhysicalEquivalence
@[expose] public section
namespace Vienna46
open scoped BigOperators InnerProductSpace
section Blocks
variable {S : Type*} [Fintype S] [DecidableEq S] {V : S → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]

omit [Fintype S] [∀ i, FiniteDimensional ℂ (V i)] in
theorem offDiagonal_eq_zero (e : S → ℝ) (he : Function.Injective e)
    (U : (∀ i, V i) →ₗ[ℂ] (∀ i, V i))
    (comm : ∀ x, U (fun i => (e i : ℂ) • x i) = fun i => (e i : ℂ) • U x i)
    {i j : S} (hij : i ≠ j) (v : V i) :
    U (Pi.single i v) j = 0 := by
  have hx : (fun k => (e k : ℂ) • Pi.single i v k) =
      (e i : ℂ) • Pi.single i v := by
    funext k
    by_cases h : k = i
    · subst k; rfl
    · simp [Pi.single_eq_of_ne h]
  have h := congrFun (comm (Pi.single i v)) j
  rw [hx, map_smul] at h
  have hh : ((e i : ℂ) - (e j : ℂ)) • U (Pi.single i v) j = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h
  refine (smul_eq_zero.mp hh).resolve_left ?_
  exact sub_ne_zero.mpr (fun H => hij (he (Complex.ofReal_injective H)))

noncomputable def blockAt (U : (∀ i, V i) →ₗ[ℂ] (∀ i, V i)) (i : S) :
    V i →ₗ[ℂ] V i :=
  (LinearMap.proj i).comp (U.comp (LinearMap.single ℂ V i))

omit [∀ i, FiniteDimensional ℂ (V i)] in
theorem diagonal_eq_block (e : S → ℝ) (he : Function.Injective e)
    (U : (∀ i, V i) →ₗ[ℂ] (∀ i, V i))
    (comm : ∀ x, U (fun i => (e i : ℂ) • x i) = fun i => (e i : ℂ) • U x i)
    (x : ∀ i, V i) (j : S) : U x j = blockAt U j (x j) := by
  have hx : (∑ i, Pi.single i (x i)) = x := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  change U x j = U (Pi.single j (x j)) j
  conv_lhs => rw [← hx, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · intro i _ h
    exact offDiagonal_eq_zero e he U comm h (x i)
  · simp

theorem exists_sector_unitaries_of_commuting (e : S → ℝ) (he : Function.Injective e)
    (U : (∀ i, V i) →ₗ[ℂ] (∀ i, V i))
    (comm : ∀ x, U (fun i => (e i : ℂ) • x i) = fun i => (e i : ℂ) • U x i)
    (pres : ∀ x y : ∀ i, V i, (∑ i, ⟪U x i, U y i⟫_ℂ) = ∑ i, ⟪x i, y i⟫_ℂ) :
    ∃ W : ∀ i, V i ≃ₗᵢ[ℂ] V i, ∀ x i, U x i = W i (x i) := by
  have hb (i : S) (x y : V i) : ⟪blockAt U i x, blockAt U i y⟫_ℂ = ⟪x,y⟫_ℂ := by
    have h := pres (Pi.single i x) (Pi.single i y)
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h
    · change ⟪U (Pi.single i x) i, U (Pi.single i y) i⟫_ℂ = _
      simpa using h
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
    · intro j _ hj; simp [offDiagonal_eq_zero e he U comm (Ne.symm hj) x]
    · simp
  let I (i : S) : V i →ₗᵢ[ℂ] V i :=
    { toLinearMap := blockAt U i
      norm_map' := by
        intro x
        have hx := congrArg (RCLike.re (K := ℂ)) (hb i x x)
        rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hx
        nlinarith [norm_nonneg (blockAt U i x), norm_nonneg x] }
  let W (i : S) : V i ≃ₗᵢ[ℂ] V i :=
    LinearIsometryEquiv.ofSurjective (I i)
      (LinearMap.injective_iff_surjective.mp (I i).injective)
  exact ⟨W, fun x i => diagonal_eq_block e he U comm x i⟩
end Blocks
section Physical
variable {ι κ η ε D : Type}
  [Fintype ι] [Fintype ε] [Fintype D] [Fintype κ] [Fintype η]

omit [Fintype κ] [Fintype η] in
theorem totalEnergy_mem_of_env_coord (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (j : ι) (z : ℝ)
    (k : Fin (jointEnvDim a b z)) : z + d.systemEnergy j ∈ physicalTotalSupport d a b := by
  classical
  let x := (Fintype.equivFin {x : ε × D // a x.1 + b x.2 = z}).symm k
  apply Finset.mem_image.mpr
  exact ⟨(j, x.val), Finset.mem_univ _, by have h := x.property; linarith⟩

/-- Read the physical output amplitudes directly from an arbitrary global map.
Every coordinate belongs to a genuine total-energy sector. -/
noncomputable def readGlobalOutput (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (U : PhysicalJoint d a b →ₗ[ℂ] PhysicalJoint d a b) :
    Amplitudes ι κ η (jointEnvDim a b) :=
  fun z r k => U (fun g => physicalProjectedInput d a b occ u g.val r.1)
    ⟨z + d.systemEnergy r.2, totalEnergy_mem_of_env_coord d a b r.2 z k⟩
    ⟨r.2, Fin.cast (congrArg (jointEnvDim a b) (add_sub_cancel_right z _).symm) k⟩

omit [Fintype κ] [Fintype η] in
theorem global_sector_output_match (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (U : PhysicalJoint d a b →ₗ[ℂ] PhysicalJoint d a b)
    (comm : ∀ x, U (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
      fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • U x g)
    (pres : ∀ x y : PhysicalJoint d a b,
      (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
      ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ) :
    ∃ W : ∀ g, SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ]
        SectorSpace d (jointEnvDim a b) g,
      readGlobalOutput d a b occ u U = readPhysicalOutput d a b occ u W := by
  classical
  obtain ⟨Z, hZ⟩ := exists_sector_unitaries_of_commuting
    (V := fun g : (physicalTotalSupport d a b : Set ℝ) =>
      SectorSpace d (jointEnvDim a b) g.val)
    Subtype.val Subtype.val_injective U comm pres
  let W (g : ℝ) : SectorSpace d (jointEnvDim a b) g ≃ₗᵢ[ℂ]
      SectorSpace d (jointEnvDim a b) g :=
    if h : g ∈ physicalTotalSupport d a b then Z ⟨g,h⟩ else LinearIsometryEquiv.refl ℂ _
  refine ⟨W, ?_⟩
  funext z r k
  unfold readGlobalOutput readPhysicalOutput
  rw [hZ]
  simp only [W, dite_eq_left (totalEnergy_mem_of_env_coord d a b r.2 z k)]

theorem gram_of_global_dynamics (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (U : PhysicalJoint d a b →ₗ[ℂ] PhysicalJoint d a b)
    (comm : ∀ x, U (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
      fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • U x g)
    (pres : ∀ x y : PhysicalJoint d a b,
      (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
      ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h)
    (hQ : physicalReducedChoi d a b (readGlobalOutput d a b occ u U) = d.choi) :
    Nonempty (GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) := by
  obtain ⟨W, hW⟩ := global_sector_output_match d a b occ u U comm pres
  exact ⟨gramOfPhysicalSector d a b occ u hclock hocc W (hW ▸ hQ)⟩

/-- Exact feasibility at fixed physical bases, before imposing a work budget. -/
theorem global_dynamics_iff_gram (d : GramData ι κ η)
    (a : ε → ℝ) (b : D → ℝ) (occ : η ↪ D) (u : κ → ε → ℂ)
    (hclock : d.clockOverlap = spectralOverlap a u)
    (hocc : ∀ h, b (occ h) = d.auxiliaryEnergy h) :
    (∃ U : PhysicalJoint d a b ≃ₗ[ℂ] PhysicalJoint d a b,
      (∀ x, U (fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • x g) =
        fun g : (physicalTotalSupport d a b : Set ℝ) => (g.val : ℂ) • U x g) ∧
      (∀ x y : PhysicalJoint d a b,
        (∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪U x g, U y g⟫_ℂ) =
        ∑ g : (physicalTotalSupport d a b : Set ℝ), ⟪x g, y g⟫_ℂ) ∧
      physicalReducedChoi d a b (readGlobalOutput d a b occ u U.toLinearMap) = d.choi) ↔
    Nonempty (GramCertificate d (physicalEnvSupport a b) (jointEnvDim a b)) := by
  classical
  constructor
  · rintro ⟨U, hcomm, hpres, hQ⟩
    exact gram_of_global_dynamics d a b occ u U.toLinearMap hcomm hpres hclock hocc hQ
  · intro h
    obtain ⟨W, hW⟩ := (physicalSector_iff_gram d a b occ u hclock hocc).mpr h
    let Z (g : (physicalTotalSupport d a b : Set ℝ)) := W g.val
    exact ⟨sectorDirectSum Z, sectorDirectSum_commutes_energy Z Subtype.val,
      sectorDirectSum_inner Z, hW⟩
end Physical
#print axioms Vienna46.global_dynamics_iff_gram
#print axioms Vienna46.gram_of_global_dynamics
#print axioms Vienna46.exists_sector_unitaries_of_commuting
end Vienna46

