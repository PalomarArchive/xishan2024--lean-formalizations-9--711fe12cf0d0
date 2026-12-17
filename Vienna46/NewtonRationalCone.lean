module
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Vienna46
open scoped BigOperators
section
variable {X E : Type*} [Fintype X] [AddCommGroup E] [Module ℝ E]
def EndpointSupportedOn (y w : X → ℝ) : Prop := ∀ i, y i = 0 → w i = 0
theorem endpoint_sparse_real_fiber (G : (X → ℝ) →ₗ[ℝ] E) (y : X → ℝ)
    (hy : ∀ x, 0 ≤ y x) :
    ∃ v, (∀ x, 0 ≤ v x) ∧ G v = G y ∧ EndpointSupportedOn y v ∧ ∀ w, EndpointSupportedOn v w → G w=0 → w=0 := by
  classical
  let s (v : X → ℝ) : Finset X := Finset.univ.filter (fun x => v x ≠ 0)
  let P (n : ℕ) := ∃ v : X → ℝ, (∀ x, 0 ≤ v x) ∧ G v = G y ∧
    EndpointSupportedOn y v ∧ (s v).card = n
  have hP : ∃ n, P n := ⟨_, y, hy, rfl, fun _ hx => hx, rfl⟩
  obtain ⟨v, hv, hG, hs, hcard⟩ := Nat.find_spec hP
  refine ⟨v,hv,hG,hs,?_⟩
  intro w hw hkw
  by_contra hn
  have hne : ∃ x, w x ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  obtain ⟨i, hi⟩ := hne
  let u := if w i < 0 then w else -w
  have hu : u i < 0 := by
    by_cases hh : w i < 0
    · simp [u, hh]
    · have hh' : 0 < w i := lt_of_le_of_ne (le_of_not_gt hh) hi.symm
      simpa [u, hh] using hh'
  have hus : EndpointSupportedOn v u := by
    intro x hx
    by_cases hh : w i < 0 <;> simp [u, hh, hw x hx]
  have huG : G u = 0 := by
    by_cases hh : w i < 0 <;> simp [u, hh, hkw]
  let N : Set X := {x | u x < 0}
  let r (x : X) := v x / (-u x)
  obtain ⟨j, hj, hjmin⟩ := Set.exists_min_image N r (Set.toFinite N) ⟨i,hu⟩
  have hj' : u j < 0 := hj
  have hvj : 0 < v j := by
    apply lt_of_le_of_ne (hv j)
    intro h
    exact hj'.ne (hus j h.symm)
  have hr : 0 ≤ r j := (div_pos hvj (neg_pos.mpr hj')).le
  let a := v + r j • u
  have ha (x : X) : 0 ≤ a x := by
    change 0 ≤ v x + r j * u x
    by_cases hh : u x < 0
    · have h' := (le_div_iff₀ (neg_pos.mpr hh)).mp (hjmin x hh)
      linarith
    · exact add_nonneg (hv x) (mul_nonneg hr (le_of_not_gt hh))
  have haj : a j = 0 := by
    change v j + (v j / (-u j)) * u j = 0
    field_simp [hj'.ne]
    ring
  have has : EndpointSupportedOn v a := by
    intro x hx
    change v x + r j * u x = 0
    rw [hx, hus x hx, mul_zero, add_zero]
  have hsub : s a ⊆ s v := by
    intro x hxa
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun hx => ?_⟩
    exact (Finset.mem_filter.mp hxa).2 (has x hx)
  have hlt : (s a).card < (s v).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, fun h => ?_⟩
    have hmem : j ∈ s v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj.ne'⟩
    rw [← h] at hmem
    exact (Finset.mem_filter.mp hmem).2 haj
  have hmin := Nat.find_min' hP (show P (s a).card from
    ⟨a,ha,by simp [a,huG,hG],fun x a => has x (hs x a),rfl⟩)
  exact (not_lt_of_ge hmin) (hcard ▸ hlt)


end

noncomputable def endpointRatProjection : ℝ →ₗ[ℚ] ℚ :=
  Classical.choose (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr (Rat.cast_injective : Function.Injective ((↑) : ℚ → ℝ))))

theorem endpointRatProjection_cast (a : ℚ) : endpointRatProjection (a : ℝ) = a := by
  exact congrArg (fun m : ℚ →ₗ[ℚ] ℚ => m a)
    (Classical.choose_spec (LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr (Rat.cast_injective : Function.Injective ((↑) : ℚ → ℝ)))))

theorem endpoint_rational_conic_solution {I D : Type*} [Fintype I]
    (V : I → D → ℚ) (x : D → ℚ) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ d, ∑ i, a i * (V i d : ℝ) = (x d : ℝ)) :
    ∃ b : I → ℚ, (∀ i, 0 ≤ b i) ∧ (∀ d, ∑ i, b i * V i d = x d) := by
  classical
  let G := Fintype.linearCombination ℝ (fun i d => (V i d : ℝ))
  have HG (w : I → ℝ) (d : D) : G w d = ∑ i, w i * (V i d : ℝ) := by
    simp [G,Fintype.linearCombination_apply,Finset.sum_apply]
  obtain ⟨v,hv,hG,_,hvker⟩ := endpoint_sparse_real_fiber G a ha
  let b (i : I) := endpointRatProjection (v i)
  have hVr (d : D) : ∑ i, v i * (V i d : ℝ) = (x d : ℝ) := by
    simpa only [HG,h] using congrFun hG d
  have hq (d : D) : ∑ i, b i * V i d = x d := by
    have E := congrArg endpointRatProjection (hVr d)
    rw [map_sum,endpointRatProjection_cast] at E
    rw [← E]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm]
    simpa [b,Rat.smul_def,mul_comm] using (endpointRatProjection.map_smul (V i d) (v i)).symm
  have hbe : G (fun i => (b i : ℝ)) = G v := by
    funext d
    rw [HG,HG,hVr]
    exact_mod_cast hq d
  have he := hvker ((fun i => (b i : ℝ)) - v)
    (fun i hi => by change (b i : ℝ) - v i = 0; simp [b,hi]) (by rw [map_sub,hbe,sub_self])
  have hev : (fun i => (b i : ℝ)) = v := sub_eq_zero.mp he
  refine ⟨b,fun i => ?_,hq⟩
  have hi : (0 : ℝ) ≤ (b i : ℝ) := congrFun hev i ▸ hv i
  exact_mod_cast hi

#print axioms endpoint_rational_conic_solution
end Vienna46
