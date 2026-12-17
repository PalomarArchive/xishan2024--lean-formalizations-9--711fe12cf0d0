module
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
namespace Vienna46
open Polynomial

noncomputable def endpointJetModulus (t : ℝ) (n : ℕ) : ℝ[X] := (X-C t)^n

theorem endpointJetModulus_coprime (n : ℕ) :
    IsCoprime (endpointJetModulus 0 n) (endpointJetModulus 1 n) := by
  unfold endpointJetModulus
  exact (isCoprime_X_sub_C_of_isUnit_sub (a := (0:ℝ)) (b:=1) (by
    apply isUnit_iff_ne_zero.2; norm_num)).pow

theorem endpointJetModulus_denom_coprime (t : ℝ) (n : ℕ) (b : ℝ[X]) (hb : b.eval t≠0) :
    IsCoprime (endpointJetModulus t n) b := by
  unfold endpointJetModulus
  apply IsCoprime.pow_left
  rcases (irreducible_X_sub_C t).isCoprime_or_dvd b with h|h
  · exact h
  · exact False.elim (hb (dvd_iff_isRoot.mp h))

theorem two_point_rational_hermite (n : ℕ) (a₀ b₀ a₁ b₁ : ℝ[X]) (h₀ : b₀.eval 0≠0) (h₁ : b₁.eval 1≠0) :
    ∃ p r₀ r₁ : ℝ[X], a₀-b₀*p=endpointJetModulus 0 n*r₀ ∧
      a₁-b₁*p=endpointJetModulus 1 n*r₁ := by
  let m₀ := endpointJetModulus 0 n
  let m₁ := endpointJetModulus 1 n
  obtain ⟨c₀,c₁,hc⟩ := endpointJetModulus_coprime n
  obtain ⟨v₀,u₀,hu₀⟩ := endpointJetModulus_denom_coprime 0 n b₀ h₀
  obtain ⟨v₁,u₁,hu₁⟩ := endpointJetModulus_denom_coprime 1 n b₁ h₁
  let p₀ := a₀*u₀
  let p₁ := a₁*u₁
  let p := c₁*m₁*p₀+c₀*m₀*p₁
  refine ⟨p,a₀*v₀+c₀*b₀*(p₀-p₁),a₁*v₁+c₁*b₁*(p₁-p₀),?_⟩
  change c₀*m₀+c₁*m₁=1 at hc
  change v₀*m₀+u₀*b₀=1 at hu₀
  change v₁*m₁+u₁*b₁=1 at hu₁
  have HP₀ : p = p₀+c₀*m₀*(p₁-p₀) := by
    dsimp [p]
    linear_combination hc*p₀
  have HP₁ : p = p₁+c₁*m₁*(p₀-p₁) := by
    dsimp [p]
    linear_combination hc*p₁
  constructor
  · change a₀-b₀*p=m₀*(a₀*v₀+c₀*b₀*(p₀-p₁))
    rw [HP₀]
    dsimp [p₀]
    linear_combination -hu₀*a₀
  · change a₁-b₁*p=m₁*(a₁*v₁+c₁*b₁*(p₁-p₀))
    rw [HP₁]
    dsimp [p₁]
    linear_combination -hu₁*a₁

#print axioms Vienna46.two_point_rational_hermite
end Vienna46

