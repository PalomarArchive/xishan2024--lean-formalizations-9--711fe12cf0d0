module
public import Vienna46.NewtonToricExposure

@[expose] public section
namespace Vienna46
open scoped BigOperators
def endpointHomog {n : ℕ} (a : Fin n → ℤ) : Fin (n+1) → ℤ := Fin.cons 1 a
def EndpointToricRelations {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) (p q : I → ℕ) : Prop :=
  ∀ d : Fin (n+1),
    ∑ i, (p i : ℤ) * endpointHomog (a i) d =
    ∑ i, (q i : ℤ) * endpointHomog (a i) d

def EndpointToricZero {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) (y : I → ℝ) : Prop :=
  ∀ p q : I → ℕ, EndpointToricRelations a p q → ∏ i, (y i)^(p i) = ∏ i, (y i)^(q i)

def EndpointFacePositive {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) (c : I → ℝ) : Prop :=
  ∀ L : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ,
    (∀ i, 0 ≤ L (fun d => endpointHomog (a i) d)) →
    (∃ i, L (fun d => endpointHomog (a i) d) = 0) →
    ∀ x : Fin n → ℝ, (∀ j, 0<x j) →
      0 < ∑ i ∈ Finset.univ.filter (fun i => L (fun d => endpointHomog (a i) d)=0),
        c i * ∏ j, x j ^ (a i j)

theorem endpoint_restrict_toric {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) (y : I → ℝ) (h : EndpointToricZero a y) (S : Finset I) :
    EndpointToricZero (fun i : S => a i) (fun i => y i) := by
  classical
  intro p q H
  let f (r : S → ℕ) (i : I) : ℕ := if hs : i ∈ S then r ⟨i,hs⟩ else 0
  have hf₁ (r : S → ℕ) (d : Fin (n+1)) :
      ∑ i, (f r i : ℤ) * endpointHomog (a i) d =
      ∑ i : S, (r i : ℤ) * endpointHomog (a i) d := by
    have H : ∑ i ∈ S, (f r i : ℤ) * endpointHomog (a i) d =
        ∑ i, (f r i : ℤ) * endpointHomog (a i) d :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [f,hi])
    rw [← H,Finset.sum_subtype S (fun i => Iff.rfl)]
    exact Finset.sum_congr rfl (fun i _ => by simp [f,i.property])
  have hf₂ (r : S → ℕ) : ∏ i, (y i)^(f r i) = ∏ i : S, (y i)^(r i) := by
    have H : ∏ i ∈ S, (y i)^(f r i) = ∏ i, (y i)^(f r i) :=
      Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by simp [f,hi])
    rw [← H,Finset.prod_subtype S (fun i => Iff.rfl)]
    exact Finset.prod_congr rfl (fun i _ => by simp [f,i.property])
  have hf : EndpointToricRelations a (f p) (f q) := fun d =>
    (hf₁ p d).trans ((H d).trans (hf₁ q d).symm)
  exact (hf₂ p).symm.trans ((h _ _ hf).trans (hf₂ q))

theorem endpoint_face_positive_on_toric_zero {I : Type*} [Fintype I] {n : ℕ}
    (a : I → Fin n → ℤ) (c y : I → ℝ) (hface : EndpointFacePositive a c)
    (hy : ∀ i, 0≤y i) (hyw : ∑ i, y i=1) (hz : EndpointToricZero a y) :
    0 < ∑ i, c i*y i := by
  classical
  let S := Finset.univ.filter (fun i => y i ≠ 0)
  have hS (i : S) : 0<y i := lt_of_le_of_ne (hy i) (Finset.mem_filter.mp i.property).2.symm
  obtain ⟨L,hL,hL'⟩ := endpoint_toric_support_exposed (fun i => endpointHomog (a i)) y hz
  have hex : ∃ i, y i ≠ 0 := by
    by_contra! h
    simp [h] at hyw
  obtain ⟨i,hi⟩ := hex
  have hn (i : I) : 0 ≤ L (fun d => endpointHomog (a i) d) := by
    by_cases h : y i=0
    · exact (hL' i h).le
    · exact (hL i h).ge
  have Heq :
      Finset.univ.filter (fun i => L (fun d => endpointHomog (a i) d)=0) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ,true_and,S]
    exact ⟨fun h hi => (hL' i hi).ne' h, hL i⟩
  obtain ⟨b,hb,x,hx,Hx⟩ := endpoint_binomial_positive_toric_chart
    (fun i : S => endpointHomog (a i)) (fun i => by simp [endpointHomog]) (fun i : S => y i) hS
    (endpoint_restrict_toric a y hz S)
  have hF := hface L hn ⟨i,hL i hi⟩ x hx
  rw [Heq, Finset.sum_subtype S (fun i => Iff.rfl)] at hF
  have H₁ : ∑ i : S, c i*y i = ∑ i, c i*y i := by
    rw [← Finset.sum_subtype S (fun i => Iff.rfl) (fun i => c i*y i)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hn => by
      have H : y i=0 := by simpa [S] using hn
      simp [H])
  rw [← H₁]
  calc
    0 < b * ∑ i : S, c i * ∏ j, x j ^ a i j := mul_pos hb hF
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Hx i]
      simp only [endpointHomog,Fin.cons_succ]
      ring
#print axioms endpoint_face_positive_on_toric_zero
end Vienna46
