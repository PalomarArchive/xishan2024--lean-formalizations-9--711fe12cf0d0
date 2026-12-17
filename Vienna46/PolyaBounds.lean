module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
namespace Vienna46
open scoped BigOperators

theorem polya_normalized_descFactorial (t : ℝ) (ht : 0<t) (m : ℕ) (hm : (m : ℝ) ≤ t) (k : ℕ) :
    let v := ((m : ℝ)/t)^k
    let u := (m.descFactorial k : ℝ)/t^k
    0≤u ∧ u≤v ∧ v≤1 ∧ v-u≤(k : ℝ)^2/t := by
  induction k with
  | zero => simp
  | succ k IH =>
    let v := ((m : ℝ)/t)^k
    let u := (m.descFactorial k : ℝ)/t^k
    let r := (m : ℝ)/t
    let s := ((m-k : ℕ) : ℝ)/t
    obtain ⟨hu,huv,hv,herr⟩ := IH
    change 0≤u at hu
    change u≤v at huv
    change v≤1 at hv
    change v-u≤(k : ℝ)^2/t at herr
    have hs : 0≤s := by positivity
    have hr : 0≤r := by positivity
    have hsle : s≤r := div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) ht.le
    have hrle : r≤1 := (div_le_one ht).mpr hm
    have hs' : r-s≤(k : ℝ)/t := by
      dsimp [r,s]
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ ht.le
      have H : m ≤ (m-k)+k := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast (Nat.add_comm (m-k) k ▸ H))
    have H : (m.descFactorial (k+1) : ℝ)/t^(k+1)=u*s := by
      rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
      dsimp [u,s]
      ring
    rw [H,pow_succ]
    change 0≤u*s ∧ u*s≤v*r ∧ v*r≤1 ∧ v*r-u*s≤((k+1 : ℕ) : ℝ)^2/t
    refine ⟨mul_nonneg hu hs, mul_le_mul huv hsle hs (hu.trans huv),
      (mul_le_of_le_one_right (hu.trans huv) hrle).trans hv, ?_⟩
    have H₁ : (v-u)*r≤(k : ℝ)^2/t := (mul_le_of_le_one_right (sub_nonneg.mpr huv) hrle).trans herr
    have H₂ : u*(r-s)≤(k : ℝ)/t := (mul_le_of_le_one_left (sub_nonneg.mpr hsle) (huv.trans hv)).trans hs'
    calc
      v*r-u*s = (v-u)*r + u*(r-s) := by ring
      _ ≤ (k : ℝ)^2/t + (k : ℝ)/t := add_le_add H₁ H₂
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ ht.le
        push_cast
        nlinarith

theorem polya_product_difference {I : Type*} (s : Finset I) (u v e : I → ℝ)
    (hu : ∀ i ∈ s, 0≤u i) (hUV : ∀ i ∈ s,u i≤v i) (hv : ∀ i ∈ s,v i≤1)
    (he : ∀ i ∈ s, v i-u i≤e i) :
    0≤∏ i ∈ s,u i ∧ (∏ i ∈ s,u i)≤(∏ i ∈ s,v i) ∧ (∏ i ∈ s,v i)≤1 ∧
      (∏ i ∈ s,v i)-(∏ i ∈ s,u i)≤∑ i ∈ s,e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi IH =>
    have hs : s ⊆ insert i s := Finset.subset_insert ..
    obtain ⟨hU,hUV',hV,hE⟩ := IH (fun j hj=>hu j (hs hj)) (fun j hj=>hUV j (hs hj))
      (fun j hj=>hv j (hs hj)) (fun j hj=>he j (hs hj))
    have hu₀ := hu i (Finset.mem_insert_self i s)
    have hUV₀ := hUV i (Finset.mem_insert_self i s)
    have hv₀ := hv i (Finset.mem_insert_self i s)
    have hE₀ := he i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    refine ⟨mul_nonneg hu₀ hU,mul_le_mul hUV₀ hUV' hU (hu₀.trans hUV₀),
      (mul_le_of_le_one_left (hU.trans hUV') hv₀).trans hV,?_⟩
    have Ha := (mul_le_of_le_one_right (sub_nonneg.mpr hUV₀) hV).trans hE₀
    have Hb := (mul_le_of_le_one_left (sub_nonneg.mpr hUV') (hUV₀.trans hv₀)).trans hE
    calc
      _ = (v i-u i)*(∏ j ∈ s,v j)+u i*((∏ j ∈ s,v j)-(∏ j ∈ s,u j)) := by ring
      _ ≤ _ := add_le_add Ha Hb

#print axioms polya_normalized_descFactorial
#print axioms polya_product_difference
end Vienna46
