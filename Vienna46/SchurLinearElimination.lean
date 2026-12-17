module
public import Vienna46.SchurOraclePhysicalEndpoint

@[expose] public section
namespace Vienna46
open scoped BigOperators

/-- A finite non-strict system has one affine row per constraint,
representing b + a·x ≥ 0. -/
structure SchurLinRow (K : Type) (n : ℕ) where
  constant : K
  coeff : Fin n → K

namespace SchurLinRow

def value (r : SchurLinRow ℝ n) (x : Fin n → ℝ) : ℝ :=
  r.constant + ∑ i, r.coeff i * x i

def tail (r : SchurLinRow K (n+1)) : SchurLinRow K n :=
  ⟨r.constant, fun i => r.coeff i.succ⟩

def scale [Mul K] (a : K) (r : SchurLinRow K n) : SchurLinRow K n :=
  ⟨a * r.constant, fun i => a * r.coeff i⟩

def sub [Sub K] (p q : SchurLinRow K n) : SchurLinRow K n :=
  ⟨p.constant - q.constant, fun i => p.coeff i - q.coeff i⟩

def cross [Mul K] [Sub K] (p q : SchurLinRow K (n+1)) : SchurLinRow K n :=
  sub (scale (p.coeff 0) q.tail) (scale (q.coeff 0) p.tail)

theorem scale_value (a : ℝ) (r : SchurLinRow ℝ n) (x : Fin n → ℝ) :
    (r.scale a).value x = a * r.value x := by
  simp only [scale,value,mul_add]
  rw [Finset.mul_sum]
  simp_rw [mul_assoc]

theorem sub_value (p q : SchurLinRow ℝ n) (x : Fin n → ℝ) :
    (p.sub q).value x = p.value x - q.value x := by
  simp only [sub,value,sub_mul,Finset.sum_sub_distrib]
  ring

theorem cross_value (p q : SchurLinRow ℝ (n+1)) (y : Fin n → ℝ) :
    (p.cross q).value y = p.coeff 0 * q.tail.value y - q.coeff 0 * p.tail.value y := by
  simp only [cross,sub_value,scale_value]

theorem value_cons (r : SchurLinRow ℝ (n+1)) (t : ℝ) (y : Fin n → ℝ) :
    r.value (Fin.cons t y) = r.coeff 0 * t + r.tail.value y := by
  simp only [value,tail,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

def Satisfies (S : List (SchurLinRow ℝ n)) (x : Fin n → ℝ) : Prop :=
  ∀ r ∈ S, 0 ≤ r.value x

def elim [LinearOrder K] [Zero K] [Mul K] [Sub K]
    (S : List (SchurLinRow K (n+1))) : List (SchurLinRow K n) :=
  (S.filter (fun r => decide (r.coeff 0 = 0))).map tail ++
    (S.filter (fun r => decide (0 < r.coeff 0))).flatMap fun p =>
      (S.filter (fun r => decide (r.coeff 0 < 0))).map (cross p)

private theorem finite_interval {l u : Set ℝ} (lf : l.Finite) (uf : u.Finite)
    (h : ∀ x ∈ l, ∀ y ∈ u, x ≤ y) :
    ∃ t : ℝ, (∀ x ∈ l, x ≤ t) ∧ (∀ y ∈ u, t ≤ y) := by
  by_cases hL : l.Nonempty
  · refine ⟨sSup l, fun _ hx => le_csSup lf.bddAbove hx, ?_⟩
    intro y hy
    exact csSup_le hL (fun x hx => h x hx y hy)
  · obtain ⟨t,ht⟩ := uf.bddBelow
    exact ⟨t, fun x hx => (hL ⟨x,hx⟩).elim,ht⟩

theorem elim_sound (S : List (SchurLinRow ℝ (n+1))) (y : Fin n → ℝ) :
    Satisfies (elim S) y ↔ ∃ t, Satisfies S (Fin.cons t y) := by
  classical
  constructor
  · intro h
    let l := (↑(S.toFinset.filter fun r => 0 < r.coeff 0) : Set (SchurLinRow ℝ (n+1)))
    let u := (↑(S.toFinset.filter fun r => r.coeff 0 < 0) : Set (SchurLinRow ℝ (n+1)))
    let b (r : SchurLinRow ℝ (n+1)) := -r.tail.value y / r.coeff 0
    have hl : ∀ p, p ∈ l ↔ p ∈ S ∧ 0 < p.coeff 0 := by
      intro p; simp [l]
    have hu : ∀ p, p ∈ u ↔ p ∈ S ∧ p.coeff 0 < 0 := by
      intro p; simp [u]
    have hpair : ∀ p ∈ l, ∀ q ∈ u, b p ≤ b q := by
      intro p hp q hq
      obtain ⟨hp,hpos⟩ := (hl p).mp hp
      obtain ⟨hq,hneg⟩ := (hu q).mp hq
      have hh := h (p.cross q) (by simp only [elim,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]; exact Or.inr ⟨p,⟨hp,hpos⟩,q,⟨hq,hneg⟩,rfl⟩)
      rw [cross_value] at hh
      dsimp [b]
      rw [div_le_iff₀' hpos, ← mul_div_assoc, le_div_iff_of_neg hneg]
      nlinarith
    have hordered : ∀ x ∈ b '' l, ∀ z ∈ b '' u, x ≤ z := by
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      exact hpair p hp q hq
    obtain ⟨t,hlo,hupp⟩ := finite_interval
      (Finset.finite_toSet _ |>.image b) (Finset.finite_toSet _ |>.image b) hordered
    refine ⟨t,?_⟩
    intro r hr
    rw [value_cons]
    rcases lt_trichotomy (r.coeff 0) 0 with hn | hz | hp
    · have hh := hupp (b r) ⟨r,(hu r).mpr ⟨hr,hn⟩,rfl⟩
      dsimp [b] at hh
      rw [le_div_iff_of_neg hn] at hh
      nlinarith
    · have hh := h r.tail (by simp only [elim,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq]; exact Or.inl ⟨r,⟨hr,hz⟩,rfl⟩)
      simpa [hz] using hh
    · have hh := hlo (b r) ⟨r,(hl r).mpr ⟨hr,hp⟩,rfl⟩
      dsimp [b] at hh
      rw [div_le_iff₀' hp] at hh
      nlinarith
  · rintro ⟨t,h⟩ r hr
    simp only [elim,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,
      List.mem_flatMap] at hr
    rcases hr with ⟨q,⟨hq,hz⟩,rfl⟩ | ⟨p,⟨hp,hpos⟩,q,⟨hq,hneg⟩,rfl⟩
    · simpa [value_cons,hz] using h q hq
    · have hp' := h p hp
      have hq' := h q hq
      rw [value_cons] at hp' hq'
      rw [cross_value]
      nlinarith [mul_nonneg hpos.le hq', mul_nonpos_of_nonpos_of_nonneg hneg.le hp']

/-- Fourier–Motzkin elimination as an executable finite Boolean test. -/
def feasible [LinearOrder K] [Zero K] [Mul K] [Sub K] :
    (n : ℕ) → List (SchurLinRow K n) → Bool
  | 0, S => S.all (fun r => decide (0 ≤ r.constant))
  | n+1, S => feasible n (elim S)

theorem feasible_real_iff (n : ℕ) (S : List (SchurLinRow ℝ n)) :
    feasible n S = true ↔ ∃ x, Satisfies S x := by
  induction n with
  | zero =>
    simp only [feasible,List.all_eq_true,decide_eq_true_eq,Satisfies]
    simp [value]
  | succ n ih =>
    rw [feasible,ih]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨t,ht⟩ := (elim_sound S y).mp hy
      exact ⟨_,ht⟩
    · rintro ⟨x,hx⟩
      exact ⟨fun i => x i.succ,(elim_sound S _).mpr ⟨x 0,by
        have he : Fin.cons (x 0) (fun i => x i.succ) = x := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rwa [he]⟩⟩

#print axioms Vienna46.SchurLinRow.feasible_real_iff
end SchurLinRow
end Vienna46
