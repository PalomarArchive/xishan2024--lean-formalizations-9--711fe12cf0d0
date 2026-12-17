module
public import MIPRE.HaltingGameValue
public import Vienna46.SchurHaltingEndpoint
public import Vienna46.SchurGameProjectionOverlap
public import Mathlib.Tactic

@[expose] public section
namespace Vienna46
open HaltingGameValue
open scoped BigOperators Matrix MatrixOrder ComplexOrder

def mipreRationalWeight (g : GameData)
    (e : (Fin (g.nX+1) × Fin (g.nA+1)) × (Fin (g.nX+1) × Fin (g.nA+1))) : ℚ :=
  let ((x,a),(y,b)) := e
  (if g.totalWeight = 0 then (if x = 0 ∧ y = 0 then 1 else 0)
    else (g.questionWeight x.val y.val : ℚ) / (g.totalWeight : ℚ)) *
  (if x = y ∧ a ≠ b then 0 else if (x.val,y.val,a.val,b.val) ∈ g.acc then 1 else 0)

abbrev mipreSchurGame (g : GameData) : SchurCodeGame where
  questions := g.nX + 1
  answers := g.nA + 1
  anchor := 0
  weight := mipreRationalWeight g

theorem mipreRationalWeight_cast (g : GameData)
    (x y : Fin (g.nX+1)) (a b : Fin (g.nA+1)) :
    (mipreRationalWeight g ((x,a),(y,b)) : ℝ) =
      g.toGame.μ x y * (if g.toGame.D x y a b then 1 else 0) := by
  unfold mipreRationalWeight GameData.toGame
  simp only [Rat.cast_mul]
  congr 1
  · split_ifs <;> push_cast <;> rfl
  · split_ifs <;> simp_all

section
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
variable {G : SynchronousGame X A}

theorem mipre_strategy_hermitian (S : SyncStrategy G) (x : X) (a : A) :
    (((S.povm x).mats a).val)ᴴ = ((S.povm x).mats a).val := by
  exact (selfAdjoint.star_val_eq (x := (S.povm x).mats a))

theorem mipre_strategy_sum (S : SyncStrategy G) (x : X) :
    ∑ a, ((S.povm x).mats a).val = 1 := by
  have H := congrArg (selfAdjoint (Matrix (Fin S.d) (Fin S.d) ℂ)).subtype (S.povm x).normalized
  rw [map_sum] at H
  exact H

def mipre_makeStrategy (d : ℕ) (hd : 0 < d)
    (Q : X → A → Matrix (Fin d) (Fin d) ℂ)
    (hq : ∀ x a, (Q x a)ᴴ = Q x a ∧ Q x a * Q x a = Q x a)
    (hs : ∀ x, ∑ a, Q x a = 1) : SyncStrategy G where
  d := d
  d_pos := hd
  povm x := {
    mats := fun a => ⟨Q x a, (selfAdjoint.mem_iff).mpr (hq x a).1⟩
    nonneg := fun a => by
      apply Matrix.nonneg_iff_posSemidef.mpr
      have hp := Matrix.posSemidef_conjTranspose_mul_self (Q x a)
      rw [(hq x a).1, (hq x a).2] at hp
      exact hp
    normalized := by
      apply Subtype.ext
      change (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)).subtype (∑ a, _) = _
      rw [map_sum]
      exact hs x }
  projective := fun x a => (hq x a).2

theorem mipre_strategyValue_le_one (S : SyncStrategy G) :
    strategyValue G S ≤ 1 := by
  have hD : (0 : ℝ) < S.d := by exact_mod_cast S.d_pos
  let Q (x : X) (a : A) := ((S.povm x).mats a).val
  have hnon (x y : X) (a b : A) : 0 ≤ (Q x a * Q y b).trace.re :=
    schurGame_overlap_nonneg _ _ (mipre_strategy_hermitian S x a)
      (mipre_strategy_hermitian S y b) (S.projective x a) (S.projective y b)
  have hs (x y : X) : (∑ a, ∑ b, (Q x a * Q y b).trace.re / (S.d : ℝ)) = 1 := by
    simp_rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    dsimp only [Q]
    simp only [mipre_strategy_sum, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
    simp [hD.ne']
  unfold strategyValue
  calc
    _ ≤ ∑ x, ∑ y, G.μ x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum]
      have hib : (∑ a, ∑ b, (if G.D x y a b then 1 else 0) *
          ((Q x a * Q y b).trace.re / (S.d : ℝ))) ≤
          ∑ a, ∑ b, (Q x a * Q y b).trace.re / (S.d : ℝ) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · rw [one_mul]
        · rw [zero_mul]
          exact div_nonneg (hnon x y a b) hD.le
      rw [hs x y] at hib
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hib (G.μ_nonneg x y)
    _ = 1 := G.μ_sum_one

theorem mipre_bddAbove (G : SynchronousGame X A) :
    BddAbove (Set.range (strategyValue G)) :=
  ⟨1, by rintro _ ⟨S,rfl⟩; exact mipre_strategyValue_le_one S⟩
end

theorem mipre_score_eq (g : GameData) (S : SyncStrategy g.toGame) :
    schurGameTraceScore (fun e => ((mipreSchurGame g).weight e : ℝ))
       (fun e => ((S.povm e.1).mats e.2).val) =
      strategyValue g.toGame S := by
  unfold schurGameTraceScore strategyValue
  simp only [Fintype.sum_prod_type, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [mipre_strategy_hermitian S x a]
  rw [mipreRationalWeight_cast]
  ring

theorem mipre_haltingCase (g : GameData) (h : gameValue g.toGame = 1) :
    (mipreSchurGame g).HaltingCase := by
  have hex : ∃ S : SyncStrategy g.toGame, (3/4 : ℝ) < strategyValue g.toGame S := by
    by_contra! hn
    have hle : gameValue g.toGame ≤ (3/4 : ℝ) := by
      unfold gameValue
      exact Real.iSup_le (fun S => hn S) (by norm_num)
    rw [h] at hle
    norm_num at hle
  obtain ⟨S,hS⟩ := hex
  refine ⟨S.d,S.d_pos,fun x a => ((S.povm x).mats a).val,
    fun x a => ⟨mipre_strategy_hermitian S x a, S.projective x a⟩,
    mipre_strategy_sum S,?_⟩
  rw [mipre_score_eq g S]
  exact hS.le

theorem mipre_nonhaltingCase (g : GameData) (h : gameValue g.toGame ≤ 1/2) :
    (mipreSchurGame g).NonhaltingCase := by
  intro d hd Q hq _ hs
  let S : SyncStrategy g.toGame := mipre_makeStrategy d hd Q hq hs
  change schurGameTraceScore (fun e => ((mipreSchurGame g).weight e : ℝ))
    (fun e => ((S.povm e.1).mats e.2).val) ≤ _
  rw [mipre_score_eq g S]
  have hv : strategyValue g.toGame S ≤ gameValue g.toGame := le_ciSup (mipre_bddAbove _) S
  exact hv.trans (h.trans (by norm_num))

theorem mipre_schur_effective_gap_of (reduction : HaltingReducesToGameValue) :
    ∃ code : Nat.Partrec.Code → GameData, Computable code ∧
      (∀ c, (c.eval 0).Dom → (mipreSchurGame (code c)).HaltingCase) ∧
      (∀ c, ¬ (c.eval 0).Dom → (mipreSchurGame (code c)).NonhaltingCase) := by
  obtain ⟨code, hcode, hcases⟩ := reduction
  exact ⟨code,hcode,fun c hc => mipre_haltingCase _ ((hcases c).1 hc),
    fun c hc => mipre_nonhaltingCase _ ((hcases c).2 hc)⟩
end Vienna46
