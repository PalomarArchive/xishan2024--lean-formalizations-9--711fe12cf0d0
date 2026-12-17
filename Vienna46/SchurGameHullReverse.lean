module
public import Vienna46.SchurGameGramWiring
public import Vienna46.SchurGameGeneratorDensity
public import Vienna46.SchurProjectionEncoding
@[expose] public section
namespace Vienna46
open scoped Matrix BigOperators Matrix.Norms.Frobenius
open Filter Topology
set_option linter.style.haveILetI false
variable {X A I : Type} [Fintype X] [Fintype A] [Fintype I] [DecidableEq I]

noncomputable def schurGameEncodedCoeff (o i : I) : I → ℂ :=
  (2:ℂ)⁻¹ • (Pi.single o 1 - Pi.single i 1)

noncomputable def schurGamePhaseCoeff (o i j : I) : I → ℂ :=
  (((Real.sqrt 2 : ℝ):ℂ)⁻¹) • (Pi.single o 1 + Complex.I • Pi.single i 1) - Pi.single j 1

noncomputable def schurGameSumCoeff (o : I) (u : X → A → I) (x : X) : I → ℂ :=
  (∑ a,schurGameEncodedCoeff o (u x a)) - Pi.single o 1

noncomputable def schurGameGramScore (o : I) (u : X → A → I)
    (w : (X×A)×(X×A) → ℝ) (F : I×I → ℂ) : ℝ :=
  ∑ e, w e * (schurGameGramPair F
    (schurGameEncodedCoeff o (u e.1.1 e.1.2)) (schurGameEncodedCoeff o (u e.2.1 e.2.2))).re

theorem schurGameGramScore_continuous (o : I) (u : X → A → I) (w : (X×A)×(X×A) → ℝ) :
    Continuous (schurGameGramScore o u w) := by
  unfold schurGameGramScore
  apply continuous_finsetSum _ (fun e _ => continuous_const.mul
    (Complex.continuous_re.comp (schurGameGramPair_continuous _ _)))

section
variable {D : Type} [Fintype D] [DecidableEq D]

private noncomputable def schurGameSynthesis (U : I → Matrix D D ℂ) :
    (I → ℂ) →ₗ[ℂ] Matrix D D ℂ where
  toFun c := ∑ i, c i • U i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c d := by simp [mul_smul, Finset.smul_sum]

omit [Fintype D] [DecidableEq D] in
@[simp] private theorem schurGameSynthesis_single (U : I → Matrix D D ℂ) (i : I) :
    schurGameSynthesis U (Pi.single i 1) = U i := by
  unfold schurGameSynthesis
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem synth_encoded (U : I → Matrix D D ℂ) (o i : I) :
    schurGameSynthesis U (schurGameEncodedCoeff o i) = (2:ℂ)⁻¹ • (U o-U i) := by
  simp [schurGameEncodedCoeff]

private theorem synth_phase (U : I → Matrix D D ℂ) (o i j : I) :
    schurGameSynthesis U (schurGamePhaseCoeff o i j) =
      (((Real.sqrt 2 : ℝ):ℂ)⁻¹) • (U o+Complex.I • U i)-U j := by
  simp [schurGamePhaseCoeff]

omit [Fintype X] in
private theorem synth_sum (U : I → Matrix D D ℂ) (o : I) (u : X → A → I) (x : X) :
    schurGameSynthesis U (schurGameSumCoeff o u x) =
      (∑ a, (2:ℂ)⁻¹ • (U o-U (u x a)))-U o := by
  simp [schurGameSumCoeff, map_sum, synth_encoded]

theorem schurGameGramScore_eq_matrix (o : I) (u : X → A → I) (w : (X×A)×(X×A) → ℝ)
    (U : I → Matrix D D ℂ) :
    schurGameGramScore o u w (fun ij => schurBlockCorrelation (U ij.1) (U ij.2)) =
      schurGameTraceScore w (fun e => (2:ℂ)⁻¹ • (U o-U (u e.1 e.2))) := by
  unfold schurGameGramScore schurGameTraceScore
  apply Finset.sum_congr rfl
  intro e _
  rw [schurGameGramPair_trace]
  change _ * (((schurGameSynthesis U _)ᴴ * schurGameSynthesis U _).trace /
    (Fintype.card D : ℂ)).re = _
  rw [synth_encoded,synth_encoded,← Complex.ofReal_natCast,Complex.div_ofReal_re]
  ring
end
theorem schurGame_hull_rounding_near_score [DecidableEq A]
    (a : A) (o : I) (u v : X → A → I) (w : (X×A)×(X×A) → ℝ)
    (F : I×I → ℂ) (hF : F ∈ schurCorrelationHull I)
    (hphase : ∀ x i, (schurGameGramPair F (schurGamePhaseCoeff o (u x i) (v x i))
      (schurGamePhaseCoeff o (u x i) (v x i))).re=0)
    (hsum : ∀ x, (schurGameGramPair F (schurGameSumCoeff o u x) (schurGameSumCoeff o u x)).re=0)
    (r τ : ℝ) (hr : 0 < r) (hτ : 0 < τ) :
    ∃ (d : ℕ) (Q : X → A → Matrix (Fin d) (Fin d) ℂ), 0 < d ∧
      (∀ x i, (Q x i)ᴴ=Q x i ∧ Q x i*Q x i=Q x i) ∧
      (∀ x i j, i ≠ j → Q x i*Q x j=0) ∧
      (∀ x, (∑ i,Q x i)=1) ∧
      schurGameGramScore o u w F - τ -
        2*schurGameNormalizedRoundingError A a r r * (∑ e, |w e|) <
        schurGameTraceScore w (fun e => Q e.1 e.2) := by
  classical
  have hfq : ∃ᶠ H in 𝓝 F, H ∈ schurTracialGenerators I :=
    mem_closure_iff_frequently.mp ((schurGame_closed_generators_eq_hull (I := I)).symm ▸ hF)
  have hnear (c : I → ℂ) (hc : (schurGameGramPair F c c).re=0) :
      ∀ᶠ H in 𝓝 F, (schurGameGramPair H c c).re < r^2 := by
    have hh := (Complex.continuous_re.comp (schurGameGramPair_continuous c c)).continuousAt (x := F)
    exact hh.eventually_lt continuousAt_const (by simpa [hc] using sq_pos_of_pos hr)
  have hpE := Filter.eventually_all.mpr (fun x => Filter.eventually_all.mpr
    (fun i => hnear _ (hphase x i)))
  have hsE := Filter.eventually_all.mpr (fun x => hnear _ (hsum x))
  have hscore : ∀ᶠ H in 𝓝 F, schurGameGramScore o u w F-τ < schurGameGramScore o u w H :=
    continuousAt_const.eventually_lt (schurGameGramScore_continuous o u w).continuousAt
      (by exact sub_lt_self _ hτ)
  obtain ⟨H,hH,hpH,hsH,hscoreH⟩ := (hfq.and_eventually (hpE.and (hsE.and hscore))).exists
  obtain ⟨d,hd,U,hu,hG⟩ := hH
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let W : I → Matrix (Fin d) (Fin d) ℂ := fun i => (U o)ᴴ*U i
  obtain ⟨hWo,hWu,hWg⟩ := schurGame_gauge_unitary U hu o
  have hH' : H = (fun ij => schurBlockCorrelation (W ij.1) (W ij.2)) := by
    funext ij
    exact (hG ij).trans (hWg ij.1 ij.2).symm
  have hscaled (c : I → ℂ) (hc : (schurGameGramPair H c c).re < r^2) :
      ‖schurGameSynthesis W c‖ ≤ ‖(1:Matrix (Fin d) (Fin d) ℂ)‖*r := by
    rw [hH',schurGameGramPair_residual_sq] at hc
    have hc' := (div_lt_iff₀ (by simpa using (show (0:ℝ)<d by exact_mod_cast hd))).mp hc
    change ‖schurGameSynthesis W c‖^2 < _ at hc'
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,schurGame_frobenius_one_sq,mul_comm]
    exact hc'.le
  have hphaseW x i := hscaled _ (hpH x i)
  have hsumW x := hscaled _ (hsH x)
  simp only [synth_phase,show W o=1 from hWo] at hphaseW
  simp only [synth_sum,show W o=1 from hWo] at hsumW
  obtain ⟨Q,hQ,horth,hunit,hscoreQ⟩ := schurGame_reverse_round_score a
    (fun x i => W (u x i)) (fun x i => W (v x i))
    (fun x i => hWu _) (fun x i => hWu _) r r hphaseW hsumW w
  rw [hH',schurGameGramScore_eq_matrix,show W o=1 from hWo] at hscoreH
  exact ⟨d,Q,hd,hQ,horth,hunit,by linarith [(abs_le.mp hscoreQ).2]⟩
theorem schurGame_hull_reverse_finite_strategy [DecidableEq A]
    (a : A) (o : I) (u v : X → A → I) (w : (X×A)×(X×A) → ℝ)
    (F : I×I → ℂ) (hF : F ∈ schurCorrelationHull I)
    (hphase : ∀ x i, (schurGameGramPair F (schurGamePhaseCoeff o (u x i) (v x i))
      (schurGamePhaseCoeff o (u x i) (v x i))).re=0)
    (hsum : ∀ x, (schurGameGramPair F (schurGameSumCoeff o u x) (schurGameSumCoeff o u x)).re=0)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ (d : ℕ) (Q : X → A → Matrix (Fin d) (Fin d) ℂ), 0 < d ∧
      (∀ x i, (Q x i)ᴴ=Q x i ∧ Q x i*Q x i=Q x i) ∧
      (∀ x i j, i ≠ j → Q x i*Q x j=0) ∧
      (∀ x, (∑ i,Q x i)=1) ∧
      schurGameGramScore o u w F - τ < schurGameTraceScore w (fun e => Q e.1 e.2) := by
  let K : ℝ → ℝ := fun r => 2*schurGameNormalizedRoundingError A a r r * (∑ e, |w e|)
  have hc : Continuous K := by dsimp [K,schurGameNormalizedRoundingError]; fun_prop
  have hK : K 0=0 := by simp [K,schurGameNormalizedRoundingError]
  have hsmall : ∀ᶠ r in 𝓝 (0:ℝ), K r < τ/2 :=
    hc.continuousAt.eventually_lt continuousAt_const (by rw [hK]; positivity)
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp hsmall
  have hr : 0 < s/2 := by positivity
  have he := hs' (y := s/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; linarith)
  obtain ⟨d,Q,hd,hQ,horth,hunit,hscore⟩ := schurGame_hull_rounding_near_score a o u v w F
    hF hphase hsum (s/2) (τ/2) hr (by positivity)
  refine ⟨d,Q,hd,hQ,horth,hunit,?_⟩
  change K (s/2) < τ/2 at he
  change schurGameGramScore o u w F - τ/2 - K (s/2) < _ at hscore
  linarith
abbrev SchurSynchronousLabels (X A : Type) := Unit ⊕ ((X×A) ⊕ (X×A))

def schurSyncOrigin (X A : Type) : SchurSynchronousLabels X A := Sum.inl ()
def schurSyncU {X A : Type} (x : X) (a : A) : SchurSynchronousLabels X A :=
  Sum.inr (Sum.inl (x,a))
def schurSyncV {X A : Type} (x : X) (a : A) : SchurSynchronousLabels X A :=
  Sum.inr (Sum.inr (x,a))

theorem schurGame_finite_strategy_forward {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    [DecidableEq X] [DecidableEq A]
    (Q : X → A → Matrix D D ℂ)
    (hQ : ∀ x i, (Q x i)ᴴ=Q x i ∧ Q x i*Q x i=Q x i)
    (hs : ∀ x, ∑ i,Q x i=1)
    (w : (X×A)×(X×A) → ℝ) :
    ∃ F : SchurSynchronousLabels X A × SchurSynchronousLabels X A → ℂ,
      F ∈ schurCorrelationHull (SchurSynchronousLabels X A) ∧
      (∀ x i, (schurGameGramPair F
        (schurGamePhaseCoeff (schurSyncOrigin X A) (schurSyncU x i) (schurSyncV x i))
        (schurGamePhaseCoeff (schurSyncOrigin X A) (schurSyncU x i) (schurSyncV x i))).re=0) ∧
      (∀ x, (schurGameGramPair F (schurGameSumCoeff (schurSyncOrigin X A) schurSyncU x)
        (schurGameSumCoeff (schurSyncOrigin X A) schurSyncU x)).re=0) ∧
      schurGameGramScore (schurSyncOrigin X A) schurSyncU w F =
        schurGameTraceScore w (fun e => Q e.1 e.2) := by
  classical
  let U (x : X) (i : A) : Matrix D D ℂ := 1-(2:ℂ) • Q x i
  let V (x : X) (i : A) : Matrix D D ℂ :=
    (((Real.sqrt 2 : ℝ):ℂ)⁻¹) • (1+Complex.I • U x i)
  let W : SchurSynchronousLabels X A → Matrix D D ℂ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun e => U e.1 e.2) (fun e => V e.1 e.2))
  have hW₀ : W (schurSyncOrigin X A)=1 := rfl
  have hWu (x : X) (i : A) : W (schurSyncU x i)=U x i := rfl
  have hWv (x : X) (i : A) : W (schurSyncV x i)=V x i := rfl
  have hL (x : X) (i : A) : (U x i)ᴴ*U x i=1 ∧ (V x i)ᴴ*V x i=1 ∧
      (2:ℂ)⁻¹ • (1-U x i)=Q x i :=
    schur_projection_unitary_labels (Q x i) (hQ x i).1 (hQ x i).2
  have hW (i : SchurSynchronousLabels X A) : (W i)ᴴ*W i=1 := by
    rcases i with (_|⟨x,i⟩|⟨x,i⟩)
    · change (1:Matrix D D ℂ)ᴴ*1=1
      simp
    · exact (hL x i).1
    · exact (hL x i).2.1
  let F : SchurSynchronousLabels X A × SchurSynchronousLabels X A → ℂ :=
    fun ij => schurBlockCorrelation (W ij.1) (W ij.2)
  refine ⟨F, subset_closure (subset_convexHull ℝ _ (schurGame_generator_any_index W hW)),?_,?_,?_⟩
  · intro x i
    change (schurGameGramPair (fun ij => schurBlockCorrelation (W ij.1) (W ij.2)) _ _).re=0
    rw [schurGameGramPair_residual_sq]
    change ‖schurGameSynthesis W _‖^2 / _=0
    rw [synth_phase,hW₀,hWu,hWv]
    simp [V]
  · intro x
    change (schurGameGramPair (fun ij => schurBlockCorrelation (W ij.1) (W ij.2)) _ _).re=0
    rw [schurGameGramPair_residual_sq]
    change ‖schurGameSynthesis W _‖^2 / _=0
    rw [synth_sum,hW₀]
    simp only [hWu,(fun i => (hL x i).2.2),hs,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div]
  · rw [show F = _ by rfl,schurGameGramScore_eq_matrix]
    congr 1
    funext e
    rw [hW₀,hWu,(hL e.1 e.2).2.2]
end Vienna46
