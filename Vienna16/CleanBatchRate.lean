module
public import Vienna16.WireRelabel
public import Vienna16.RateTransport
@[expose] public section
namespace Vienna16
open Filter Topology

theorem exists_cast_circuit_run {a b : ℕ} (h : a = b) (c : Circuit a) (v w : State a)
    (hr : run c v = w) :
    ∃ d : Circuit b, run d (castState h v) = castState h w ∧ circuitCost d = circuitCost c := by
  subst b
  exact ⟨c,hr,rfl⟩

@[simp] theorem castState_zeroKet {a b : ℕ} (h : a = b) :
    castState h (zeroKet a) = zeroKet b := by subst b; rfl

def swapLastTwo (a b d : ℕ) : Fin (a+(b+d)) ≃ Fin (a+(d+b)) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans <|
      (Equiv.sumComm _ _).trans finSumFinEquiv)).trans finSumFinEquiv

theorem relabel_swapLastTwo {a b d : ℕ} (x : State a) (y : State b) (z : State d) :
    relabelState (swapLastTwo a b d) (tensor x (tensor y z)) = tensor x (tensor z y) := by
  funext q
  simp only [relabelState, tensor, splitBits, Equiv.coe_fn_mk, Function.comp_apply]
  have hA (i : Fin a) : swapLastTwo a b d (Fin.castAdd (b+d) i) = Fin.castAdd (d+b) i := by
    simp [swapLastTwo]
  have hB (i : Fin b) : swapLastTwo a b d (Fin.natAdd a (Fin.castAdd d i)) =
      Fin.natAdd a (Fin.natAdd d i) := by
    simp [swapLastTwo]
  have hD (i : Fin d) : swapLastTwo a b d (Fin.natAdd a (Fin.natAdd b i)) =
      Fin.natAdd a (Fin.castAdd b i) := by
    simp [swapLastTwo]
  simp only [hA,hB,hD]
  ring

theorem cast_copies_of_count {m a b : ℕ} (v : State m) (h : a = b) :
    castState (congrArg (·*m) h) (copies v a) = copies v b := by subst b; rfl

theorem repeat_clean_batch {m D R : ℕ} {v : State m}
    (c : Circuit (D*m+R))
    (hc : run c (zeroKet (D*m+R)) = tensor (copies v D) (zeroKet R)) (n : ℕ) :
    ∃ d : Circuit ((n*D)*m+R),
      run d (zeroKet ((n*D)*m+R)) = tensor (copies v (n*D)) (zeroKet R) ∧
      circuitCost d = (n:ℝ)*circuitCost c := by
  induction n with
  | zero =>
      refine ⟨[], ?_, by simp [circuitCost]⟩
      have hz (q : ℕ) (hq : q = 0) : copies v q = zeroKet (q*m) := by
        subst q
        exact castState_zeroKet _
      rw [run, hz (0*D) (Nat.zero_mul D),tensor_zeroKet]
  | succ n ih =>
      obtain ⟨d,hd,hcst⟩ := ih
      let A := (n*D)*m
      let B := D*m
      let old : Circuit ((A+R)+B) := leftCircuit d
      have ho : run old (zeroKet ((A+R)+B)) =
          tensor (tensor (copies v (n*D)) (zeroKet R)) (zeroKet B) := by
        change run (leftCircuit d) (zeroKet ((A+R)+B)) = _
        rw [← tensor_zeroKet,run_left_tensor,hd]
      obtain ⟨lifted, hl, hlc⟩ := exists_cast_circuit_run (Nat.add_assoc A R B) old _ _ ho
      rw [castState_zeroKet,tensor_associative_cast] at hl
      let e := swapLastTwo A R B
      let moved := relabelCircuit e lifted
      have hm : run moved (zeroKet (A+(B+R))) =
          tensor (copies v (n*D)) (tensor (zeroKet B) (zeroKet R)) := by
        change run (relabelCircuit e lifted) _ = _
        rw [← relabelState_zero e, run_relabel, hl, relabel_swapLastTwo]
      let combined := moved ++ rightCircuit (m := A) c
      have hcombined : run combined (zeroKet (A+(B+R))) =
          tensor (copies v (n*D)) (tensor (copies v D) (zeroKet R)) := by
        simp only [combined,run_append,hm, tensor_zeroKet,run_right_tensor]
        exact congrArg (tensor (copies v (n*D))) hc
      have hq : circuitCost combined = ((n:ℝ)+1)*circuitCost c := by
        simp only [combined,circuitCost_append,circuitCost_right,moved,relabelCircuit_cost,hlc,old,circuitCost_left,hcst,add_mul,one_mul]
      have hn : A+(B+R) = (((n+1)*D)*m+R) := by dsimp [A,B]; ring
      obtain ⟨result,hr,hrc⟩ := exists_cast_circuit_run hn combined _ _ hcombined
      refine ⟨result,?_ ,?_⟩
      · rw [castState_zeroKet] at hr
        rw [hr, ← tensor_associative_cast, castState_castState]
        have hn' : n*D+D = (n+1)*D := (Nat.succ_mul n D).symm
        rw [← cast_copies_of_count v hn', copies_add_cast,castState_castState,tensor_cast_left]
      · rw [hrc,hq,Nat.cast_succ]

theorem clean_batch_implies_copy_rate {m D R : ℕ} {v : State m} (hv : energy v = 1)
    (hD : 0 < D) (c : Circuit (D*m+R*m))
    (hc : run c (zeroKet (D*m+R*m)) = tensor (copies v D) (zeroKet (R*m))) :
    stateCopyRate v ≤ circuitCost c / D := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  obtain ⟨_,r,hr,_⟩ := reachable_cost_nonempty (copies v R) (by simp [energy_copies,hv])
  let B := circuitCost c
  let C := circuitCost r
  let N (n : ℕ) := n*D+R
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun n => show n ≤ n*D+R by
      have hh := Nat.mul_le_mul_left n (show 1 ≤ D by omega)
      omega) tendsto_id
  have hb (n : ℕ) : prepCost (copies v (N n)) ≤ (n:ℝ)*B+C := by
    obtain ⟨d,hd,hdc⟩ := repeat_clean_batch c hc n
    let f := d ++ rightCircuit (m := (n*D)*m) r
    have hf : sameRay (run f (zeroKet ((n*D)*m+R*m)))
        (tensor (copies v (n*D)) (copies v R)) := by
      simp only [f,run_append,hd,run_right_tensor]
      exact sameRay_tensor ⟨1,complex_norm_one,fun _ => (one_mul _).symm⟩ hr
    rw [copies_add_cast,prepCost_castState]
    exact (prepCost_le f hf).trans_eq (by simp [f,circuitCost_append,hdc,B,C])
  have H : Tendsto (fun n : ℕ => prepCost (copies v (N n)) / (N n:ℝ)) atTop (𝓝 (stateCopyRate v)) :=
    (state_copy_rate_limit v hv).1.comp hN
  have HC : Tendsto (fun n : ℕ => B/(D:ℝ)+C/(N n:ℝ)) atTop (𝓝 (B/(D:ℝ))) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat C).comp hN)
  apply le_of_tendsto_of_tendsto H HC
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (N n : ℝ) := by
    have hh : 0 < n*D+R := Nat.add_pos_left (Nat.mul_pos hn hD) _
    exact_mod_cast hh
  have hm : (n:ℝ)*B ≤ (N n:ℝ)*(B/(D:ℝ)) := by
    dsimp [N]
    push_cast
    rw [add_mul, mul_assoc, show (D:ℝ)*(B/(D:ℝ)) = B by field_simp]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg R) (div_nonneg (circuitCost_nonneg c) hD'.le))
  exact (div_le_div_of_nonneg_right (hb n) hp.le).trans (by
    rw [add_div]
    exact add_le_add ((div_le_iff₀ hp).2 (by simpa [mul_comm] using hm)) le_rfl)

/-- An arbitrary fixed finite clean workspace can be reserved within output
blocks. Its size does not enter the rate bound. -/
theorem arbitrary_clean_workspace_copy_rate {m D R : ℕ} {v : State m}
    (hv : energy v = 1) (hm : 0 < m) (hD : 0 < D) (c : Circuit (D*m+R))
    (hc : run c (zeroKet (D*m+R)) = tensor (copies v D) (zeroKet R)) :
    stateCopyRate v ≤ circuitCost c / D := by
  have hR : R ≤ R*m := by
    simpa using (Nat.mul_le_mul_left R (show 1 ≤ m by omega))
  let s := R*m-R
  let p : Circuit ((D*m+R)+s) := leftCircuit c
  have hp : run p (zeroKet ((D*m+R)+s)) =
      tensor (tensor (copies v D) (zeroKet R)) (zeroKet s) := by
    dsimp [p]
    rw [← tensor_zeroKet,run_left_tensor,hc]
  have e : R+s = R*m := by dsimp [s]; omega
  have e' : (D*m+R)+s = D*m+R*m := (Nat.add_assoc _ _ _).trans (congrArg (D*m+·) e)
  obtain ⟨p',hr,hcost⟩ := exists_cast_circuit_run e' p _ _ hp
  rw [castState_zeroKet,← castState_castState (Nat.add_assoc _ _ _) (congrArg (D*m+·) e),
    tensor_associative_cast,tensor_zeroKet,← tensor_cast_right e,castState_zeroKet] at hr
  have hh := clean_batch_implies_copy_rate hv hD p' hr
  simpa [hcost,p] using hh

end Vienna16


