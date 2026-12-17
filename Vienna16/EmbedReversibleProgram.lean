module
public import Vienna16.ReversiblePhaseProgram
@[expose] public section
namespace Vienna16

def embedControls {m n : ℕ} (f : Fin m → Fin n) (l : Controls m) : Controls n :=
  l.map (fun (i,b) => (f i,b))

def embedFlip {m n : ℕ} (f : Fin m → Fin n) (p : FlipInstr m) : FlipInstr n :=
  (embedControls f p.1,f p.2)

def embedPhase {m n : ℕ} (f : Fin m → Fin n) (p : Controls m × ℝ) : Controls n × ℝ :=
  (embedControls f p.1,p.2)

def restrictBits {m n : ℕ} (f : Fin m → Fin n) (v : Bits n) : Bits m := v ∘ f

@[simp] theorem embedControls_matches {m n : ℕ} (f : Fin m → Fin n) (l : Controls m) (v : Bits n) :
    controlsMatch (embedControls f l) v = controlsMatch l (restrictBits f v) := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [embedControls,controlsMatch,restrictBits,List.all_map,Function.comp_def]

theorem embedFlip_eval {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (p : FlipInstr m) (v : Bits n) :
    restrictBits f (controlledFlip (embedControls f p.1) (f p.2) v) =
      controlledFlip p.1 p.2 (restrictBits f v) := by
  funext i
  simp only [controlledFlip,embedControls_matches]
  split
  · by_cases hi : i = p.2
    · subst i
      simp [restrictBits]
    · simp only [restrictBits,Function.comp_apply,Function.update_of_ne (fun H => hi (hf H)),
        Function.update_of_ne hi]
  · rfl

theorem eval_embedProgram {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (p : List (FlipInstr m)) (v : Bits n) :
    restrictBits f (evalFlipProgram (p.map (embedFlip f)) v) =
      evalFlipProgram p (restrictBits f v) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    simp only [List.map_cons,evalFlipProgram,embedFlip]
    rw [embedFlip_eval f hf a,ih]

theorem embedControls_nodup {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (l : Controls m) (h : (l.map Prod.fst).Nodup) :
    ((embedControls f l).map Prod.fst).Nodup := by
  simpa [embedControls,List.map_map,Function.comp_def] using h.map hf

theorem embedFlip_valid {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    (p : FlipInstr m) (hp : (p.1.map Prod.fst).Nodup ∧ p.2 ∉ p.1.map Prod.fst) :
    ((embedFlip f p).1.map Prod.fst).Nodup ∧ (embedFlip f p).2 ∉ (embedFlip f p).1.map Prod.fst := by
  refine ⟨embedControls_nodup f hf _ hp.1,?_⟩
  intro h
  have hh : f p.2 ∈ (p.1.map Prod.fst).map f := by
    simpa [embedFlip,embedControls,List.map_map,Function.comp_def] using h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hh
  exact hp.2 ((hf he) ▸ hi)

theorem accumulate_embedPhases {m n : ℕ} (f : Fin m → Fin n)
    (l : List (Controls m × ℝ)) (v : Bits n) :
    accumulateConditionalPhases (l.map (embedPhase f)) v =
      accumulateConditionalPhases l (restrictBits f v) := by
  simp [accumulateConditionalPhases,embedPhase,List.map_map,Function.comp_def]

theorem sum_embedPhase_cost {m n : ℕ} (f : Fin m → Fin n) (p : List (Controls m × ℝ)) :
    ((p.map (embedPhase f)).map (fun i => |i.2|)).sum = (p.map (fun i => |i.2|)).sum := by
  rw [List.map_map]
  rfl

end Vienna16


