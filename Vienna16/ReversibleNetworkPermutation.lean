module
public import Vienna16.ReversibleNetwork
@[expose] public section
namespace Vienna16

noncomputable def NetworkStep.stepPermutation {N w m : ℕ} (s : NetworkStep N w m)
    (v : Fin N → Fin w → Bool) : Equiv.Perm (Fin N) :=
  if lexGreater (List.ofFn (fun k => (v s.left k,v s.right k))) then Equiv.swap s.left s.right else Equiv.refl _

theorem NetworkStep.orderedStep_eq_reindex {N w m : ℕ} (s : NetworkStep N w m)
    (v : Fin N → Fin w → Bool) : s.orderedStep v = v ∘ s.stepPermutation v := by
  funext j
  unfold orderedStep stepPermutation
  split
  · rw [Function.comp_apply]
    rw [Equiv.swap_apply_def]
    split
    · rfl
    · split <;> rfl
  · simp

theorem evalNetwork_eq_reindex {N w m : ℕ} (net : List (NetworkStep N w m))
    (v : Fin N → Fin w → Bool) :
    ∃ π : Equiv.Perm (Fin N), evalNetwork net v = v ∘ π := by
  induction net generalizing v with
  | nil => exact ⟨Equiv.refl _,rfl⟩
  | cons s net ih =>
    obtain ⟨e,he⟩ := ih (s.orderedStep v)
    exact ⟨e.trans (s.stepPermutation v),by
      change evalNetwork net (s.orderedStep v) = _
      rw [he,s.orderedStep_eq_reindex]
      rfl⟩

theorem list_ofFn_equiv_perm {N : ℕ} {α : Type*} (π : Equiv.Perm (Fin N)) (f : Fin N → α) :
    (List.ofFn (f ∘ π)).Perm (List.ofFn f) := by
  have h : (List.ofFn π).Perm (List.ofFn (id : Fin N → Fin N)) := by
    change (List.ofFn π).Perm (List.ofFn (fun i : Fin N => i))
    rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr π.injective)
      (List.nodup_ofFn.mpr fun _ _ h => h)]
    intro i
    simp only [List.mem_ofFn]
    exact ⟨fun _ => ⟨i,rfl⟩,fun _ => π.surjective i⟩
  simpa only [List.map_ofFn,Function.comp_id] using h.map f

theorem evalNetwork_records_perm {N w m : ℕ} {α : Type*}
    (net : List (NetworkStep N w m)) (v : Fin N → Fin w → Bool) (read : (Fin w → Bool) → α) :
    (List.ofFn (fun j => read (evalNetwork net v j))).Perm
      (List.ofFn (fun j => read (v j))) := by
  obtain ⟨π,hπ⟩ := evalNetwork_eq_reindex net v
  rw [hπ]
  exact list_ofFn_equiv_perm π (fun j => read (v j))

theorem evalNetwork_preserves_uniform_column {N w m : ℕ}
    (net : List (NetworkStep N w m)) (v : Fin N → Fin w → Bool)
    (site : Fin w) (b : Bool) (h : ∀ j, v j site = b) :
    ∀ j, evalNetwork net v j site = b := by
  obtain ⟨π,hπ⟩ := evalNetwork_eq_reindex net v
  rw [hπ]
  exact fun j => h (π j)

end Vienna16


