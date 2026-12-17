module
public import Vienna46.ClockTranslatedPopulation

@[expose] public section
namespace Vienna46

section GenericRoute
variable {V : Type*} (edge : V → V → Prop)

/-- An explicit vertex list for a walk, including both endpoints. -/
inductive ClockRoute : V → V → List V → Prop
  | nil (a : V) : ClockRoute a a [a]
  | cons {a b c : V} {vs : List V} (h : edge a b) (w : ClockRoute b c vs) :
      ClockRoute a c (a :: vs)

theorem route_starts_mem {a b : V} {vs : List V} (w : ClockRoute edge a b vs) :
    a ∈ vs := by cases w <;> simp

theorem route_suffix {a b x : V} {vs : List V} (w : ClockRoute edge a b vs) (hx : x ∈ vs)
    (hd : vs.Nodup) : ∃ ws, ClockRoute edge x b ws ∧ ws.Nodup := by
  induction w with
  | nil a =>
    have h : x = a := List.mem_singleton.mp hx
    subst x
    exact ⟨[a], ClockRoute.nil a, hd⟩
  | @cons a b c vs h w ih =>
    rcases List.mem_cons.mp hx with he | ht
    · subst x
      exact ⟨a::vs, w.cons h, hd⟩
    · exact ih ht hd.tail

theorem route_exists_simple {a b : V} (h : Relation.ReflTransGen edge a b) :
    ∃ vs, ClockRoute edge a b vs ∧ vs.Nodup := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[_],ClockRoute.nil _,by simp⟩
  | @head a c he _ ih =>
    obtain ⟨vs,w,hd⟩ := ih
    by_cases ha : a ∈ vs
    · exact route_suffix edge w ha hd
    · exact ⟨a::vs,w.cons he,List.nodup_cons.mpr ⟨ha,hd⟩⟩
end GenericRoute

variable {ι : Type} [Fintype ι]

noncomputable def gapDiffFinset (e : ι → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun x : (ι × ι) × (ι × ι) => bohrGap e x.1 - bohrGap e x.2)

theorem mem_gapDiffFinset (e : ι → ℝ) (v : ℝ) :
    v ∈ gapDiffFinset e ↔ v ∈ gapDifferenceSet e := by
  classical
  simp only [gapDiffFinset, Finset.mem_image, Finset.mem_univ, true_and, gapDifferenceSet,Set.mem_ofPred_eq]
  exact ⟨fun ⟨x,h⟩ => ⟨x.1,x.2,h.symm⟩,fun ⟨x,y,h⟩ => ⟨(x,y),h.symm⟩⟩

noncomputable def boundedClockSums (e : ι → ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => by
    classical
    exact insert 0 ((gapDiffFinset e).biUnion fun d => (boundedClockSums e n).image (d+·))

theorem zero_mem_boundedClockSums (e : ι → ℝ) (n : ℕ) :
    0 ∈ boundedClockSums e n := by
  classical
  cases n <;> simp [boundedClockSums]

theorem boundedClockSums_mono (e : ι → ℝ) {n m : ℕ} (h : n ≤ m) :
    boundedClockSums e n ⊆ boundedClockSums e m := by
  classical
  have H (k : ℕ) : boundedClockSums e k ⊆ boundedClockSums e (k+1) := by
    induction k with
    | zero =>
      intro z hz
      have hx : z = 0 := by simpa [boundedClockSums] using hz
      rw [hx]
      exact zero_mem_boundedClockSums e _
    | succ k ih =>
      intro z hz
      rw [boundedClockSums, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact zero_mem_boundedClockSums e _
      · obtain ⟨d,hd,ha⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ha
        rw [boundedClockSums, Finset.mem_insert]
        exact Or.inr (Finset.mem_biUnion.mpr
          ⟨d,hd,Finset.mem_image.mpr ⟨x,ih hx,he⟩⟩)
  exact monotone_nat_of_le_succ H h

def clockAdjacent (e : ι → ℝ) (A : Finset ℝ) (x y : {z // z ∈ A}) : Prop :=
  y.val-x.val ∈ gapDifferenceSet e

omit [Fintype ι] in
theorem clockAdjacent_symm (e : ι → ℝ) (A : Finset ℝ) :
    Std.Symm (clockAdjacent e A) where
  symm := by
    rintro x y ⟨i,j,h⟩
    exact ⟨j,i,by linarith⟩

theorem route_energy_difference (e : ι → ℝ) (A : Finset ℝ) {x y : {z // z ∈ A}}
    {vs : List {z // z ∈ A}} (w : ClockRoute (clockAdjacent e A) x y vs) :
    y.val-x.val ∈ boundedClockSums e (vs.length-1) := by
  classical
  induction w with
  | nil a =>
    simpa using zero_mem_boundedClockSums e 0
  | @cons a b c vs h w ih =>
    have hv : 0 < vs.length := List.length_pos_iff_exists_mem.mpr ⟨b,route_starts_mem _ w⟩
    have hidx : (a::vs).length-1 = (vs.length-1)+1 := by simp; omega
    rw [hidx,boundedClockSums,Finset.mem_insert]
    exact Or.inr (Finset.mem_biUnion.mpr ⟨b.val-a.val,(mem_gapDiffFinset _ _).mpr h,
      Finset.mem_image.mpr ⟨c.val-b.val,ih,by ring⟩⟩)

theorem reachable_energy_difference (e : ι → ℝ) (A : Finset ℝ) (r : ℕ) (hA : A.card ≤ r)
    {x y : {z // z ∈ A}} (h : Relation.ReflTransGen (clockAdjacent e A) x y) :
    y.val-x.val ∈ boundedClockSums e (r-1) := by
  classical
  obtain ⟨vs,w,hn⟩ := route_exists_simple _ h
  have hl : vs.length ≤ A.card := by simpa using hn.length_le_card
  exact boundedClockSums_mono e (by omega) (route_energy_difference e A w)

#print axioms Vienna46.reachable_energy_difference
end Vienna46

