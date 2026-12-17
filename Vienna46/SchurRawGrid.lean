module
public import Vienna46.SchurRawPositive

@[expose] public section
namespace Vienna46

namespace SchurRawMatrix

def rationalMesh (N : ℕ) : List SchurRawRat :=
  (List.range (2*N+1)).map fun i => SchurRawRat.mk i N N

def complexMesh (N : ℕ) : List SchurRawC :=
  (rationalMesh N).flatMap fun x => (rationalMesh N).map fun y => (x,y)

def vectors (S : List SchurRawC) (k : ℕ) : List (List SchurRawC) :=
  k.rec [[]] fun _ T => S.flatMap fun x => T.map (x :: ·)

def readUpper (m : ℕ) (v : List SchurRawC) (i j : ℕ) : SchurRawC :=
  if i = j then SchurRawC.one
  else if i < j then v.getD (i*m+j) SchurRawC.zero
  else (v.getD (j*m+i) SchurRawC.zero).conj

def fromUpper (m : ℕ) (v : List SchurRawC) : SchurRawMatrix :=
  (List.range m).map fun i => (List.range m).map fun j => readUpper m v i j

def codedMesh (m N : ℕ) : List SchurRawMatrix :=
  (vectors (complexMesh N) (m*m)).map (fromUpper m)

def codedPDGrid (m N : ℕ) : List SchurRawMatrix :=
  (codedMesh m N).filter (posDef m)

theorem vector_spec (S : List SchurRawC) (v : List SchurRawC) (k : ℕ) :
    v ∈ vectors S k ↔ v.length = k ∧ ∀ x ∈ v, x ∈ S := by
  induction k generalizing v with
  | zero => simp [vectors]; aesop
  | succ k ih =>
    constructor
    · intro h
      unfold vectors at h
      obtain ⟨x,hx,hxz⟩ := List.mem_flatMap.mp h
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hxz
      obtain ⟨hl,hmem⟩ := (ih z).mp hz
      exact ⟨by simp [hl],fun y hy => (List.mem_cons.mp hy).elim
        (fun hEq => hEq ▸ hx) (hmem y)⟩
    · rintro ⟨hlen,hm⟩
      cases v with
      | nil => simp at hlen
      | cons x z =>
        apply List.mem_flatMap.mpr
        refine ⟨x,hm x List.mem_cons_self,List.mem_map.mpr ⟨z,?_,rfl⟩⟩
        exact (ih z).mpr ⟨Nat.succ.inj hlen,fun y hy => hm y (List.mem_cons_of_mem _ hy)⟩

theorem vector_covers (S : List SchurRawC) {k : ℕ} (f : Fin k → SchurRawC)
    (hf : ∀ i, f i ∈ S) : List.ofFn f ∈ vectors S k := by
  apply (vector_spec S _ _).mpr
  refine ⟨List.length_ofFn,?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hf i

theorem value_mesh_iff (N : ℕ) (hp : 0 < N) (a : ℚ) :
    (∃ x ∈ rationalMesh N, x.value = a) ↔ ∃ k : SchurMeshCoord N, schurGridValue N k = a := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hh := List.mem_range.mp hi
    let k : SchurMeshCoord N := ⟨(i : ℤ)-(N : ℤ),by
      change -(N : ℤ) ≤ (i : ℤ)-(N : ℤ) ∧ (i : ℤ)-(N : ℤ) ≤ (N : ℤ)
      omega⟩
    refine ⟨k,?_⟩
    rw [SchurRawRat.value_mk _ _ _ hp] at he
    simpa [k,schurGridValue] using he
  · rintro ⟨k,rfl⟩
    have hk : -(N : ℤ) ≤ k.val ∧ k.val ≤ (N : ℤ) := k.property
    let i := (k.val+(N : ℤ)).toNat
    have hi : i < 2*N+1 := by dsimp [i]; omega
    refine ⟨SchurRawRat.mk i N N,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,?_⟩
    rw [SchurRawRat.value_mk _ _ _ hp]
    have he : (i : ℤ) = k.val + (N : ℤ) := by
      dsimp [i]; omega
    have hz : (i : ℚ) = (k.val : ℚ) + (N : ℚ) := by exact_mod_cast he
    rw [hz,add_sub_cancel_right]
    rfl

theorem value_complexMesh_iff (N : ℕ) (hp : 0 < N) (a : SchurRatComplex) :
    (∃ x ∈ complexMesh N, x.value = a) ↔
      ∃ k : SchurMeshCoord N × SchurMeshCoord N,
        (schurGridValue N k.1,schurGridValue N k.2) = a := by
  rcases a with ⟨a,b⟩
  constructor
  · rintro ⟨p,hp',he⟩
    obtain ⟨x,hx,hp'⟩ := List.mem_flatMap.mp hp'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp'
    have he₁ : x.value = a := congrArg Prod.fst he
    have he₂ : y.value = b := congrArg Prod.snd he
    obtain ⟨k,hk⟩ := (value_mesh_iff N hp a).mp ⟨x,hx,he₁⟩
    obtain ⟨l,hl⟩ := (value_mesh_iff N hp b).mp ⟨y,hy,he₂⟩
    exact ⟨(k,l),by simp [hk,hl]⟩
  · rintro ⟨⟨k,l⟩,he⟩
    have he₁ : schurGridValue N k = a := congrArg Prod.fst he
    have he₂ : schurGridValue N l = b := congrArg Prod.snd he
    obtain ⟨x,hx,he₁⟩ := (value_mesh_iff N hp a).mpr ⟨k,he₁⟩
    obtain ⟨y,hy,he₂⟩ := (value_mesh_iff N hp b).mpr ⟨l,he₂⟩
    exact ⟨(x,y),List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,by
      simp [SchurRawC.value,he₁,he₂]; rfl⟩

theorem getD_mem_vector (S : List SchurRawC) (v : List SchurRawC) (k j : ℕ)
    (hv : v ∈ vectors S k) (hj : j < k) : v.getD j SchurRawC.zero ∈ S := by
  obtain ⟨hL,hmem⟩ := (vector_spec S v k).mp hv
  have h : j < v.length := hL.symm ▸ hj
  have hm := hmem _ (List.getElem_mem h)
  simpa [List.getD_eq_getElem?_getD,h] using hm

theorem codeMesh_reflect_entry (m : ℕ) (v : List SchurRawC) (i j : Fin m) :
    (fromUpper m v).value m i j = (readUpper m v i.val j.val).value := by
  simp [fromUpper,value,entry,List.getD_eq_getElem?_getD,i.isLt,j.isLt]

theorem rationalMesh_prim : Primrec rationalMesh := by
  have hN : Primrec (fun n : ℕ => 2*n+1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  exact Primrec.list_map (Primrec.list_range.comp hN)
    ((SchurRawRat.mk_prim.comp (Primrec.snd.pair (Primrec.fst.pair Primrec.fst))).to₂)

theorem complexMesh_prim : Primrec complexMesh := by
  have h : Primrec₂ (fun p : ℕ × SchurRawRat => fun y : SchurRawRat => (p.2,y)) :=
    ((Primrec.snd.comp (Primrec.fst : Primrec (fun p : (ℕ × SchurRawRat) × SchurRawRat => p.1))).pair
      Primrec.snd).to₂
  have h₁ : Primrec₂ (fun N x => (rationalMesh N).map fun y => (x,y)) :=
    (Primrec.list_map (rationalMesh_prim.comp Primrec.fst) h).to₂
  exact Primrec.list_flatMap rationalMesh_prim h₁

theorem vectors_prim : Primrec₂ vectors := by
  let P := List SchurRawC × (ℕ × List (List SchurRawC))
  have hs : Primrec (fun p : P => p.1) := Primrec.fst
  have hT : Primrec (fun p : P × SchurRawC => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  let W := (P × SchurRawC) × List SchurRawC
  have hc : Primrec₂ (fun p : P × SchurRawC => fun w : List SchurRawC => p.2 :: w) :=
    (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst : Primrec (fun w : W => w.1)))
      Primrec.snd).to₂
  have hm : Primrec₂ (fun p : P => fun x : SchurRawC => p.2.2.map (x :: ·)) :=
    (Primrec.list_map hT hc).to₂
  exact Primrec.nat_rec (Primrec.const [[]]) (Primrec.list_flatMap hs hm).to₂

theorem readUpper_prim :
    Primrec (fun p : ℕ × List SchurRawC × ℕ × ℕ => readUpper p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let T := ℕ × List SchurRawC × ℕ × ℕ
  have hm : Primrec (fun p : T => p.1) := Primrec.fst
  have hv : Primrec (fun p : T => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun p : T => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec (fun p : T => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hread (i j : T → ℕ) (hI : Primrec i) (hJ : Primrec j) :
      Primrec (fun p : T => p.2.1.getD (i p * p.1 + j p) SchurRawC.zero) :=
    (Primrec.list_getD _).comp hv (Primrec.nat_add.comp (Primrec.nat_mul.comp hI hm) hJ)
  exact Primrec.ite (Primrec.eq.comp hi hj) (Primrec.const SchurRawC.one)
    (Primrec.ite (Primrec.nat_lt.comp hi hj) (hread _ _ hi hj)
      (SchurRawC.conj_prim.comp (hread _ _ hj hi)))

theorem fromUpper_prim : Primrec₂ fromUpper := by
  let P := ℕ × List SchurRawC
  let T := (P × ℕ) × ℕ
  have hm : Primrec (fun p : T => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec (fun p : T => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun p : T => p.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun p : T => p.2) := Primrec.snd
  have ht : Primrec₂ (fun p : P × ℕ => readUpper p.1.1 p.1.2 p.2) :=
    (readUpper_prim.comp (hm.pair (hv.pair (hi.pair hj)))).to₂
  have hinner : Primrec₂ (fun p : P => fun i : ℕ =>
      (List.range p.1).map (readUpper p.1 p.2 i)) :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ht).to₂
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst) hinner

theorem codedMesh_prim : Primrec₂ codedMesh := by
  have hl : Primrec (fun p : ℕ × ℕ => vectors (complexMesh p.2) (p.1*p.1)) :=
    vectors_prim.comp (complexMesh_prim.comp Primrec.snd)
      (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  have hr : Primrec₂ (fun p : ℕ × ℕ => fromUpper p.1) :=
    (fromUpper_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.list_map hl hr

theorem codedPDGrid_prim : Primrec₂ codedPDGrid := by
  let P := ℕ × ℕ
  have hf : Primrec₂ (fun p : P => fun m : SchurRawMatrix =>
      if posDef p.1 m then some m else none) :=
    (Primrec.ite (Primrec.eq.comp (posDef_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const true)) (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  exact (Primrec.listFilterMap codedMesh_prim hf).of_eq
    (fun p => by rw [codedPDGrid,← List.filterMap_eq_filter]; rfl)

#print axioms Vienna46.SchurRawMatrix.codedPDGrid_prim
end SchurRawMatrix
end Vienna46
