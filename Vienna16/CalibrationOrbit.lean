module
public import Vienna16.DiagonalBloch
public import Vienna16.CalibrationSortedDerivative

@[expose] public section
namespace Vienna16

theorem hasDerivAt_affineTrig (a b c t : ℝ) :
    HasDerivAt (fun u => a*Real.cos (2*u)+b*Real.sin (2*u)+c)
       (2*(-a*Real.sin (2*t)+b*Real.cos (2*t))) t := by
  have H : HasDerivAt (fun u : ℝ => 2*u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hc := (Real.hasDerivAt_cos (2*t)).comp t H
  have hs := (Real.hasDerivAt_sin (2*t)).comp t H
  convert ((hc.const_mul a).add (hs.const_mul b)).add_const c using 1
  · rfl
  · ring

theorem bloch_pulse_id (t : ℝ) (v : State 1) :
    let w := pulse (fun _ => Axis.id) t v
    blochX w = blochX v ∧ blochY w = blochY v ∧ blochZ w = blochZ v := by
  unfold blochX blochY blochZ
  simp only [oneQubit_pulse_apply,Axis.phase,Axis.flip,one_mul,Complex.star_def,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.normSq_apply]
  have hs : Real.sin t^2 = 1-Real.cos t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> rw [hs] <;> ring

private theorem orbitDeriv_cosSin (f : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ t, f t = Real.cos (2*t)*a+Real.sin (2*t)*b) (t : ℝ) :
    HasDerivAt f (2*(Real.cos (2*t)*b-Real.sin (2*t)*a)) t := by
  have H : f = (fun u => a*Real.cos (2*u)+b*Real.sin (2*u)+0) := by
    funext u
    rw [hf]
    ring
  rw [H]
  convert hasDerivAt_affineTrig a b 0 t using 1
  ring

theorem bloch_pulse_orbit (a : Axis) (v : State 1) :
    let w := fun t => pulse (fun _ => a) t v
    let x := fun t => blochX (w t)
    let y := fun t => blochY (w t)
    let z := fun t => blochZ (w t)
    CalibTrig x ∧ CalibTrig y ∧ CalibTrig z ∧
      ((∀ t, x t = x 0 ∧ y t = y 0 ∧ z t = z 0) ∨
        ∀ t, ∃ dx dy dz, HasDerivAt x dx t ∧ HasDerivAt y dy t ∧ HasDerivAt z dz t ∧
          RawPauliVelocity (x t) (y t) (z t) dx dy dz) := by
  let x := blochX v
  let y := blochY v
  let z := blochZ v
  cases a
  · refine ⟨⟨0,0,x,?_⟩,⟨0,0,y,?_⟩,⟨0,0,z,?_⟩,Or.inl (fun t => ?_)⟩
    · intro t; simpa using (bloch_pulse_id t v).1
    · intro t; simpa using (bloch_pulse_id t v).2.1
    · intro t; simpa using (bloch_pulse_id t v).2.2
    · exact ⟨(bloch_pulse_id t v).1.trans (bloch_pulse_id 0 v).1.symm,
        (bloch_pulse_id t v).2.1.trans (bloch_pulse_id 0 v).2.1.symm,
        (bloch_pulse_id t v).2.2.trans (bloch_pulse_id 0 v).2.2.symm⟩
  · have hx (t : ℝ) := (bloch_pulse_X t v).1
    have hy (t : ℝ) := (bloch_pulse_X t v).2.1
    have hz (t : ℝ) := (bloch_pulse_X t v).2.2
    refine ⟨⟨0,0,x,fun t => by simpa using hx t⟩,
      ⟨y,z,0,fun t => by simp only [hy]; dsimp [y,z]; ring⟩,
      ⟨z,-y,0,fun t => by simp only [hz]; dsimp [y,z]; ring⟩,Or.inr (fun t => ?_)⟩
    refine ⟨0,2*blochZ (pulse (fun _ => Axis.x) t v),-2*blochY (pulse (fun _ => Axis.x) t v),?_,?_,?_,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · convert hasDerivAt_const t x using 1
      exact funext hx
    · rw [hz]
      exact orbitDeriv_cosSin _ y z hy t
    · rw [hy]
      convert orbitDeriv_cosSin (fun t => blochZ (pulse (fun _ => Axis.x) t v)) z (-y) (fun t => by simp only [hz]; dsimp [y,z]; ring) t using 1
      dsimp [y,z]
      ring
  · have hx (t : ℝ) := (bloch_pulse_Y t v).1
    have hy (t : ℝ) := (bloch_pulse_Y t v).2.1
    have hz (t : ℝ) := (bloch_pulse_Y t v).2.2
    refine ⟨⟨x,-z,0,fun t => by simp only [hx]; dsimp [x,z]; ring⟩,
      ⟨0,0,y,fun t => by simpa using hy t⟩,
      ⟨z,x,0,fun t => by simp only [hz]; dsimp [x,z]; ring⟩,Or.inr (fun t => ?_)⟩
    refine ⟨-2*blochZ (pulse (fun _ => Axis.y) t v),0,2*blochX (pulse (fun _ => Axis.y) t v),?_,?_,?_,
      Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    · rw [hz]
      convert orbitDeriv_cosSin (fun t => blochX (pulse (fun _ => Axis.y) t v)) x (-z) (fun t => by simp only [hx]; dsimp [x,z]; ring) t using 1
      dsimp [x,z]
      ring
    · convert hasDerivAt_const t y using 1
      exact funext hy
    · rw [hx]
      exact orbitDeriv_cosSin _ z x hz t
  · have hx (t : ℝ) := (bloch_pulse_Z t v).1
    have hy (t : ℝ) := (bloch_pulse_Z t v).2.1
    have hz (t : ℝ) := (bloch_pulse_Z t v).2.2
    refine ⟨⟨x,y,0,fun t => by simp only [hx]; dsimp [x,y]; ring⟩,
      ⟨y,-x,0,fun t => by simp only [hy]; dsimp [x,y]; ring⟩,
      ⟨0,0,z,fun t => by simpa using hz t⟩,Or.inr (fun t => ?_)⟩
    refine ⟨2*blochY (pulse (fun _ => Axis.z) t v),-2*blochX (pulse (fun _ => Axis.z) t v),0,?_,?_,?_,
      Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
    · rw [hy]
      exact orbitDeriv_cosSin _ x y hx t
    · rw [hx]
      convert orbitDeriv_cosSin (fun t => blochY (pulse (fun _ => Axis.z) t v)) y (-x) (fun t => by simp only [hy]; dsimp [x,y]; ring) t using 1
      dsimp [x,y]
      ring
    · convert hasDerivAt_const t z using 1
      exact funext hz

end Vienna16
