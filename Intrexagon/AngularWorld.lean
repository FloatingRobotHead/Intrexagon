module

public import Intrexagon.AngularTransport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {D E F W : Set ℝ}
  {A B : Pt} {C H : Set Pt}

structure World (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) : Prop
    extends Viewing J K t D C where
  aligned : Aligned J K t D

theorem shift_L (f : Faithful J) {v : Space} (n : J.Y v ≠ 0) :
    ∃ H : Camera, Faithful H ∧ H.Y = J.Y ∧ H.L v < 0 := by
  let c := (J.L v + 1) / J.Y v
  let H : Camera := ⟨J.L - c • J.Y,J.X,J.Y⟩
  refine ⟨H,?_,rfl,?_⟩
  · intro x l a b
    apply f _ _ a b
    change J.Y x = 0 at b
    simpa [H,b] using l
  change J.L v - c * J.Y v < 0
  rw [show c * J.Y v = J.L v + 1 from div_mul_cancel₀ _ n]
  linarith

theorem Viewing.flat_basis (v : Viewing J K t D C) {Q : Set D}
    (o : IsOpen Q) (m : Q.Nonempty) {F : View.Form} (n : F ≠ 0)
    (all : ∀ i ∈ Q, F (K.curve i) = b) :
    ∃ (W : Set D) (J' : Camera), W ⊆ Q ∧ IsOpen W ∧ W.Nonempty ∧
      Faithful J' ∧ J'.Y = F ∧ b ≠ F (K.curve t) ∧ ∀ i ∈ W, depth J' K t i < 0 := by
  have nb : b ≠ F (K.curve t) := by
    intro e
    exact n (v.determines o m fun i u => by rw [ray,map_sub,all _ u,e,sub_self])
  obtain ⟨p,g⟩ := m
  obtain ⟨q,w,k⟩ := v.escapes Q o ⟨p,g⟩ (K.curve p) 0
  have d : ray K p q ≠ 0 := fun z => k
    (show ray K p q ∈ Submodule.span ℝ {(0:Space)} by rw [z]; exact Submodule.zero_mem _)
  obtain ⟨r,y,h⟩ := v.escapes Q o ⟨p,g⟩ (K.curve p) (ray K p q)
  have nv : ray K p r ∉ Submodule.span ℝ {ray K p q} := h
  have fr : F (ray K p r) = 0 := by rw [ray,map_sub,all r y,all p g,sub_self]
  have fq : F (ray K p q) = 0 := by rw [ray,map_sub,all q w,all p g,sub_self]
  obtain ⟨J₀,e,_,_,_,f⟩ := Level.choose_camera d nv fr fq n
  have a : J₀.Y (ray K t p) ≠ 0 := by rw [e,ray,map_sub,all p g]; exact sub_ne_zero.mpr nb
  obtain ⟨J',u,z,bp⟩ := shift_L f a
  have c : Continuous (fun i : D => depth J' K t i) :=
    (depth_ct J' K t).comp continuous_subtype_val
  exact ⟨Q ∩ {i : D | depth J' K t i < 0},J',inter_subset_left,
    o.inter (isOpen_lt c continuous_const),⟨p,g,bp⟩,u,z.trans e,nb,fun _ m => m.2⟩

theorem Viewing.align (v : Viewing J K t D C) :
    ∃ J' E H, World J' K t E H ∧ (Native J K t C → Native J' K t H) := by
  obtain ⟨D',C',v',off,keep⟩ := v.avoid_Y
  by_cases c : Unconfined K D'
  · exact ⟨J,D',C',⟨v',off,Or.inr c⟩,keep⟩
  unfold Unconfined at c
  push Not at c
  obtain ⟨Q,o,m,F,n,b,h⟩ := c
  obtain ⟨W,J',s,j,l,f,e,d,g⟩ := v'.flat_basis o m n h
  obtain ⟨E,H,w,k,u⟩ := v'.part j l
  have z (x) (p : x ∈ E) : depth J' K t x < 0 := by
    obtain ⟨i,rfl,a⟩ := k x p
    exact g i a
  obtain ⟨B,y,a⟩ := w.reframe f z
  have py (x) (p : x ∈ E) : J'.Y (K.curve x) = b := by
    obtain ⟨i,rfl,t⟩ := k x p
    rw [e,h i (s t)]
  refine ⟨J',E,B,⟨y,?_,Or.inl ?_⟩,fun t => a (u (keep t))⟩
  · intro x p
    rw [ray,map_sub,py _ p,e]
    exact sub_ne_zero.mpr d
  intro x p i q
  rw [map_sub,py _ p,py _ q,sub_self]

end
end Tame.Angle

end
