module

public import Intrexagon.AngularEnvelope

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s L R : ℝ} {I D E : Set ℝ}
  {C U : Set Pt}
open Graph
variable {g : ℝ → ℝ} {σ : ℝ}

def StrictNear (g : ℝ → ℝ) (x : ℝ) :=
  ∃ l r, x ∈ Ioo l r ∧ StrictConvexOn ℝ (Ioo l r) g

theorem StrictNear.convex (h : StrictNear g x) : ConvexNear g x := by
  obtain ⟨l,r,m,d⟩ := h
  exact ⟨l,r,m,d.convexOn⟩

def Higher (J : Camera) (K : Knot) (t p : ℝ) :=
  ∀ᶠ i in 𝓝 t, SameAngle J K t p i → depth J K t i < 0

theorem LimitTest.behavior (h : LimitTest (look J a b) K t p t j D σ)
    (s : Selected J K t D C p) (z : SameAngle J K t p j)
    (w : GraphAt C (proj J K t p) a b g) (n : σ ≠ 0) :
    StrictNear (fun x => σ*g x) (proj (look J a b) K t p).1 ∧ Higher J K t p := by
  let R := look J a b
  let v := (proj R K t p).1
  have l := w.lens s.cover
  have t' := h.touches l ((same_look a w.nz).mpr z)
  obtain ⟨I,m,d,f⟩ := w.patch s.angle s.view.rich s.view.faithful
  rw [← proj_look] at m
  obtain ⟨L,U,mu,r⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem m t')
  let E := {x | Refined R K t g x}
  have de : Dense E := refined_dense R K t w.lip.choose_spec
  have sup (x) (me : x ∈ E) (mx : x ∈ Ioo L U) (y) (my : y ∈ Ioo L U) :=
    Touch.support ((r mx).2 me) s.dense (f y (r my).1)
  have cv : ConvexOn ℝ (Ioo L U) (fun y => σ*g y) :=
    convex_dense (w.cont.const_mul _) (convex_Ioo _ _) de
      (fun x e u => ⟨σ*deriv g x,sup x e u⟩)
  have st := Nonlinear.strict (fun x u y v => d.smul n x (r u).1 y (r v).1) cv
  refine ⟨⟨L,U,mu,st⟩,?_⟩
  by_contra bad
  have pos : Approaching R K t (proj R K t p) 1 := by
    apply approach_positive
    apply (not_eventually.mp bad).mono
    intro i e
    obtain ⟨u,k⟩ := not_imp.mp e
    exact ⟨lt_of_le_of_ne (le_of_not_gt k) u.1.symm,((same_look a w.nz).mpr u).2⟩
  obtain ⟨x,⟨l',u'⟩,mx⟩ := de.inter_open_nonempty (Ioo v U) isOpen_Ioo
    (nonempty_Ioo.mpr mu.2)
  have j : x ∈ Ioo L U := ⟨mu.1.trans l',u'⟩
  have k := strict_support st j mu l'.ne' (sup x mx j)
  have q := (show Touch R K t g σ x from (r j).2 mx) _ _ pos
  change σ * 1 * ((proj R K t p).2 - g x - deriv g x*(v-x)) ≤ 0 at q
  have ee : (proj R K t p).2 = g v := l.atGraph
  rw [ee] at q
  change σ*g x + σ*deriv g x*(v-x) < σ*g v at k
  linarith only [k,q]

theorem LimitTest.central (h : LimitTest (look J a b) K t p t j D σ)
    (s : Selected J K t D C p) (z : SameAngle J K t p j)
    (w : GraphAt C (proj J K t p) a b g) (n : σ ≠ 0) (f : front J K p j) :
    StrictNear (fun x => σ*g x) (proj (look J a b) K t p).1 ∧ Higher J K t p ∧
      SignedSide (look J a b) K t p j g (-σ) ∧
      ∀ᶠ i in 𝓝 t, SameAngle J K t p i → SignedSide (look J a b) K t p i g σ := by
  obtain ⟨o,u⟩ := h.behavior s z w n
  have l := w.lens s.cover
  have v := (same_look a w.nz).mpr z
  refine ⟨o,u,(h.swap.signs l f (Or.inl rfl)).self_of_nhds v,?_⟩
  filter_upwards [h.signs l (faces.mpr s.neg) (Or.inr v)] with i q z using
    q ((same_look a w.nz).mpr z)

end
end Tame.Angle

end
