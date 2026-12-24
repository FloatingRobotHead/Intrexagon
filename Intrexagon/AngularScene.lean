module

public import Intrexagon.AngularHigher

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j k x y u v w r s : ℝ} {I D : Set ℝ} {A : Pt}
  {C H : Set Pt}
open Graph Level

theorem World.singleton (v : World J K t D C) :
    ∀ᶠ r : D in residual D, ThreeOn J K r {t} := by
  rcases v.aligned.2 with f|u
  · exact three_on {t} continuous_subtype_val v.faithful v.escapes
      (fun i j => f i i.property j j.property)
  exact v.toViewing.three_on u _

theorem Native.back (h : Native J K t C) : Native J K.back (backwards t) C := by
  filter_upwards [h] with A m
  unfold Approach
  apply (back_cont.tendsto t).frequently
  exact m.mono fun i w => by
    simpa only [depth,proj,alt,ray,View.reverse_curve,back_back] using w

structure Scene (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) (p : ℝ) : Prop
    extends Ready J K t D C p where
  sel : Selected J K t D C p
  right : ThreeOn J K p {t}
  left : ThreeOn J K.back (-p) {backwards t}

theorem World.scenes (v : World J K t D C) (n : Native J K t C)
    (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∀ᶠ A : C in residual C, ∀ p ∈ D, proj J K t p = A → Scene J K t D C p := by
  filter_upwards [v.select n no fail,v.cover.transfer v.singleton,
    v.back.cover.transfer v.back.singleton] with A g r l p m e
  exact ⟨(g p m e).1,(g p m e).2.1,r ⟨p,m⟩ (Subtype.ext e),
    l ⟨-p,mem_image_of_mem _ m⟩ (Subtype.ext (by
      change proj J K.back (backwards t) (-p) = A
      rw [reverse_view,neg_neg,e]))⟩

theorem both_scenes (w : View.Window K t I) (h : Bent K t I)
    (no : ¬ Minor.HasCertificate K) (fail : ¬ View.BoxAt K t) :
    ∃ J D C p, Scene J K t D C p ∧ Scene J K.back (backwards t) (Neg.neg '' D) C (-p) := by
  obtain ⟨J,D,C,v,n,_⟩ := same_side_returns w h no fail
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp v.compact
  let _ : Nonempty C := v.nonempty.to_subtype
  have r := v.back.scenes n.back (fun h => no h.back) (fun b => fail (View.box_back_iff.mp b))
  obtain ⟨A,m,l⟩ := (dense_of_mem_residual ((v.scenes n no fail).and r)).nonempty
  obtain ⟨p,u,e⟩ := v.cover.onto.symm.subset A.property
  exact ⟨J,D,C,p,m p u e,l (-p) (mem_image_of_mem _ u) (by rw [reverse_view,neg_neg,e])⟩

def Protected (J : Camera) (K : Knot) (p i j : ℝ) :=
  ∃ H : Set Pt, Convex ℝ H ∧ (interior H).Nonempty ∧
    (∀ᶠ a in 𝓝 j, proj J K p a ∈ H) ∧
    ((∀ᶠ a in 𝓝[>] i, proj J K p a ∉ interior H) ∨
     (∀ᶠ a in 𝓝[<] i, proj J K p a ∉ interior H))

theorem Scene.unprotected (s : Scene J K t D C p) (b : Bond J K p i j) (a : Bond J K p t i) :
    ¬ Protected J K p i j := by
  rintro ⟨H,c,k,h,e⟩
  have y : ordinate J K p i ≠ 0 := (congrArg Prod.snd a.same.symm).trans_ne s.off
  have q : proj J K p t ∈ H := by rw [a.same,b.same]; exact h.self_of_nhds
  rcases e with l|l
  · exact s.right (mem_singleton t) b a y c k h (by simpa using q) l
  have m := back_ordinate J K p i
  refine s.left (mem_singleton _) b.back a.back (m.trans_ne y) c k ?_ ?_ ?_
  · filter_upwards [(back_tendsto j).eventually h] with x q
    rwa [reverse_proj]
  · simpa only [nhdsWithin_singleton,eventually_pure,proj,alt,back_ray] using q
  have f := (back_nhds (backwards i)).1
  rw [back_back] at f
  filter_upwards [f.eventually l] with x a
  rwa [reverse_proj]

end
end Tame.Angle

end
