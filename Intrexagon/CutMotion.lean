module

public import Intrexagon.ReverseCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Placed Level Turn Support
noncomputable section

variable {k : ℝ → Strip} {L l r R : ℝ} {P Q : Set ℝ}

theorem back_icc (a b : ℝ) : backwards '' Icc (backwards b) (backwards a) = Icc a b := by
  apply Subset.antisymm
  · simpa only [back_back] using back_order.antitone.image_Icc_subset
      (a := backwards b) (b := backwards a)
  exact fun i m => ⟨backwards i,back_order.antitone.mapsTo_Icc m,back_back _⟩

theorem WholeBefore.reverse (h : WholeBefore (k ∘ backwards) P Q) :
    WholeBefore k (backwards '' P) (backwards '' Q) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact h a ha b hb

theorem ThreeOrder.reverse (h : ThreeOrder (k ∘ backwards)
    (backwards R) (backwards r) (backwards l) (backwards L)) :
    ThreeOrder k L l r R := by
  obtain ⟨P,Q,cp,cq,eq,d,A,B,C⟩ := h
  have c := back_cont
  have e : Function.Injective backwards := Function.LeftInverse.injective back_back
  refine ⟨_,_,cp.image c,cq.image c,?_,?_,?_,?_,C.reverse⟩
  · rw [← image_union,eq,image_union,back_icc,back_icc,union_comm]
  · apply disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,v⟩
    exact disjoint_left.mp d hi (e v ▸ hj)
  · simpa only [back_icc] using A.reverse
  simpa only [back_icc] using B.reverse

end
end Tame.Stack

namespace Tame.Level
open Set Filter Topology Placed Chord Stack Turn Support
noncomputable section

def Movable (J : Camera) (K : Knot) (p L l r R : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧
    ThreeOrder (M ∘ Chord.image J K p) L l r R

variable {J : Camera} {K : Knot} {p L l t r R : ℝ}

theorem unturn_image (J : Camera) (K : Knot) (p i : ℝ) :
    Chord.image J K.back (-p) i = Chord.image J K p (backwards i) := by
  simp only [Chord.image,proj,alt,reverse_ray]

theorem Movable.reverse (h : Movable J K.back (-p) (backwards R) (backwards r)
    (backwards l) (backwards L)) : Movable J K p L l r R := by
  intro δ pos
  obtain ⟨M,a,b,c⟩ := h δ pos
  refine ⟨M,a,b,ThreeOrder.reverse ?_⟩
  have e : Chord.image J K.back (-p) = Chord.image J K p ∘ backwards := by
    exact funext (unturn_image J K p)
  rw [e] at c
  exact c

theorem Target.box_three (s : Target J K p L t R) (v : Chosen J K p t) (sp : Split J K p)
    (h : ∀ u < t, ∀ w > t, ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w),
      Movable J K p L l r R) : View.BoxAt K t := by
  apply sp.box v.faithful s.lt s.tr s.short s.live
  intro δ pos
  obtain ⟨l,⟨ml,lt⟩,r,⟨tr,rm⟩,a⟩ := h (t-δ) (by linarith) (t+δ) (by linarith)
  obtain ⟨M,ap,b,c⟩ := a δ pos
  exact ⟨l,⟨(max_lt_iff.mp ml).2,lt⟩,r,⟨tr,(lt_min_iff.mp rm).2⟩,M,ap,b,Or.inl c⟩

def Inward (J : Camera) (K : Knot) (p L l t r R : ℝ) :=
  ∃ x ∈ Ico l t, ∃ y ∈ Ioc t r, Movable J K p L x y R

theorem Movable.inward (h : Movable J K p L l r R) (lt : l < t) (tr : t < r) :
    Inward J K p L l t r R := ⟨l,⟨le_rfl,lt⟩,r,⟨tr,le_rfl⟩,h⟩

theorem Inward.reverse (h : Inward J K.back (-p) (backwards R) (backwards r)
    (backwards t) (backwards l) (backwards L)) : Inward J K p L l t r R := by
  obtain ⟨x,mx,y,my,m⟩ := h
  refine ⟨backwards y,reverse_ioc my,backwards x,reverse_ico mx,Movable.reverse ?_⟩
  rwa [back_back,back_back]

theorem Target.box_inward (s : Target J K p L t R) (v : Chosen J K p t) (sp : Split J K p)
    (h : ∀ u < t, ∀ w > t, ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w),
      Inward J K p L l t r R) : View.BoxAt K t := by
  apply s.box_three v sp
  intro u ut w tw
  obtain ⟨l,⟨ml,_⟩,r,⟨_,rm⟩,x,⟨lx,xt⟩,y,⟨ty,yr⟩,mov⟩ := h u ut w tw
  exact ⟨x,⟨ml.trans_le lx,xt⟩,y,⟨ty,yr.trans_lt rm⟩,mov⟩

end
end Tame.Level

end
