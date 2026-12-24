module

public import Intrexagon.AngularLaws

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k y z u v s : ℝ} {D E F : Set ℝ} {A : Pt}
  {C : Set Pt}
open Level Graph

theorem reverse_sight (K : Knot) (t i : ℝ) :
    ray K.back (backwards t) i = ray K t (-i) := by
  simp only [ray,back_point]
  rfl

theorem reverse_view (J : Camera) (K : Knot) (t i : ℝ) :
    proj J K.back (backwards t) i = proj J K t (-i) := by
  simp only [proj,alt,reverse_sight]

theorem Viewing.back (v : Viewing J K t D C) :
    Viewing J K.back (backwards t) (Neg.neg '' D) C := by
  refine ⟨v.faithful,?_,?_,v.nonempty,v.compact,v.rich,⟨v.cover.compact.image continuous_neg,
    ?_,?_,?_⟩⟩
  · rintro _ ⟨p,m,rfl⟩
    obtain ⟨a,b⟩ := v.live m
    exact ⟨back_lt_neg.mpr b,neg_lt_back_add.mpr a⟩
  · rintro _ ⟨p,m,rfl⟩
    simp only [depth,reverse_sight,neg_neg]
    exact v.neg _ m
  · have e : proj J K.back (backwards t) = proj J K t ∘ Neg.neg := funext (reverse_view _ _ _)
    rw [e]
    apply v.cover.cont.comp continuous_neg.continuousOn
    rintro _ ⟨i,m,rfl⟩
    simpa
  · rw [← image_comp,show proj J K.back (backwards t) ∘ Neg.neg = proj J K t by
      funext i; simp only [Function.comp_apply,reverse_view,neg_neg],v.cover.onto]
  intro E s k u
  have d : Neg.neg '' E ⊆ D := by
    rintro _ ⟨i,m,rfl⟩
    obtain ⟨j,z,rfl⟩ := s m
    simpa
  have e : C ⊆ proj J K t '' (Neg.neg '' E) := by
    intro A m
    obtain ⟨i,y,rfl⟩ := u m
    exact ⟨_,mem_image_of_mem _ y,(reverse_view _ _ _ _).symm⟩
  rintro _ ⟨i,m,rfl⟩
  obtain ⟨j,y,rfl⟩ := v.cover.least _ d (k.image continuous_neg) e m
  simpa

theorem World.back (v : World J K t D C) :
    World J K.back (backwards t) (Neg.neg '' D) C := by
  refine ⟨v.toViewing.back,?_,?_⟩
  · rintro _ ⟨i,m,rfl⟩
    rw [reverse_sight,neg_neg]
    exact v.aligned.1 _ m
  rcases v.aligned.2 with f|u
  · left
    rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩
    change J.Y (K.curve (- -i) - K.curve (- -j)) = 0
    simpa only [neg_neg] using f _ mi _ mj
  right
  let e : D → (Neg.neg '' D : Set ℝ) := fun i => ⟨-i,mem_image_of_mem _ i.property⟩
  have c : Continuous e := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  rintro Q o ⟨⟨j,⟨i,m,rfl⟩⟩,h⟩ F n b
  obtain ⟨z,k,p⟩ := u _ (o.preimage c) ⟨⟨i,m⟩,h⟩ F n b
  refine ⟨e z,k,?_⟩
  change F (K.curve (- -(z:ℝ))) ≠ b
  simpa

theorem World.geometry (v : World J K t D C) :
    ∀ᶠ A : C in residual C, ∀ q : D, v.cover.map q = A →
      OrdinaryLaws J K q ∧ CleanPlane J K q ∧ CleanPlane J K.back (-q.val) := by
  filter_upwards [v.cover.transfer (v.laws.and v.clean),v.back.cover.transfer v.back.clean]
    with A g b q m
  refine ⟨(g q m).1,(g q m).2,b ⟨-q.val,mem_image_of_mem _ q.property⟩ ?_⟩
  apply Subtype.ext
  change proj J K.back (backwards t) (-q.val) = A
  rw [reverse_view,neg_neg]
  exact congrArg Subtype.val m

end
end Tame.Angle

end
