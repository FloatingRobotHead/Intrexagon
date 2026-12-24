module

public import Intrexagon.RingSleeve
public import Intrexagon.RingSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T U : Set Space} {a b u v t l r : ℝ}
variable {O V X Y : Set Space} {d e : Plane → R3}

structure Sector (K : Knot) (H : Space ≃ₜ R3) (S O : Set Space) (a b : ℝ) : Prop where
  made : PL.Made H
  link : Links K H S a b
  lt : a < b
  short : b < a+1
  closed : IsClosed O
  sub : S ⊆ O
  near : ∀ x ∈ O, x ∉ S → O ∈ 𝓝 x
  inside : MapsTo K.curve (Ioo a b) Oᶜ
  outside : MapsTo K.curve (Icc b (a+1)) O

theorem Sector.side (s : Sector K H S O a b) (J : Space ≃ₜ R3) : Side (J '' S) (J '' O) := by
  refine ⟨J.isClosedMap _ s.closed,image_mono s.sub,?_⟩
  rintro _ ⟨x,t,rfl⟩ n
  exact J.isOpenMap.image_mem_nhds (s.near x t (mt J.injective.mem_set_image.mpr n))

theorem Sector.windows (s : Sector K H S O a b) (J : Space ≃ₜ R3)
    (i : IsOpen X) (j : IsOpen Y) (n : Disjoint X Y) (c : V ∩ O ⊆ X ∪ Y) :
    Windows (J '' S) (J '' O) (J '' V) (J '' X) (J '' Y) := by
  refine ⟨s.side J,J.isOpenMap _ i,J.isOpenMap _ j,disjoint_image_of_injective J.injective n,?_⟩
  rw [← image_inter J.injective,← image_union]
  exact image_mono c

theorem Port.rechart (p : Port (H '' S) (H '' V) (H '' X) (H (K.curve a)) (H (K.curve b)) d e)
    (s : Links K H S a b) (q : EqOn J H S) :
    Port (J '' S) (J '' V) (J '' X) (J (K.curve a)) (J (K.curve b)) d e := by
  rw [q.image_eq,q (Links.first s),q (Links.last s)]
  refine ⟨p.div,p.left,p.right,?_⟩
  intro z t
  obtain ⟨y,r,rfl⟩ := p.div.left t
  have m := p.inside t
  exact ⟨⟨y,H.injective.mem_set_image.mp m.1,q r⟩,⟨y,H.injective.mem_set_image.mp m.2,q r⟩⟩

end
end Tame.View

end
