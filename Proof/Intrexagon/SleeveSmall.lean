module

public import Intrexagon.SleeveArc

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T U D W : Set Space} {a b u v t l r : ℝ}
variable {O V X Y Z : Set Space} {d e f g : Plane → R3}

theorem Sector.ports (s : Sector K H S O a b)
    (i : IsOpen X) (j : IsOpen Y) (n : Disjoint X Y) (c : V ∩ O ⊆ X ∪ Y)
    (o : IsOpen V) (m : K.curve '' Icc a b ⊆ V)
    (x : K.curve a ∈ X) (y : K.curve b ∈ Y) :
    ∃ U d e f g, IsOpen U ∧ U ⊆ V ∧ K.curve '' Icc a b ⊆ U ∧
      Port (H '' S) (H '' V) (H '' X) (H (K.curve a)) (H (K.curve b)) d e ∧
      Port (H '' S) (H '' V) (H '' Y) (H (K.curve b)) (H (K.curve a)) f g ∧
      H '' S ∩ H '' U ⊆ face d ∪ face f := by
  have w := s.windows H i j n c
  obtain ⟨d,e,f,g,P,Q⟩ := w.ports s.link (H.isOpenMap _ o)
    ⟨mem_image_of_mem H x,mem_image_of_mem H (m ⟨a,left_mem_Icc.mpr s.lt.le,rfl⟩)⟩
    ⟨mem_image_of_mem H y,mem_image_of_mem H (m ⟨b,right_mem_Icc.mpr s.lt.le,rfl⟩)⟩
  let U := V ∩ H ⁻¹' (panel e ∩ panel g)ᶜ
  have k : IsOpen U := o.inter ((P.div.b.compact.isClosed.inter
    Q.div.b.compact.isClosed).isOpen_compl.preimage H.continuous)
  refine ⟨U,d,e,f,g,k,inter_subset_left,?_,P,Q,?_⟩
  · rintro _ ⟨t,h,rfl⟩
    refine ⟨m ⟨_,h,rfl⟩,?_⟩
    rintro ⟨r,l⟩
    rcases h.1.eq_or_lt with rfl|u
    · exact disjoint_left.mp P.div.miss P.left r
    rcases h.2.eq_or_lt with rfl|v
    · exact disjoint_left.mp Q.div.miss Q.left l
    exact s.inside (show t ∈ Ioo a b from ⟨u,v⟩)
      (s.sub (H.injective.mem_set_image.mp (P.div.right r)))
  rintro _ ⟨q,z,⟨_,t⟩,rfl⟩
  by_cases u : H z ∈ panel e
  · exact Or.inr (Q.div.out q (fun h => t ⟨u,h⟩))
  exact Or.inl (P.div.out q u)

end
end Tame.View

end
