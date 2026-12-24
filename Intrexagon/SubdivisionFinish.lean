module

public import Intrexagon.SubdivisionInduction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S D : Set Space} {a b u t l r : ℝ}
  {I O A B L R P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly
variable {X Y : Set R3} {h k i j : Plane → R3} {x : R3} {ε : ℝ}
attribute [local instance] Double.metric

theorem Chain.near (p : Chain K H ε S I O a b h k) :
    a < b ∧ ∀ x ∈ closure I, ∃ t ∈ Icc a b, dist x (onK K t) < ε := by
  induction p with
  | leaf s m =>
    refine ⟨s.lt,fun x n => ⟨_,left_mem_Icc.mpr s.lt.le,m _ n _ (s.split.left.limit s.first)⟩⟩
  | step s _ q _ _ _ _ l r =>
    refine ⟨s.lt,fun x n => ?_⟩
    rcases q.cover.symm.subset n with i|i
    · obtain ⟨t,j,k⟩ := l.2 _ i
      exact ⟨t,⟨j.1,j.2.trans r.1.le⟩,k⟩
    obtain ⟨t,j,k⟩ := r.2 _ i
    exact ⟨t,⟨l.1.le.trans j.1,j.2⟩,k⟩

theorem end_available (s : Cell K H S I O a b) (n : X ∈ 𝓝 (H (K.curve a))) :
    ∃ d, EndAt K H S a X d :=
  (available s.links.round (mem_image_of_mem H s.links.first) n).imp fun _ j => ⟨j.1,j.2.1,j.2.2.1,j.2.2.2⟩

theorem Cell.subdivision (s : Cell K H S I O a b) (p : ∀ t, BoxAt K t) (z : 0 < ε)
    (m : A ∈ 𝓝 (onK K a)) (n : B ∈ 𝓝 (onK K b)) :
    ∃ (J : Space ≃ₜ R3), PL.Made J ∧ EqOn J H S ∧
    ∃ X ∈ 𝓝 (J (K.curve a)), ∃ Y ∈ 𝓝 (J (K.curve b)),
      (∃ d, EndAt K J S a X d) ∧ (∃ e, EndAt K J S b Y e) ∧
      ∀ d e, EndAt K J S a X d → EndAt K J S b Y e →
        pane J d ⊆ A ∧ pane J e ⊆ B ∧
        ∃ L P M, Trim K J S I O L P a b d e M ∧
          Chain K J ε (reduced J d e M) L P a b d e ∧
          (∀ x ∈ closure L, ∃ t ∈ Icc a b, dist x (onK K t) < ε) ∧
          ∃ R s w, Solid J R L O d e s ∧ Reads K R w := by
  obtain ⟨J,D,j,u,_,_,r⟩ := s.prepared p z (links_fence s.links)
  have e := u.mono (show S ⊆ S ∪ S from subset_union_left)
  obtain ⟨X,i,Y,l,q⟩ := r J j (fun _ _ => rfl)
  have t := s.rechart j e
  have g : place J ⁻¹' A ∈ 𝓝 (J (K.curve a)) :=
    (place_open J).continuous.continuousAt.preimage_mem_nhds (by rw [place_apply]; exact m)
  have f : place J ⁻¹' B ∈ 𝓝 (J (K.curve b)) :=
    (place_open J).continuous.continuousAt.preimage_mem_nhds (by rw [place_apply]; exact n)
  refine ⟨_,j,e,_,inter_mem i g,_,inter_mem l f,end_available t (inter_mem i g),
    end_available t.swap (inter_mem l f),?_⟩
  intro d e a b
  obtain ⟨L,P,M,c,g⟩ := q d e {a with size := a.size.trans inter_subset_left}
    {b with size := b.size.trans inter_subset_left}
  obtain ⟨R,s,k⟩ := c.solid
  obtain ⟨w,h⟩ := c.winding k
  exact ⟨image_subset_iff.mpr (a.size.trans inter_subset_right),
    image_subset_iff.mpr (b.size.trans inter_subset_right),L,P,M,c,g,g.near.2,R,s,w,k,h⟩

end
end Tame.Subdivision

end
