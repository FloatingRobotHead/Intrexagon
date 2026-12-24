module

public import Intrexagon.AngularPart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i k x y z u v w r s : ℝ} {D E V : Set ℝ}
  {A B : Pt} {C H U : Set Pt}
open Graph

theorem part_residual (o : IsOpen U) (s : closure (U ∩ C) ⊆ C) :
    Tendsto (inclusion s) (residual (closure (U ∩ C))) (residual C) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro S ⟨a,d⟩
  apply residual_of_dense_open (a.preimage (continuous_inclusion s))
  apply dense_iff_inter_open.mpr
  rintro V v ⟨x,m⟩
  obtain ⟨B,b,rfl⟩ := isOpen_induced_iff.mp v
  obtain ⟨y,by',yu,yc⟩ := mem_closure_iff.mp x.property B b m
  have openA : IsOpen ((Subtype.val : C → Pt) ⁻¹' (B ∩ U)) :=
    (b.inter o).preimage continuous_subtype_val
  obtain ⟨z,⟨w,g⟩,n⟩ := d.inter_open_nonempty _ openA ⟨⟨y,yc⟩,by',yu⟩
  exact ⟨⟨z,subset_closure ⟨g,z.property⟩⟩,w,n⟩

def Native (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) :=
  ∀ᶠ A : C in residual C, Approach J K t A

theorem Viewing.part (v : Viewing J K t D C) {Q : Set D} (o : IsOpen Q) (m : Q.Nonempty) :
    ∃ E H, Viewing J K t E H ∧ (∀ x ∈ E, ∃ i : D, i.val = x ∧ i ∈ Q) ∧
      (Native J K t C → Native J K t H) := by
  obtain ⟨U,u,n,a⟩ := enclosed v.cover o m
  have b := closure_minimal (inter_subset_right (s := U)) v.compact.isClosed
  have k := v.compact.of_isClosed_subset isClosed_closure b
  obtain ⟨E,s,e⟩ := minimal_cover v.cover.compact v.cover.cont k (b.trans v.cover.onto.symm.subset)
  refine ⟨E,_,⟨v.faithful,s.trans v.live,fun _ w => v.neg _ (s w),n.closure,k,
    v.rich.restrict u,e⟩,?_,fun r => (part_residual u b).eventually r⟩
  intro x p
  exact ⟨⟨x,s p⟩,rfl,a _ (e.onto.subset (mem_image_of_mem _ p))⟩

theorem Viewing.avoid_Y (v : Viewing J K t D C) :
    ∃ E H, Viewing J K t E H ∧ (∀ i ∈ E, J.Y (ray K t i) ≠ 0) ∧
      (Native J K t C → Native J K t H) := by
  have ny : J.Y ≠ 0 := by
    obtain ⟨f,h⟩ := frame_equiv v.faithful
    obtain ⟨x,e⟩ := f.surjective (0,0,1)
    intro l
    rw [h,l] at e
    simp at e
  have ne : (Set.univ : Set D).Nonempty := by
    have h := v.nonempty
    rw [← v.cover.onto, image_nonempty] at h
    exact ⟨_,mem_univ (Classical.choice h.to_subtype)⟩
  obtain ⟨p,m⟩ : ∃ p : D, J.Y (ray K t p) ≠ 0 := by
    by_contra! h
    exact ny (v.determines isOpen_univ ne fun i _ => h i)
  have c : Continuous (fun x : D => J.Y (ray K t x)) := by
    unfold ray
    exact J.Y.continuous.comp ((K.continuous.comp continuous_subtype_val).sub continuous_const)
  obtain ⟨E,H,b,k,z⟩ := v.part (isOpen_ne_fun c continuous_const) ⟨p,m⟩
  refine ⟨E,H,b,?_,z⟩
  intro x mx
  obtain ⟨q,rfl,n⟩ := k x mx
  exact n

end
end Tame.Angle

end
