module

public import Intrexagon.ConvexShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

open PlaneEngulf
open scoped Classical
variable {L N R W V U B : Set Z} {p : Z}

theorem leaf_center (cl : IsClosed L) (cr : IsClosed R) (cn : Convex ℝ N)
    (cw : IsClosed W) (vw : Convex ℝ W) (adj : (L ∩ N).Nonempty)
    (sub : N ⊆ R) (touch : L ∩ R ⊆ N) (c : IsConnected (W ∩ (L ∪ R)))
    (root : p ∈ W ∩ R) :
    IsConnected (W ∩ R) ∧ ∃ q ∈ L ∩ N, (L ∩ W).Nonempty → q ∈ W := by
  by_cases hit : (L ∩ W).Nonempty
  swap
  · have e : W ∩ (L ∪ R) = W ∩ R := by
      ext x
      exact ⟨fun m => ⟨m.1,m.2.resolve_left (fun l => hit ⟨x,l,m.1⟩)⟩,
        fun m => ⟨m.1,Or.inr m.2⟩⟩
    obtain ⟨q,m⟩ := adj
    exact ⟨e ▸ c,q,m,fun u => (hit u).elim⟩
  obtain ⟨x,l,w⟩ := hit
  obtain ⟨q,⟨qw,_⟩,ql,qr⟩ := isPreconnected_closed_iff.mp c.2 L R cl cr
    inter_subset_right ⟨x,⟨w,Or.inl l⟩,l⟩ ⟨p,⟨root.1,Or.inr root.2⟩,root.2⟩
  have qn := touch ⟨ql,qr⟩
  rw [inter_union_distrib_left] at c
  refine ⟨connected_removal (cw.inter cl) (cw.inter cr) c
    ((vw.inter cn).isConnected ⟨q,qw,qn⟩) (inter_subset_inter_right _ sub) ?_,q,⟨ql,qn⟩,fun _ => qw⟩
  exact fun _ a => ⟨a.1.1,touch ⟨a.1.2,a.2.2⟩⟩

theorem place_leaf (cl : IsCompact L) (vl : Convex ℝ L) (vn : Convex ℝ N)
    (cb : IsClosed B) (dis : Disjoint L B) (op : IsOpen U) (sub : L ⊆ U)
    {O : Set Z} (ov : IsOpen O) (inside : N ∪ B ⊆ O)
    (protect : Convex ℝ V) (mark : W ⊆ V)
    (space : (L ∩ closure V).Nonempty → (L ∩ W).Nonempty)
    (center : ∃ q ∈ L ∩ N, (L ∩ W).Nonempty → q ∈ W) :
    ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id Uᶜ ∧ MapsTo F (L ∪ (N ∪ B)) O ∧
      MapsTo F V V := by
  obtain ⟨q,⟨ql,qn⟩,qw⟩ := center
  have su : L ⊆ U \ B := fun _ m => ⟨sub m,disjoint_left.mp dis m⟩
  have main : ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id (U \ B)ᶜ ∧ MapsTo F L O ∧
      MapsTo F N N ∧ MapsTo F V V := by
    by_cases y : (L ∩ closure V).Nonempty
    · obtain ⟨F,w,e,m,k⟩ := contract cl vl ql (op.sdiff cb) su ov (inside (Or.inl qn))
      exact ⟨F,w,e,m,k N vn qn,k V protect (mark (qw (space y)))⟩
    have a : L ⊆ (U \ B) \ closure V := fun _ m => ⟨su m,fun z => y ⟨_,m,z⟩⟩
    obtain ⟨F,w,e,m,k⟩ := contract cl vl ql ((op.sdiff cb).sdiff isClosed_closure)
      a ov (inside (Or.inl qn))
    refine ⟨F,w,fun _ n => e (fun u => n u.1),m,k N vn qn,?_⟩
    intro x mx
    rw [e (show x ∈ ((U \ B) \ closure V)ᶜ from fun a => a.2 (subset_closure mx))]
    exact mx
  obtain ⟨F,w,e,m,n,v⟩ := main
  refine ⟨F,w,fun _ a => e (fun z => a z.1),?_,v⟩
  rintro x (l|a|b)
  · exact m l
  · exact inside (Or.inl (n a))
  have z : F x = x := e (fun u => u.2 b)
  rw [z]
  exact inside (Or.inr b)

end
end Tame.Engulf

end
