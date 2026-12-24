module

public import Intrexagon.AngularShadowGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D F V W : Set ℝ}
  {C : Set Pt}
open Graph
namespace Axis
variable {F : Axis} {σ : ℝ}
open Level

theorem Shows.passes (h : F.Shows C (proj J K t p)) (c : Coverage J K t p D C)
    (m : SameAngle J K t p i) (f : front J K p i) (a : alt J K p t < alt J K p i)
    (v : V ∈ 𝓝 i) :
    (F.frame (proj J K t p)).1 ∈ interior ((fun x => (F.frame (proj J K p x)).1) '' V) := by
  let W := look J F.a F.b
  let g := fun x => (proj W K p x).1
  let q := (proj W K t p).1
  have fi : front W K p i := f
  have e := (fi.near tendsto_const_nhds tendsto_id).1
  have n := (factor_cont tendsto_const_nhds tendsto_id fi t).eventually
    (gt_mem_nhds (factor_negative c.neg f a))
  obtain ⟨l,r,k,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem v (inter_mem e n))
  have d := (GraphAt.lens h c).mates i (Or.inr ((same_look F.a F.nz).mpr m)) (Ioo l r)
    (isOpen_Ioo.mem_nhds k)
  obtain ⟨⟨z,zb,j,jr,dj,pj⟩,w,uw,k',kr,dk,pk⟩ := straddle_of_nhds d
  have less : g k' < q := by
    dsimp only [g,q]
    rw [read (show depth W K t p ≠ 0 from c.neg.ne) dk (s kr).2.1,pk]
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (s kr).2.2 (sub_pos.mpr uw))
  have more : q < g j := by
    dsimp only [g,q]
    rw [read (show depth W K t p ≠ 0 from c.neg.ne) dj (s jr).2.1,pj]
    exact lt_add_of_pos_right _ (mul_pos_of_neg_of_neg (s jr).2.2 (sub_neg.mpr zb))
  have cont : ContinuousOn g (Ioo l r) := fun _ h =>
    (view_ct (show front W K p _ from (s h).2.1)).fst.continuousWithinAt
  have o : q ∈ interior (g '' V) := by
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (Ioo_mem_nhds less more) ?_
    intro u m
    exact image_mono (show Ioo l r ⊆ V from fun _ a => (s a).1)
      (isPreconnected_Ioo.intermediate_value kr jr cont (Ioo_subset_Icc_self m))
  simpa only [g,q,W,proj_look,frame] using o

theorem Shows.screen (h : F.Shows C (proj J K t p)) (c : Coverage J K t p D C)
    (m : SameAngle J K t p i) (b : Bond J K p t i)
    (mem : p ∈ D)
    (test : LimitTest (look J F.a F.b) K t p t i D F.σ)
    (v : V ∈ 𝓝 i) :
    ∀ᶠ y in 𝓝 t, ∃ z ∈ V, F.Lower (proj J K p y) (proj J K p z) := by
  obtain ⟨d,_,S,a,T',g,k⟩ := test
  have e := (k.self_of_nhdsWithin mem).2
  have o := h.passes c m b.high b.lt (inter_mem v g)
  rw [← center c.neg] at o
  have l := F.frame_ct.fst.continuousAt.tendsto.comp (b.low.near tendsto_const_nhds tendsto_id).2.2
  filter_upwards [a,l.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp o))]
    with y u ⟨z,⟨x,w⟩,eq⟩
  have r := (e _ u _ w).2.2
  simp only [frame,Function.comp_apply,id_eq] at eq
  simp only [proj_look,eq,sub_self,abs_zero,mul_zero] at r
  refine ⟨z,x,eq.symm,?_⟩
  rw [mul_sub,sub_nonpos] at r
  exact r

end Axis
end
end Tame.Angle

end
