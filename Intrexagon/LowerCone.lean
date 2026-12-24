module

public import Intrexagon.MixedCone

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I D B V : Set ℝ} {u v : Z} {H : Set Z}

variable {O : Set Z}

def Removable (f : ℝ → Strip) (L l r R i : ℝ) :=
  ∃ V ∈ 𝓝 i, Available f L l r R r V

theorem JointData.lower_cone (h : JointData J K p L l t r R r f)
    (mi : i ∈ Ioo l r) (e : (f i).2 = (f r).2) (hi : (f i).1 < (f r).1)
    (ma' : a ∈ Ico L l) (ea : (f a).2 = (f r).2) (ha : (f a).1 < (f i).1)
    (sep' : Separates H O (f r).2) (op : IsOpen O) (subO : O ⊆ H)
    (near : ∀ᶠ j in 𝓝 i, (f j).2 ∈ H)
    (plan : TwoWays J K p L l i r R H O) : Removable f L l r R i := by
  let u := (f r).2
  let I := Icc L R
  have k := h.frame.pieces
  have bi : I ∈ 𝓝 i := mem_of_superset (isOpen_Ioo.mem_nhds mi) k.first
  have ci := (k.cont i (k.first mi)).continuousAt bi
  have va : a ∈ visits f I u := ⟨k.last (.inl ma'),ea⟩
  have vi : i ∈ visits f I u := ⟨k.first mi,e⟩
  have out : u ∉ O := by
    have ha' := ha
    rw [h.original.here va,h.original.here vi] at ha'
    have e : proj J K p a = u := ((h.original.view va).here va.1).symm.trans ea
    intro m
    have vv := (h.target.cont_proj _ va.1).eventually (op.eventually_mem (e.symm ▸ m))
    rcases plan.2 with b|b
    · exact (b _ ma' (h.read_hit va) ha').self_of_nhds (e.symm ▸ m)
    obtain ⟨j,n,v⟩ := ((b _ ma' (h.read_hit va) ha').and_eventually vv).exists
    exact n (subO v)
  have no : i ∉ closure (wings L l r R) := fun ci =>
    (closed_wings ci).elim (fun z => mi.1.not_ge z.2) (fun z => mi.2.not_ge z.1)
  obtain ⟨γ,pg,gap⟩ := free_window k mi no
  obtain ⟨z,iz,y⟩ := exists_between (lt_min hi (lt_add_of_pos_right (f i).1 pg))
  obtain ⟨zr,zu⟩ := lt_min_iff.mp y
  let w := (f i).1-γ
  have da : dist (f a).2 (f i).2 < γ := by rwa [ea,e,dist_self]
  have aw : (f a).1 < w := gap _ (.inl ma') da (ha.trans (iz.trans zu)).le
  have wi : w < (f i).1 := sub_lt_self _ pg
  obtain ⟨U,side,small,inc,wit,edge⟩ := h.cone_side mi e wi
    ⟨a,⟨.inl (Ico_subset_Icc_self ma'),aw.le⟩,ea⟩ out sep' op subO near
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (eventually_iff.mp (eventually_eventually_nhds.mpr (edge.and (ci.fst.eventually (gt_mem_nhds iz)))))
  refine ⟨V,v,h.mix_available h.joint ⟨cl,z,U,_,zr,side,small,?_,?_⟩⟩
  · refine h.backed vi plan wit ?_ zr ?_
    · intro x mx
      have y := k.cont.snd x mx.1
      rw [ContinuousWithinAt,mx.2] at y
      filter_upwards [y.eventually inc,y.eventually (ball_mem_nhds _ pg)] with j n m l t v
      have a := gap _ t (by rw [e]; exact m) (l.trans zu).le
      exact n ⟨j,⟨closed_wings (subset_closure t),a.le⟩,rfl⟩ v
    intro x mx g b
    exact (gap _ mx (by rwa [g,e,dist_self]) (b.trans zu.le)).trans wi
  intro j _ m
  exact ((sub m).filter_mono nhdsWithin_le_nhds).mono fun _ a => ⟨a.1.1,a.2,a.1.2.2⟩

end
end Tame.Level

end
