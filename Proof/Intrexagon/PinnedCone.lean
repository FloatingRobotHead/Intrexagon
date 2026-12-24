module

public import Intrexagon.UpperCone
public import Intrexagon.PinnedReserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {I D B V : Set ℝ} {u v : Z} {H : Set Z}

open Engulf

theorem JointData.pin_cone (h : JointData J K p L l t r R r f)
    (mi : i ∈ Ioo l r) (e : (f i).2 = (f r).2) (hi : (f r).1 < (f i).1)
    (cv : Convex ℝ H) (big : (interior H).Nonempty)
    (guard : ∀ᶠ j in 𝓝[>] r, (f j).2 ∉ interior H)
    (near : ∀ᶠ j in 𝓝 i, (f j).2 ∈ H)
    (esc : ∀ x ∈ visits f (Icc L R) (f r).2, (f x).1 < (f r).1 →
      ∃ᶠ j in 𝓝[Icc L R] x, (f j).2 ∉ H) :
    ∃ V ∈ 𝓝 i, CanPin f (Icc L R) (wings L l r R) V r (f r).2 := by
  let u := (f r).2
  let I := Icc L R
  have k := h.frame.pieces
  have br : I ∈ 𝓝 r := Icc_mem_nhds (h.frame.left.trans h.frame.gap) h.frame.right
  have cr := (k.cont r h.joint.mem).continuousAt br
  have out : u ∉ interior H := by
    intro bad
    obtain ⟨j,m,n⟩ := (guard.and ((cr.snd.eventually
      (isOpen_interior.eventually_mem bad)).filter_mono nhdsWithin_le_nhds)).exists
    exact m n
  obtain ⟨z,rz,zi⟩ := exists_between hi
  obtain ⟨U,side,small,inc,wit,edge⟩ := h.cone_side mi e zi
    ⟨r,⟨.inr ⟨le_rfl,h.frame.right.le⟩,rz.le⟩,rfl⟩ out
    (tight_hull_side cv big u) isOpen_interior interior_subset near
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (eventually_iff.mp (eventually_eventually_nhds.mpr edge))
  refine ⟨V,v,cl,U,_,side,small,fun m => lt_irrefl _ (sub m).self_of_nhds.1.2,?_,
    fun x mx l => wit x mx (esc x mx l),?_⟩
  · have avoid := eventually_nhdsWithin_iff.mp guard
    filter_upwards [mem_nhdsWithin_of_mem_nhds avoid,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.frame.gap),
        mem_nhdsWithin_of_mem_nhds (cr.fst.eventually (gt_mem_nhds rz)),
        (cr.snd.eventually inc).filter_mono nhdsWithin_le_nhds]
      with j o l' y a mj
    have hit : j ∈ Ioc r R := mj.resolve_left fun m => l'.not_gt m.2
    exact a ⟨j,⟨.inr (Ioc_subset_Icc_self hit),y.le⟩,rfl⟩ (o hit.1)
  exact fun _ _ m => ((sub m).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.2.2

end
end Tame.Level

end
