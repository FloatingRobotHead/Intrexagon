module

public import Intrexagon.PairedShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i k x y z L l r R : ℝ} {f : ℝ → Strip} {W : Set ℝ}
  {δ : ℝ} {M N : Strip ≃ₜ Strip} {u : Z}

variable {w : ℝ} {Y : Set ℝ}

theorem GuardPlan.finish_high (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (gap : OutsideGap f L R b Y W z w)
    (a : HighPush f L b R (Ioo l r) (wings L l r R) z (wall (f b).2 δ)
      (nearbyHull (proj J K p) (Ioo l r) b) M)
    (pos : 0 < δ) : ∃ A, Repair f (Icc L R) (Ioo l r) (wings L l r R) b δ A := by
  have k := h.frame.ranked h.mark
  have e := a.other k
  have last : (M ∘ f) b = f b := e (mem_insert _ _)
  have fr := h.frame.moved (a.thin ordConnected_Icc h.frame.thin)
  have tr := a.traced k h.traces
  have mid : MiddleData J K p L l t r R (M ∘ f) := ⟨h.target,h.survey,h.dust,fr,tr⟩
  suffices Repairable (M ∘ f) L l r R b by
    obtain ⟨N,s⟩ := this _ pos
    exact ⟨_,s.prepend a.approx a.height a.fixed last⟩
  by_cases hit : (f b).2 ∈ ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R)
  case neg => exact mid.repair_clear (by rwa [last])
  have joint : SingleJoint (M ∘ f) L l r R b := by
    refine ⟨k.mb,?_⟩
    intro i mi u
    have t := h.frame.ranked mi
    have fix : (M ∘ f) i = f i := by_contra fun d => t.off (a.change i t.mb d).piece
    apply h.joint.only i mi
    rwa [last,fix] at u
  have track := a.tracks k (h.original.view ⟨h.joint.mem,rfl⟩)
  apply PairedTip.repairable
  refine ⟨fr,h.mark,joint,by rw [last]; exact h.nz,mid.weak,?_,q.region h gap e tr track⟩
  rw [last]
  exact ⟨z,a.cut,a.low_band k hit⟩

theorem GuardPlan.after_gap (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (gap : OutsideGap f L R b Y W z w) :
    Repairable f L l r R b := by
  intro δ pos
  obtain ⟨M,N,_,ap,k,fix,m,d,e,a⟩ :=
    q.remove_high h gap (wall_closed _ _) (wall_free _ pos) pos
  have ae : HighPush (M ∘ f) L b R (Ioo l r) (wings L l r R) z (wall ((M ∘ f) b).2 δ)
      (nearbyHull (proj J K p) (Ioo l r) b) N := by
    rw [show (M ∘ f) b = f b from m]
    exact a
  obtain ⟨A,c⟩ := q.finish_high d e ae pos
  exact ⟨_,c.prepend ap k fix m⟩

theorem GuardPlan.repairable (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) : Repairable f L l r R b := by
  intro δ pos
  obtain ⟨M,z,w,_,a,m,d,e⟩ := h.cap q.toRemoteSets (wall_closed _ _) (wall_free _ pos) pos
  obtain ⟨N,c⟩ := q.after_gap d e δ pos
  exact ⟨_,c.prepend a.approx a.height a.fixed m⟩

end
end Tame.Level

end
