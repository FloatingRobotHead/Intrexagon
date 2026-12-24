module

public import Intrexagon.PairedRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p a b d j k x y z L l r R : ℝ} {g : ℝ → Strip} {W : Set ℝ} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

theorem PairedTip.shift (h : PairedTip g L l r R b) (pos : 0 < δ) :
    ∃ G M z w ρ γ X, CutShift g L b R (Ioo l r) (wings L l r R)
      (wall (g b).2 δ) G M z w ρ γ X := by
  obtain ⟨z,w,m,low,k⟩ := h.room
  obtain ⟨X,tip,plan⟩ := h.zone m.1 low h.weak.small
  have sub : closure (Ioo l r) ⊆ Icc l r := closure_minimal Ioo_subset_Icc_self isClosed_Icc
  obtain ⟨G,M,ρ,γ,q,_⟩ := CutShift.make (h.frame.ranked h.mark) h.off
    (near_between (mem_of_superset self_mem_nhdsWithin sub))
    (fun i v n e => middle_away (sub v) (fun a => n (h.joint.only i a e)))
    m low k tip plan (wall_safe pos) pos
  exact ⟨G,M,_,_,_,_,X,q⟩

theorem PairedTip.repairable (h : PairedTip g L l r R b) : Repairable g L l r R b := by
  intro δ pos
  obtain ⟨G,M,z,w,ρ,γ,X,a⟩ := h.shift pos
  have k := h.frame.ranked h.mark
  exact ⟨M,a.lift.approx,a.lift.height,a.lift.fixed,a.thin k.tk h.frame.thin,
    a.framed k.tk k.mb h.weak,a.no_cut k.tk k.mb⟩

end
end Tame.Level

end
