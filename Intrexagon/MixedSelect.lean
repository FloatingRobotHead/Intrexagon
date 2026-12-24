module

public import Intrexagon.MixedArc

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r L R : ℝ}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow

theorem MixedArc.before (h : MixedArc J K p L t R) (li : L ≤ i) (ij : i < j)
    (jt : j ≤ t) (q : StraddleB J K p .plane i j) : j < t := by
  refine jt.lt_of_ne ?_
  rintro rfl
  exact q.bond.lt.not_gt (h.low _ ⟨li,ij⟩ q.bond.same.symm).1.lt

theorem MixedArc.late (h : MixedArc J K p L t R) (xt : x < t) :
    ∃ v ∈ Ioo x t, ∀ j ∈ Icc v t, ∀ i ∈ Icc L x, ¬ StraddleB J K p .plane i j := by
  apply late_exclusion xt
  intro i mi f
  have it := mi.2.trans_lt xt
  exact (h.before mi.1 it le_rfl (h.limitB mi.1 it h.tr.le f)).false

def Forward (J : Camera) (K : Knot) (p L b t : ℝ) :=
  ∃ a ∈ Ico L b, TerminalF J K p .plane (Icc L t) a b

def OftenForward (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ b in 𝓝[<] t, Forward J K p L b t

theorem MixedArc.fixed (h : MixedArc J K p L t R) (mx : x ∈ Ico L t)
    (v : ∃ᶠ i in 𝓝[<] t, Force J K p x i) : OftenForward J K p L t := by
  obtain ⟨w,⟨xw,wt⟩,g⟩ := h.late mx.2
  apply (v.and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsLT wt))).mono
  rintro i ⟨a,wi,it⟩
  have xi := xw.trans wi
  have y := h.off i ⟨mx.1.trans xi.le,it.le.trans h.tr.le⟩
  refine ⟨x,⟨mx.1,xi⟩,⟨sub_lt_sub_left xi _,a.forward y⟩,?_⟩
  intro j mj k mk d e
  have l := h.earlier (h.track.left mj) e.other.1
  exact g k ⟨wi.le.trans e.other.2,mk.2⟩ j ⟨mj.1,l⟩ d.active

end
end Tame.Angle

end
