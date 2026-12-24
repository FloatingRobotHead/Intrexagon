module

public import Intrexagon.GuardHigh
public import Intrexagon.TerminalSolved

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P Q V : Set ℝ} {F : Set Strip} {M : Strip ≃ₜ Strip} {u v : Z} {Zon : ℝ → Set Z}

variable {A C e : ℝ}

theorem PairFrame.in_wing (h : PairFrame f L l r R) (mj : j ∈ wings L l r R) :
    ∀ᶠ s in 𝓝[Icc L R] j, s ∈ wings L l r R := by
  rcases mj with a|a
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a.2)]
      with s x y using Or.inl ⟨x.1,y⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds a.1)]
    with s x y using Or.inr ⟨y,x.2⟩

theorem PairFrame.ranked (h : PairFrame f L l r R) (m : b ∈ ({l,r} : Set ℝ)) :
    MarkedRanks f L b R (Ioo l r) (wings L l r R) := by
  refine ⟨h.pieces,?_,?_,disjoint_left.mpr ?_,fun _ j => h.in_wing j⟩
  · exact m.elim (fun x => x.symm ▸ h.cuts.1) (fun x => (mem_singleton_iff.mp x).symm ▸ h.cuts.2)
  · exact fun i => m.elim (fun x => i.1.ne x.symm) (fun x => i.2.ne x)
  exact fun _ i j => j.elim (fun a => i.1.not_ge a.2.le) (fun a => i.2.not_ge a.1.le)

end
end Tame.Level

end
