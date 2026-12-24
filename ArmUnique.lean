module

public import ArmEnds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology
variable {K : Knot} {P J : Set Space}

theorem SectionInterval.one_flat_side (sj : SectionInterval K P J)
    (hp : IsClosed P) {t : ℝ} (ht : K.curve t ∈ J) :
    (∀ᶠ s in 𝓝 t, s ≤ t → K.curve s ∈ J) ∨
    (∀ᶠ s in 𝓝 t, t ≤ s → K.curve s ∈ J) := by
  have other : ∃ y, K.curve y ∈ J ∧ K.curve y ≠ K.curve t := by
    by_contra! all
    obtain ⟨u,_,_,eq,non⟩ := sj
    have same (x) (hx : x ∈ J) : x = K.curve t := by
      have inK : x ∈ range K.curve := (connectedComponentIn_subset (range K.curve ∩ P) (K.curve u) (eq ▸ hx)).1
      obtain ⟨y,rfl⟩ := inK
      exact all y hx
    exact non fun x hx y hy => (same x hx).trans (same y hy).symm
  obtain ⟨y,hy,diff⟩ := other
  obtain ⟨s,eq,arc⟩ := sj.lift_between hp ht hy
  have ne : s ≠ t := fun e => diff (eq.symm.trans (congrArg _ e))
  rcases ne.lt_or_gt with left|right
  · left
    rw [uIcc_of_ge left.le] at arc
    exact (lt_mem_nhds left).mono fun _ h h' => arc _ ⟨h.le,h'⟩
  right
  rw [uIcc_of_le right.le] at arc
  exact (gt_mem_nhds right).mono fun _ h h' => arc _ ⟨h',h.le⟩

end Tame.Ray.Box

end
