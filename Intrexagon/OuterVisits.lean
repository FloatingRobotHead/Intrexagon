module

public import Intrexagon.Restore

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B : Set ℝ} {F : Set Strip} {ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

theorem JointData.outer_zone (h : JointData J K p L l t r R r f)
    (e : OuterWeak J K p L l r R) :
    ∃ z > (f r).1, RemovableAt f (Icc L R) r {j ∈ wings L l r R | (f j).1 ≤ z} := by
  obtain ⟨no,x,m,v⟩ := e
  let A := Icc L l ∪ Icc x R
  have s : A ⊆ Icc L R := union_subset
    (Icc_subset_Icc le_rfl (h.frame.gap.trans h.frame.right).le)
    (Icc_subset_Icc (h.frame.left.trans (h.frame.gap.trans m.1)).le le_rfl)
  obtain ⟨z,w,p,d⟩ := h.frame.right_gap (isCompact_Icc.union isCompact_Icc) s
    (fun a => a.elim (fun q => h.frame.gap.not_ge q.2) (fun q => m.1.not_ge q.1))
  refine ⟨w,p.2,h.removable h.joint h.original h.nz ?_⟩
  intro i mi ni
  have n := h.frame.gap
  refine ⟨mi.1.elim (fun g => (g.2.trans n).ne) (fun g => g.1.ne'),?_,no i mi.1⟩
  intro g
  have hi : (f r).1 < (f i).1 := by
    rw [h.same,h.original.here ni]
    exact g.1.lt
  have u : i ∉ A := fun a => d i a ni.2 ⟨(p.1.trans hi).le,mi.2⟩
  rcases mi.1 with q|q
  · exact u (Or.inl (Ico_subset_Icc_self q))
  exact v i ⟨q.1,lt_of_not_ge fun y => u (Or.inr ⟨y,q.2⟩)⟩ g

end
end Tame.Level

end
