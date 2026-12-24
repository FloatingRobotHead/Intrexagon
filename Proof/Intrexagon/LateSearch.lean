module

public import Intrexagon.LateRemoval
public import Intrexagon.ShortSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D V : Set ℝ} {F : Set Strip} {M : Strip ≃ₜ Strip} {u v : Z}

theorem PreparedPair.last_zone (h : PreparedPair J K p L l t r R f)
    (n : ordinate J K p r ≠ 0) (e : LastVisits J K p L l t r R) :
    ∃ z < (f r).1, Clearable f L l r R r {i ∈ Ioo l r | z ≤ (f i).1} := by
  obtain ⟨a,q⟩ := e.short
  obtain ⟨x,o,no⟩ := e.last
  obtain ⟨w,mw,y⟩ := e.guard
  have d := h.jointData (q.distinct_ordinary (.inr n)) (.inr rfl) n
  have vr : r ∈ visits f (Icc L R) (f r).2 := ⟨d.joint.mem,rfl⟩
  have m0 := h.frame.pieces.last (.inl mw)
  have v := (h.read _ (.inr rfl) n w m0 (.inr y.1.same)).self_of_nhdsWithin m0
  have l0 : (f w).1 < (f r).1 := by rw [v,d.original.here vr]; exact y.1.lt
  have e0 : (f w).2 = (f r).2 := by rw [v,d.original.here vr]; exact y.1.same
  obtain ⟨b,b',⟨br,rb⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.late_removal q o no)
  let k := max x b
  have kr : k < r := max_lt o.bound.2 br
  obtain ⟨z,w',p,gap⟩ := h.frame.right_gap isCompact_Icc
    (Icc_subset_Icc h.frame.left.le (kr.trans h.frame.right).le)
    (fun m => kr.not_ge m.2)
  refine ⟨z,p.1,?_⟩
  rintro i ⟨mi,lo⟩ vi
  have ne : (f i).1 ≠ (f r).1 := fun a => mi.2.ne (h.frame.inj vi.1 vr.1 (Prod.ext a vi.2))
  rcases ne.lt_or_gt with lt|gt
  · have ki : k < i := lt_of_not_ge fun u =>
      gap i ⟨mi.1.le,u⟩ vi.2 ⟨lo,(lt.trans p.2).le⟩
    obtain ⟨xi,bi⟩ := max_lt_iff.mp ki
    rw [d.original.here vi,d.original.here vr] at lt
    exact s (show i ∈ Ioo b b' from ⟨bi,mi.2.trans rb⟩)
      ⟨⟨xi,mi.2⟩,d.read_hit vi,lt⟩
  exact d.short_available q i ⟨⟨mi,w,.inl mw,l0.trans gt,vi.2.trans e0.symm⟩,vi.2,gt⟩ vi

end
end Tame.Level

end
