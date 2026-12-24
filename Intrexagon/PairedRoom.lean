module

public import Intrexagon.PairedRegion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b c d i j k x y z L l r R : ℝ} {g : ℝ → Strip} {D B W : Set ℝ} {δ : ℝ} {v : Z}
  {H : Set Z}

variable {w : ℝ} {T X : Set Z}

theorem PairedTip.zone (h : PairedTip g L l r R b)
    (low : z < (g b).1) (no : ∀ i ∈ (Ioo l r), (g i).2 = (g b).2 → (g i).1 < z)
    (thin : Graph.Thin T) :
    ∃ X, (∀ᶠ s in 𝓝[insert b (Ioo l r)] b, (g s).2 ∈ X) ∧
      ∀ δ > 0, ∃ G, Clearance (g b).2 X (belowTrace g (wings L l r R) b z) T δ G ∧ G (g b).2 ∉ T := by
  obtain ⟨D,kD,sub,core⟩ := h.frame.lower_core h.joint low
  refine h.region.zone (h.frame.ranked h.mark) h.frame.whole (h.frame.thin _)
    (fun e => h.frame.first_window h.mark e) kD
    (fun _ m => ⟨mem_insert_of_mem _ (sub m).1,(sub m).2⟩) ?_ low no thin
  filter_upwards [core] with v a
  rintro ⟨j,m,rfl⟩
  exact a ⟨j,⟨below_last m low,m.2⟩,rfl⟩

theorem PairFrame.room (h : PairFrame g L l r R)
    (lo : a < (g b).1) (hi : (g b).1 < d) :
    ∃ z w, (g b).1 ∈ Ioo z w ∧ a < z ∧ w < d ∧
      ∀ s ∈ visits g (Icc L R) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w := by
  have gaps := (h.thin (g b).2).gaps isCompact_Icc h.cont h.inj
  obtain ⟨z,l,az,zb⟩ := gaps.exists_between lo
  obtain ⟨w,r,bw,wd⟩ := gaps.exists_between hi
  refine ⟨z,w,⟨zb,bw⟩,az,wd,fun i v m => ?_⟩
  rw [closure_Ioo (zb.trans bw).ne] at m
  exact ⟨m.1.lt_of_ne (l _ v.1 v.2).symm,m.2.lt_of_ne (r _ v.1 v.2)⟩

theorem PairedTip.room (h : PairedTip g L l r R b) :
    ∃ z w, (g b).1 ∈ Ioo z w ∧
      (∀ s ∈ Ioo l r, (g s).2 = (g b).2 → (g s).1 < z) ∧
      (∀ s ∈ visits g (Icc L R) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w) := by
  obtain ⟨a,p,y⟩ := h.buffer
  obtain ⟨z,w,m,l,_,k⟩ := h.frame.room p (lt_add_one _)
  exact ⟨z,w,m,fun i s e => (y i s e).trans l,k⟩

theorem wall_safe {u : Z} (p : 0 < δ) :
    ∀ᶠ v in 𝓝 u, ∀ y ∈ Ioo z w, (y,v) ∉ wall u δ := by
  filter_upwards [ball_mem_nhds u p] with v m y _ using fun n => n m

end
end Tame.Level

end
