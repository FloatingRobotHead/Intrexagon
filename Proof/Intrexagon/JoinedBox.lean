module

public import Intrexagon.FourHeights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric PL
noncomputable section
variable {r : ℝ} {a b c d : Z → ℝ}

theorem Bands.cube (e : Bands r a b c d) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ p,
      (‖F p‖ < 1 ↔ ‖p.2‖ < 1 ∧ a p.2 < p.1 ∧ p.1 < d p.2 ∧
        (‖p.2‖ < r ∨ p.1 < b p.2 ∨ c p.2 < p.1)) ∧
      (‖F p‖ ≤ 1 ↔ p.2 ∈ disk ∧ a p.2 ≤ p.1 ∧ p.1 ≤ d p.2 ∧
        (p.1 ≤ b p.2 ∨ c p.2 ≤ p.1)) := by
  obtain ⟨H,h,f⟩ := e.match_heights
  obtain ⟨G,g,m⟩ := double_model e.pos
  refine ⟨H.trans G,h.made.trans g,fun p => ?_⟩
  rw [Homeomorph.trans_apply,(m _).1,(m _).2,h.base]
  by_cases w : p.2 ∈ disk
  · obtain ⟨ha,hb,hc,hd⟩ := f _ w
    have lt (x : ℝ) := h.iff_lt (x,p.2) p rfl
    have gt (x : ℝ) := h.iff_lt p (x,p.2) rfl
    have le (x : ℝ) : (H (x,p.2)).1 ≤ (H p).1 ↔ x ≤ p.1 :=
      not_lt.symm.trans ((not_congr (gt x)).trans not_lt)
    have ge (x : ℝ) : (H p).1 ≤ (H (x,p.2)).1 ↔ p.1 ≤ x :=
      not_lt.symm.trans ((not_congr (lt x)).trans not_lt)
    rw [← ha,← hb,← hc,← hd,lt,gt,gt,lt,le,ge,ge,le]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have n : ¬ ‖p.2‖ < 1 := fun z => w (disk_mem.mpr z.le)
  simp only [w,n,false_and,iff_self,and_self]

end
end Tame.Stack

end
