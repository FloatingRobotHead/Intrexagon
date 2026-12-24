module

public import Intrexagon.SingleSweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

inductive Guided (J : Camera) (K : Knot) (p A b C : ℝ) : Set ℝ → Set ℝ → Prop
  | forward {a} : a ∈ Ico A b → TerminalF J K p .plane (Icc A C) a b →
      Guided J K p A b C (Ico A b) (Ioc b C)
  | backward {d D} : d ∈ Ioc b C → TerminalB J K p .plane D b d →
      Ico A C ⊆ D → (proj J K p C = proj J K p b → ordinate J K p C ≠ 0 → C ∈ D) →
      Guided J K p A b C (Ioc b C) (Ico A b)

variable {A b C e p L t R i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot}

theorem OrdinaryData.guided (h : OrdinaryData J K p L t R A b C f P Q F)
    (hit : (f b).2 ∈ ErrorFootprint f P Q) :
    ordinate J K p b ≠ 0 ∧ Guided J K p A b C P Q := by
  have nz : ordinate J K p b ≠ 0 := fun z => h.fiber.1 z hit
  have m := Ioo_subset_Icc_self h.frame.cut
  have e := (h.fiber.2 nz b m rfl).1.here m
  have weak : proj J K p b ∈ Graph.weak J K p (Graph.ordinary J K p) := by
    obtain ⟨i,⟨mi,j,mj,l,q⟩,z⟩ := hit
    have g := h.traces i mi j mj l q
    exact ⟨j,g.aligned.on.trans_ne g.off,i,g.aligned,g.weak,
      (g.low.here (h.frame.tk.last mj)).symm.trans (q.symm.trans (z.trans e))⟩
  refine ⟨nz,?_⟩
  rcases h.source with a|⟨rfl,rfl,ne,d,md,g⟩
  case inr => exact .backward (Ioo_subset_Ioc_self md) g Subset.rfl (fun e => (ne e).elim)
  cases a with
  | forward a r => exact .forward a r
  | backward d r s w => exact .backward d r s (fun _ n => w.resolve_right n)
  | ordinary _ r => exact (r.skips h.dust.sparse weak).elim

end
end Tame.Level

end
