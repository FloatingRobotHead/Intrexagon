module

public import Intrexagon.OuterTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {Q D : Set ℝ} {δ : ℝ} {u v : Z}

variable {w z₀ : ℝ} {X : Set Z}

def lowTraceAt (g : ℝ → Strip) (Q : Set ℝ) (w : ℝ) :=
  Tip.shadow g {i ∈ Q | (g i).1 ≤ w}

theorem InnerClean.tip (h : InnerClean g L l r R z₀) (bw : w < (g r).1)
    (hit : (g r).2 ∈ lowTraceAt g (wings L l r R) w) :
    ∃ X, (∀ᶠ i in 𝓝[Icc l r] r, (g i).2 ∈ X) ∧ (g r).2 ∈ X ∧
      ∀ δ > 0, ∃ G, Clearance (g r).2 X (lowTraceAt g (wings L l r R) w) {(g r).2} δ G ∧
        G (g r).2 ∉ ({(g r).2} : Set Z) := by
  have c := h.frame.cont.mono h.frame.middle
  have m := right_mem_Icc.mpr h.frame.gap.le
  obtain ⟨a,y,p⟩ := exists_between (max_lt bw h.high)
  obtain ⟨aw,az⟩ := max_lt_iff.mp y
  obtain ⟨D,kd,s,t⟩ := h.frame.lower_core h.joint bw
  have inc : D ⊆ Icc L R := fun _ e => h.frame.pieces.last (s e).1
  refine h.frame.clear_tip (U := {j ∈ wings L l r R | (g j).1 < a}) h.frame.gap (.inr rfl)
    h.frame.middle kd inc t hit ?_ ?_
  · intro i mi
    exact (h.frame.in_wing (s mi).1).and
      ((h.frame.cont.fst i (inc mi)).eventually (gt_mem_nhds ((s mi).2.trans_lt aw)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h.frame.gap),
    (c.fst _ m).eventually (lt_mem_nhds p),(c.snd _ m).eventually h.clear] with i mi l0 y clear
  rcases mi.2.eq_or_lt with e|e
  · subst i; exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  have q : i ∈ Ioo l r := ⟨l0,e⟩
  exact ⟨fun eq => ((h.low i q eq).not_gt (az.trans y)).elim,
    fun j hj eq => clear ⟨i,⟨q,j,hj.1,hj.2.trans y,eq⟩,rfl⟩⟩

end
end Tame.Level

end
