module

public import Intrexagon.Layer
public import Intrexagon.JoinedBox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric
noncomputable section

structure HalfOrder (M O : Set Strip) : Prop where
  cm : IsCompact M
  co : IsCompact O
  origin : (0:Strip) ∈ M
  mid : ∀ p ∈ M, ‖p‖ < 1
  nonpos : ∀ p ∈ M, p.1 ≤ 0
  zero : ∀ p ∈ M, p.1 = 0 → p.2 = 0
  outside : ∀ p ∈ O, -1 < p.1 ∧ p.1 < 0
  order : Under M O ∨ Under O M

def joinFace (r : ℝ) : Set Strip := {p | p.1 = 0 ∧ ‖p.2‖ ≤ r}

variable {M O : Set Strip} {r : ℝ}

structure HalfSplit (M O A C : Set Strip) (r : ℝ) : Prop where
  ca : IsCompact A
  cc : IsCompact C
  bottom : cap (-1) ⊆ A
  top : cap 0 ⊆ C
  outer : O ⊆ A ∪ C
  rim : C ⊆ cap 0 ∪ O
  low : A ⊆ cap (-1) ∪ O
  ord : Ordered A (M ∪ joinFace r) C

theorem joinFace_compact (r : ℝ) : IsCompact (joinFace r) := by
  have eq : joinFace r = (fun u => ((0:ℝ),u)) '' closedBall (0:Z) r := by
    ext ⟨s,y⟩
    simp [joinFace,mem_closedBall,eq_comm]
    exact and_comm
  rw [eq]
  exact (isCompact_closedBall _ _).image (continuous_const.prodMk continuous_id)

theorem HalfOrder.clearance (h : HalfOrder M O) (lo : Under M O) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ O, d < ‖p.2‖ := by
  by_cases e : O.Nonempty
  · obtain ⟨x,hx,j⟩ := h.co.exists_isMinOn e continuous_snd.norm.continuousOn
    have nz : x.2 ≠ 0 := fun z =>
      (h.outside x hx).2.not_ge (lo _ h.origin _ hx z.symm)
    exact ⟨‖x.2‖/2,half_pos (norm_pos_iff.mpr nz),fun p hp =>
      (half_lt_self (norm_pos_iff.mpr nz)).trans_le (j hp)⟩
  exact ⟨1,zero_lt_one,fun p hp => False.elim (e ⟨p,hp⟩)⟩

theorem HalfOrder.split (h : HalfOrder M O) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ≤ d, ∃ A C, HalfSplit M O A C r := by
  have bot : Under (cap (-1)) M := by
    intro p hp q hq _
    exact (cap_mem.mp hp).1.le.trans (abs_lt.mp (box_open.mp (h.mid q hq)).1).1.le
  have top : Under M (cap 0) := fun p hp q hq _ => (h.nonpos p hp).trans (cap_mem.mp hq).1.ge
  rcases h.order with lo|hi
  · obtain ⟨d,pd,far⟩ := h.clearance lo
    refine ⟨d,pd,fun r rd => ⟨cap (-1),cap 0 ∪ O,cap_compact _,
      (cap_compact _).union h.co,Subset.rfl,subset_union_left,?_,Subset.rfl,
      subset_union_left,⟨?_,?_,?_,?_⟩⟩⟩
    · exact subset_union_right.trans subset_union_right
    · rintro p hp q (hq|hq) e
      · exact bot _ hp _ hq e
      rw [(cap_mem.mp hp).1,hq.1]
      norm_num
    · rintro p (hp|hp) q (hq|hq) e
      · exact top _ hp _ hq e
      · exact lo _ hp _ hq e
      · rw [hp.1,(cap_mem.mp hq).1]
      exact False.elim ((far q hq).not_ge ((e ▸ hp.2 : ‖q.2‖ ≤ r).trans rd))
    · rintro p hp q (hq|hq) _
      · rw [(cap_mem.mp hp).1,(cap_mem.mp hq).1]
        norm_num
      exact (cap_mem.mp hp).1.le.trans (h.outside q hq).1.le
    · apply disjoint_left.mpr
      rintro p hp (hq|hq)
      · linarith [(cap_mem.mp hp).1,(cap_mem.mp hq).1]
      exact (h.outside p hq).1.ne (cap_mem.mp hp).1.symm
  refine ⟨1,zero_lt_one,fun r _ => ⟨cap (-1) ∪ O,cap 0,(cap_compact _).union h.co,
    cap_compact _,subset_union_left,Subset.rfl,?_,subset_union_left,Subset.rfl,⟨?_,?_,?_,?_⟩⟩⟩
  · exact subset_union_right.trans subset_union_left
  · rintro p (hp|hp) q (hq|hq) e
    · exact bot _ hp _ hq e
    · rw [(cap_mem.mp hp).1,hq.1]
      norm_num
    · exact hi _ hp _ hq e
    rw [hq.1]
    exact (h.outside p hp).2.le
  · rintro p (hp|hp) q hq e
    · exact top _ hp _ hq e
    rw [hp.1,(cap_mem.mp hq).1]
  · rintro p (hp|hp) q hq _
    · rw [(cap_mem.mp hp).1,(cap_mem.mp hq).1]
      norm_num
    exact (h.outside p hp).2.le.trans (cap_mem.mp hq).1.ge
  · apply disjoint_left.mpr
    rintro p (hp|hp) hq
    · linarith [(cap_mem.mp hp).1,(cap_mem.mp hq).1]
    exact (h.outside p hp).2.ne (cap_mem.mp hq).1

end
end Tame.Stack

end
