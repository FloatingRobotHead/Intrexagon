module

public import Intrexagon.OrdinaryChoice
public import Intrexagon.ExteriorGuard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b i j r x z u v w s L R : ℝ}

theorem weak_turn :
    Graph.weak J K p (Graph.ordinary J K p) ⊆
      Graph.weak J K.back (-p) (Graph.ordinary J K.back (-p)) := by
  rintro u ⟨i,m,j,f,h,rfl⟩
  refine ⟨backwards i,(back_ordinate J K p i).trans_ne m,backwards j,f.back,?_,?_⟩
  · intro g
    apply h
    simpa only [back_twice,neg_neg,back_back] using ordinary_back g
  simp only [proj,alt,back_ray]

theorem Skips.unturn (h : Skips J K.back (-p) b) : Skips J K p (backwards b) := by
  have e : Graph.weak J K.back (-p) (Graph.ordinary J K.back (-p)) =
      Graph.weak J K p (Graph.ordinary J K p) :=
    Subset.antisymm (by simpa only [back_twice,neg_neg] using
      (weak_turn (K := K.back) (p := -p) (J := J))) weak_turn
  intro s
  unfold Graph.SparsePlane at s
  have z := h (by unfold Graph.SparsePlane; rwa [e])
  rw [e,← back_back b] at z
  simpa only [proj,alt,back_ray] using z

theorem HalfChoice.unturn (h : HalfChoice J K.back (-p) (backwards R) b (backwards t)) :
    HalfChoice J K p t (backwards b) R := by
  cases h with
  | forward m g =>
    have w := g.back
    rw [back_twice,neg_neg,Stack.back_icc] at w
    exact .backward ⟨back_order m.2,sub_le_comm.mp m.1⟩ w
  | backward m g =>
    have w := g.back
    rw [back_twice,neg_neg,Stack.back_icc] at w
    exact .forward ⟨le_sub_comm.mp m.2,back_order m.1⟩ w
  | free s n =>
    refine .free s.unturn ?_
    rintro i ⟨ti,ib⟩ j ⟨bj,jr⟩ ij f
    exact n _ ⟨back_order.antitone jr,sub_le_comm.mp bj⟩
      _ ⟨le_sub_comm.mp ib,back_order.antitone ti⟩ (back_order ij) f.back

theorem OrdArc.right (h : OrdArc J K p L t R) (q : QuietAxis J K p L t R)
    (tx : t < x) : ∃ r ∈ Ioo t (min R x), proj J K p r ≠ proj J K p t ∧ HalfChoice J K p t r R := by
  obtain ⟨b,⟨lo,hi⟩,ne,u⟩ := h.back.left (q.back.half h.back.tr.le) (sub_lt_sub_left tx (-1))
  refine ⟨backwards b,?_,?_,u.unturn⟩
  · obtain ⟨v,w⟩ := max_lt_iff.mp lo
    exact ⟨lt_sub_comm.mp hi,lt_min (sub_lt_comm.mp v) (sub_lt_comm.mp w)⟩
  intro e
  apply ne
  rw [← back_back b]
  simpa only [proj,alt,back_ray] using e

end
end Tame.Level

end
