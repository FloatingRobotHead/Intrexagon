module

public import Tame.KnotRay
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Set

theorem arc_pair_cover (K : Knot) {a b : ℝ} (ab : a < b) (ba : b < a+1) :
    range K.curve = K.curve '' Icc a b ∪ K.curve '' Icc b (a+1) := by
  rw [← image_union, Icc_union_Icc_eq_Icc ab.le ba.le, K.periodic.image_Icc zero_lt_one]

theorem arc_pair_ends (K : Knot) {a b : ℝ} {y : Space} (h : y ∈ K.curve '' Icc a b)
    (k : y ∈ K.curve '' Icc b (a+1)) : y = K.curve a ∨ y = K.curve b := by
  obtain ⟨s,⟨sa,sb⟩,rfl⟩ := h
  obtain ⟨t,⟨bt,ta⟩,eq⟩ := k
  rcases sa.eq_or_lt with e|l
  · exact Or.inl (congrArg K.curve e.symm)
  rcases sb.eq_or_lt with e|r
  · exact Or.inr (congrArg K.curve e)
  exact (knot_distinct K (r.trans_le bt) (ta.trans_lt (add_lt_add_left l 1)) eq.symm).elim

theorem connected_gap (K : Knot) {a b c d : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a + 1)
    {S : Set Space} (conn : IsPreconnected S) (sub : S ⊆ range K.curve)
    (ha : K.curve a ∈ S) (hc : K.curve c ∈ S) : K.curve b ∈ S ∨ K.curve d ∈ S := by
  let U := K.curve '' Icc b d
  let V := K.curve '' Icc d (b + 1)
  have cover : S ⊆ U ∪ V :=
    sub.trans (arc_pair_cover K (bc.trans cd) (da.trans (add_lt_add_left ab 1))).subset
  obtain ⟨x,hx,hu,hv⟩ := isPreconnected_closed_iff.mp conn U V
    (isCompact_Icc.image K.continuous).isClosed (isCompact_Icc.image K.continuous).isClosed
    cover ⟨_,hc,c,⟨bc.le,cd.le⟩,rfl⟩
      ⟨_,ha,a+1,⟨da.le,add_le_add_left ab.le 1⟩,K.periodic a⟩
  rcases arc_pair_ends K (a := b) (b := d) hu hv with rfl|rfl
  · exact Or.inl hx
  exact Or.inr hx

theorem chord_gap (K : Knot) {a b c d : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a + 1)
    (sub : segment ℝ (K.curve a) (K.curve c) ⊆ range K.curve) :
    K.curve b ∈ segment ℝ (K.curve a) (K.curve c) ∨
    K.curve d ∈ segment ℝ (K.curve a) (K.curve c) :=
  connected_gap K ab bc cd da (convex_segment _ _).isPreconnected sub
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

end Tame.Ray

end
