module

public import Intrexagon.DirectionClosure

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

def Half (J : Camera) (K : Knot) (p a c : ℝ) :=
  (∀ U : Pt, 0 < U.2 → Fixed J K p a c U) ∨
  (∀ U : Pt, U.2 < 0 → Fixed J K p a c U)

def HalfB (J : Camera) (K : Knot) (p b d : ℝ) := OffPair J K p b d ∧ Half J K p d b

variable {J : Camera} {K : Knot} {p a b c d t : ℝ} {B X C : Pt}

theorem ordinary_half (o : OrdinaryB J K p b d) : HalfB J K p b d :=
  ⟨o.1,Or.inl fun U _ => o.2 U⟩

theorem OffPair.half (o : OffPair J K p b d) (h : Lateral J K p) (f : Frozen J K p)
    {k : ℝ} (eq : (proj J K p b).2 = k)
    (active : Active (level J K p k) b d) : HalfB J K p b d := by
  refine ⟨o,?_⟩
  rcases active with a|a
  · exact Or.inl fun U pos => h.fixed f o.last o.first o.same o.height.ne eq (Or.inl ⟨pos,a.2⟩)
  exact Or.inr fun U neg => h.fixed f o.last o.first o.same o.height.ne eq (Or.inr ⟨neg,a.2⟩)

theorem Half.opens (h : Half J K p a c)
    (sign : (X-B).2 < 0 ∧ 0 < (B-C).2 ∨ 0 < (X-B).2 ∧ (B-C).2 < 0) :
    ∃ U, Opens B X C U ∧ Fixed J K p a c U := by
  have pos (W : Pt) (s : 0 < W.2) (u : ∀ U : Pt, 0 < U.2 → Fixed J K p a c U) :
      ∀ᶠ V in 𝓝 W, Fixed J K p a c V :=
    ((continuous_snd.tendsto W).eventually (lt_mem_nhds s)).mono u
  have neg (W : Pt) (s : W.2 < 0) (u : ∀ U : Pt, U.2 < 0 → Fixed J K p a c U) :
      ∀ᶠ V in 𝓝 W, Fixed J K p a c V :=
    ((continuous_snd.tendsto W).eventually (gt_mem_nhds s)).mono u
  apply combine (P := Fixed J K p a c) (A := X-B) (B := B-C)
  rcases sign with z|z <;> rcases h with up|down
  · exact Or.inr (pos _ z.2 up)
  · exact Or.inl (neg _ z.1 down)
  · exact Or.inl (pos _ z.1 up)
  exact Or.inr (neg _ z.2 down)

theorem HalfB.near (h : HalfB J K p b d) (v : Chosen J K p t) :
    ∀ᶠ u in 𝓝 t, ∃ U, Opens (proj J K p b) (proj J K p u) (proj J K p t) U ∧
      Fixed J K p d b U := by
  have lim := ((on_front v.mark).near tendsto_const_nhds tendsto_id).2.2.snd_nhds
  have z : (proj J K p t).2 = 0 := by rw [on_proj v.mark]
  rcases h.1.off.lt_or_gt with lo|hi
  · filter_upwards [lim.eventually (lt_mem_nhds (lo.trans_eq z.symm))] with u w
    exact h.2.opens (Or.inr ⟨sub_pos.mpr w,sub_neg.mpr (lo.trans_eq z.symm)⟩)
  filter_upwards [lim.eventually (gt_mem_nhds (z.trans_lt hi))] with u w
  exact h.2.opens (Or.inl ⟨sub_neg.mpr w,sub_pos.mpr (z.trans_lt hi)⟩)

end
end Tame.Level

end
