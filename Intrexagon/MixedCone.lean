module

public import Intrexagon.MixedEject
public import Intrexagon.ShortUpper

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {Q : Set ℝ} {v : Z} {H : Set Z}

variable {O U : Set Z}

def ProtectedHits (J : Camera) (K : Knot) (p : ℝ) (Q : Set ℝ) (i r : ℝ) (O : Set Z) :=
  ∀ j ∈ Q, proj J K p j = proj J K p r → alt J K p j < alt J K p i →
    ∀ᶠ s in 𝓝 j, proj J K p s ∉ O

def EscapeLeft (J : Camera) (K : Knot) (p L l i r R : ℝ) (H : Set Z) :=
  ∀ j ∈ Ico L l, proj J K p j = proj J K p r → alt J K p j < alt J K p i →
    ∃ᶠ s in 𝓝[Icc L R] j, proj J K p s ∉ H

def TwoWays (J : Camera) (K : Knot) (p L l i r R : ℝ) (H O : Set Z) :=
  ProtectedHits J K p (Ioc r R) i r O ∧
    (ProtectedHits J K p (Ico L l) i r O ∨ EscapeLeft J K p L l i r R H)

theorem JointData.read_hit (h : JointData J K p L l t r R r f)
    (v : j ∈ visits f (Icc L R) (f r).2) : proj J K p j = proj J K p r := by
  have m : r ∈ visits f (Icc L R) (f r).2 := ⟨h.joint.mem,rfl⟩
  rw [← (h.original.view v).here v.1,← (h.original.view m).here m.1,v.2]

theorem JointData.backed (h : JointData J K p L l t r R r f)
    (vi : i ∈ visits f (Icc L R) (f r).2)
    (s : TwoWays J K p L l i r R H O)
    (w : ∀ j ∈ visits f (Icc L R) (f r).2, (∃ᶠ x in 𝓝[Icc L R] j, (f x).2 ∉ H) →
      ∃ᶠ x in 𝓝[Icc L R] j, (f x).2 ∈ U)
    (a : ∀ j ∈ visits f (Icc L R) (f r).2,
      ∀ᶠ x in 𝓝[Icc L R] j, (f x).1 < z → x ∈ wings L l r R → (f x).2 ∉ O → (f x).2 ∈ closure U)
    (high : z < (f r).1)
    (gap : ∀ j ∈ wings L l r R, (f j).2 = (f r).2 → (f j).1 ≤ z → (f j).1 < (f i).1)
    (j : ℝ) (m : j ∈ visits f (Icc L R) (f r).2) :
    Backed f (Icc L R) (wings L l r R) z (f r).2 U j := by
  by_cases y : j ∈ closure (wings L l r R)
  case neg =>
    left
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds y)]
      with x n _ v using (n (subset_closure v)).elim
  by_cases low : (f j).1 ≤ z
  case neg =>
    left
    filter_upwards [(h.frame.cont.fst _ m.1).eventually (lt_mem_nhds (not_le.mp low))]
      with x l t using (l.not_gt t).elim
  have opp : j ∈ wings L l r R := by
    have out (n : j ∈ ({l,r} : Set ℝ)) := high.not_ge ((h.joint.only j n m.2) ▸ low)
    rcases closed_wings y with g|g
    · exact .inl ⟨g.1,g.2.lt_of_ne (fun e => out (.inl e))⟩
    exact .inr ⟨g.1.lt_of_ne (fun e => out (.inr e.symm)),g.2⟩
  have lt : alt J K p j < alt J K p i := by
    have w := gap _ opp m.2 low
    rw [h.original.here m,h.original.here vi] at w
    exact w
  have ok (d : ∀ᶠ x in 𝓝 j, proj J K p x ∉ O) :
      ∀ᶠ x in 𝓝[Icc L R] j, (f x).1 < z → x ∈ wings L l r R → (f x).2 ∈ closure U := by
    filter_upwards [a _ m,mem_nhdsWithin_of_mem_nhds d,h.original.view m] with x b c e l v
    exact b l v (by rwa [e])
  rcases opp with o|o
  case inr => exact .inl (ok (s.1 _ o (h.read_hit m) lt))
  rcases s.2 with k|k
  · exact .inl (ok (k _ o (h.read_hit m) lt))
  right
  have l0 := gap _ (.inl o) m.2 low
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds o.2),
    (h.frame.cont.fst _ m.1).eventually (gt_mem_nhds l0)] with x mx xl l e
  have vx : x ∈ visits f (Icc L R) (f r).2 := ⟨mx,e⟩
  rw [h.original.here vx,h.original.here vi] at l
  apply w x vx
  exact ((k x ⟨mx.1,xl⟩ (h.read_hit vx) l).and_eventually (h.original.view vx)).mono
    fun y a => by rw [a.2]; exact a.1

end
end Tame.Level

end
