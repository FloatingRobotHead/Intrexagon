module

public import Intrexagon.ReadsSide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ}

structure LeftFinish (J : Camera) (K : Knot) (p k L l t r R : ℝ) (f : ℝ → Strip)
    (s : Bool) : Prop extends Current J K p k L l r R f where
  early : ∀ i j, MClash f k L l r R i j → i < t
  safe : ∀ i j, MClash f k L l r R i j →
    Leans f k (Ioo l r) i s ∧ Leans f k (wings L l r R) j (!s)
  inner : ReadsSide J K p k f (Ioo l r) l s
  outer : ReadsSide J K p k f (wings L l r R) l (!s)
  off : ∀ i j, MClash f k L l r R i j → proj J K p i ≠ proj J K p r

variable (q : NearShort J K p m L a l t r R)
include q

theorem LeftFinish.joint (u : LeftFinish J K p k L l t r R f s)
    (d : EarlyGuide J K p k L l t r R s) (x : MClash f k L l r R i j) :
    UpOK f k (Ioo l r) (wings L l r R) i s ∨ DownOK f k (Ioo l r) (wings L l r R) j s := by
  by_contra no
  obtain ⟨high,low⟩ := not_or.mp no
  unfold UpOK at high
  unfold DownOK at low
  push Not at high low
  obtain ⟨b,mb,c,n⟩ := high
  obtain ⟨d',md,v,z⟩ := low
  have nb : b ∉ wings L l r R := fun m => n (u.safe _ _ x).1
    (u.safe _ _ (x.otherLow c m)).2
  have nd : d' ∉ Ioo l r := fun m => z (u.safe _ _ (x.otherHigh v m)).1
    (u.safe _ _ x).2
  obtain ⟨w,y⟩ := q.read_low u.toCurrent x mb c
  have h := (q.read_high u.toCurrent x md v).1
  have lb : b = l := (outer_boundary mb nb).resolve_right (by
    intro a
    obtain rfl := mem_singleton_iff.mp a
    exact u.off i j x w.same.symm)
  have ld : d' = l := (middle_boundary md nd).resolve_right (by
    intro a
    obtain rfl := mem_singleton_iff.mp a
    exact u.off i j x ((q.read_pair u.toCurrent x).1.same.symm.trans h.same))
  subst b d'
  apply d.clear i ⟨x.first.1,u.early _ _ x⟩ j x.last w h (w.on.trans y)
  · have g : Facing (orients s (level J K p k)) (wings L l r R) l := by
      by_contra a
      exact n (u.safe _ _ x).1 (u.outer (by simpa using a))
    exact g.left ((gt_mem_nhds q.frame.gap : ∀ᶠ z in 𝓝 l, z < r).mono
      fun _ p b => (b.resolve_right (fun a => p.not_gt a.1)).2)
  have g : Facing (orients (!s) (level J K p k)) (Ioo l r) l := by
    by_contra a
    exact z (u.inner a) (u.safe _ _ x).2
  exact g.right (Eventually.of_forall fun _ v => v.1)

theorem LeftFinish.done (u : LeftFinish J K p k L l t r R f s)
    (d : EarlyGuide J K p k L l t r R s) (sg : Signed m k)
    (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, Cleanup m M f (Icc L R) (Ioo l r) (wings L l r R) {k} (planes V) δ := by
  have h : Entire f (Ioo l r) (wings L l r R) k (threeDirections l r s (some s) s) := by
    intro i mi j mj b y
    have a := three_in (u := s) (w := some s) (v := s) mi
    have g : ∀ᶠ x in 𝓝 j, threeDirections l r s (some s) s x = some (!s) :=
      mj.elim (fun e => three_left e.2) (fun e => three_right q.frame.gap e.1)
    refine ⟨s,by simp [a.self_of_nhds],by simp [g.self_of_nhds],?_⟩
    exact (u.joint q d ⟨mi,mj,b,y⟩).imp (fun w => ⟨a,w.germ u.ranks mi y⟩)
      (fun w => ⟨g,w.germ u.ranks mj (b.on.trans y)⟩)
  exact h.move u.ranks sg c n pos

end
end Tame.Level

end
