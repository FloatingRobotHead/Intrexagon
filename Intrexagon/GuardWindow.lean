module

public import Intrexagon.UpperCone

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I W V : Set ℝ} {u v : Z} {H : Set Z}

variable {Y : Set ℝ} {w : ℝ}

structure GuardPlan (J : Camera) (K : Knot) (p L l r R b x y : ℝ) (Y W : Set ℝ) : Prop
    extends RemoteSets J K p L R b Y W where
  window : x < y
  edge : x = b ∨ y = b
  sub : Ioo x y ⊆ Ioo l r
  starts : ∀ i ∈ Ioo l r, i ∉ Y → i ∈ Ioo x y
  protects : CoveredSide J K p (Icc x y) (wings L l r R \ W)

theorem OutsideGap.remote (g : OutsideGap f L R b Y W z w)
    (q : RemoteSets J K p L R b Y W) (c : ContinuousOn f (Icc L R)) :
    ∀ᶠ v in 𝓝 (f b).2, ∀ j ∈ W, (f j).2 = v → w < (f j).1 := by
  have k := c.mono q.sw
  obtain ⟨ρ,pos,y⟩ := Tip.localize (p := fun j => w < (f j).1) q.cw k.snd
    (fun i mi e => (k.fst i mi).eventually (lt_mem_nhds (g.last _ mi e)))
  filter_upwards [ball_mem_nhds (f b).2 pos] with v m j mj e
  exact y j mj (by rw [e]; exact m)

theorem GuardPlan.protect (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f)
    (g : OutsideGap f L R b Y W z w) (k : a ≤ w)
    {A C : ℝ} (ac : A < C) (sub : Icc A C ⊆ Icc x y)
    (v : ∀ᶠ u in 𝓝 (f b).2, ∀ j ∈ wings L l r R, (f j).1 ≤ a → (f j).2 = u →
      ∀ i ∈ Icc A C, (f j).1 < alt J K p i) :
    Shield f (wings L l r R) (f b).2 a (body J K p A C) := by
  refine q.protects.protect h.toMiddleData h.original ac sub ?_ v
  filter_upwards [g.remote q.toRemoteSets h.frame.cont] with u gap j mj l0 e
  exact ⟨mj,fun m => (gap _ m e).not_ge (l0.trans k)⟩

theorem GuardPlan.hull (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (m : i ∈ highErrors f (Ioo l r) (wings L l r R) (f b).2 z) :
    ∃ H a, Convex ℝ H ∧ (interior H).Nonempty ∧ (f b).2 ∈ H ∧ (f i).1 < a ∧
      Shield f (wings L l r R) (f b).2 (min a w) H ∧
      ∀ᶠ j in 𝓝[Icc L R] i, j ∈ Ioo l r ∧ (f j).2 ∈ H ∧
        H ⊆ nearbyHull (proj J K p) (Ioo l r) b j := by
  obtain ⟨⟨mi,j,mj,lt,e⟩,u,hi⟩ := m
  have win := q.starts _ mi (fun s => hi.not_gt (g.first i s u))
  apply q.protects.hull h.toMiddleData h.original mi u (h.traces i mi j mj lt e)
    (h.ne mi) (Icc_mem_nhds win.1 win.2)
  filter_upwards [g.remote q.toRemoteSets h.frame.cont] with v gap j mj l0 e
  exact ⟨mj,fun m => (gap _ m e).not_ge l0⟩

theorem GuardPlan.above (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (m : i ∈ highErrors f (Ioo l r) (wings L l r R) (f b).2 w) :
    ∃ V ∈ 𝓝 i, CanLiftOff f (Icc L R) (wings L l r R) V (f b).2 w := by
  have n := (g.lo.trans g.hi).trans m.2.2
  obtain ⟨H,a,c,v,_,p,s,ne⟩ := q.hull h g ⟨m.1,m.2.1,n⟩
  rw [min_eq_right (m.2.2.trans p).le] at s
  exact h.upper_cone g.hi m.1.1 m.2.1 m.2.2 c v s (ne.mono fun _ t => t.2.1)

theorem GuardPlan.below (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (m : i ∈ highErrors f (Ioo l r) (wings L l r R) (f b).2 z) (low : (f i).1 < w) :
    ∃ V ∈ 𝓝[Icc L R] i, ∃ H a,
      PushZone f (Ioo l r) (wings L l r R) z (f b).2
        (nearbyHull (proj J K p) (Ioo l r) b) V H a := by
  obtain ⟨H,a,c,v,atb,ap,s,ne⟩ := q.hull h g m
  obtain ⟨⟨mi,j,mj,lt,e⟩,u,hi⟩ := m
  exact s.push h.frame.pieces mi mj (e.symm.trans u) lt hi (lt_min ap low) c v atb ne

end
end Tame.Level

end
