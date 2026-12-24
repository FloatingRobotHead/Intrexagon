module

public import Intrexagon.HighSelection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {D : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {α : Bool} {duty : ℝ → Option Bool}

structure ReadyMiddle (J : Camera) (K : Knot) (p k L l t r R : ℝ) (f : ℝ → Strip)
    (α : Bool) (d : ℝ → Option Bool) : Prop extends Current J K p k L l r R f where
  inner : ReadsSide J K p k f (Ioo l r) l α
  outer : ∀ s, ReadsSide J K p k f (wings L l r R) l s
  pair : ∀ i j, MClash f k L l r R i j → ∀ s, Assigned t α d i s →
    Leans f k (Ioo l r) i s ∧ Leans f k (wings L l r R) j (!s)
  endTest : ∀ i j, MClash f k L l r R i j → ∀ s, Assigned t α d i s →
    Bond J K p r i → Leans f k (wings L l r R) r (!s)

variable (q : AtRight J K p m k L a l t r R)
include q

theorem ReadyMiddle.high (a0 : ReadyMiddle J K p k L l t r R f α duty)
    (v : Labels J K p k L l t r R α duty)
    (x : MClash f k L l r R i j) (z : Eligible J K p l t r i)
    (u : Assigned t α duty i s) :
    UpOK f k (Ioo l r) (wings L l r R) i s := by
  intro y my hy
  refine ⟨(a0.pair i j x s u).1,?_⟩
  by_cases h : y ∈ wings L l r R
  · exact (a0.pair i y (x.otherLow hy h) s u).2
  obtain ⟨b,e⟩ := q.read_low a0.toCurrent x my hy
  rcases outer_boundary my h with w|w
  · subst y
    exact (a0.outer _).down (not_or.mp (q.left_cut v.basic x.first e z u b)).1
  obtain rfl := mem_singleton_iff.mp w
  exact a0.endTest i j x s u b

theorem ReadyMiddle.plan (a0 : ReadyMiddle J K p k L l t r R f α duty)
    (v : Labels J K p k L l t r R α duty) :
    SelectPlan f (Ioo l r) (wings L l r R) k (fun i _ => Eligible J K p l t r i)
      (highDuty J K p l t r α duty univ) := by
  intro i mi j mj b e
  have x : MClash f k L l r R i j := ⟨mi,mj,b,e⟩
  by_cases z : Eligible J K p l t r i
  · obtain ⟨s,w⟩ := q.pick v.basic a0.toCurrent x
    obtain ⟨h,y⟩ := q.read_pair a0.toCurrent x
    exact .inl ⟨s,highDuty_agrees w,by rw [highDuty_out mj]; simp,
      .inl ⟨highDuty_near v.basic mi h.high y z w (mem_univ _),
        (a0.high q v x z w).germ a0.ranks mi e⟩⟩
  exact .inr ⟨z,highDuty_off (j := j) (.inr fun u => z u.1),highDuty_out mj⟩

theorem ReadyMiddle.hinge (a0 : ReadyMiddle J K p k L l t r R f α duty)
    (e : SelectSweep m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ
      (highDuty J K p l t r α duty univ))
    (g : Filtered m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ
      (fun i _ => Eligible J K p l t r i)) :
    LeftFinish J K p k L l t r R (M ∘ f) α := by
  have early (i j) (x : MClash (M ∘ f) k L l r R i j) : i < t := by
    obtain ⟨b,y⟩ := q.read_pair a0.toCurrent (x.old g)
    exact lt_of_le_of_ne (le_of_not_gt (fun h => x.kept g (.inl h)))
      (q.no_center q.nq y (closed_wings (subset_closure x.last)) b).symm
  refine ⟨a0.toCurrent.after q.frame g,early,?_,e.read a0.inner q.ranks.tk.first
    (highDuty_early q.lt),e.protected (a0.outer _) q.ranks.tk.last (fun _ => highDuty_out),?_⟩
  · intro i j x
    have it := early _ _ x
    obtain ⟨a,b⟩ := a0.pair i j (x.old g) α (.inl ⟨it,rfl⟩)
    refine ⟨a.follows (e.follows q.ranks.tk.first (highDuty_early it)),
      b.follows (e.follows q.ranks.tk.last ?_)⟩
    exact Eventually.of_forall fun _ h => by rw [highDuty_out h]; simp
  intro i j x eq
  apply x.kept g
  by_cases h : proj J K p i = proj J K p l
  · exact .inr (.inr (h.symm.trans eq))
  exact .inr (.inl h)

theorem ReadyMiddle.done (a0 : ReadyMiddle J K p k L l t r R f α duty)
    (v : Labels J K p k L l t r R α duty) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, Cleanup m M f (Icc L R) (Ioo l r) (wings L l r R) {k} (planes V) δ := by
  obtain ⟨M,e,g⟩ := (a0.plan q v).move a0.ranks q.dist.1 c n (half_pos pos)
  obtain ⟨N,z⟩ := (a0.hinge q e g).done q.toNearShort v.early q.dist.1 c n (half_pos pos)
  exact ⟨M.trans N,g.then_finish z⟩

theorem AtRight.direct (v : Labels J K p k L l t r R α duty)
    (w : ∀ s, RightSafe J K p k l t r R α duty s) :
    MiddleLevel J K p m L l r R k := by
  intro M u V c n δ pos
  have a0 := q.frame.current q.tgt.live u
  have h := u.reads (q.tgt.live l q.frame.cuts.1)
    (D := Ioo l r) (s := α)
  apply ReadyMiddle.done q _ v c n pos
  refine ⟨a0,h,fun _ => u.reads (q.tgt.live l q.frame.cuts.1),?_,?_⟩
  · intro i j x s z
    obtain ⟨b,y⟩ := q.read_pair a0 x
    exact (u.reads b.high).both (u.reads b.low) (v.basic.opens (w s) x.first y z x.last b)
  intro i j x s z b
  have y := (q.read_pair a0 x).2
  exact u.negative b.low fun f => (w s i x.first y z).2 b (f.at_right q.frame.gap)

end
end Tame.Level

end
