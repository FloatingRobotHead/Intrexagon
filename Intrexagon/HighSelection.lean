module

public import Intrexagon.MiddleDuty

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
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {α : Bool} {duty : ℝ → Option Bool}

variable {G : Set Bool}

theorem Facing.at_right (h0 : Facing h (wings L l r R) r) (lr : l < r) :
    Facing h (Ioc r R) r :=
  (h0.and_eventually (Ioi_mem_nhds lr)).mono fun _ a =>
    ⟨a.1.1.resolve_left (fun n => n.2.not_gt a.2),a.1.2⟩

theorem MiddleLabels.opens (v : MiddleLabels J K p k L l t r α duty)
    (w : RightSafe J K p k l t r R α duty s)
    (mi : i ∈ Ioo l r) (e : ordinate J K p i = k) (u : Assigned t α duty i s)
    (mj : j ∈ wings L l r R) (b : Bond J K p j i) : ¬ Access J K p k s j i :=
  mj.elim (fun a => v.rule mi e u a b) (fun a => (w i mi e u).1 j a b)

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.left_cut (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (e : ordinate J K p i = k) (z : Eligible J K p l t r i)
    (u : Assigned t α duty i s) (b : Bond J K p l i) : ¬ Access J K p k s l i := by
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · have same := (z.resolve_left it.not_gt).resolve_left fun n => n b.same.symm
    have top := q.upper same
    exact (b.lt.not_ge (top.top _ ⟨mi.1,it.le⟩ (b.same.symm.trans top.bond.same.symm)).le).elim
  exact (v.late.get ⟨ti,mi.2⟩ e h).2.2 _ (right_mem_Icc.mpr q.frame.left.le) b

theorem AtRight.high_safe (v : MiddleLabels J K p k L l t r α duty)
    (w : RightSafe J K p k l t r R α duty s)
    (mi : i ∈ Ioo l r) (mj : j ∈ wings L l r R) (b : Bond J K p j i)
    (e : ordinate J K p i = k) (z : Eligible J K p l t r i)
    (u : Assigned t α duty i s) : HighSafe J K p k (wings L l r R) i s := by
  intro x mx h
  refine ⟨(not_or.mp (v.opens w mi e u mj b)).2,?_⟩
  intro f
  by_cases y : x ∈ wings L l r R
  · exact v.opens w mi e u y h (.inl f.plus)
  rcases outer_boundary mx y with hx|hx
  · subst x
    exact q.left_cut v mi e z u h (.inl f.plus)
  obtain rfl := mem_singleton_iff.mp hx
  exact (w i mi e u).2 h (f.at_right q.frame.gap)

theorem AtRight.high_plan (v : MiddleLabels J K p k L l t r α duty)
    (w : ∀ s ∈ G, RightSafe J K p k l t r R α duty s) (a0 : Retains M k) :
    SelectPlan (M ∘ Chord.image J K p) (Ioo l r) (wings L l r R) k
      (ChosenHigh J K p l t r α duty G) (highDuty J K p l t r α duty G) := by
  intro i mi j mj b y
  have a := highDuty_out (J := J) (K := K) (p := p) (t := t) (α := α) (duty := duty) (G := G) mj
  by_cases h : ChosenHigh J K p l t r α duty G i j
  · obtain ⟨z,s,ms,u⟩ := h
    obtain ⟨g,e⟩ := q.read_pair (q.frame.current q.tgt.live a0) (i := i) (j := j) ⟨mi,mj,b,y⟩
    exact .inl ⟨s,highDuty_agrees u,by simp [a],.inl ⟨highDuty_near v mi g.high e z u ms,
      (q.high_safe v (w _ ms) mi mj g e z u).retained a0 q.ranks mi e⟩⟩
  exact .inr ⟨h,highDuty_off (j := j) (.inr h),a⟩

theorem AtRight.pick (v : MiddleLabels J K p k L l t r α duty)
    (h : Current J K p k L l r R f) (x : MClash f k L l r R i j) :
    ∃ s, Assigned t α duty i s := by
  obtain ⟨b,e⟩ := q.read_pair h x
  exact v.pick x.first (q.no_center q.nq e (closed_wings (subset_closure x.last)) b) e

theorem AtRight.common (eq : proj J K p l = proj J K p r) :
    MiddleLevel J K p m L l r R k := by
  obtain ⟨α,d,v,h⟩ := q.common_labels eq
  intro M u V c n δ pos
  have w := q.frame.current q.tgt.live u
  have b := q.high_plan (G := univ) v (fun s _ => h s) u
  obtain ⟨N,_,g⟩ := b.move w.ranks q.dist.1 c n pos
  refine ⟨N,g.finish ?_⟩
  intro i mi j mj e y
  obtain ⟨s,z⟩ := q.pick v w (i := i) (j := j) ⟨mi,mj,e,y⟩
  exact ⟨.inr (.inr eq),s,mem_univ _,z⟩

end
end Tame.Level

end
