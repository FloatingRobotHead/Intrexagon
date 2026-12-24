module

public import Intrexagon.LateDirection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {I : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}

def rightDuty (r : ℝ) (s : Bool) (x : ℝ) : Option Bool :=
  if r < x then some (!s) else none

theorem right_none (h : x ≤ r) : rightDuty r s x = none := ite_eq_right h.not_gt

theorem right_label (h : r < i) : ∀ᶠ x in 𝓝 i, rightDuty r s x = some (!s) := by
  filter_upwards [Ioi_mem_nhds h] with x h using ite_eq_left h

theorem right_unmoved (h : i < r) : ∀ᶠ x in 𝓝 i, rightDuty r s x = none := by
  filter_upwards [Iio_mem_nhds h] with x h using right_none h.le

theorem right_select (z : Ranks f I (Ioo l r) (wings L l r R))
    (b : ∀ i j, MClash f k L l r R i j → j ∈ Ioc r R →
      DownOK f k (Ioo l r) (wings L l r R) j s) :
    SelectPlan f (Ioo l r) (wings L l r R) k (fun _ j => r < j) (rightDuty r s) := by
  intro i mi j mj u e
  have c : MClash f k L l r R i j := ⟨mi,mj,u,e⟩
  have a : rightDuty r s i = none := right_none mi.2.le
  rcases mj with x|x
  · have h := x.2.trans (mi.1.trans mi.2)
    exact .inr ⟨h.not_gt,a,right_none h.le⟩
  have y := right_label (s := s) x.1
  exact .inl ⟨s,by simp [a],by simp [y.self_of_nhds],.inr ⟨y,(b _ _ c x).germ z c.last c.low⟩⟩

structure LeftOnly (J : Camera) (K : Knot) (p k L l r R : ℝ) (f : ℝ → Strip) : Prop
    extends Current J K p k L l r R f where
  left : ∀ i j, MClash f k L l r R i j → j ∈ Ico L l
  inner : ∀ i ∈ Icc l r, ∀ s, ReadsSide J K p k f (Ioo l r) i s
  outer : ∀ j ∈ Icc L l, ∀ s, ReadsSide J K p k f (wings L l r R) j s

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.right_first (sg : Signed m k) (u : Retains M k)
    (v : WingPlan J K p k l r (Ioc r R) s) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    let f := M ∘ Chord.image J K p
    ∃ N, Filtered m N f (Icc L R) (Ioo l r) (wings L l r R) V k δ (fun _ j => r < j) ∧
      LeftOnly J K p k L l r R (N ∘ f) ∧
      SelectSweep m N f (Icc L R) (Ioo l r) (wings L l r R) V k δ (rightDuty r s) := by
  intro f
  have h := q.frame.current q.tgt.live u
  have p0 : SelectPlan f (Ioo l r) (wings L l r R) k (fun _ j => r < j) (rightDuty r s) := by
    apply right_select h.ranks
    intro i j g y
    obtain ⟨b,e⟩ := q.read_pair h g
    exact (v _ g.first _ y b e).down u q.ranks g.last (b.on.trans e)
  obtain ⟨N,e,b⟩ := p0.move h.ranks sg c n pos
  refine ⟨N,b,⟨h.after q.frame b,?_,?_,?_⟩,e⟩
  · exact fun _ _ a => a.last.resolve_right fun y => a.kept b y.1
  · exact fun _ mi _ => e.protected (u.reads (q.tgt.live _ (q.frame.middle mi))) q.ranks.tk.first
      fun _ a => right_none a.2.le
  exact fun _ mj _ => e.dormant (u.reads (q.tgt.live _ (q.frame.exterior (.inl mj))))
    q.ranks.tk.last ((right_unmoved (mj.2.trans_lt q.frame.gap)).mono fun _ y _ => y)

end
end Tame.Level

end
