module

public import Intrexagon.TargetChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Quiet (J : Camera) (K : Knot) (p t : ℝ) (w : Pt) :=
  w.2 = 0 ∧ t ∉ bothSet (signal J K p)

def LowFlat (J : Camera) (K : Knot) (p t i : ℝ) :=
  proj J K p i = proj J K p t →
    alt J K p i < alt J K p t ∧ Flat (signal J K p) i ∧ t ∉ bothSet (signal J K p)

variable {J : Camera} {K : Knot} {p L t R i : ℝ} {m : Mode}

theorem Chosen.lowFlat (v : Chosen J K p t) (hi : Chord.front J K p i)
    (sh : Shares (signal J K p) t i) (low : ¬ Hard J K p t i)
    (up : ¬ Above J K p t i) (ne : proj J K p i = proj J K p t →
      alt J K p i ≠ alt J K p t) : LowFlat J K p t i := by
  intro eq
  have plane := v.mate hi eq
  have lt : alt J K p i < alt J K p t :=
    (ne eq).lt_or_gt.resolve_right
      (fun ht => up ⟨_,by rw [← on_alt v.mark]; exact ht,plane⟩)
  have n : ¬ Full (signal J K p) i t :=
    fun a => low ⟨⟨_,by rw [← on_alt v.mark]; exact lt,plane⟩,a⟩
  exact ⟨lt,by_contra (fun z => n (sh.full z)),fun b => n (full_of_both b)⟩

theorem LowFlat.near (h : LowFlat J K p t i) (eq : proj J K p i = proj J K p t) :
    ∀ᶠ u in 𝓝 i, Quiet J K p t (proj J K p u) := by
  filter_upwards [(h eq).2.1] with u su
  exact ⟨by simp [proj,show J.Y (ray K p u) = 0 from su],(h eq).2.2⟩

structure Secluded (J : Camera) (K : Knot) (p L t R : ℝ) : Prop
    extends ClearArc J K p L t R where
  leftFlat : ∀ i ∈ Ico L t, LowFlat J K p t i
  rightFlat : ∀ i ∈ Ioc t R, LowFlat J K p t i
  share : ∀ i ∈ Icc L R, Shares (signal J K p) t i

theorem Chosen.secluded (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (l : ¬ LowerFrom J K p t (𝓝[<] t)) (r : ¬ LowerFrom J K p t (𝓝[>] t))
    (a : ¬ UpperFrom J K p t (𝓝[<] t)) (b : ¬ UpperFrom J K p t (𝓝[>] t)) :
    ∃ L R, Secluded J K p L t R := by
  obtain ⟨L,R,s,sh,A,B⟩ := v.clear fail l r (not_frequently.mp a) (not_frequently.mp b)
  refine ⟨L,R,s,?_,?_,sh⟩
  · intro i hi
    have im : i ∈ Icc L R := ⟨hi.1,hi.2.le.trans s.tr.le⟩
    exact v.lowFlat (s.live _ im) (sh _ im) (s.left i hi) (A i hi)
      (s.diff_alt v.faithful hi.1 hi.2 s.tr.le)
  intro i hi
  have im : i ∈ Icc L R := ⟨s.lt.le.trans hi.1.le,hi.2⟩
  exact v.lowFlat (s.live _ im) (sh _ im) (s.right i hi) (B i hi)
    (fun e => (s.diff_alt v.faithful s.lt.le hi.1 hi.2 e.symm).symm)

theorem Secluded.choose (s : Secluded J K p L t R)
    (b : Across t (StraddleB J K p m)) (f : Across t (StraddleF J K p m))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), Shape J K p m L l t r R (Quiet J K p t) :=
  s.toClearArc.choose (fun i hi => (s.leftFlat i hi).near) b f ut tw

end
end Tame.Level

end
