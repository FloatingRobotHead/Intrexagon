module

public import Intrexagon.OrdinaryBox
public import Intrexagon.OrdinaryTasks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {u : Z}

theorem OrdArc.frame (h : OrdArc J K p L t R)
    (ll : L < l) (lr : l < r) (rr : r < R) :
    PairFrame (Chord.image J K p) L l r R :=
  ⟨ll,lr,rr,h.track.cont,h.track.inj,h.core.split.thin h.short h.live⟩

theorem OrdArc.prepare (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (frame : PairFrame (Chord.image J K p) L l r R)
    (w : WeakMiddle J K p .plane L l r R) :
    PreparedPair J K p L l t r R (Chord.image J K p) := by
  refine ⟨⟨h.toTarget,h.core,dust,frame,?_⟩,fun _ _ => rfl,fun _ _ _ _ _ _ => Filter.EventuallyEq.rfl⟩
  intro i mi j mj lt eq
  have x := frame.pieces.first mi
  have y := frame.pieces.last mj
  have b : Bond J K p j i := ⟨h.live _ y,h.live _ x,eq.symm,lt⟩
  have z := h.off _ x
  have u : OnlyWeak J K p .plane j i := mj.elim ((w i mi).1 j) ((w i mi).2 j)
  exact ⟨b,z,u (fun m => z (m.1.resolve_right (by rintro ⟨⟩))) b,
    Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

theorem Guards.ordinary_weak (g : Guards J K p .plane L a l t d r R)
    (h : OrdArc J K p L t R)
    (other : ∀ i ∈ Ico L l, ∀ j ∈ Ioo l r, d ≤ j → ¬ StraddleF J K p .plane i j) :
    WeakMiddle J K p .plane L l r R := by
  have ll := g.start.trans g.al
  have nl := h.off l ⟨ll,g.lt.le.trans h.tr.le⟩
  have nr := h.off r ⟨h.lt.le.trans g.tr.le,g.endR⟩
  intro j mj
  constructor
  · intro i mi
    rcases lt_or_ge j d with k|k
    · have n := h.off j ⟨ll.trans mj.1.le,mj.2.le.trans g.endR⟩
      intro _ b f
      exact h.core.guard h.toTarget mi.1 mi.2 mj.1 k g.dr b g.b.bond n f (g.b.ordinary nl)
    exact h.only_left mi.1 (mi.2.trans mj.1) (mj.2.le.trans g.endR) (other _ mi _ mj k)
  intro i mi _ b f
  exact h.core.guard h.toTarget g.start (g.al.trans_lt mj.1) mj.2 mi.1 mi.2 g.f.bond b nr
    (g.f.ordinary nr) f

theorem Covered.off_level (g : Covered J K p .plane L l t r R)
    (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p) (ll : L < l) (rr : r < R) :
    Movable J K p L l r R := by
  obtain ⟨a,d,u,rd⟩ := g
  have frame := h.frame ll (u.lt.trans u.tr) rr
  have w := u.ordinary_weak h (fun _ _ _ mj k => (mj.2.not_ge (rd.trans k)).elim)
  have cover : Covered J K p .plane L l t r R := ⟨_,_,u,rd⟩
  exact frame.movable (cover.ordinary (h.off _ frame.cuts.1) (h.off _ frame.cuts.2)
    rfl _ (h.prepare dust frame w))

theorem Short.off_level (g : Short J K p .plane L a l t d r R)
    (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p) (ll : L < l) (rr : r < R)
    (ne : proj J K p l ≠ proj J K p r) (q : QuietAxis J K p L t R) (finish : FinishEnds) :
    Inward J K p L l t r R := by
  have frame := h.frame ll (g.lt.trans g.tr) rr
  have w := g.toGuards.ordinary_weak h (by
    intro i mi j mj dj
    rcases (g.td.trans dj).eq_or_lt with k|k
    · intro f
      exact q i ⟨mi.1,mi.2.le.trans frame.cuts.1.2⟩ j (frame.pieces.first mj)
        (mi.2.trans mj.1) (.inr f) (f.bond.same.trans (congrArg _ k.symm))
    exact g.noF _ (Ico_subset_Icc_self mi) _ ⟨k,mj.2⟩)
  have s : ShortOrdinary J K p L a l t r R :=
    ⟨h.toTarget,h.core,frame,g.lt,g.tr,g.start,g.al,g.f,g.noF,g.noB,h.bounds,fun _ => ne,
      fun n => ⟨d,⟨g.td,g.gap⟩,g.b.bond,g.b.ordinary n⟩,
      fun _ z => q _ frame.cuts.1 _ ⟨h.lt.le,h.tr.le⟩ g.lt (.inr (z.forward
        (h.off _ ⟨h.lt.le,h.tr.le⟩))) z.1.same⟩
  rcases s.ends (.inl (h.off _ frame.cuts.1)) with z|⟨c,u,z⟩
  · exact (frame.movable (finish z (h.prepare dust frame w))).inward g.lt g.tr
  have a := u.frame frame g.lt
  exact ⟨l,⟨le_rfl,g.lt⟩,c,u.inside,a.movable (finish z (h.prepare dust a (u.weak w)))⟩

end
end Tame.Level

end
