module

public import Intrexagon.UpperFinish

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l R : ℝ} {f g : ℝ → Strip}
  {D : Set ℝ} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

theorem Prepares.close {T : (ℝ → Strip) → Prop} (a : Prepares f T)
    (k : ∀ g, T g → ClosedMotion g L b t abovePlane) : ClosedMotion f L b t abovePlane := by
  intro δ p
  obtain ⟨M,x,s,e,v⟩ := a _ (half_pos p)
  obtain ⟨N,y,w,j,o⟩ := k _ v _ (half_pos p)
  exact ⟨_,x.trans y,small_pair s w,fixed_trans e j,o⟩

end
end Tame.Level

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w s L R : ℝ} {D E : Set ℝ}
  {C U : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

theorem MixedArc.upper_motion (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (q : LowQuiet J K p L t) (m : b ∈ Ioo L t) (src : Backward J K p L b t)
    (op : OpenHalves f L t R) (low : LowerBy (Chord.image J K p) f (Icc L t)) :
    ClosedMotion f L b t abovePlane := by
  have sub := h.track.left
  have ne := src.off h q m
  have k : Pieces f (Icc L t) (Ioo b t) (Ico L b) := by
    apply Pieces.lower _ low
    exact ⟨isCompact_Icc,h.track.cont.mono sub,h.track.inj.mono sub,
      fun _ v => ⟨(m.1.trans v.1).le,v.2.le⟩,fun _ v => ⟨v.1,(v.2.trans m.2).le⟩⟩
  have same (i) : SameView J K p f (Icc L t) i :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ m => low.fixed m
  have see {i j} (mi : i ∈ Icc L t) (mj : j ∈ Icc L t)
      (lt : (f j).1 < (f i).1) (e : (f i).2 = (f j).2) : Bond J K p j i := by
    have eq := (low.fixed mj).symm.trans (e.symm.trans (low.fixed mi))
    exact ⟨h.live _ (sub mj),h.live _ (sub mi),eq,(low.before mj mi eq).mp lt⟩
  have tr : Traced J K p f (Icc L t) (Ioo b t) (Ico L b) := by
    obtain ⟨d,y,g⟩ := src
    intro i mi j mj lt e
    have a := see (k.first mi) (k.last mj) lt e
    have w := h.no_opposition g ⟨mj.1,mj.2.trans m.2⟩ ⟨(m.1.trans mi.1).le,mi.2⟩ mj.1
      mj.2 mi.1 (mi.2.trans h.tr).le (y.2.trans h.tr).le a
    exact ⟨a,h.off _ (sub (k.first mi)),w,same i,same j⟩
  have off := h.off b (sub (Ioo_subset_Icc_self m))
  have mt := right_mem_Icc.mpr h.lt.le
  have et : (f t).2 = proj J K p t := low.fixed mt
  have data : Pending J K p f L b t := by
    have small := (tr.errors k s.dust.sparse).small
    rw [← Clear.adverse_bad k] at small
    refine ⟨⟨m,k.cont,k.inj,?_,small,op.zero,op.below⟩,off,?_,tr,fun v => (off v).elim,?_⟩
    · exact fun z => thin_on (fun _ m => (low.fixed m).symm)
        ((h.core.split.thin h.short h.live z).mono sub)
    · exact fun e => ne ((low.fixed (Ioo_subset_Icc_self m)).symm.trans (e.symm.trans et))
    exact fun _ i mi e => ⟨same i,fun _ mj z lt => see mi mj lt (e.trans z.symm)⟩
  suffices u : Prepares f (fun g => Pending J K p g L b t ∧ Unblocked g L b t) by
    exact u.close fun _ d => (d.1.sweep s.dust d.2).close fun _ g =>
      (g.1.seal s.dust g.2).close fun _ v => v.1.close h.toOrdArc s.dust src ne v.2
  apply data.unblock s.dust
  intro i mi y o
  apply data.solo_gap s.dust.sparse mi y o
  intro E c n e
  have z : i ∈ Ico L t := ⟨(m.1.trans mi.1).le,mi.2⟩
  have a := (h.low i z ((low.fixed (k.first mi)).symm.trans (y.trans et))).1
  have w (j) (mj : j ∈ E) : LowerWeak J K p j i := by
    obtain ⟨d,u,l⟩ := e j mj
    have v := see (k.first mi) (data.exterior d) l (y.trans u.symm)
    exact ⟨v,q _ ⟨d.1,d.2.trans_lt m.2⟩ i z (v.same.trans a.same) v⟩
  obtain ⟨U,side,arm,edge⟩ := s.lower_cover a c n w
  refine ⟨U,et.symm ▸ side,?_,?_⟩
  · intro j mj
    filter_upwards [self_mem_nhdsWithin,(arm j mj).filter_mono nhdsWithin_le_nhds] with x m g
    exact (low.fixed m).symm ▸ g
  filter_upwards [isOpen_Ioo.mem_nhds mi,edge] with x v g
  have f0 : (f x).2 = proj J K p x := low.fixed (k.first v)
  rwa [f0]

theorem MixedArc.upper (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (q : LowQuiet J K p L t) (g : OftenBackward J K p L t) : LeftRule J K p L t R := by
  intro f op low δ pos
  obtain ⟨b,m,y⟩ := frequently_iff.mp g (Ioo_mem_nhdsLT (max_lt h.lt (sub_lt_self _ pos)))
  refine ⟨b,m,(h.upper_motion s q ⟨(max_lt_iff.mp m.1).1,m.2⟩ y op low).left δ pos⟩

end
end Tame.Angle

end
