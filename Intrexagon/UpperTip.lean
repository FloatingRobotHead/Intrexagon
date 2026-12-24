module

public import Intrexagon.UpperSweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r : ℝ} {f g : ℝ → Strip} {u v : Z}
open Tip

structure TipGap (f : ℝ → Strip) (L b t l a c r : ℝ) : Prop where
  cut : b ∈ Ioo L t
  hit : (f t).2 ∈ shadow f (Icc L b)
  la : l < a
  cr : c < r
  neg : r < 0
  all : ∀ j ∈ Icc L b, (f j).1 < c
  near : ∀ j ∈ Icc L b, (f j).2 = (f t).2 → a < (f j).1
  low : ∀ i ∈ Ico b t, (f i).2 = (f t).2 → (f i).1 < l

theorem Ascent.closed_inner (h : Ascent f L b t) : Icc b t ⊆ Icc L t :=
  Icc_subset_Icc h.cut.1.le le_rfl

theorem Pending.tip_gap (h : Pending J K p f L b t) (o : InOrderNear f L b t)
    (hit : (f t).2 ∈ shadow f (Icc L b)) :
    ∃ l a c r, TipGap f L b t l a c r := by
  have comp := visits_compact isCompact_Icc (h.cont.mono h.exterior) (f t).2
  have vn : (visits f (Icc L b) (f t).2).Nonempty := by
    obtain ⟨i,m,e⟩ := hit
    exact ⟨i,m,e⟩
  obtain ⟨j,mj,p⟩ := comp.exists_isMinOn vn (h.cont.fst.mono (fun _ v => h.exterior v.1))
  obtain ⟨k,mk,q⟩ := isCompact_Icc.exists_isMaxOn ⟨j,mj.1⟩ (h.cont.fst.mono h.exterior)
  obtain ⟨c,kc,cn⟩ := exists_between (h.negative k ⟨mk.1,mk.2.trans_lt h.cut.2⟩)
  obtain ⟨r,cr,rn⟩ := exists_between cn
  have jb := mj.1.2.lt_of_ne (fun d => h.apart (mj.2.symm.trans (by rw [d])))
  have miss : f j ∉ f '' Icc b t := by
    rintro ⟨i,m,e⟩
    exact jb.not_ge ((h.inj (h.closed_inner m) (h.exterior mj.1) e) ▸ m.1)
  obtain ⟨ρ,u,y⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isCompact_Icc.image_of_continuousOn (h.cont.mono h.closed_inner)).isClosed.isOpen_compl.mem_nhds miss)
  obtain ⟨a,la,aj⟩ := exists_between (sub_lt_self (f j).1 u)
  refine ⟨_,_,_,_,h.cut,hit,la,cr,rn,fun _ m => (q m).trans_lt kc,
    fun i m e => aj.trans_le (p (show i ∈ visits f (Icc L b) (f t).2 from ⟨m,e⟩)),?_⟩
  intro i mi e
  have bi := mi.1.lt_of_ne (fun d => h.apart (e.symm.trans (by rw [d])))
  have ord : (f i).1 ≤ (f j).1 := le_of_not_gt fun v =>
    (show (f t).2 ∉ ErrorFootprint f (Ioo b t) (Ico L b) from o.self_of_nhds)
      ⟨i,⟨⟨bi,mi.2⟩,j,⟨mj.1.1,jb⟩,v,e.trans mj.2.symm⟩,e⟩
  by_contra! n
  apply y _ (mem_image_of_mem f (Ico_subset_Icc_self mi))
  rw [mem_closedBall,Prod.dist_eq,e,mj.2,dist_self,max_le_iff,Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr ord)]
  exact ⟨by linarith,u.le⟩

structure ShortEnd (f : ℝ → Strip) (b t l r : ℝ) (E X : Set Z) : Prop where
  tip : SoleTip X (f t).2
  once : E ∩ X ⊆ {(f t).2}
  near : ∃ ρ > 0, ∀ i ∈ Icc b t, dist (f i).2 (f t).2 < ρ →
    (f i).1 < l ∨ (r < (f i).1 ∧ (f i).2 ∈ X)

theorem Pending.tip (h : Pending J K p f L b t) (o : InOrderNear f L b t)
    (g : TipGap f L b t l a c r) :
    ∃ X, ShortEnd f b t l r (shadow f (Icc L b)) X := by
  have k := h.cont.mono h.closed_inner
  have mt := right_mem_Icc.mpr h.cut.2.le
  obtain ⟨j,mj,e⟩ := g.hit
  have lr := g.la.trans ((g.near j mj e).trans ((g.all _ mj).trans g.cr))
  have z : r < (f t).1 := g.neg.trans_eq h.zero.symm
  have gap : ∀ᶠ i in 𝓝[Icc b t] t, b < i ∧ r < (f i).1 ∧
      (f i).2 ∉ ErrorFootprint f (Ioo b t) (Ico L b) ∧ (f i).2 ≠ (f b).2 :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.cut.2))
      (((k.fst t mt).eventually (lt_mem_nhds z)).and
        (((k.snd t mt).eventually o).and ((k.snd t mt).eventually_ne h.apart)))
  obtain ⟨x,y,xy,d,n,w⟩ := Tip.window h.cut.2 mt gap
  have yt := (d (right_mem_Icc.mpr xy.le)).2.antisymm (mem_of_mem_nhdsWithin mt n).2
  subst y
  let X := shadow f (Icc x t)
  refine ⟨X,⟨fun i => (f i).2,x,t,t,xy,Or.inr rfl,k.snd.mono d,rfl,rfl,?_⟩,?_,?_⟩
  · intro i mi a
    exact mi.2.eq_or_lt.resolve_right fun it =>
      lr.not_gt ((w i mi).2.1.trans (g.low i ⟨(w i mi).1.le,it⟩ a))
  · rintro _ ⟨⟨v,mv,y⟩,i,mi,rfl⟩
    rcases mi.2.eq_or_lt with a|a
    · subst i; rfl
    have u := (w i mi)
    have vb := mv.2.lt_of_ne (fun e => u.2.2.2 (y.symm.trans (by rw [e])))
    exact (u.2.2.1 ⟨i,⟨⟨u.1,a⟩,v,⟨mv.1,vb⟩,
      (g.all v mv).trans (g.cr.trans u.2.1),y.symm⟩,rfl⟩).elim
  apply Tip.localize (p:=fun i => (f i).1 < l ∨ (r < (f i).1 ∧ (f i).2 ∈ X)) isCompact_Icc k.snd
  intro i mi e
  rcases mi.2.eq_or_lt with q|q
  · subst i
    exact (eventually_mem_set.mpr n).mono fun j m => Or.inr ⟨(w _ m).2.1,j,m,rfl⟩
  exact ((k.fst i mi).eventually (gt_mem_nhds (g.low i ⟨mi.1,q⟩ e))).mono fun _ a => Or.inl a

end
end Tame.Level

end
