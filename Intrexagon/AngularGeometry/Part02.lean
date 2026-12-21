module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.LocalGeometry
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Intrexagon.AngularGeometry.Part01

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.MixedArc -/
section

/-! # A common ordinary arc with lower contacts on the left and higher contacts on the right -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y u v w r s L R : ℝ} {D E V : Set ℝ}
  {A B : Pt} {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M : Strip ≃ₜ Strip} {f : ℝ → Strip}

structure MixedArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop extends OrdArc J K p L t R where
  low : ∀ i ∈ Ico L t, proj J K p i = proj J K p t → Force J K p i t
  high : ∀ i ∈ Ioc t R, proj J K p i = proj J K p t → Force J K p t i
  missing : Missing (StraddleB J K p .plane) L t R

theorem Scene.mixed_arc (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) (v : V ∈ 𝓝 t) :
    ∃ L R, MixedArc J K p L t R ∧ Icc L R ⊆ V := by
  have left : ¬ FullLeft J K t p := s.one_left l
  have right : ¬ LowRight J K t p := fun g => b.one_left g.back r.back
  have rv := eventually_nhdsWithin_iff.mp (not_frequently.mp right)
  obtain ⟨A,B,h,_⟩ := s.around univ_mem
  obtain ⟨x,⟨ax,xt⟩,g⟩ := frequently_iff.mp l (Ioo_mem_nhdsLT h.lt)
  obtain ⟨L,R,y,d⟩ := s.around (inter_mem v (inter_mem (Ioo_mem_nhds xt h.tr)
    (inter_mem (left_neighborhood left) rv)))
  have mt := y.live _ ⟨y.lt.le,y.tr.le⟩
  refine ⟨L,R,⟨y,?_,?_,?_⟩,fun _ q => (d q).1⟩
  · intro i u e
    have mi := y.track.left (Ico_subset_Icc_self u)
    rcases (y.diff_alt y.core.faithful u.1 u.2 y.tr.le e).lt_or_gt with k|k
    · exact s.mixed_down m ⟨y.live _ mi,mt,e,k⟩
    exact ((d mi).2.2.1 u.2.le (s.mixed_up m ⟨mt,y.live _ mi,e.symm,k⟩)).elim
  · intro i u e
    have mi := y.track.right (Ioc_subset_Icc_self u)
    rcases (y.diff_alt y.core.faithful y.lt.le u.1 u.2 e.symm).lt_or_gt with k|k
    · exact s.mixed_up m ⟨mt,y.live _ mi,e.symm,k⟩
    exact ((d mi).2.2.2 u.1 (s.mixed_down m ⟨y.live _ mi,mt,e,k⟩)).elim
  intro i mi j mj e
  have u := y.track.left (Ico_subset_Icc_self mi)
  have w := y.track.right (Ioc_subset_Icc_self mj)
  exact h.core.guard h.toTarget ax.le (d u).2.1.1 mi.2 mj.1 (d w).2.1.2.le
    g.1 e.bond s.off g.2 (e.ordinary (y.off _ u))

theorem MixedArc.order (h : MixedArc J K p L t R) : CentralOrder J K p L t R := by
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ a b
  have l : alt J K p i ≤ alt J K p t := mi.2.eq_or_lt.elim
    (fun e => (congrArg _ e).le) (fun g => (h.low _ ⟨mi.1,g⟩ a).1.lt.le)
  have r : alt J K p t ≤ alt J K p j := mj.1.eq_or_lt.elim
    (fun e => (congrArg _ e).le) (fun g => (h.high _ ⟨g,mj.2⟩ b).1.lt.le)
  exact l.trans r

def LeftRule (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ f, OpenHalves f L t R → LowerBy (Chord.image J K p) f (Icc L t) → LeftCut f L t

theorem MixedArc.box (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (r : FullRight J K t p) (rule : LeftRule J K p L t R) : View.BoxAt K t := by
  obtain ⟨M,ap,op,left,right⟩ := h.track.split h.order (h.misses s.dust.sparse h.missing h.order)
  have a : Above J K p t t R := fun i m n e => (h.high _ ⟨m.1.lt_of_ne n.symm,m.2⟩ e).1.lt
  have cut := s.right_rule h.toOrdArc a r _ op right
  exact h.toOrdArc.box_of_cuts (h.core.split.thin h.short h.live) ap left right op
    (rule _ op left) cut

end
end Tame.Angle
end

/-! ## Intrexagon.MixedSelect -/
section

/-! # Late backward pairs cannot approach a fixed earlier point -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r L R : ℝ}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow

theorem MixedArc.before (h : MixedArc J K p L t R) (li : L ≤ i) (ij : i < j)
    (jt : j ≤ t) (q : StraddleB J K p .plane i j) : j < t := by
  refine jt.lt_of_ne ?_
  rintro rfl
  exact q.bond.lt.not_gt (h.low _ ⟨li,ij⟩ q.bond.same.symm).1.lt

theorem MixedArc.late (h : MixedArc J K p L t R) (xt : x < t) :
    ∃ v ∈ Ioo x t, ∀ j ∈ Icc v t, ∀ i ∈ Icc L x, ¬ StraddleB J K p .plane i j := by
  apply late_exclusion xt
  intro i mi f
  have it := mi.2.trans_lt xt
  exact (h.before mi.1 it le_rfl (h.limitB mi.1 it h.tr.le f)).false

def Forward (J : Camera) (K : Knot) (p L b t : ℝ) :=
  ∃ a ∈ Ico L b, TerminalF J K p .plane (Icc L t) a b

def OftenForward (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ b in 𝓝[<] t, Forward J K p L b t

theorem MixedArc.fixed (h : MixedArc J K p L t R) (mx : x ∈ Ico L t)
    (v : ∃ᶠ i in 𝓝[<] t, Force J K p x i) : OftenForward J K p L t := by
  obtain ⟨w,⟨xw,wt⟩,g⟩ := h.late mx.2
  apply (v.and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsLT wt))).mono
  rintro i ⟨a,wi,it⟩
  have xi := xw.trans wi
  have y := h.off i ⟨mx.1.trans xi.le,it.le.trans h.tr.le⟩
  refine ⟨x,⟨mx.1,xi⟩,⟨sub_lt_sub_left xi _,a.forward y⟩,?_⟩
  intro j mj k mk d e
  have l := h.earlier (h.track.left mj) e.other.1
  exact g k ⟨wi.le.trans e.other.2,mk.2⟩ j ⟨mj.1,l⟩ d.active

end
end Tame.Angle
end

/-! ## Intrexagon.MixedMax -/
section

/-! # Late backward pairs expand unless a forward cut already works -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w L R : ℝ}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

def Backward (J : Camera) (K : Knot) (p L b t : ℝ) :=
  ∃ d ∈ Ioo b t, TerminalB J K p .plane (Ico L t) b d

def OftenBackward (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Backward J K p L i t

def OftenFree (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, proj J K p i ≠ proj J K p t ∧ OrdinaryCut J K p L i t

theorem MixedArc.options (h : MixedArc J K p L t R)
    (n : ¬ OftenForward J K p L t) (w : ¬ OftenBackward J K p L t) :
    OftenFree J K p L t := by
  intro missed
  obtain ⟨x,xt,near⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsLT h.lt) (inter_mem (not_frequently.mp n)
      (inter_mem (not_frequently.mp w) missed)))
  obtain ⟨v,⟨xv,vt⟩,away⟩ := h.late xt
  have lv := (near ⟨xv,vt⟩).1.1
  obtain ⟨l,⟨vl,lt⟩,ne,skip⟩ := h.skip lv.le vt h.tr.le (proj J K p t)
  have ll := lv.trans vl
  apply (near ⟨xv.trans vl,lt⟩).2.2.2
  refine ⟨ne,ll,lt,h.off _ ⟨ll.le,lt.le.trans h.tr.le⟩,skip,?_⟩
  intro i mi j mj g
  have ij := g.bond.apart (mi.2.trans mj.1)
  have jt := h.before mi.1 ij mj.2 g
  obtain ⟨a,ma,b,mb,ai,jb,c⟩ := h.expand (Ico_subset_Icc_self.trans h.track.left)
    ⟨mi.1,ij.trans jt⟩ ⟨mi.1.trans ij.le,jt⟩ ij (.inl g)
  have ab := ai.trans_lt (ij.trans_le jb)
  rcases c with c|c
  · have xa := lt_of_not_ge (fun e => away b ⟨vl.le.trans (mj.1.trans jb),mb.2.le⟩
      a ⟨ma.1,e⟩ c.active)
    exact (near ⟨xa,ab.trans mb.2⟩).2.2.1 ⟨b,⟨ab,mb.2⟩,c⟩
  apply (near ⟨xv.trans (vl.trans_le (mj.1.trans jb)),mb.2⟩).2.1
  refine ⟨a,⟨ma.1,ab⟩,c.pair,?_⟩
  intro u mu v mv e
  have vt := h.before mu.1 e.lt mv.2 e.active
  exact c.stop u ⟨mu.1,e.lt.trans vt⟩ v ⟨mv.1,vt⟩ e

end
end Tame.Angle
end

/-! ## Intrexagon.MixedRestore -/
section

/-! # Restoring the high terminal segment after a lower cut -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l R : ℝ} {f : ℝ → Strip} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u v : Z}

abbrev LowerMotion (f : ℝ → Strip) (L b c : ℝ) :=
  OrderedMotion f (Icc L b) (Icc b c) abovePlane

theorem LowerMotion.restore (a : LowerMotion f L b c) (εp : 0 < ε)
    (gap : ∀ i ∈ Icc L b, ∀ j ∈ Icc c t, (f i).1 + ε + ε ≤ (f j).1) :
    LowerMotion f L b t := by
  intro δ pos
  obtain ⟨M,m,k,v,u⟩ := a _ (lt_min pos εp)
  have mv (i) : |(M (f i)).1 - (f i).1| < ε := by
    have z := (k (f i)).trans_le (min_le_right _ _)
    rw [Prod.dist_eq,Real.dist_eq] at z
    exact (max_lt_iff.mp z).1
  refine ⟨M,m,fun x => (k x).trans_le (min_le_left _ _),v,?_⟩
  intro i mi j mj
  rcases le_total j c with l|l
  · exact u i mi j ⟨mj.1,l⟩
  intro _
  change (M (f i)).1 ≤ (M (f j)).1
  linarith only [gap i mi j ⟨l,mj.2⟩,(abs_lt.mp (mv i)).2,(abs_lt.mp (mv j)).1]

theorem trim_end (h : OrdArc J K p L t R) (m : b ∈ Ioo L t)
    (op : OpenHalves f L t R) (ct : ContinuousOn f (Icc L t)) :
    ∃ c ∈ Ioo b t, proj J K p c ≠ proj J K p b ∧ ∃ ε > 0,
      ∀ i ∈ Icc L b, ∀ j ∈ Icc c t, (f i).1 + ε + ε ≤ (f j).1 := by
  obtain ⟨x,mx,v⟩ := isCompact_Icc.exists_isMaxOn ⟨L,left_mem_Icc.mpr m.1.le⟩
    (ct.fst.mono (Icc_subset_Icc_right m.2.le))
  have l := op.below x ⟨mx.1,mx.2.trans_lt m.2⟩
  let ε := -(f x).1/3
  have q : (f x).1 + ε + ε < (f t).1 := by rw [op.zero]; unfold ε; linarith
  have a := (ct.fst t (right_mem_Icc.mpr h.lt.le)).eventually (lt_mem_nhds q)
  obtain ⟨u,w,⟨ut,tw⟩,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp a)
  obtain ⟨c,⟨y,z⟩,d,_⟩ := h.skip (m.1.le.trans (le_max_left _ _)) (max_lt m.2 ut) h.tr.le
    (proj J K p b)
  obtain ⟨bc,uc⟩ := max_lt_iff.mp y
  refine ⟨c,⟨bc,z⟩,d,ε,by unfold ε; linarith,?_⟩
  intro i mi j mj
  exact (add_le_add_left (add_le_add_left (v mi) ε) ε).trans
    (e ⟨uc.trans_le mj.1,mj.2.trans_lt tw⟩ ⟨(m.1.trans bc).le.trans mj.1,mj.2⟩).le

end
end Tame.Level
end

/-! ## Intrexagon.MixedLower -/
section

/-! # Terminal forward pairs and free cuts on the lower side -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w s L R : ℝ} {D : Set ℝ}
  {C : Set Pt}
open Graph Level
open Turn Stack Flow
variable {M : Strip ≃ₜ Strip} {f : ℝ → Strip}

theorem lower_motion (h : OrdArc J K p L t R) (dust : CleanPlane J K p)
    (m : b ∈ Ioo L t) (g : Forward J K p L b t ∨ OrdinaryCut J K p L b t)
    (op : OpenHalves f L t R) (low : LowerBy (Chord.image J K p) f (Icc L t)) :
    LowerMotion f L b t := by
  have post := h.plain h.track.left Subset.rfl low
  obtain ⟨c,⟨bc,ct⟩,ne,ε,pos,gap⟩ := trim_end h m op post.cont
  apply LowerMotion.restore _ pos gap
  have u : Icc L c ⊆ Icc L t := Icc_subset_Icc_right ct.le
  have sub : Icc L c ⊆ Icc L R := u.trans h.track.left
  have cut : b ∈ Ioo L c := ⟨m.1,bc⟩
  have v : OrdArc J K p L c R := ⟨⟨m.1.trans bc,ct.trans h.tr,h.rp,h.pl,h.live⟩,h.core,h.off,h.bounds⟩
  have avoid (i) (mi : i ∈ Icc L c) : f i ∉ abovePlane := (op.below i ⟨mi.1,mi.2.trans_lt ct⟩).not_ge
  have src : CutSource J K p .plane L b c (Ico L b) (Ioc b c) := by
    rcases g with ⟨a,y,q⟩|z
    · exact .forward y ⟨q.pair,fun _ x _ y => q.stop _ (u x) _ (u y)⟩
    exact .ordinary rfl ⟨z.ab,bc,z.away,z.skips,
      fun _ mi _ mj => z.miss _ mi _ (Icc_subset_Icc_right ct.le mj)⟩
  have mc := right_mem_Icc.mpr (m.1.trans bc).le
  have diff : (f c).2 ≠ (f b).2 := fun e =>
    ne ((low.fixed (u mc)).symm.trans (e.trans (low.fixed (Ioo_subset_Icc_self m))))
  obtain ⟨fr,o⟩ := (h.plain sub u low).opens v dust (.inl ⟨rfl,rfl⟩) cut src diff
    above_closed above_safe (.inr ⟨bc,le_rfl⟩) (fun _ x y => (avoid _ x y).elim)
    (fun y => (avoid _ mc y).elim)
  simpa only [insert_right_Ico cut.1.le,insert_left_Ioc cut.2.le] using fr.finish_ordered Tip.repaired o

theorem MixedArc.lower (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (g : OftenForward J K p L t ∨ OftenFree J K p L t) : LeftRule J K p L t R := by
  have q : ∃ᶠ b in 𝓝[<] t, Forward J K p L b t ∨ OrdinaryCut J K p L b t :=
    g.elim (fun v => v.mono fun _ e => Or.inl e) (fun v => v.mono fun _ e => Or.inr e.2)
  intro f op low δ pos
  obtain ⟨b,m,y⟩ := frequently_iff.mp q (Ioo_mem_nhdsLT (max_lt h.lt (sub_lt_self _ pos)))
  obtain ⟨M,a,k,z,o⟩ := lower_motion h.toOrdArc s.dust ⟨(max_lt_iff.mp m.1).1,m.2⟩ y op low δ pos
  exact ⟨b,m,M,a,k,fun _ i => z i,Or.inl o⟩

end
end Tame.Angle
end

/-! ## Intrexagon.MixedTriangle -/
section

/-! # Three pairwise weak lower returns cannot all leave the cone -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L R : ℝ} {D F V : Set ℝ}
  {A : Pt} {C H U : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip} {S T' : Set ℝ}

theorem Axis.Agrees.trans {A : Pt} {F G H : Axis} (u : F.Agrees G C A) (v : G.Agrees H C A) :
    F.Agrees H C A := by
  obtain ⟨U,a,b⟩ := u
  obtain ⟨V,k,q⟩ := v
  refine ⟨U ∩ V,inter_mem a k,?_⟩
  intro x m y n e
  have p := mul_pos (b x m.1 y n.1 e) (q x m.2 y n.2 e)
  apply pos_of_mul_pos_right _ (sq_nonneg (G.col (x-y)))
  linarith only [p]

theorem Scene.lower_sides (s : Scene J K t D C p)
    (a : Bond J K p i t) (b : Bond J K p j t)
    (d : Bond J K p i j) (w : ¬ OrdinaryFull J K p i j) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.PlacedOn J K t p i 1 ∧ F.PlacedOn J K t p j (-1) := by
  have si := angle_lower s.world.faithful s.neg a
  have sj := angle_lower s.world.faithful s.neg b
  obtain ⟨x,y,m,S,T',n,h⟩ := persistent s.regular s.neg d w
  obtain ⟨g,q⟩ := h.graph n s.sel.cover (Or.inr si) (Or.inr sj) (s.broad x y n)
  obtain ⟨u,v,_⟩ := h.sides q s.sel.cover si sj d
  refine ⟨⟨x,y,g,1,n,one_ne_zero⟩,q,?_,?_⟩
  · simpa only [Axis.PlacedOn,mul_one] using u
  simpa only [Axis.PlacedOn,mul_one] using v

def LowerWeak (J : Camera) (K : Knot) (p i j : ℝ) :=
  Bond J K p i j ∧ ¬ OrdinaryFull J K p i j

theorem Scene.triangle (s : Scene J K t D C p)
    (a : Bond J K p i t) (b : Bond J K p j t) (c : Bond J K p k t)
    (u : LowerWeak J K p i j) (v : LowerWeak J K p i k) (d : LowerWeak J K p j k)
    (x : ¬ OnCone J K t C i) (y : ¬ OnCone J K t C k) : OnCone J K t C j := by
  obtain ⟨F,f,fi,fj⟩ := s.lower_sides a b u.1 u.2
  obtain ⟨G,g,gi,gk⟩ := s.lower_sides a c v.1 v.2
  obtain ⟨H,h,hj,hk⟩ := s.lower_sides b c d.1 d.2
  have q := f.same_side g (angle_lower s.world.faithful s.neg a) a.low one_ne_zero fi gi x
  have w := g.same_side h (angle_lower s.world.faithful s.neg c) c.low
    (neg_ne_zero.mpr one_ne_zero) gk hk y
  exact f.opposite h (angle_lower s.world.faithful s.neg b) b.low (neg_ne_zero.mpr one_ne_zero)
    fj (by rwa [neg_neg]) (q.trans w) s.angle

theorem MixedArc.weak_after (h : MixedArc J K p L t R) (n : ¬ OftenForward J K p L t)
    (m : i ∈ Ico L t) (a : Bond J K p i t) :
    ∀ᶠ j in 𝓝[<] t, Bond J K p j t → LowerWeak J K p i j := by
  have z : ¬ ∃ᶠ j in 𝓝[<] t, Force J K p i j := fun u => n (h.fixed m u)
  filter_upwards [not_frequently.mp z,((alt_ct a.high).eventually
    (lt_mem_nhds a.lt)).filter_mono nhdsWithin_le_nhds] with j q l b
  have g : Bond J K p i j := ⟨a.low,b.low,a.same.trans b.same.symm,l⟩
  exact ⟨g,fun w => q ⟨g,w⟩⟩

theorem MixedArc.on_cone (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (n : ¬ OftenForward J K p L t) :
    ∀ᶠ i in 𝓝[<] t, Bond J K p i t → OnCone J K t C i := by
  by_contra z
  have w : ∃ᶠ i in 𝓝[<] t, i ∈ Ioo L t ∧ Bond J K p i t ∧ ¬ OnCone J K t C i :=
    ((not_eventually.mp z).and_eventually (eventually_mem_set.mpr (Ioo_mem_nhdsLT h.lt))).mono
      fun _ e => ⟨e.2,not_imp.mp e.1⟩
  obtain ⟨i,mi,a,p⟩ := w.exists
  have u := h.weak_after n (Ioo_subset_Ico_self mi) a
  obtain ⟨j,⟨mj,b,q⟩,d⟩ := (w.and_eventually u).exists
  obtain ⟨k,⟨_,c,r⟩,e,f⟩ := (w.and_eventually (u.and (h.weak_after n (Ioo_subset_Ico_self mj) b))).exists
  exact q (s.triangle a b c (d b) (e c) (f c) p r)

end
end Tame.Angle
end

/-! ## Intrexagon.MixedBarrier -/
section

/-! # A common open region for all lower exterior contacts -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j x v w s : ℝ} {D E : Set ℝ} {C U : Set Pt}
open Graph Level
open Engulf

theorem lower_reciprocal (n : depth J K t p < 0)
    (b : Bond J K p i j) (a : Bond J K p j t) :
    reciprocal J K t p i < reciprocal J K t p j :=
  (inv_lt_inv₀ (factor_positive n b.low (b.lt.trans a.lt)) (factor_positive n b.high a.lt)).mpr
    (factor_lt n b.low b.high b.lt)

theorem Scene.lower_cover (s : Scene J K t D C p)
    (a : Bond J K p i t) (c : IsCompact E) (n : E.Nonempty)
    (w : ∀ j ∈ E, LowerWeak J K p j i) :
    ∃ U, Side U (proj J K p t) ∧ (∀ j ∈ E, ∀ᶠ x in 𝓝 j, proj J K p x ∈ closure U) ∧
      ∀ᶠ x in 𝓝 i, proj J K p x ∉ U ∧
        (proj J K p x ∈ closure U → proj J K p x ∈ weak J K p (ordinary J K p)) := by
  have si := angle_lower s.world.faithful s.neg a
  refine s.cover_barriers c n si a.low ?_
  intro j v
  obtain ⟨d,b⟩ := w j v
  have jt : Bond J K p j t := ⟨d.low,a.high,d.same.trans a.same,d.lt.trans a.lt⟩
  exact s.barrier d b (angle_lower s.world.faithful s.neg jt) si
    (factor_positive s.neg jt.low jt.lt).ne' (lower_reciprocal s.neg d a)

end
end Tame.Angle
end

/-! ## Intrexagon.MixedWeak -/
section

/-! # Away from forward cuts the late lower returns are pairwise weak -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s L R : ℝ} {D E F : Set ℝ}
  {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {f : ℝ → Strip}

def LowQuiet (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, ∀ j ∈ Ico L t, proj J K p i = proj J K p t →
    Bond J K p i j → ¬ OrdinaryFull J K p i j

theorem MixedArc.convex_frame (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (l : LowLeft J K t p) (n : ¬ OftenForward J K p L t) :
    ∃ F : Axis, F.Shows C (proj J K t p) ∧ F.Curved (proj J K t p) := by
  obtain ⟨i,⟨⟨a,_⟩,v⟩,ni⟩ := (l.and_eventually (h.on_cone s n)).and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT h.lt)) |>.exists
  obtain ⟨j,⟨b,_⟩,w⟩ := (l.and_eventually (h.weak_after n (Ioo_subset_Ico_self ni) a)).exists
  obtain ⟨d,y⟩ := w b
  obtain ⟨u,k,_,_,_,g,_,q,_,_,o⟩ := weak_order s.sel
    (angle_lower s.world.faithful s.neg a) (angle_lower s.world.faithful s.neg b) d y (Or.inl (v a))
  have lt := lower_reciprocal s.neg d b
  have o' := (o.resolve_right (fun r => lt.not_gt r.1)).2
  rw [proj_look] at o'
  refine ⟨⟨u,k,g,1,q.nz,one_ne_zero⟩,q,?_⟩
  simpa only [Axis.Curved,one_mul] using q.strict s.angle s.view.rich s.view.faithful o'

theorem MixedArc.quiet_arc (h : MixedArc J K p L t R) (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) (n : ¬ OftenForward J K p L t) :
    ∃ L' R', MixedArc J K p L' t R' ∧ LowQuiet J K p L' t := by
  obtain ⟨F,f,c⟩ := h.convex_frame s l n
  obtain ⟨L',R',k,d⟩ := s.mixed_arc b m l r (eventually_nhdsWithin_iff.mp (h.on_cone s n))
  have on (i) (mi : i ∈ Ico L' t) (v : Bond J K p i t) : OnCone J K t C i :=
    d (k.track.left (Ico_subset_Icc_self mi)) mi.2 v
  refine ⟨L',R',k,?_⟩
  intro i mi j mj e v
  have a := (k.low _ mi e).1
  have w := (k.low _ mj (v.same.symm.trans e)).1
  have x := angle_lower s.world.faithful s.neg a
  have y := angle_lower s.world.faithful s.neg w
  exact f.comparison s.angle c s.neg x y v (Or.inl (factor_positive s.neg w.low w.lt))
    (f.on_side x (on i mi a) 1) (f.on_side y (on j mj w) (-1))

theorem Backward.off (g : Backward J K p L b t) (h : MixedArc J K p L t R)
    (q : LowQuiet J K p L t) (m : b ∈ Ioo L t) : proj J K p b ≠ proj J K p t := by
  obtain ⟨d,y,w⟩ := g
  intro e
  exact q d ⟨(m.1.trans y.1).le,y.2⟩ b (Ioo_subset_Ico_self m) (w.active.bond.same.trans e)
    w.active.bond (w.active.ordinary (h.off _ (h.track.left (Ioo_subset_Icc_self m))))

end
end Tame.Angle
end

/-! ## Intrexagon.UpperData -/
section

/-! # Data for a backward comparison with the last parameter temporarily omitted -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Engulf

structure Pending (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (L b t : ℝ) : Prop
    extends Ascent f L b t where
  off : ordinate J K p b ≠ 0
  apart : (f t).2 ≠ (f b).2
  traces : Traced J K p f (Icc L t) (Ioo b t) (Ico L b)
  fiber : CutFiber J K p f (Icc L t) (Ioc b t) (Ico L b) b

structure LocalStep (f : ℝ → Strip) (L b t : ℝ) (M : Strip ≃ₜ Strip) : Prop where
  height : ∀ x, (M x).1 = x.1
  thin : ∀ v, Thin (M ∘ f) (Icc L t) v
  center : M (f t) = f t
  cut : ∀ᶠ v in 𝓝 (f b).2, ∀ x : Strip, x.2 = v → M x = x
  kept : ∀ i ∈ Icc L t, ∀ j ∈ Icc L t, adverse f (Ioo b t) (Ico L b) i j →
    (M (f i)).2 = (M (f j)).2 → Still f (Icc L t) M i ∧ Still f (Icc L t) M j

theorem Ascent.open_pieces (h : Ascent f L b t) :
    Pieces f (Icc L t) (Ioo b t) (Ico L b) :=
  ⟨isCompact_Icc,h.cont,h.inj,h.inner,Ico_subset_Icc_self.trans h.exterior⟩

theorem Pending.errors (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p) :
    WeakErrors f (Icc L t) (Ioo b t) (Ico L b) :=
  h.traces.errors h.open_pieces dust.sparse

theorem LocalStep.at_cut (u : LocalStep f L b t M) : M (f b) = f b :=
  u.cut.self_of_nhds _ rfl

theorem LocalStep.survive (u : LocalStep f L b t M) (c : ContinuousOn f (Icc L t))
    (m : i ∈ Icc L t) (e : ((M ∘ f) i).2 = ((M ∘ f) b).2) :
    (f i).2 = (f b).2 ∧ Still f (Icc L t) M i := by
  simp only [Function.comp_apply,u.at_cut] at e
  have d := M.injective (u.cut.self_of_nhds _ e)
  have x : (f i).2 = (f b).2 := (congrArg Prod.snd d).symm.trans e
  refine ⟨x,?_⟩
  have k : Tendsto (fun j => (f j).2) (𝓝[Icc L t] i) (𝓝 (f b).2) := x ▸ c.snd i m
  exact (k.eventually u.cut).mono fun _ y => y _ rfl

theorem Pending.next (h : Pending J K p f L b t) (u : LocalStep f L b t M)
    (dust : Graph.CleanPlane J K p) : Pending J K p (M ∘ f) L b t := by
  have k := h.open_pieces
  have d := k.mapped M
  have tr : Traced J K p (M ∘ f) (Icc L t) (Ioo b t) (Ico L b) := by
    intro i mi j mj l e
    simp only [Function.comp_apply,u.height] at l
    obtain ⟨y,x⟩ := u.kept _ (k.last mj) _ (k.first mi) ⟨mj,mi,l⟩ e.symm
    simp only [Function.comp_apply,y.at_point (k.last mj),x.at_point (k.first mi)] at e
    have s := h.traces _ mi _ mj l e
    exact ⟨s.aligned,s.off,s.weak,s.high.still x,s.low.still y⟩
  have small := (tr.errors d dust.sparse).small
  rw [← adverse_bad d] at small
  refine ⟨⟨h.cut,d.cont,d.inj,u.thin,small,(u.height _).trans h.zero,
    fun _ m => (u.height _).trans_lt (h.negative _ m)⟩,h.off,?_,tr,fun e => (h.off e).elim,?_⟩
  · simpa only [Function.comp_apply,u.center,u.at_cut] using h.apart
  intro _ i mi e
  obtain ⟨v,w⟩ := u.survive h.cont mi e
  obtain ⟨a,g⟩ := h.fiber.2 h.off i mi v
  refine ⟨a.still w,?_⟩
  intro j mj y l
  simp only [Function.comp_apply,u.height] at l
  exact g j mj (u.survive h.cont mj y).1 l

theorem LocalStep.near_cut (h : EqOn M id (wall (f t).2 δ))
    (z : δ < dist (f b).2 (f t).2) :
    ∀ᶠ v in 𝓝 (f b).2, ∀ x : Strip, x.2 = v → M x = x := by
  filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds z)] with v w x e
  exact h (show x.2 ∉ ball (f t).2 δ from fun m => w.not_gt (e ▸ m))

end
end Tame.Level
end

/-! ## Intrexagon.UpperClear -/
section

/-! # Clearing open conflicts over the terminal projection -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j k x y L l r : ℝ} {f g : ℝ → Strip} {P V : Set ℝ}
  {δ ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}
open Engulf

def Unblocked (f : ℝ → Strip) (L b t : ℝ) :=
  (f t).2 ∉ ErrorFootprint f (Ioo b t) (Ico L b)

def Prepares (f : ℝ → Strip) (P : (ℝ → Strip) → Prop) :=
  ∀ ε > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M ε ∧ EqOn M id abovePlane ∧
    P (M ∘ f)

theorem Pending.unblock (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (w : ∀ i ∈ Ioo b t, (f i).2 = (f t).2 →
      (∃ j ∈ Icc L b, (f j).2 = (f t).2 ∧ (f j).1 < (f i).1) →
      ∃ V ∈ 𝓝 i, SkyAt f L b t t {t} V) :
    Prepares f (fun g => Pending J K p g L b t ∧ Unblocked g L b t) := by
  intro ε a
  obtain ⟨δ,p,l⟩ := exists_between (lt_min (dist_pos.mpr h.apart.symm) (half_pos a))
  obtain ⟨far,sm⟩ := lt_min_iff.mp l
  obtain ⟨M,g,fixed,marks,rigid⟩ := solo_repair (F := abovePlane) (b:=t) (l:=b) (r:=t) (X:={t})
    h.open_pieces (h.errors dust) h.thin ⟨rfl,singleton_subset_iff.mpr h.marks.1⟩ p
    (fun mi _ _ => mi) (fun i mi y j mj e lt => w i mi y ⟨j,Ico_subset_Icc_self mj,e,lt⟩)
  have step : LocalStep f L b t M :=
    ⟨g.height,g.thin,marks t rfl,LocalStep.near_cut g.fixed far,rigid⟩
  exact ⟨M,g.approx,fun x => (wall_small g.fixed g.height p x).trans (by linarith),
    fixed,h.next step dust,g.clear⟩

end
end Tame.Level
end

/-! ## Intrexagon.UpperSweep -/
section

/-! # A sweep near the final projection and away from the backward cut -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r : ℝ} {f g : ℝ → Strip}
  {D V : Set ℝ} {ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

def InOrderNear (f : ℝ → Strip) (L b t : ℝ) :=
  ∀ᶠ v in 𝓝 (f t).2, v ∉ ErrorFootprint f (Ioo b t) (Ico L b)

theorem Pending.uniform (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (k : u ∉ ({(f t).2,(f b).2} : Set Z)) :
    UniformAt f (Icc L t) (adverse f (Ioo b t) (Ico L b)) u := by
  obtain ⟨a,r⟩ := interval_ranks (s:=L) (t:=t) (show u ≠ (f b).2 from fun e => k (.inr e))
  have d : Disjoint (Ioo b t) (Ico L b) := disjoint_left.mpr fun _ x y => x.1.not_gt y.2
  refine weak_uniform h.open_pieces d ?_ a (h.errors dust).cones
  intro i mi
  have it := mi.1.2.lt_of_ne (fun e => k (Or.inl (mi.2.symm.trans (by rw [e]))))
  filter_upwards [r i mi,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds it)]
    with j z mj jt
  exact ⟨fun m => ⟨(z.mp ⟨m.1,mj.2⟩).1,it⟩,fun m => ⟨(z.mpr ⟨m.1,mi.1.2⟩).1,jt⟩⟩

theorem Pending.sweep (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (o : Unblocked f L b t) :
    Prepares f (fun g => Pending J K p g L b t ∧ InOrderNear g L b t) := by
  let S := adverse f (Ioo b t) (Ico L b)
  obtain ⟨U,V,ou,ov,dis,a,c,cov⟩ := h.small.separate isClosed_singleton isClosed_singleton
    (disjoint_singleton.mpr h.apart)
  have mt : (f t).2 ∈ U := a rfl
  have mb : (f b).2 ∈ V := c rfl
  have cl := compact_bad isCompact_Icc h.cont S
  have td := thin_closure isCompact_Icc h.cont h.small
    ((finite_singleton (f b).2).insert (f t).2) (fun _ => h.uniform dust)
  have plan (v) (m : v ∈ closure (bad f (Icc L t) S) ∩ (U \ {(f t).2})) :
      UniformAt f (Icc L t) S v ∧ Clear.Free f (Icc L t) abovePlane v := by
    have n : v ≠ (f t).2 := m.2.2
    refine ⟨h.uniform dust (fun e => e.elim n fun x =>
      disjoint_left.mp dis m.2.1 ((show v = (f b).2 from x).symm ▸ mb)),?_⟩
    intro i mi e
    rcases mi.1.2.eq_or_lt with eq|l
    · subst i; exact n mi.2.symm
    exact (h.negative _ ⟨mi.1.1,l⟩).not_ge e
  intro ε pos
  obtain ⟨D,d,M,g,sm⟩ := global_sweep (h.cut.1.trans h.cut.2) h.cont h.inj h.thin above_closed
    h.small cl td (ou.sdiff isClosed_singleton) plan pos
  have fixed (x : Strip) (m : x.2 ∈ V) : M x = x :=
    g.outside _ (fun y => disjoint_left.mp dis (d y).1 m)
  have ct : M (f t) = f t := g.fixed h.zero.ge
  have past {i j} (mi : i ∈ Icc L t) (mj : j ∈ Icc L t) (y : S i j)
      (e : (M (f i)).2 = (M (f j)).2) :
      M (f i) = f i ∧ M (f j) = f j ∧ (f i).2 ∈ V ∧ (f j).2 ∈ V := by
    obtain ⟨x,z,q⟩ := g.remaining i mi j mj y e
    rw [x,z] at e
    have bad' : (f i).2 ∈ bad f (Icc L t) S := ⟨i,mi,j,mj,y,rfl,e.symm⟩
    have n : (f i).2 ≠ (f t).2 := by
      intro u
      exact o ⟨j,⟨y.2.1,i,y.1,y.2.2,e.symm⟩,e.symm.trans u⟩
    have t' : (f i).2 ∈ V := (cov bad').resolve_left (fun b => q ⟨subset_closure bad',b,n⟩)
    exact ⟨x,z,t',e ▸ t'⟩
  have step : LocalStep f L b t M := by
    refine ⟨g.height,g.thin h.thin ordConnected_Icc,ct,?_,?_⟩
    · filter_upwards [ov.mem_nhds mb] with v m x e
      exact fixed x (e.symm ▸ m)
    intro i mi j mj y e
    obtain ⟨_,_,s,t⟩ := past mi mj y e
    exact ⟨((h.cont.snd i mi).eventually (ov.mem_nhds s)).mono (fun _ => fixed _),
      ((h.cont.snd j mj).eventually (ov.mem_nhds t)).mono (fun _ => fixed _)⟩
  refine ⟨_,g.approx,sm,g.fixed,h.next step dust,?_⟩
  unfold InOrderNear
  rw [Function.comp_apply,ct]
  filter_upwards [ou.mem_nhds mt] with v z
  rintro ⟨j,⟨mj,i,mi,l,e⟩,rfl⟩
  simp only [Function.comp_apply,g.height] at l
  obtain ⟨_,y,_,w⟩ := past (h.open_pieces.last mi) (h.open_pieces.first mj) ⟨mi,mj,l⟩ e.symm
  simp only [Function.comp_apply,y] at z
  exact disjoint_left.mp dis z w

end
end Tame.Level
end

/-! ## Intrexagon.UpperTip -/
section

/-! # The last parameter is a single tip above the exterior visits -/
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

/-! ## Intrexagon.UpperPush -/
section

/-! # Extending a planar separation over the band of exterior heights -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Tip
variable {G : Z ≃ₜ Z} {X : Set Z} {ρ : ℝ}

structure EndPush (f : ℝ → Strip) (L b t l a c r ρ : ℝ) (X : Set Z)
    (G : Z ≃ₜ Z) (M : Strip ≃ₜ Strip) : Prop where
  shuttle : Shuttle M (f t).2 l r ρ
  tiny : ρ < dist (f b).2 (f t).2
  ext : ∀ j ∈ Icc L b, dist (f j).2 (f t).2 < ρ → (f j).1 ∈ Ioo a c
  core : ∀ i ∈ Icc b t, dist (f i).2 (f t).2 < ρ →
    (f i).1 < l ∨ (r < (f i).1 ∧ (f i).2 ∈ X)
  acts : ∀ x : Strip, x.1 ∈ Ioo a c → (M x).2 = G x.2
  separate : ∀ j ∈ Icc L b, G (f j).2 ∉ X
  tip : (f t).2 ∈ X

theorem Pending.push (h : Pending J K p f L b t) (o : InOrderNear f L b t)
    (g : TipGap f L b t l a c r) (p : 0 < δ) :
    ∃ ρ > 0, ρ < δ/2 ∧ ∃ X G M, EndPush f L b t l a c r ρ X G M := by
  obtain ⟨X,y⟩ := h.tip o g
  let E := shadow f (Icc L b)
  have k := h.cont.mono h.exterior
  have comp : IsCompact E := isCompact_Icc.image_of_continuousOn k.snd
  have conn : IsPreconnected E := isPreconnected_Icc.image _ k.snd
  obtain ⟨i,mi,ne⟩ := Tip.separates (h.thin (f t).2) h.cut.1 h.exterior
  have more : ∃ v ∈ E, v ≠ (f t).2 := ⟨_,⟨i,mi,rfl⟩,ne⟩
  obtain ⟨α,pa,near⟩ := Tip.localize (p := fun i => (f i).1 ∈ Ioo a c)
    (v := (f t).2) isCompact_Icc k.snd
    (fun j m e => (k.fst j m).eventually (Ioo_mem_nhds (g.near j m e) (g.all j m)))
  obtain ⟨β,pb,core⟩ := y.near
  obtain ⟨ρ,pos,m⟩ := exists_between (lt_min (lt_min pa pb)
    (lt_min (half_pos p) (dist_pos.mpr h.apart.symm)))
  obtain ⟨⟨v,w⟩,d,z⟩ := (lt_min_iff.mp m).imp lt_min_iff.mp lt_min_iff.mp
  obtain ⟨G,ag,sp,clear⟩ := Tip.separate comp conn g.hit more y.tip y.once ρ pos
  obtain ⟨s,t',q,full,off⟩ := cutoff g.la g.cr
  obtain ⟨M,ap,e⟩ := sp.taper ag pos t' (fun x => (q x).1)
  refine ⟨ρ,pos,d,X,G,M,⟨ap,?_,?_,?_⟩,z,fun _ m u => near _ m (u.trans v),
    fun _ m u => core _ m (u.trans w),?_,fun j m => clear _ ⟨j,m,rfl⟩,?_⟩
  · intro x
    rw [e,tube]
  · intro x n
    rw [e,tube,off _ n]
    simp [pinch]
  · intro x n
    rw [e,tube,sp.pinch_fixed (by rw [abs_of_nonneg (q _).1]; exact (q _).2) n]
  · intro x u
    rw [e,tube,full _ (Ioo_subset_Icc_self u),pinch_one]
  obtain ⟨g',x,y',z',xz,v',_,rfl,k',_⟩ := y.tip
  exact ⟨y',v'.elim (fun e => e ▸ left_mem_Icc.mpr xz.le) (fun e => e ▸ right_mem_Icc.mpr xz.le),k'⟩

theorem EndPush.inner (u : EndPush f L b t l a c r ρ X G M)
    (m : i ∈ Icc b t) : M (f i) = f i := by
  rcases lt_or_ge (dist (f i).2 (f t).2) ρ with d|d
  · exact u.shuttle.out _ (fun y => (u.core i m d).elim (fun e => e.not_gt y.1)
      (fun e => e.1.not_gt y.2))
  exact u.shuttle.stop _ d

theorem EndPush.thin (u : EndPush f L b t l a c r ρ X G M) (h : Ascent f L b t) :
    ∀ v, Thin (M ∘ f) (Icc L t) v := by
  apply thin_of_changed ordConnected_Icc h.thin
  intro i mi n
  have ib := lt_of_not_ge fun z => n (u.inner ⟨z,mi.2⟩)
  have d := lt_of_not_ge (fun v => n (u.shuttle.stop _ v))
  have y := u.ext i ⟨mi.1,ib.le⟩ d
  exact ⟨G,((h.cont.fst i mi).eventually (isOpen_Ioo.mem_nhds y)).mono fun _ => u.acts _⟩

end
end Tame.Level
end

/-! ## Intrexagon.UpperFinish -/
section

/-! # The last parameter can now be included in every comparison -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {ε : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}
open Tip
variable {G : Z ≃ₜ Z} {X : Set Z} {ρ : ℝ}

def Sealed (f : ℝ → Strip) (L b t : ℝ) :=
  (f t).2 ∉ shadow f (Icc L b)

theorem EndPush.sealed (u : EndPush f L b t l a c r ρ X G M) (p : 0 < ρ)
    (bt : b < t) : Sealed (M ∘ f) L b t := by
  rintro ⟨j,mj,e⟩
  simp only [Function.comp_apply,u.inner (right_mem_Icc.mpr bt.le)] at e
  rcases lt_or_ge (dist (f j).2 (f t).2) ρ with d|d
  · rw [u.acts _ (u.ext _ mj d)] at e
    exact u.separate j mj (e.symm ▸ u.tip)
  rw [u.shuttle.stop _ d] at e
  exact d.not_gt (by rw [e,dist_self]; exact p)

theorem EndPush.step (u : EndPush f L b t l a c r ρ X G M)
    (h : Ascent f L b t) (la : l < a)
    (z : ∀ v ∈ closedBall (f t).2 ρ, v ∉ ErrorFootprint f (Ioo b t) (Ico L b)) :
    LocalStep f L b t M := by
  have wall' : EqOn M id (wall (f t).2 ρ) := fun _ n => u.shuttle.stop _ (not_lt.mp n)
  refine ⟨u.shuttle.vertical,u.thin h,u.inner (right_mem_Icc.mpr h.cut.2.le),
    LocalStep.near_cut wall' u.tiny,?_⟩
  rintro j mj i mi ⟨q,d,e⟩ y
  rw [u.inner (Ioo_subset_Icc_self d)] at y
  have far : ρ ≤ dist (f j).2 (f t).2 := by
    by_contra! m
    have a' := u.ext j (Ico_subset_Icc_self q) m
    have s := u.shuttle.stays m
    rw [y] at s
    rcases u.core i (Ioo_subset_Icc_self d) s with v|v
    · exact la.not_ge (a'.1.trans (e.trans v)).le
    rw [u.acts _ a'] at y
    exact u.separate j (Ico_subset_Icc_self q) (y.symm ▸ v.2)
  rw [u.shuttle.stop _ far] at y
  have gt : ρ < dist (f i).2 (f t).2 := lt_of_not_ge fun n =>
    z _ n ⟨i,⟨d,j,q,e,y.symm⟩,rfl⟩
  have fixed {j : ℝ} (m : j ∈ Icc L t) (a : ρ < dist (f j).2 (f t).2) :
      Still f (Icc L t) M j := by
    filter_upwards [((h.cont.snd j m).dist tendsto_const_nhds).eventually (lt_mem_nhds a)]
      with k v using u.shuttle.stop _ v.le
  exact ⟨fixed mj (y.symm ▸ gt),fixed mi gt⟩

theorem Pending.seal (h : Pending J K p f L b t) (dust : Graph.CleanPlane J K p)
    (o : InOrderNear f L b t) :
    Prepares f (fun g => Pending J K p g L b t ∧ Sealed g L b t) := by
  intro ε a
  by_cases hit : (f t).2 ∈ shadow f (Icc L b)
  swap
  · exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun _ => (dist_self _).trans_lt a,fun _ _ => rfl,h,hit⟩
  obtain ⟨l,x,c,r,g⟩ := h.tip_gap o hit
  obtain ⟨γ,p,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_iff.mp o)
  obtain ⟨ρ,pos,q,X,G,M,u⟩ := h.push o g (lt_min a p)
  have le := q.le.trans (half_le_self (lt_min a p).le)
  have z : ∀ y ∈ closedBall (f t).2 ρ, y ∉ ErrorFootprint f (Ioo b t) (Ico L b) :=
    fun _ n => v (closedBall_subset_closedBall (le.trans (min_le_right _ _)) n)
  exact ⟨M,u.shuttle.approx,fun w => (u.shuttle.small (lt_min a p) q.le w).trans_le (min_le_left _ _),
    fun _ m => u.shuttle.out _ (fun y => g.neg.not_ge (le_trans m y.2.le)),
    h.next (u.step h.toAscent g.la z) dust,u.sealed pos h.cut.2⟩

theorem Pending.close (h : Pending J K p f L b t) (v : OrdArc J K p L t R)
    (dust : Graph.CleanPlane J K p) (src : Angle.Backward J K p L b t)
    (off : proj J K p b ≠ proj J K p t) (e : Sealed f L b t) :
    ClosedMotion f L b t abovePlane := by
  have d : SplitAt L b t (Ioc b t) (Ico L b) := .inr ⟨rfl,rfl⟩
  have k := d.pieces h.cut h.cont h.inj
  have lock : ∀ i ∈ Icc L t, f i ∈ abovePlane → i = t :=
    fun _ m a => m.2.eq_or_lt.resolve_right (fun l => (h.negative _ ⟨m.1,l⟩).not_ge a)
  have fr : HalfFrame f L b t t (Ioc b t) (Ico L b) abovePlane := by
    refine ⟨h.cut,d,k,h.thin,above_closed,above_safe,(h.negative b (Ioo_subset_Ico_self h.cut)).not_ge,
      lock,?_,?_⟩
    · intro i m a eq
      exact (h.apart ((congrArg (fun x => (f x).2) (lock _ (k.first m) a)).symm.trans eq)).elim
    intro i m a
    exact ((m.2.trans h.cut.2).ne (lock _ (k.last m) a)).elim
  have tr : Traced J K p f (Icc L t) (Ioc b t) (Ico L b) := by
    intro i mi j mj l eq
    rcases mi.2.eq_or_lt with z|z
    · subst i; exact (e ⟨_,Ico_subset_Icc_self mj,eq.symm⟩).elim
    exact h.traces i ⟨mi.1,z⟩ _ mj l eq
  have data : OrdinaryData J K p L t R L b t f (Ioc b t) (Ico L b) abovePlane := by
    refine ⟨v.toTarget,v.core,dust,.inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl,off.symm,src⟩,
      fr,.inl h.zero.ge,?_,fun _ => h.apart,tr,tr.errors k dust.sparse,h.fiber⟩
    rintro _ ⟨i,⟨_,j,mj,_,eq⟩,a⟩
    exact e ⟨j,Ico_subset_Icc_self mj,eq.symm.trans a⟩
  exact fr.finish Tip.repaired (Clear.prepared.clear data)

end
end Tame.Level
end

/-! ## Intrexagon.MixedUpper -/
section

/-! # Composition of the three local preparations for a backward cut -/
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

/-! ## Intrexagon.AngularMixed -/
section

/-! # Opposite sides for the two height types and the resulting boxes -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b k z r s L R : ℝ} {D E : Set ℝ} {C : Set Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow

theorem Scene.oriented (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p)
    (l : LowLeft J K t p) (r : FullRight J K t p) : View.BoxAt K t := by
  obtain ⟨L,R,h,_⟩ := s.mixed_arc b m l r univ_mem
  by_cases n : OftenForward J K p L t
  · exact h.box s r (h.lower s (.inl n))
  obtain ⟨L',R',k,q⟩ := h.quiet_arc s b m l r n
  apply k.box s r
  by_cases n' : OftenForward J K p L' t
  · exact k.lower s (.inl n')
  by_cases z : OftenBackward J K p L' t
  · exact k.upper s q z
  exact k.lower s (.inr (k.options n' z))

theorem Scene.mixed (s : Scene J K t D C p)
    (b : Scene J K.back (backwards t) E C (-p)) (m : ¬ Higher J K t p) :
    View.BoxAt K t := by
  obtain ⟨l|l,r|r⟩ := s.mixed_types m
  · exact (s.one_left l r).elim
  · exact s.oriented b m l r
  · have g : Scene J K.back.back (backwards (backwards t)) D C (- -p) := by
      simpa only [back_twice,neg_neg,back_back] using s
    apply View.box_back_iff.mp
    exact b.oriented g (fun n => m (by simpa only [back_twice,neg_neg,back_back]
      using n.back)) l.back r.back
  · exact (b.one_left l.back r.back).elim

end
end Tame.Angle
end

/-! ## Intrexagon.AngularFinish -/
section

/-! # A failure of the local box condition forces planar windows -/
namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t b z w s : ℝ} {I D V : Set ℝ} {C : Set Pt}

theorem signed_box_trace : View.SignedBoxTrace := by
  intro K t no fail I w
  by_contra h
  have z : Bent K t I := fun V sub win hv => h ⟨V,sub,win,hv⟩
  obtain ⟨J,D,C,p,s,b⟩ := both_scenes w z no fail
  exact fail ((em (Higher J K t p)).elim (s.only_higher b) (s.mixed b))

theorem box_trace : View.BoxTrace :=
  fun K t no => signed_box_trace K t (fun h => no h.inscribed)

end
end Tame.Angle
end

end
