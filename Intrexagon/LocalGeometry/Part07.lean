module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.Foundations
public import Intrexagon.TrefoilGeometry
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UrysohnsLemma
public import Intrexagon.LocalGeometry.Part06

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.FullDirection -/
section

/-!
# The right guard forbids every direction occurring in the middle when full
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem Access.unturn (h : Access J K.back (-p) k s (backwards i) (backwards j)) :
    Access J K p k s i j := by
  simpa only [back_twice,neg_neg,back_back] using h.back

theorem turned_full (h : Full (level J K p k) i j) :
    Full (level J K.back (-p) k) (backwards i) (backwards j) :=
  ⟨Access.back (s := true) h.1,Access.back (s := false) h.2⟩

theorem Seen.turn (z : Seen (level J K p k) s i j) :
    Seen (level J K.back (-p) k) s (backwards j) (backwards i) := by
  obtain ⟨x,m,p⟩ := z
  exact ⟨backwards x,⟨sub_lt_sub_left m.2 _,sub_lt_sub_left m.1 _⟩,by rwa [oriented_back]⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.reverse_guard :
    ∃ w, LeftCover J K.back (-p) (backwards t) m k w
        (backwards R) (backwards r) (backwards l) (backwards a) (backwards L) := by
  obtain ⟨w,v⟩ := q.chosen
  exact ⟨backwards w,q.tgt.back,q.sur.back,q.dist.1,v.back,
    sub_lt_sub_left q.frame.gap _,sub_le_sub_left q.al _,sub_le_sub_left q.la _,q.active⟩

theorem AtRight.full_rule (v : Full (level J K p k) a r)
    (z : Seen (level J K p k) s l r) :
    OpenRule J K p k (Ioo l r) (Ioc r R) s := by
  obtain ⟨w,g⟩ := q.reverse_guard
  have y : ordinate J K.back (-p) (backwards r) = k := (back_ordinate _ _ _ _).trans q.eq
  apply (g.full_rule (s := s) y (turned_full v) (z.widen q.al le_rfl).turn).unturn
  · rintro i ⟨li,ir⟩
    exact ⟨sub_lt_sub_left ir _,sub_lt_sub_left (q.al.trans_lt li) _⟩
  rintro j ⟨rj,jr⟩
  exact g.extend ⟨sub_le_sub_left jr _,sub_lt_sub_left rj _⟩

theorem AtRight.nonfull (n : ¬ Full (level J K p k) a r) :
    ∃ s, Access J K p k s a r ∧ ¬ Plus (orients s (level J K p k)) r ∧
      (∀ b, ¬ Facing (orients b (level J K p k)) (Ioo l r) r) ∧
      OpenRule J K p k (Ioo l r) (Ioc r R) s ∧
      WingPlan J K p k l r (Ioc r R) s := by
  obtain ⟨w,g⟩ := q.reverse_guard
  have y : ordinate J K.back (-p) (backwards r) = k := (back_ordinate _ _ _ _).trans q.eq
  have no : ¬ Full (level J K.back (-p) k) (backwards a) (backwards r) :=
    fun h => n ⟨Access.unturn (s := true) h.1,Access.unturn (s := false) h.2⟩
  obtain ⟨s,h,u,v⟩ := active_side (g.active.act y g.signed) no
  have av : Access J K p k s a r := Access.unturn u
  have nz : ¬ Plus (orients s (level J K p k)) r := fun a0 => v (plus_turn a0)
  have turn0 : MapsTo backwards (Ioo l r) (Ioo (backwards r) (backwards l)) := by
    rintro i ⟨li,ir⟩
    exact ⟨sub_lt_sub_left ir _,sub_lt_sub_left li _⟩
  have flat (b) : ¬ Facing (orients b (level J K p k)) (Ioo l r) r :=
    fun z => Initial.quiet_right h v _ (z.turn turn0)
  have rule : OpenRule J K p k (Ioo a r) (Ioc r R) s := by
    intro i mi j mj b e z
    have x := g.ordered (show backwards i ∈ Ioo (backwards r) (backwards a) from
      ⟨sub_lt_sub_left mi.2 _,sub_lt_sub_left mi.1 _⟩)
      (g.extend ⟨sub_le_sub_left mj.2 _,sub_lt_sub_left mj.1 _⟩)
    have lk := g.active.bond.link b.back x y ((back_ordinate _ _ _ _).trans e)
    exact g.survey.absent (g.anchor.initial_guard lk h u z.back)
  have o := rule.shrink (Ioo_subset_Ioo q.al le_rfl) Subset.rfl
  refine ⟨s,av,nz,flat,o,?_⟩
  intro i mi j mj b e
  by_contra fail
  obtain ⟨x,mx,out,c,z⟩ := o.low mi mj b e fail
  rcases middle_boundary mx out with a0|a0
  · subst x
    have z' : Minus (orients s (level J K p k)) l := by
      simpa only [orients_not,plus_neg] using z.plus
    rcases q.al.eq_or_lt with ea|al
    · subst l
      apply n
      have b0 : Access J K p k (!s) a r := Or.inl z.plus
      cases s
      · exact ⟨b0,av⟩
      exact ⟨av,b0⟩
    exact rule _ ⟨al,q.frame.gap⟩ _ mj c (c.on.symm.trans (b.on.trans e)) (Or.inr z')
  obtain rfl := mem_singleton_iff.mp a0
  exact flat _ z

end
end Tame.Level
end

/-! ## Intrexagon.RightRemote -/
section

/-!
# A right cut admitting both signs cannot obstruct an assigned middle direction
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b i k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}

theorem Restricted.no_seen (z : Restricted h a i r R)
    (u : Facing (orients s h) (Ioc r R) r)
    (v : Seen h s a i) (rr : r < R) : False := by
  cases s with
  | true =>
    obtain ⟨x,⟨m,p⟩,xr⟩ := (u.and_eventually (Iio_mem_nhds rr)).exists
    exact p.not_ge (z.2.2.1 x ⟨m.1,xr⟩)
  | false =>
    obtain ⟨x,m,p⟩ := v
    exact ((neg_pos.mp p).not_ge (z.2.2.2 x m))

theorem Restricted.no_seen_neg (z : Restricted (-h) a i r R)
    (u : Facing (orients s h) (Ioc r R) r)
    (v : Seen h s a i) (rr : r < R) : False := by
  cases s with
  | false => exact Restricted.no_seen (s := true) z u v rr
  | true =>
    have e : orients false (-h) = orients true h := by simp [orients]
    unfold Seen at v
    rw [← e] at u v
    exact Restricted.no_seen z u v rr

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.remote (mi : i ∈ Ioo l r) (b : Bond J K p r i)
    (both : r ∈ bothSet (level J K p k))
    (u : Facing (orients s (level J K p k)) (Ioc r R) r)
    (v : Seen (level J K p k) s l i) : False := by
  obtain ⟨w,ch⟩ := q.chosen
  have f := q.active.bond
  have ma := f.low.mark (f.on.trans q.eq)
  have mh := b.high.mark (b.on.symm.trans q.eq)
  rw [f.same] at ma
  rw [← b.same] at mh
  have h : Remote (layer J k) K p w a i r (proj J K p r).1 (alt J K p a)
      (alt J K p i) (alt J K p r) :=
    ⟨ch.clean,ch.faithful,q.al.trans_lt mi.1,mi.2,q.frame.right.trans q.tgt.rp,
      q.tgt.pl.trans_le (by gcongr; exact q.la),ma,mh,b.low.mark q.eq,f.lt,b.lt,
      fun _ m => q.tgt.live _ ⟨q.la.trans m.1.le,(m.2.trans q.frame.right).le⟩⟩
  have z := h.conclusion both ch.flat q.frame.right q.tgt.rp.le
    (fun _ m => q.tgt.live _ ⟨(q.frame.left.trans (q.frame.gap.trans m.1)).le,m.2.le⟩) q.sur.absent
  exact z.elim (fun y => Restricted.no_seen y u (v.widen q.al le_rfl) q.frame.right)
    (fun y => Restricted.no_seen_neg y u (v.widen q.al le_rfl) q.frame.right)

theorem AtRight.no_both (v : Labels J K p k L l t r R α duty)
    (mi : i ∈ Ioo l r) (b : Bond J K p r i) (u : Assigned t α duty i s)
    (z : Facing (orients s (level J K p k)) (Ioc r R) r) :
    r ∉ bothSet (level J K p k) := by
  have seen := q.before_hit v mi (left_mem_Icc.mpr q.frame.right.le) b
    (b.on.symm.trans q.eq) u (.inl z.plus)
  exact fun h => q.remote mi b h z seen

end
end Tame.Level
end

/-! ## Intrexagon.CentralCuts -/
section

/-!
# The common projection forces an upper cut and a higher right mate
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b i j k x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

theorem flat_on_left (z : h r = 0) (lr : l < r)
    (n : ∀ s, ¬ Facing (orients s h) (Ioo l r) r) :
    ∃ x < r, ∀ i ∈ Icc x r, h i = 0 := by
  have pos := not_frequently.mp (n true)
  have neg := not_frequently.mp (n false)
  obtain ⟨a,b,⟨ar,rb⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((pos.and neg).and (Ioi_mem_nhds lr))
  obtain ⟨x,ax,xr⟩ := exists_between ar
  refine ⟨x,xr,?_⟩
  rintro i ⟨xi,ir⟩
  rcases ir.eq_or_lt with eq|lt
  · rwa [eq]
  obtain ⟨⟨p,q⟩,m⟩ := inc (show i ∈ Ioo a b from ⟨ax.trans_le xi,lt.trans rb⟩)
  exact le_antisymm (not_lt.mp fun y => p ⟨⟨m,lt⟩,y⟩)
    (not_lt.mp fun y => q ⟨⟨m,lt⟩,neg_pos.mpr y⟩)

theorem both_first (v : t ∈ bothSet h) : Full h t i :=
  ⟨.inl v.2.1,.inl ((plus_neg h t).mpr v.2.2)⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.upper (eq : proj J K p l = proj J K p r) :
    UpperCut J K p L l t :=
  q.coincidence q.nq ((congrArg Prod.snd eq).trans q.eq) eq

theorem AtRight.central_level (eq : proj J K p l = proj J K p r) : k = 0 :=
  q.eq.symm.trans ((congrArg Prod.snd eq.symm).trans ((q.upper eq).on q.arc.v))

theorem AtRight.higher (eq : proj J K p l = proj J K p r) : Bond J K p t r := by
  have same := (q.upper eq).bond.same.trans eq
  have m : r ∈ Icc r R := left_mem_Icc.mpr q.frame.right.le
  have hi := q.tgt.live r q.frame.cuts.2
  have lo := on_front q.arc.v.mark
  refine ⟨lo,hi,same,?_⟩
  have ne := q.tgt.diff_alt q.arc.v.faithful q.tgt.lt.le q.tr q.frame.right.le same
  exact ne.lt_or_gt.resolve_right fun gt =>
    q.no_center q.nq ((congrArg Prod.snd same).trans q.eq) (.inr m) ⟨hi,lo,same.symm,gt⟩ rfl

theorem AtRight.flat_mate (eq : proj J K p l = proj J K p r)
    (n : ∀ s, ¬ Facing (orients s (level J K p k)) (Ioo l r) r) :
    Flat (level J K p k) r := by
  obtain ⟨x,xr,w⟩ := flat_on_left (q.active.bond.high.level_iff.mpr q.eq) q.frame.gap n
  have b := q.higher eq
  rw [q.central_level eq,level_zero] at w ⊢
  have h := q.arc.v.clean.distinct q.arc.v.mark (q.arc.v.mate b.high b.same.symm)
    (by rw [← on_alt q.arc.v.mark]; exact b.lt.ne) (mem_insert _ _)
  by_contra bad
  exact h (.inr (.inr ⟨show ∃ᶠ i in 𝓝 r, signal J K p i ≠ 0 by
    exact fun g => bad (g.mono fun _ hh => not_not.mp hh),.inr ⟨x,xr,w⟩⟩))

theorem AtRight.recurs (eq : proj J K p l = proj J K p r) (s : Bool) :
    Recurs (orients s (level J K p k)) L t R := by
  obtain ⟨_,a,b⟩ := (q.distinct.resolve_left (fun n => n eq)).resolve_left
    (fun z => z.2 (q.nq (q.central_level eq)))
  rw [q.central_level eq,level_zero]
  cases s
  · exact b
  exact a

theorem AtRight.center_both (eq : proj J K p l = proj J K p r) :
    t ∈ bothSet (level J K p k) := by
  have h := q.central_level eq
  rw [h,level_zero]
  exact q.nq h

theorem AtRight.early_rule (eq : proj J K p l = proj J K p r)
    (w : Seen (level J K p k) s l t) :
    OpenRule J K p k (Ioo l t) (Ico L l) s := by
  intro i mi j mj b y u
  obtain ⟨x,m,v⟩ := w
  have f := (q.upper eq).bond
  have g := q.tgt.interlace mj.1 mj.2 mi.1 mi.2 q.tgt.tr.le b f
  have e : ordinate J K p l = k := (congrArg Prod.snd eq).trans q.eq
  obtain ⟨_,ch⟩ := q.chosen
  exact q.sur.absent (ch.full_guard (f.link b g.order e y)
    (both_first (q.center_both eq)) u m v)

theorem AtRight.center_rule (eq : proj J K p l = proj J K p r)
    (w : Seen (level J K p k) s t r) :
    OpenRule J K p k (Ioo t r) (Ioc r R) s := by
  intro i mi j mj b y u
  obtain ⟨x,m,v⟩ := w.turn
  have f := q.higher eq
  have g := q.tgt.interlace q.tgt.lt.le mi.1 mi.2 mj.1 mj.2 f b
  obtain ⟨_,ch⟩ := q.chosen
  have lk := f.back.link b.back g.reverse.order ((back_ordinate _ _ _ _).trans q.eq)
    ((back_ordinate _ _ _ _).trans y)
  exact q.sur.back.absent (ch.back.full_guard lk
    (turned_full (both_first (q.center_both eq))) u.back m v)

end
end Tame.Level
end

/-! ## Intrexagon.RightChoice -/
section

/-!
# Assigning the middle marks when the two cuts project together
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}

structure MiddleLabels (J : Camera) (K : Knot) (p k L l t r : ℝ)
    (α : Bool) (d : ℝ → Option Bool) : Prop where
  left : OpenRule J K p k (Ioo l t) (Ico L l) α
  late : LateLabels J K p k L l t r d

def RightSafe (J : Camera) (K : Knot) (p k l t r R : ℝ)
    (α : Bool) (d : ℝ → Option Bool) (s : Bool) :=
  ∀ i ∈ Ioo l r, ordinate J K p i = k → Assigned t α d i s →
    (∀ j ∈ Ioc r R, Bond J K p j i → ¬ Access J K p k s j i) ∧
      (Bond J K p r i → ¬ Facing (orients s (level J K p k)) (Ioc r R) r)

theorem Labels.basic (v : Labels J K p k L l t r R α duty) :
    MiddleLabels J K p k L l t r α duty := ⟨v.early.rule,v.late⟩

theorem MiddleLabels.pick (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (n : t ≠ i) (e : ordinate J K p i = k) :
    ∃ s, Assigned t α duty i s := by
  rcases n.lt_or_gt with ti|it
  · obtain ⟨s,h,_⟩ := v.late.marked i ⟨ti,mi.2⟩ e
    exact ⟨s,.inr ⟨ti,h.self_of_nhds⟩⟩
  exact ⟨α,.inl ⟨it,rfl⟩⟩

theorem MiddleLabels.rule (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (e : ordinate J K p i = k) (u : Assigned t α duty i s)
    (mj : j ∈ Ico L l) (b : Bond J K p j i) : ¬ Access J K p k s j i := by
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · exact v.left _ ⟨mi.1,it⟩ _ mj b e
  exact (v.late.get ⟨ti,mi.2⟩ e h).2.2 _ (Ico_subset_Icc_self mj) b

theorem Flat.no_admission (v : Flat h i) (s : Bool) : ¬ Plus (orients s h) i := by
  cases s
  · exact (flat_iff.mp v.neg).1
  exact (flat_iff.mp v).1

theorem full_start (z : Full h a r) (e : h r = 0) (b : r ∉ bothSet h)
    (v : Plus (orients s h) r) : Plus (orients s h) a := by
  cases s
  · exact z.2.resolve_right fun p => b ⟨e,(minus_neg h r).mp p,(plus_neg h r).mp v⟩
  exact z.1.resolve_right fun p => b ⟨e,v,p⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.common_full (eq : proj J K p l = proj J K p r)
    (full : Full (level J K p k) a r) (v : Labels J K p k L l t r R α duty)
    (s : Bool) : RightSafe J K p k l t r R α duty s := by
  intro i mi e u
  refine ⟨fun j mj b => q.full_rule full (v.seen mi e u) _ mi _ mj b e,?_⟩
  intro b f
  have z := full_start full (q.active.bond.high.level_iff.mpr q.eq)
    (q.no_both v mi b u f) f.plus
  have ai : Bond J K p a i :=
    ⟨q.active.bond.low,b.high,q.active.bond.same.trans b.same,q.active.bond.lt.trans b.lt⟩
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · rcases q.al.eq_or_lt with al|al
    · subst a
      exact ai.lt.not_ge ((q.upper eq).top _ ⟨mi.1,it.le⟩
        (ai.same.symm.trans (q.upper eq).bond.same.symm)).le
    exact v.early.rule _ ⟨mi.1,it⟩ _ ⟨q.la,al⟩ ai e (.inl z)
  exact (v.late.get ⟨ti,mi.2⟩ e h).2.2 _ ⟨q.la,q.al⟩ ai (.inl z)

theorem AtRight.common_nonfull (eq : proj J K p l = proj J K p r)
    (no : ¬ Full (level J K p k) a r) (d : LateLabels J K p k L l t r duty) :
    ∃ α, MiddleLabels J K p k L l t r α duty ∧ ∀ s, RightSafe J K p k l t r R α duty s := by
  obtain ⟨α,av,_,quiet,rule,_⟩ := q.nonfull no
  have flat := q.flat_mate eq quiet
  have pos := av.resolve_right fun n => flat.no_admission (!α)
    (by simpa only [orients_not,plus_neg] using n)
  have w := (q.recurs eq α).1 a ⟨q.la,q.al.trans_lt q.lt⟩ pos _ q.lt
  refine ⟨α,⟨q.early_rule eq w,d⟩,?_⟩
  intro s i mi e u
  refine ⟨?_,fun _ f => flat.no_admission s f.plus⟩
  intro j mj b z
  by_cases h : s = α
  · subst s
    exact rule i mi j mj b e z
  obtain ⟨ti,y⟩ := u.resolve_left fun u => h u.2
  have eq' : (!s) = α := by revert h; cases s <;> cases α <;> decide
  have seen := (d.get ⟨ti,mi.2⟩ e y).2.1
  have departure := q.last_departure mi mj b e seen (eq'.symm ▸ av) z
  have hit := (q.recurs eq s).2 j ⟨q.tr.trans mj.1,mj.2⟩ departure _ q.tr
  exact q.center_rule eq hit i ⟨ti,mi.2⟩ j mj b e z

theorem AtRight.common_labels (eq : proj J K p l = proj J K p r) :
    ∃ α d, MiddleLabels J K p k L l t r α d ∧ ∀ s, RightSafe J K p k l t r R α d s := by
  obtain ⟨d,u⟩ := q.labels
  by_cases h : Full (level J K p k) a r
  · obtain ⟨α,g⟩ := q.guide q.dist
    exact ⟨α,d,⟨g.rule,u⟩,q.common_full eq h ⟨g,u⟩⟩
  obtain ⟨α,v,z⟩ := q.common_nonfull eq h u
  exact ⟨α,d,v,z⟩

end
end Tame.Level
end

/-! ## Intrexagon.MiddleDuty -/
section

/-!
# Local constancy of a partial assignment away from the left cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode} {g : ℝ → Strip}
  {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}

variable {G : Set Bool}

def Eligible (J : Camera) (K : Knot) (p l t r i : ℝ) :=
  t < i ∨ proj J K p i ≠ proj J K p l ∨ proj J K p l = proj J K p r

def ChosenHigh (J : Camera) (K : Knot) (p l t r : ℝ) (α : Bool) (d : ℝ → Option Bool)
    (G : Set Bool) (i _j : ℝ) :=
  Eligible J K p l t r i ∧ ∃ s ∈ G, Assigned t α d i s

open scoped Classical in
def highDuty (J : Camera) (K : Knot) (p l t r : ℝ) (α : Bool) (d : ℝ → Option Bool)
    (G : Set Bool) (x : ℝ) : Option Bool :=
  if x ∈ Ioo l r ∧ ChosenHigh J K p l t r α d G x x then
    if x < t then some α else d x
  else none

theorem Eligible.near (u : Eligible J K p l t r i) (hi : front J K p i) :
    ∀ᶠ x in 𝓝 i, Eligible J K p l t r x := by
  rcases u with h|h|h
  · filter_upwards [Ioi_mem_nhds h] with x g using .inl g
  · exact ((view_ct hi).eventually_ne h).mono fun _ y => .inr (.inl y)
  exact Eventually.of_forall fun _ => .inr (.inr h)

theorem highDuty_off (n : i ∉ Ioo l r ∨ ¬ ChosenHigh J K p l t r α duty G i j) :
    highDuty J K p l t r α duty G i = none := by
  apply ite_eq_right
  exact fun a => n.elim (fun h => h a.1) (fun h => h a.2)

theorem highDuty_out (mj : j ∈ wings L l r R) :
    highDuty J K p l t r α duty G j = none :=
  highDuty_off (j := j) (.inl fun n => mj.elim (fun m => m.2.not_gt n.1) (fun m => m.1.not_gt n.2))

theorem highDuty_agrees (u : Assigned t α duty i s) :
    highDuty J K p l t r α duty G i ≠ some (!s) := by
  unfold highDuty
  split
  · rcases u with ⟨it,rfl⟩|⟨ti,e⟩
    · simp [it]
    simp [ti.not_gt,e]
  simp

theorem highDuty_none (u : Assigned t α duty i s) (a : s ∉ G) :
    highDuty J K p l t r α duty G i = none := by
  apply highDuty_off (j := i)
  right
  rintro ⟨_,b,mb,q⟩
  exact a (u.unique q ▸ mb)

theorem highDuty_set (mi : i ∈ Ioo l r) (e : Eligible J K p l t r i)
    (u : Assigned t α duty i s) (ms : s ∈ G) :
    highDuty J K p l t r α duty G i = some s := by
  unfold highDuty
  rw [ite_eq_left (show i ∈ Ioo l r ∧ ChosenHigh J K p l t r α duty G i i from ⟨mi,e,s,ms,u⟩)]
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · exact ite_eq_left it
  rwa [ite_eq_right ti.not_gt]

theorem MiddleLabels.local_sign (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (e : ordinate J K p i = k) (u : Assigned t α duty i s) :
    ∀ᶠ x in 𝓝 i, Assigned t α duty x s := by
  rcases u with ⟨it,rfl⟩|⟨ti,h⟩
  · filter_upwards [Iio_mem_nhds it] with x n using .inl ⟨n,rfl⟩
  filter_upwards [Ioi_mem_nhds ti,(v.late.get ⟨ti,mi.2⟩ e h).1] with x n z using .inr ⟨n,z⟩

theorem highDuty_near (v : MiddleLabels J K p k L l t r α duty)
    (mi : i ∈ Ioo l r) (hi : front J K p i) (e : ordinate J K p i = k)
    (z : Eligible J K p l t r i) (u : Assigned t α duty i s) (ms : s ∈ G) :
    ∀ᶠ x in 𝓝 i, highDuty J K p l t r α duty G x = some s := by
  filter_upwards [isOpen_Ioo.mem_nhds mi,z.near hi,v.local_sign mi e u] with x h q a
  exact highDuty_set h q a ms

theorem highDuty_early (it : i < t) :
    ∀ᶠ x in 𝓝 i, x ∈ Ioo l r → highDuty J K p l t r α duty G x ≠ some (!α) := by
  filter_upwards [Iio_mem_nhds it] with x h _ using highDuty_agrees (.inl ⟨h,rfl⟩)

end
end Tame.Level
end

/-! ## Intrexagon.HighSelection -/
section

/-!
# A selective high motion including both limiting cut tests
-/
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

/-! ## Intrexagon.ReadyMiddle -/
section

/-!
# A common final step for the two ways of treating the right cut
-/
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

/-! ## Intrexagon.RightObstruction -/
section

/-!
# The obstruction selects a last sign and a direction for the first motion
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

/-- If the flag is true the second motion treats the whole right exterior.
Otherwise it treats only a neighborhood of the right projection on each exterior. -/
structure TurnPlan (J : Camera) (K : Knot) (p k L a l t r R : ℝ)
    (α θ flag : Bool) (d : ℝ → Option Bool) : Prop where
  different : proj J K p l ≠ proj J K p r
  labels : Labels J K p k L l t r R α d
  tail : ∀ᶠ x in 𝓝 r, x < r → d x = some θ
  first : RightSafe J K p k l t r R α d (!θ)
  quiet : ¬ Facing (orients (!θ) (level J K p k)) (Ioo l r) r
  full : flag = false → Full (level J K p k) a r
  whole : flag = true → WingPlan J K p k l r (Ioc r R) (!θ)

theorem other_missing (z : h r = 0) (n : r ∉ bothSet h) (u : Plus (orients s h) r) :
    ¬ Plus (orients (!s) h) r := by
  intro w
  cases s
  · exact n ⟨z,w,(plus_neg _ _).mp u⟩
  exact n ⟨z,u,(plus_neg _ _).mp w⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.limited (diff : proj J K p l ≠ proj J K p r)
    (full : Full (level J K p k) a r) (v : Labels J K p k L l t r R α duty)
    (no : ¬ RightSafe J K p k l t r R α duty θ) :
    ∃ d, TurnPlan J K p k L a l t r R α θ false d := by
  unfold RightSafe at no
  push Not at no
  obtain ⟨i,mi,e,u,g⟩ := no
  obtain ⟨b,z⟩ := g (fun j mj h => q.full_rule full (v.seen mi e u) _ mi _ mj h e)
  have n := other_missing (q.active.bond.high.level_iff.mpr q.eq) (q.no_both v mi b u z) z.plus
  obtain ⟨d,v',tail,_⟩ := q.change v mi (left_mem_Icc.mpr q.frame.right.le) b e u z.plus
  refine ⟨d,diff,v',tail,?_,fun f => n f.plus,fun _ => full,by simp⟩
  intro i mi e w
  exact ⟨fun j mj h => q.full_rule full (v'.seen mi e w) _ mi _ mj h e,fun _ f => n f.plus⟩

theorem AtRight.broad (diff : proj J K p l ≠ proj J K p r)
    (v : Labels J K p k L l t r R α duty)
    (av : Access J K p k (!θ) a r) (n : ¬ Plus (orients (!θ) (level J K p k)) r)
    (flat : ∀ b, ¬ Facing (orients b (level J K p k)) (Ioo l r) r)
    (rule : OpenRule J K p k (Ioo l r) (Ioc r R) (!θ))
    (wing : WingPlan J K p k l r (Ioc r R) (!θ))
    (no : ¬ RightSafe J K p k l t r R α duty θ) :
    ∃ d, TurnPlan J K p k L a l t r R α θ true d := by
  unfold RightSafe at no
  push Not at no
  obtain ⟨i,mi,e,u,g⟩ := no
  have dep : ∃ y ∈ Icc r R, Bond J K p y i ∧ Plus (orients θ (level J K p k)) y := by
    by_cases good : ∀ j ∈ Ioc r R, Bond J K p j i → ¬ Access J K p k θ j i
    · obtain ⟨b,z⟩ := g good
      exact ⟨r,left_mem_Icc.mpr q.frame.right.le,b,z.plus⟩
    push Not at good
    obtain ⟨y,my,b,z⟩ := good
    have w := q.before_hit v mi (Ioc_subset_Icc_self my) b e u z
    exact ⟨y,Ioc_subset_Icc_self my,b,q.last_departure mi my b e w av z⟩
  obtain ⟨y,my,b,z⟩ := dep
  obtain ⟨d,v',tail,_⟩ := q.change v mi my b e u z
  exact ⟨d,diff,v',tail,fun _ x y _ => ⟨fun _ a b => rule _ x _ a b y,
    fun _ h => n h.plus⟩,flat _,by simp,fun _ => wing⟩

theorem AtRight.reduction :
    MiddleLevel J K p m L l r R k ∨
      ∃ α θ flag d, TurnPlan J K p k L a l t r R α θ flag d := by
  by_cases eq : proj J K p l = proj J K p r
  · exact .inl (q.common eq)
  obtain ⟨α,u⟩ := q.guide q.dist
  obtain ⟨d,h⟩ := q.labels
  have v : Labels J K p k L l t r R α d := ⟨u,h⟩
  by_cases z : ∀ s, RightSafe J K p k l t r R α d s
  · exact .inl (q.direct v z)
  push Not at z
  obtain ⟨θ,no⟩ := z
  by_cases full : Full (level J K p k) a r
  · exact .inr ⟨α,θ,false,q.limited eq full v no⟩
  obtain ⟨s,av,n,f,g,b⟩ := q.nonfull full
  have diff : s ≠ θ := by
    rintro rfl
    exact no fun _ x y _ => ⟨fun _ a b => g _ x _ a b y,fun _ e => n e.plus⟩
  have e : s = (!θ) := by revert diff; cases s <;> cases θ <;> decide
  subst s
  exact .inr ⟨α,θ,true,q.broad eq v av n f g b no⟩

end
end Tame.Level
end

/-! ## Intrexagon.AfterFirst -/
section

/-!
# What the first high motion preserves on each of the two pieces
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

variable {flag : Bool}

structure AfterFirst (J : Camera) (K : Knot) (p k L l t r R : ℝ) (f : ℝ → Strip)
    (α θ : Bool) (d : ℝ → Option Bool) : Prop extends Current J K p k L l r R f where
  chosen : ∀ i j, MClash f k L l r R i j → Eligible J K p l t r i →
    ∀ s, Assigned t α d i s → s = θ
  inner : ∀ i ∈ Ioo l r, ordinate J K p i = k → ∀ s, Assigned t α d i s →
    ReadsSide J K p k f (Ioo l r) i s
  atLeft : ReadsSide J K p k f (Ioo l r) l α
  atRight : ∀ s, ReadsSide J K p k f (Ioo l r) r s
  uniform : ∀ i ∈ closure (Ioo l r), ReadsSide J K p k f (Ioo l r) i (!θ)
  outer : ∀ j ∈ Icc L R, ∀ s, ReadsSide J K p k f (wings L l r R) j s

theorem highDuty_single :
    highDuty J K p l t r α duty {(!θ)} i ≠ some (!(!θ)) := by
  by_cases h : i ∈ Ioo l r ∧ ChosenHigh J K p l t r α duty {(!θ)} i i
  · obtain ⟨_,_,s,ms,u⟩ := h
    obtain rfl := mem_singleton_iff.mp ms
    exact highDuty_agrees u
  have d : highDuty J K p l t r α duty {(!θ)} i = none := ite_eq_right h
  simp [d]

theorem highDuty_tail (tr : t < r) (z : ∀ᶠ x in 𝓝 r, x < r → duty x = some θ) :
    ∀ᶠ x in 𝓝 r, x ∈ Ioo l r → highDuty J K p l t r α duty {(!θ)} x = none := by
  filter_upwards [Ioi_mem_nhds tr,z] with x h w m
  exact highDuty_none (.inr ⟨h,w m.2⟩) (by simp)

variable (q : AtRight J K p m k L a l t r R)
variable (w0 : TurnPlan J K p k L a l t r R α θ flag duty)
include q w0

theorem TurnPlan.after_first (u : Retains M k)
    (e : SelectSweep m N (M ∘ Chord.image J K p) (Icc L R) (Ioo l r)
      (wings L l r R) V k δ (highDuty J K p l t r α duty {(!θ)}))
    (g : Filtered m N (M ∘ Chord.image J K p) (Icc L R) (Ioo l r)
      (wings L l r R) V k δ (ChosenHigh J K p l t r α duty {(!θ)})) :
    AfterFirst J K p k L l t r R (N ∘ M ∘ Chord.image J K p) α θ duty := by
  refine ⟨(q.frame.current q.tgt.live u).after q.frame g,?_,?_,
    e.read (u.reads (q.tgt.live l q.frame.cuts.1)) q.ranks.tk.first (highDuty_early q.lt),
    fun _ => e.dormant (u.reads (q.tgt.live r q.frame.cuts.2)) q.ranks.tk.first
      (highDuty_tail q.tr w0.tail),?_,?_⟩
  · intro i j x z s a
    by_contra n
    have b : s = (!θ) := by revert n; cases s <;> cases θ <;> decide
    exact x.kept g ⟨z,s,mem_singleton_iff.mpr b,a⟩
  · intro i mi y s a
    exact e.read (u.reads (q.ranks.live _ (q.ranks.tk.first mi))) q.ranks.tk.first
      ((w0.labels.basic.local_sign mi y a).mono fun _ h _ => highDuty_agrees h)
  · intro i mi
    exact e.read (u.reads (q.ranks.in_first mi)) q.ranks.tk.first
      (Eventually.of_forall fun _ _ => highDuty_single)
  intro j mj s
  exact e.protected (u.reads (q.tgt.live _ mj)) q.ranks.tk.last (fun _ => highDuty_out)

theorem TurnPlan.first_step (u : Retains M k) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ N : Strip ≃ₜ Strip, AfterFirst J K p k L l t r R (N ∘ M ∘ Chord.image J K p) α θ duty ∧
      Filtered m N (M ∘ Chord.image J K p) (Icc L R) (Ioo l r)
        (wings L l r R) V k δ (ChosenHigh J K p l t r α duty {(!θ)}) := by
  have h := q.high_plan (G := {(!θ)}) w0.labels.basic
    (fun s ms => (mem_singleton_iff.mp ms).symm ▸ w0.first) u
  obtain ⟨N,e,g⟩ := h.move (q.ranks.map M) q.dist.1 c n pos
  exact ⟨N,w0.after_first q u e g,g⟩

end
end Tame.Level
end

/-! ## Intrexagon.LowSelection -/
section

/-!
# Localizing the exterior motion away from the left projection
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p a b c d i j x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {v : Z}
variable {h : ℝ → ℝ}
variable {θ : Bool}

variable {flag : Bool}

def Nearer (J : Camera) (K : Knot) (p l r x : ℝ) :=
  dist (proj J K p x) (proj J K p r) < dist (proj J K p x) (proj J K p l)

def OnRight (r : ℝ) (flag : Bool) (j : ℝ) := r < j ∧ flag = true

def LowTarget (J : Camera) (K : Knot) (p l r : ℝ) (flag : Bool) (_i j : ℝ) :=
  OnRight r flag j ∨ Nearer J K p l r j

open scoped Classical in
def lowDuty (J : Camera) (K : Knot) (p l r : ℝ) (flag θ : Bool) (x : ℝ) : Option Bool :=
  if OnRight r flag x then some (!(!θ)) else
  if (x < l ∨ r < x) ∧ Nearer J K p l r x then some (!θ) else none

theorem Nearer.near (v : Nearer J K p l r j) (hj : front J K p j) :
    ∀ᶠ x in 𝓝 j, Nearer J K p l r x := by
  have c := view_ct hj
  exact (c.dist continuousAt_const).eventually_lt (c.dist continuousAt_const) v

theorem Nearer.off (v : Nearer J K p l r j) : proj J K p j ≠ proj J K p l :=
  fun z => v.not_ge ((dist_eq_zero.mpr z).le.trans dist_nonneg)

theorem Nearer.right (diff : proj J K p l ≠ proj J K p r)
    (e : proj J K p j = proj J K p r) : Nearer J K p l r j := by
  unfold Nearer
  rw [e,dist_self]
  exact dist_pos.mpr diff.symm

theorem Nearer.away (diff : proj J K p l ≠ proj J K p r)
    (hj : front J K p j) (e : proj J K p j = proj J K p l) :
    ∀ᶠ x in 𝓝 j, ¬ Nearer J K p l r x :=
  ((Nearer.right diff.symm e).near hj).mono fun _ v => (show _ < _ from v).not_gt

theorem lowDuty_off (m : i ∈ Ioo l r) : lowDuty J K p l r flag θ i = none := by
  simp [lowDuty,OnRight,m.1.not_gt,m.2.not_gt]

theorem lowDuty_skip (n : ¬ LowTarget J K p l r flag i j) :
    lowDuty J K p l r flag θ j = none := by
  obtain ⟨h,v⟩ := not_or.mp n
  simp [lowDuty,h,v]

theorem lowDuty_all (z : OnRight r flag j) :
    ∀ᶠ x in 𝓝 j, lowDuty J K p l r flag θ x = some (!(!θ)) := by
  filter_upwards [Ioi_mem_nhds z.1] with x h
  exact ite_eq_left (show OnRight r flag x from ⟨h,z.2⟩)

theorem avoid_all (h : j < r ∨ flag = false) :
    ∀ᶠ x in 𝓝 j, ¬ OnRight r flag x := by
  rcases h with v|v
  · filter_upwards [Iio_mem_nhds v] with x a g using a.not_gt g.1
  exact Eventually.of_forall fun _ g => Bool.false_ne_true (v.symm.trans g.2)

theorem lowDuty_local (mj : j ∈ wings L l r R) (hj : front J K p j)
    (h : j < r ∨ flag = false) (v : Nearer J K p l r j) :
    ∀ᶠ x in 𝓝 j, lowDuty J K p l r flag θ x = some (!θ) := by
  have a : ∀ᶠ x in 𝓝 j, x < l ∨ r < x := by
    rcases mj with m|m
    · filter_upwards [Iio_mem_nhds m.2] with x y using .inl y
    filter_upwards [Ioi_mem_nhds m.1] with x y using .inr y
  filter_upwards [a,v.near hj,avoid_all h] with x b c d
  simp [lowDuty,b,c,d]

theorem lowDuty_compatible (h : j < r ∨ flag = false) :
    ∀ᶠ x in 𝓝 j, lowDuty J K p l r flag θ x ≠ some (!(!θ)) := by
  filter_upwards [avoid_all h] with x a
  unfold lowDuty
  rw [ite_eq_right a]
  split <;> simp

theorem lowDuty_preserves (diff : proj J K p l ≠ proj J K p r)
    (hj : front J K p j) (e : proj J K p j = proj J K p l)
    (h : j < r ∨ flag = false) :
    ∀ᶠ x in 𝓝 j, lowDuty J K p l r flag θ x = none := by
  filter_upwards [avoid_all h,Nearer.away diff hj e] with x a b
  exact lowDuty_skip (i := j) (not_or.mpr ⟨a,b⟩)

theorem remaining_side (mj : j ∈ wings L l r R) (lr : l < r)
    (n : ¬ OnRight r flag j) : j < r ∨ flag = false := by
  rcases mj with a|a
  · exact .inl (a.2.trans lr)
  exact .inr (Bool.eq_false_iff.mpr (fun f => n ⟨a.1,f⟩))

end
end Tame.Level
end

/-! ## Intrexagon.ExteriorTests -/
section

/-!
# All opposing marks see the required side at a selected exterior mark
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {m : Mode} {f : ℝ → Strip}
variable {s : Bool} {h : ℝ → ℝ}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

variable {flag : Bool}
variable (q : AtRight J K p m k L a l t r R)
variable (w0 : TurnPlan J K p k L a l t r R α θ flag duty)
variable (u : AfterFirst J K p k L l t r R f α θ duty)
include q w0 u

theorem AfterFirst.rule (x : MClash f k L l r R i j) (h : j < r ∨ flag = false)
    (v : Assigned t α duty i s) : ¬ Access J K p k s j i := by
  obtain ⟨b,e⟩ := q.read_pair u.toCurrent x
  rcases x.last with a|a
  · exact w0.labels.basic.rule x.first e v a b
  exact q.full_rule (w0.full (h.resolve_left a.1.not_gt)) (w0.labels.seen x.first e v)
    i x.first j a b e

omit w0 in
theorem AfterFirst.mark (x : MClash f k L l r R i j)
    (v : Nearer J K p l r j) : Eligible J K p l t r i := by
  have h := (q.read_pair u.toCurrent x).1
  exact .inr (.inl fun e => v.off (h.same.trans e))

omit w0 in
theorem AfterFirst.assigned (h : Labels J K p k L l t r R α duty)
    (x : MClash f k L l r R i j) (v : Nearer J K p l r j) : Assigned t α duty i θ := by
  obtain ⟨s,b⟩ := q.pick h.basic u.toCurrent x
  rwa [u.chosen i j x (u.mark q x v) s b] at b

theorem AfterFirst.local_pair (x : MClash f k L l r R i j) (h : j < r ∨ flag = false)
    (v : Nearer J K p l r j) :
    Leans f k (Ioo l r) i θ ∧ Leans f k (wings L l r R) j (!θ) := by
  have a := u.assigned q w0.labels x v
  exact (u.inner i x.first (q.read_pair u.toCurrent x).2 θ a).both
    (u.outer j (q.ranks.tk.last x.last) _) (u.rule q w0 x h a)

theorem AfterFirst.local_low (x : MClash f k L l r R i j) (h : j < r ∨ flag = false)
    (v : Nearer J K p l r j) : DownOK f k (Ioo l r) (wings L l r R) j θ := by
  intro y my b
  refine ⟨?_,(u.local_pair q w0 x h v).2⟩
  by_cases m : y ∈ Ioo l r
  · exact (u.local_pair q w0 (x.otherHigh b m) h v).1
  rcases middle_boundary my m with a|a
  · subst y
    exact (v.off (q.read_high u.toCurrent x my b).1.same).elim
  obtain rfl := mem_singleton_iff.mp a
  exact u.atRight θ w0.quiet

theorem AfterFirst.full_low (x : MClash f k L l r R i j) (z : OnRight r flag j) :
    DownOK f k (Ioo l r) (wings L l r R) j (!θ) := by
  obtain ⟨b,e⟩ := q.read_pair u.toCurrent x
  have mj := x.last.resolve_left fun a => (a.2.trans q.frame.gap).not_gt z.1
  have d := w0.whole z.2 i x.first j mj b e
  intro y my v
  obtain ⟨n,h⟩ := d y my (q.read_high u.toCurrent x my v).1
  exact ⟨u.uniform y my h,(u.outer j (q.ranks.tk.last x.last) _).down n⟩

theorem AfterFirst.low_plan :
    SelectPlan f (Ioo l r) (wings L l r R) k (LowTarget J K p l r flag)
      (lowDuty J K p l r flag θ) := by
  intro i mi j mj b y
  have x : MClash f k L l r R i j := ⟨mi,mj,b,y⟩
  have a := lowDuty_off (J := J) (K := K) (p := p) (flag := flag) (θ := θ) mi
  by_cases z : OnRight r flag j
  · have d := lowDuty_all (J := J) (K := K) (p := p) (l := l) (θ := θ) z
    exact .inl ⟨!θ,by simp [a],by simp [d.self_of_nhds],
      .inr ⟨d,(u.full_low q w0 x z).germ u.ranks mj x.low⟩⟩
  by_cases v : Nearer J K p l r j
  · have h := remaining_side mj q.frame.gap z
    have d := lowDuty_local (θ := θ) mj (q.read_pair u.toCurrent x).1.low h v
    exact .inl ⟨θ,by simp [a],by simp [d.self_of_nhds],
      .inr ⟨d,(u.local_low q w0 x h v).germ u.ranks mj x.low⟩⟩
  have n : ¬ LowTarget J K p l r flag i j := not_or.mpr ⟨z,v⟩
  exact .inr ⟨n,a,lowDuty_skip n⟩

end
end Tame.Level
end

/-! ## Intrexagon.AfterLow -/
section

/-!
# Completion of the motion on a distinguished level through the right cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {P : Set ℝ} {δ : ℝ} {M : Strip ≃ₜ Strip}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

variable {flag : Bool}
variable (q : AtRight J K p m k L a l t r R)
variable (w0 : TurnPlan J K p k L a l t r R α θ flag duty)
variable (u : AfterFirst J K p k L l t r R f α θ duty)
include q w0 u

theorem AfterFirst.outer_after (e : SelectSweep m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ
      (lowDuty J K p l r flag θ))
    (x : MClash f k L l r R i j) (h : j < r ∨ flag = false)
    (y : Assigned t α duty i s) :
    ReadsSide J K p k (M ∘ f) (wings L l r R) j (!s) := by
  have a := u.outer j (q.ranks.tk.last x.last) (!s)
  by_cases z : s = θ
  · subst s
    exact e.read a q.ranks.tk.last ((lowDuty_compatible h).mono fun _ o _ => o)
  have b := (q.read_pair u.toCurrent x).1
  have eq : proj J K p i = proj J K p l := by
    by_contra ne
    exact z (u.chosen i j x (.inr (.inl ne)) s y)
  exact e.dormant a q.ranks.tk.last
    ((lowDuty_preserves w0.different b.low (b.same.trans eq) h).mono fun _ o _ => o)

theorem AfterFirst.ready (e : SelectSweep m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ
      (lowDuty J K p l r flag θ))
    (g : Filtered m M f (Icc L R) (Ioo l r) (wings L l r R) V k δ
      (LowTarget J K p l r flag)) :
    ReadyMiddle J K p k L l t r R (M ∘ f) α duty := by
  have h := lowDuty_preserves (flag := flag) (θ := θ) w0.different
    (q.tgt.live l q.frame.cuts.1) rfl (.inl q.frame.gap)
  refine ⟨u.toCurrent.after q.frame g,
    e.protected u.atLeft q.ranks.tk.first (fun _ => lowDuty_off),
    fun _ => e.dormant (u.outer l q.frame.cuts.1 _) q.ranks.tk.last
      (h.mono fun _ o _ => o),?_,?_⟩
  · intro i j x s y
    have a := remaining_side x.last q.frame.gap (not_or.mp (x.kept g)).1
    have b := u.inner i x.first (q.read_pair u.toCurrent (x.old g)).2 s y
    exact (e.protected b q.ranks.tk.first (fun _ => lowDuty_off)).both
      (u.outer_after q w0 e (x.old g) a y) (u.rule q w0 (x.old g) a y)
  intro i j x s y b
  have z := (q.read_pair u.toCurrent (x.old g)).1.same.trans b.same.symm
  exact (x.kept g (.inr (Nearer.right w0.different z))).elim

theorem AfterFirst.finish (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ M, Cleanup m M f (Icc L R) (Ioo l r) (wings L l r R) {k} (planes V) δ := by
  obtain ⟨M,e,g⟩ := (u.low_plan q w0).move u.ranks q.dist.1 c n (half_pos pos)
  obtain ⟨N,z⟩ := (u.ready q w0 e g).done q w0.labels c n (half_pos pos)
  exact ⟨M.trans N,g.then_finish z⟩

omit u in
theorem TurnPlan.clear : MiddleLevel J K p m L l r R k := by
  intro M x V c n δ pos
  obtain ⟨N,h,g⟩ := w0.first_step q x c n (half_pos pos)
  obtain ⟨P,y⟩ := h.finish q w0 c n (half_pos pos)
  exact ⟨N.trans P,g.then_finish y⟩

omit u w0 in
theorem AtRight.clear : MiddleLevel J K p m L l r R k := by
  rcases q.reduction with z|⟨α,θ,flag,d,w⟩
  · exact z
  exact w.clear q

omit q u w0 in
theorem right_cut_level : RightCutLevel := by
  intro J K p m L a l t r R h d n
  exact AtRight.clear ⟨h,rfl,d,n⟩

omit q u w0 in
theorem after_right (other : FinishShort) : ThreeCases :=
  after_levels right_cut_level other

end
end Tame.Level
end

/-! ## Intrexagon.Recut -/
section

/-!
# Moving the right cut through a closed interval of ordinary projections
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

/-- The possible new cut lies at the left end of an ordinary interval.
No backward full pair from the open middle crosses the new cut. -/
structure Recut (J : Camera) (K : Knot) (p L l t c r R : ℝ) : Prop where
  inside : c ∈ Ioc t r
  clear : ∀ j ∈ Icc c r, ordinate J K p j ≠ 0 ∧ proj J K p j ≠ proj J K p l
  free : ∀ i ∈ Ioo l c, ∀ j ∈ Ioc c r, Bond J K p j i → ¬ OrdinaryFull J K p j i

theorem Recut.weak (v : Recut J K p L l t c r R)
    (h : WeakMiddle J K p .plane L l r R) : WeakMiddle J K p .plane L l c R := by
  intro i mi
  have a := h _ (Ioo_subset_Ioo le_rfl v.inside.2 mi)
  refine ⟨a.1,?_⟩
  intro j mj
  rcases le_or_gt j r with y|y
  · exact fun _ => v.free i mi j ⟨mj.1,y⟩
  exact a.2 j ⟨y,mj.2⟩

theorem Recut.frame (v : Recut J K p L l t c r R)
    (h : PairFrame f L l r R) (lt : l < t) : PairFrame f L l c R :=
  ⟨h.left,lt.trans v.inside.1,v.inside.2.trans_lt h.right,h.cont,h.inj,h.thin⟩

theorem Recut.margin (v : Recut J K p L l t c r R)
    (h : Target J K p L t R) (rr : r ≤ R) :
    ∃ ε > 0, ∀ j ∈ Icc c r, ε + ε < |ordinate J K p j| := by
  have u : Icc c r ⊆ Icc L R := Icc_subset_Icc (h.lt.trans v.inside.1).le rr
  obtain ⟨j,mj,b⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr v.inside.2)
    (h.cont_proj.snd.abs.mono u)
  have a := abs_pos.mpr (v.clear _ mj).1
  exact ⟨|ordinate J K p j|/3,by positivity,fun i mi =>
    lt_of_lt_of_le (by linarith only [a]) (show |ordinate J K p j| ≤ |ordinate J K p i| from b mi)⟩

theorem Recut.next (_v : Recut J K p L l t c r R) (mj : j ∈ wings L l c R) :
    j ∈ wings L l r R ∨ j ∈ Icc c r := by
  rcases mj with a|a
  · exact .inl (.inl a)
  rcases le_or_gt j r with e|e
  · exact .inr ⟨a.1.le,e⟩
  exact .inl (.inr ⟨e,a.2⟩)

theorem Recut.fixed (v : Recut J K p L l t c r R)
    (w : ∀ j ∈ Icc c r, ε + ε < |ordinate J K p j|)
    (h : PairFrame (Chord.image J K p) L l r R) (lt : l < t)
    (s : Stack.Small M ε) (a : StillAway J K p .plane (Chord.image J K p) (Icc L R) ε M)
    (mj : j ∈ Icc c r) (mi : i ∈ Icc L R)
    (e : (M (Chord.image J K p i)).2 = (M (Chord.image J K p j)).2) :
    M (Chord.image J K p i) = Chord.image J K p i ∧
      M (Chord.image J K p j) = Chord.image J K p j ∧
      ¬ Signed .plane (ordinate J K p i) := by
  have o := ordinary_read (u := proj J K p j) h s a (w _ mj)
  have m := h.middle (Icc_subset_Icc_left (lt.trans v.inside.1).le mj)
  have b : M (Chord.image J K p j) = Chord.image J K p j := (o j m (.inr rfl)).self_of_nhdsWithin m
  rw [b] at e
  have g : M (Chord.image J K p i) = Chord.image J K p i := (o i mi (.inl e)).self_of_nhdsWithin mi
  rw [g] at e
  exact ⟨g,b,fun y => (v.clear _ mj).1 ((congrArg Prod.snd e).symm.trans (signed_plane y))⟩

theorem Recut.signed (v : Recut J K p L l t c r R)
    (h : PairFrame (Chord.image J K p) L l r R) (t0 : Target J K p L t R) (lt : l < t)
    (sg : SignedMiddle J K p .plane L l r R) : SignedMiddle J K p .plane L l c R := by
  intro δ pos
  obtain ⟨ε,pe,mg⟩ := v.margin t0 h.right.le
  obtain ⟨M,u,b,d⟩ := sg _ (lt_min pe pos)
  have margin (j) (mj : j ∈ Icc c r) : min ε δ + min ε δ < |ordinate J K p j| :=
    (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_lt (mg _ mj)
  have old : Ioo l c ⊆ Ioo l r := Ioo_subset_Ioo le_rfl v.inside.2
  have sub : Icc c r ⊆ Icc L R := (Icc_subset_Icc_left (lt.trans v.inside.1).le).trans h.middle
  refine ⟨M,⟨u.appr,fun x => (u.short x).trans_le (min_le_right _ _),u.fixed,?_,u.horiz,?_,u.thin⟩,
    ?_,fun _ i mi y => d rfl i mi ((min_le_right _ _).trans_lt y)⟩
  · intro s i mi mj
    have a : i ∈ Icc l c := closure_minimal Ioo_subset_Icc_self isClosed_Icc mi
    rcases closed_wings mj with g|g
    · obtain rfl := le_antisymm a.1 g.2
      have m := h.joints l (.inl rfl)
      exact u.lock s l m.1 m.2
    obtain rfl := le_antisymm g.1 a.2
    have m := left_mem_Icc.mpr v.inside.2
    exact (v.fixed margin h lt u.short d m (sub m) rfl).1
  · intro i mi j mj z y
    rcases v.next mj with g|g
    · exact u.remains i (old mi) j g z y
    exact v.fixed margin h lt u.short d g (h.pieces.first (old mi)) y
  intro i mi j mj z n
  rcases v.next mj with g|g
  · exact b _ (old mi) _ g z n
  have a : min ε δ < |ordinate J K p j| := by linarith only [margin j g,lt_min pe pos]
  exact ⟨d rfl i (h.pieces.first (old mi)) (by rwa [← z.on]),d rfl j (sub g) a⟩

end
end Tame.Level
end

/-! ## Intrexagon.ShortTail -/
section

/-!
# An ordinary interval separating the two cut projections
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {u v : Z}

def Force (J : Camera) (K : Knot) (p i j : ℝ) :=
  Bond J K p i j ∧ OrdinaryFull J K p i j

theorem Force.B (z : Force J K p i j) (n : ordinate J K p j ≠ 0) :
    StraddleB J K p .plane j i := z.1.ordinary n z.2

theorem Force.forward (z : Force J K p i j) (n : ordinate J K p j ≠ 0) :
    StraddleF J K p .plane i j :=
  z.1.back.ordinary ((back_ordinate _ _ _ _).trans_ne n) (ordinary_back z.2)

theorem Force.opposed (z : Force J K p i j) : ¬ Force J K p j i :=
  fun w => z.1.lt.not_gt w.1.lt

def LeftOrdinary (J : Camera) (K : Knot) (p l t c R : ℝ) :=
  ordinate J K p l ≠ 0 →
    ∃ d ∈ Ico t c, Force J K p d l ∧
      (∀ i ∈ Ioo l c, Force J K p l i → i < d) ∧ (∀ j ∈ Ioc c R, ¬ Force J K p j l)

structure Tail (J : Camera) (K : Knot) (p l t x r : ℝ) : Prop where
  bound : x ∈ Ioo t r
  clear : ∀ j ∈ Icc x r, ordinate J K p j ≠ 0 ∧ proj J K p j ≠ proj J K p l
  first : ordinate J K p l ≠ 0 → ∃ d ∈ Ico t x, Force J K p d l

variable (q : NearShort J K p .plane L a l t r R)
include q

theorem NearShort.distinct_ordinary (h : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) :
    proj J K p l ≠ proj J K p r := by
  intro e
  have n : ordinate J K p l ≠ 0 := h.elim id (fun n => (congrArg Prod.snd e).trans_ne n)
  rcases q.distinct.resolve_left (fun y => y e) with z|⟨z,_⟩
  · exact n z.1
  exact n (z.on q.arc.v)

theorem NearShort.left_force (h : ordinate J K p l ≠ 0) :
    ∃ d ∈ Ico t r, Force J K p d l := by
  rcases q.before with ⟨d,md,z⟩|a
  · exact ⟨d,md,z.bond,z.ordinary h⟩
  exact (h (by
    apply (q.tgt.live _ q.frame.cuts.1).level_iff.mp
    rw [level_zero]
    exact (a _ ⟨q.frame.left.le,q.lt⟩).self_of_nhds)).elim

/-- The ordinary part uses only these bounds, exclusions and one full
pair. In particular, the center need not lie on the viewing plane. -/
structure ShortOrdinary (J : Camera) (K : Knot) (p L a l t r R : ℝ) : Prop where
  tgt : Target J K p L t R
  sur : OrdinaryBase J K p
  frame : PairFrame (Chord.image J K p) L l r R
  lt : l < t
  tr : t < r
  la : L ≤ a
  al : a ≤ l
  active : StraddleF J K p .plane a r
  noF : ∀ i ∈ Icc L l, ∀ j ∈ Ioo t r, ¬ StraddleF J K p .plane i j
  noB : ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p .plane i j
  bounds : ∃ x y : ℚ, L = (x:ℝ) ∧ R = (y:ℝ)
  distinct_ordinary : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0 →
    proj J K p l ≠ proj J K p r
  left_force : ordinate J K p l ≠ 0 → ∃ d ∈ Ico t r, Force J K p d l
  center : ordinate J K p l ≠ 0 → ¬ Force J K p l t

theorem NearShort.ordinary_data : ShortOrdinary J K p L a l t r R :=
  ⟨q.tgt,q.sur.base,q.frame,q.lt,q.tr,q.la,q.al,q.active,q.noF,q.noB,q.arc.bounds,
    q.distinct_ordinary,q.left_force,fun n z => n (z.1.on.trans q.center)⟩

omit q

variable (o : ShortOrdinary J K p L a l t r R)
include o

theorem ShortOrdinary.left_end (n : ordinate J K p l ≠ 0) (mi : i ∈ Ioo l r)
    (md : d ∈ Ico t r) (h : Force J K p l i) : i < d := by
  rcases lt_trichotomy i t with a|a|a
  · exact a.trans_le md.1
  · subst i
    exact (o.center n h).elim
  exact (o.noF _ (right_mem_Icc.mpr o.frame.left.le) _ ⟨a,mi.2⟩
    (h.forward (h.1.on.symm.trans_ne n))).elim

theorem ShortOrdinary.left_guard (c0 : c ∈ Ioc t r)
    (h : ordinate J K p l ≠ 0 → ∃ d ∈ Ico t c, Force J K p d l)
    (away : ∀ j ∈ Ioc c r, proj J K p j ≠ proj J K p l) : LeftOrdinary J K p l t c R := by
  intro n
  obtain ⟨d,md,g⟩ := h n
  refine ⟨d,md,g,fun _ m => o.left_end n (Ioo_subset_Ioo le_rfl c0.2 m)
    ⟨md.1,md.2.trans_le c0.2⟩,?_⟩
  intro j mj f
  rcases le_total r j with rj|jr
  · exact o.noB _ ⟨le_rfl,o.lt⟩ _ ⟨rj,mj.2⟩ (f.B n)
  exact away _ ⟨mj.1,jr⟩ f.1.same

theorem ShortOrdinary.tail (nr : ordinate J K p r ≠ 0) : ∃ x, Tail J K p l t x r := by
  have e : ∀ᶠ x in 𝓝 r, ordinate J K p l ≠ 0 → ∃ d ∈ Ico t x, Force J K p d l := by
    by_cases n : ordinate J K p l ≠ 0
    · obtain ⟨d,md,h⟩ := o.left_force n
      filter_upwards [Ioi_mem_nhds md.2] with x u _ using ⟨d,⟨md.1,u⟩,h⟩
    exact Eventually.of_forall fun _ h => (n h).elim
  have u := view_ct (o.tgt.live _ o.frame.cuts.2)
  have diff := (o.distinct_ordinary (.inr nr)).symm
  have g : ∀ᶠ y in 𝓝 r, ordinate J K p y ≠ 0 ∧ proj J K p y ≠ proj J K p l :=
    (u.snd.eventually_ne nr).and (u.eventually_ne diff)
  obtain ⟨d,b,⟨dr,rb⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (g.and e)
  obtain ⟨x,h,xr⟩ := exists_between (max_lt o.tr dr)
  obtain ⟨tx,dx⟩ := max_lt_iff.mp h
  exact ⟨x,⟨tx,xr⟩,fun j m => (s (Icc_subset_Ioo dx rb m)).1,
    (s (show x ∈ Ioo d b from ⟨dx,xr.trans rb⟩)).2⟩

end
end Tame.Level
end

/-! ## Intrexagon.FreeVisits -/
section

/-!
# Three possible replacements of an ordinary right cut
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u : Z}

def Unspanned (J : Camera) (K : Knot) (p l c r : ℝ) :=
  ∀ i ∈ Ioo l c, ∀ j ∈ Ioc c r, ¬ Force J K p j i

def ForwardAt (J : Camera) (K : Knot) (p l c : ℝ) :=
  ∃ i ∈ Ioo l c, Force J K p i c ∧ ∀ h ∈ Ioo l c, Force J K p c h → i < h

def MiddleWeak (J : Camera) (K : Knot) (p l c : ℝ) :=
  ∀ i ∈ Ioo l c, ¬ Force J K p c i ∧ ¬ Force J K p i c

def OuterWeak (J : Camera) (K : Knot) (p L l c R : ℝ) :=
  (∀ j ∈ wings L l c R, ¬ Force J K p j c) ∧
    ∃ x ∈ Ioc c R, ∀ j ∈ Ioo c x, ¬ Force J K p c j

def RightOrdinary (J : Camera) (K : Knot) (p L l c R : ℝ) :=
  (∀ j ∈ Ico L l, ¬ Force J K p j c) ∧
    (ForwardAt J K p l c ∨ MiddleWeak J K p l c ∨ OuterWeak J K p L l c R)

def Replaces (J : Camera) (K : Knot) (p L l t x r R : ℝ) :=
  ∃ c ∈ Ioo x r, Recut J K p L l t c r R ∧ RightOrdinary J K p L l c R

theorem Unspanned.forward (h : Unspanned J K p l i r)
    (mi : i ∈ Ioo l c) (cr : c ≤ r) (f : Force J K p i c) : ForwardAt J K p l c := by
  refine ⟨i,mi,f,?_⟩
  intro b mb g
  rcases lt_trichotomy b i with a|rfl|a
  · exact (h _ ⟨mb.1,a⟩ c ⟨mi.2,cr⟩ g).elim
  · exact (f.opposed g).elim
  exact a

variable (q : ShortOrdinary J K p L a l t r R)
variable (o : Tail J K p l t x r)
include q o

omit q in
theorem Tail.recut (mc : c ∈ Ioo x r) (h : Unspanned J K p l c r) :
    Recut J K p L l t c r R :=
  ⟨⟨o.bound.1.trans mc.1,mc.2.le⟩,
    fun _ m => o.clear _ ⟨mc.1.le.trans m.1,m.2⟩,fun i mi j mj b z => h i mi j mj ⟨b,z⟩⟩

theorem Tail.remote (mc : c ∈ Ioo x r) (mj : j ∈ Ico L l) : ¬ Force J K p j c :=
  fun z => q.noF j (Ico_subset_Icc_self mj) c ⟨o.bound.1.trans mc.1,mc.2⟩
    (z.forward (o.clear _ (Ioo_subset_Icc_self mc)).1)

theorem Tail.replace (mc : c ∈ Ioo x r) (h : Unspanned J K p l c r)
    (w : ForwardAt J K p l c ∨ MiddleWeak J K p l c ∨ OuterWeak J K p L l c R) :
    Replaces J K p L l t x r R :=
  ⟨c,mc,o.recut mc h,fun _ => o.remote q mc,w⟩

theorem Tail.incoming (no : ¬ Replaces J K p L l t x r R) (mc : c ∈ Ioo x r)
    (h : Unspanned J K p l c r) :
    ∃ i ∈ Ioo l c, Force J K p c i := by
  by_contra! z
  apply no
  apply o.replace q mc h
  by_cases a : ∃ i ∈ Ioo l c, Force J K p i c
  · obtain ⟨i,mi,b⟩ := a
    exact .inl ⟨i,mi,b,fun _ m y => (z _ m y).elim⟩
  exact .inr (.inl fun i mi => ⟨z _ mi,fun u => a ⟨i,mi,u⟩⟩)

theorem Tail.next_free (mc : c ∈ Ioo x r) (h : Unspanned J K p l c r)
    (miss : ∀ y ∈ Ioc c r, ¬ Force J K p y c)
    (mv : i ∈ Ioo c r) (f : Force J K p c i) : Unspanned J K p l i r := by
  intro j mj y my b
  rcases lt_trichotomy j c with jc|rfl|cj
  · exact h j ⟨mj.1,jc⟩ y ⟨mv.1.trans my.1,my.2⟩ b
  · exact miss _ ⟨mv.1.trans my.1,my.2⟩ b
  exact q.sur.guard q.tgt (q.tgt.lt.trans (o.bound.1.trans mc.1)).le cj mj.2 my.1
    (my.2.trans q.frame.right.le) f.1 b.1
    (o.clear _ ⟨(mc.1.trans mv.1).le,mv.2.le⟩).1 f.2 b.2

theorem Tail.outgoing (no : ¬ Replaces J K p L l t x r R) (mc : c ∈ Ioo x r)
    (h : Unspanned J K p l c r) (low : alt J K p c < alt J K p r) :
    ∃ j ∈ Ioo c r, Force J K p j c := by
  by_contra! z
  have miss (y) (my : y ∈ Ioc c r) : ¬ Force J K p y c := by
    rcases my.2.eq_or_lt with e|e
    · subst y
      exact fun u => low.not_gt u.1.lt
    exact z _ ⟨my.1,e⟩
  apply no
  have lc := q.lt.trans (o.bound.1.trans mc.1)
  by_cases w : ∃ i ∈ Ioo c r, Force J K p c i
  · obtain ⟨i,mi,f⟩ := w
    exact o.replace q ⟨mc.1.trans mi.1,mi.2⟩ (o.next_free q mc h miss mi f)
      (.inl (h.forward ⟨lc,mi.1⟩ mi.2.le f))
  refine o.replace q mc h (.inr (.inr ⟨?_,r,⟨mc.2,q.frame.right.le⟩,
    fun _ e u => w ⟨_,e,u⟩⟩))
  intro j mj u
  rcases mj with m|m
  · exact o.remote q mc m u
  rcases le_or_gt j r with a|a
  · exact miss _ ⟨m.1,a⟩ u
  have nr := (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1
  exact q.sur.guard q.tgt q.la (q.al.trans_lt lc) mc.2 a m.2 q.active.bond u.1 nr
    (q.active.ordinary nr) u.2

end
end Tame.Level
end

/-! ## Intrexagon.WeakFiber -/
section

/-! # Clearing a cut when the entire adjacent middle is weak with it -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q B : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

theorem AtFiber.ejected (h : AtFiber J K p f I u) {S : ℝ → ℝ → Prop}
    (e : Eject f I S F u B M) : AtFiber J K p (M ∘ f) I u := by
  intro i m
  filter_upwards [(e.removes i m.1 m.2).2,h i (e.visits m)] with j a b using a.trans b

theorem AtFiber.view (o : AtFiber J K p f I u) (m : i ∈ visits f I u) :
    SameView J K p f I i :=
  (o _ m).mono fun _ e => congrArg Prod.snd e

theorem MiddleData.weak_contact (h : MiddleData J K p L l t r R f)
    (o : AtFiber J K p f (Icc L R) u) (nz : u.2 ≠ 0)
    (m : i ∈ visits f (Icc L R) u) (n : j ∈ visits f (Icc L R) u)
    (a : (f j).1 < (f i).1) (b : ¬ Force J K p j i) :
    OrdinaryContact J K p f (Icc L R) i j := by
  have y := (o.view m).here m.1
  have x := (o.view n).here n.1
  have g : Bond J K p j i := by
    refine ⟨h.target.live _ n.1,h.target.live _ m.1,
      x.symm.trans (n.2.trans (m.2.symm.trans y)),?_⟩
    rw [o.here m,o.here n] at a
    exact a
  exact ⟨g,(congrArg Prod.snd (y.symm.trans m.2)).trans_ne nz,fun r => b ⟨g,r⟩,
    o.view m,o.view n⟩

theorem MiddleData.removable (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (o : AtFiber J K p f (Icc L R) (f b).2)
    (nz : (f b).2.2 ≠ 0) (q : ∀ i ∈ B, i ∈ visits f (Icc L R) (f b).2 →
      i ≠ b ∧ ¬ Force J K p b i ∧ ¬ Force J K p i b) :
    RemovableAt f (Icc L R) b B := by
  intro i mi n
  obtain ⟨d,u,v⟩ := q _ mi n
  have w : b ∈ visits f (Icc L R) (f b).2 := ⟨s.mem,rfl⟩
  rcases lt_trichotomy (f i).1 (f b).1 with l|l|l
  · exact can_weak_below h.frame.whole h.frame.cont s.mem n.1 d n.2 h.dust.sparse
      (h.weak_contact o nz w n l v)
  · exact (d (h.frame.inj n.1 s.mem (Prod.ext l n.2))).elim
  exact can_weak h.frame.whole h.frame.cont s.mem n.1 d n.2 h.dust.sparse
    (h.weak_contact o nz n w l u)

theorem wall_free (u : Z) (pos : 0 < δ) : ColumnFree (wall u δ) u :=
  fun x e m => m (show x.2 ∈ ball u δ by rw [e]; exact mem_ball_self pos)

theorem RigidPairs.framed (rigid : RigidPairs f I (adverse f P Q) M)
    (height : ∀ x, (M x).1 = x.1) (k : Pieces f I P Q) (w : WeakErrors f I P Q) :
    FramedErrors (M ∘ f) I P Q := by
  apply parallel_errors (G := Homeomorph.refl _) k w (fun _ _ => rfl)
  intro i mi j mj l a
  simp only [Function.comp_apply,height] at l a
  obtain ⟨r,s⟩ := rigid j (k.last mj) i (k.first mi) ⟨mj,mi,l⟩ a.symm
  rw [s.at_point (k.first mi),r.at_point (k.last mj)] at a
  exact ⟨l,a,.inl ⟨s,r⟩⟩

theorem Exhausted.repair (e : Exhausted f I P Q b (wall (f b).2 δ) B M)
    (k : Pieces f I P Q) (w : WeakErrors f I P Q)
    (cover : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f j).2 = (f b).2 → i ∈ B) :
    Repair f I P Q b δ M ∧ RigidPairs f I (adverse f P Q) M := by
  have off (i j) (s : adverse f P Q i j) (a : (M (f i)).2 = (M (f j)).2) :
      (M (f i)).2 ≠ (f b).2 := fun p =>
    (e.fiber j (k.first s.2.1) (a.symm.trans p)).2
      (cover _ s.2.1 _ s.1 s.2.2 (e.fiber _ (k.last s.1) p).1)
  have rigid : RigidPairs f I (adverse f P Q) M :=
    fun i mi j mj t a => e.kept i mi j mj t a (off i j t a)
  refine ⟨⟨e.approx,e.height,e.fixed,e.thin,rigid.framed e.height k w,?_⟩,rigid⟩
  rintro ⟨i,⟨mi,j,mj,l,a⟩,y⟩
  simp only [Function.comp_apply,e.height,e.center] at l y
  exact off j i ⟨mj,mi,l⟩ a.symm (a.symm.trans y)

theorem PreparedPair.right_weak (h : PreparedPair J K p L l t r R f)
    (d : proj J K p l ≠ proj J K p r) (nz : ordinate J K p r ≠ 0)
    (weak : MiddleWeak J K p l r) : Repairable f L l r R r := by
  intro δ pos
  have a := h.cuts l (.inl rfl)
  have c := h.cuts r (.inr rfl)
  have y : (f l).2 ≠ (f r).2 := by rw [a,c]; exact d
  have b := h.frame.single y (b := r) (.inr rfl)
  have z : (f r).2.2 ≠ 0 := by rw [c]; exact nz
  have o : AtFiber J K p f (Icc L R) (f r).2 := by
    rw [c]
    exact (h.read r (.inr rfl) nz).fiber
  have s : RemovableAt f (Icc L R) r (Ioo l r) :=
    h.removable b o z (fun i mi _ => ⟨mi.2.ne,weak i mi⟩)
  obtain ⟨M,e,_⟩ := h.exhaust_cover b (wall_closed _ _) (wall_free _ pos).free
    (h.removable_cover b s)
  exact ⟨M,(e.repair h.frame.pieces h.weak (fun _ a _ _ _ _ => a)).1⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryTasks -/
section

/-!
# Reducing the remaining movements to weak ordinary comparisons on two distinct fibers
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a c d i j x z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip}
  {u v : Z}

/-- The right cut was kept. No visit in the indicated interval allows
the easier replacement argument, and the full forward pair is present. -/
structure LastVisits (J : Camera) (K : Knot) (p L l t r R : ℝ) : Prop where
  short : ∃ a, ShortOrdinary J K p L a l t r R
  guard : ∃ a ∈ Ico L l, Force J K p a r
  before : ∀ j ∈ Icc L l, ∀ i ∈ Ioo t r, ordinate J K p i ≠ 0 → ¬ Force J K p j i
  last : ∃ x, Tail J K p l t x r ∧ ¬ Replaces J K p L l t x r R

structure OrdinaryEnds (J : Camera) (K : Knot) (p L l t r R : ℝ) : Prop where
  times : l < t ∧ t < r
  distinct : proj J K p l ≠ proj J K p r
  left : LeftOrdinary J K p l t r R
  right : ordinate J K p r ≠ 0 →
    RightOrdinary J K p L l r R ∨ LastVisits J K p L l t r R

def FinishEnds : Prop :=
  ∀ {J K p L l t r R f}, OrdinaryEnds J K p L l t r R →
    PreparedPair J K p L l t r R f → OpenLow f L l r R

variable (q : ShortOrdinary J K p L a l t r R)
include q

theorem ShortOrdinary.last_visits (nr : ordinate J K p r ≠ 0) (o : Tail J K p l t x r)
    (no : ¬ Replaces J K p L l t x r R) : LastVisits J K p L l t r R := by
  have al := q.al.lt_of_ne (by
    intro e
    exact q.distinct_ordinary (.inr nr) (e ▸ q.active.bond.same))
  refine ⟨⟨a,q⟩,⟨a,⟨q.la,al⟩,q.active.bond,q.active.ordinary nr⟩,?_,x,o,no⟩
  intro j mj i mi n g
  exact q.noF _ mj _ mi (g.forward n)

theorem ShortOrdinary.ends (n : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) :
    OrdinaryEnds J K p L l t r R ∨
      ∃ c, Recut J K p L l t c r R ∧ OrdinaryEnds J K p L l t c R := by
  have d := q.distinct_ordinary n
  have left := q.left_guard (c := r) ⟨q.tr,le_rfl⟩ q.left_force
    (fun _ m => (m.1.not_ge m.2).elim)
  by_cases nr : ordinate J K p r ≠ 0
  case neg => exact .inl ⟨⟨q.lt,q.tr⟩,d,left,fun h => (nr h).elim⟩
  obtain ⟨x,o⟩ := q.tail nr
  by_cases w : Replaces J K p L l t x r R
  case neg => exact .inl ⟨⟨q.lt,q.tr⟩,d,left,fun _ => .inr (q.last_visits nr o w)⟩
  obtain ⟨c,mc,u,v⟩ := w
  have dc := (u.clear _ (left_mem_Icc.mpr u.inside.2)).2.symm
  refine .inr ⟨c,u,⟨q.lt,u.inside.1⟩,dc,q.left_guard u.inside ?_
    (fun j mj => (u.clear _ (Ioc_subset_Icc_self mj)).2),fun _ => .inl v⟩
  intro h
  obtain ⟨d,md,g⟩ := o.first h
  exact ⟨d,⟨md.1,md.2.trans mc.1⟩,g⟩

omit q

variable (q' : NearShort J K p .plane L a l t r R)
include q'

theorem NearShort.ends (n : ordinate J K p l ≠ 0 ∨ ordinate J K p r ≠ 0) :
    OrdinaryEnds J K p L l t r R ∨
      ∃ c, Recut J K p L l t c r R ∧ OrdinaryEnds J K p L l t c R :=
  q'.ordinary_data.ends n

theorem NearShort.by_ends (v : MoveData J K p t .plane) (n : ordinate J K p l ≠ 0 ∨
    ordinate J K p r ≠ 0) (sg : SignedMiddle J K p .plane L l r R)
    (finish : FinishEnds) : Inward J K p L l t r R := by
  rcases q'.ends n with g|⟨c,u,g⟩
  · exact q'.inward v sg (fun _ _ => finish g)
  have a := u.signed q'.frame q'.tgt q'.lt sg
  have f := u.frame q'.frame q'.lt
  have z := a.finish (u.weak q'.weak) q'.tgt q'.sur v.sp v.dust f.left q'.lt u.inside.1 f.right
    (fun _ _ => finish g)
  obtain ⟨i,mi,j,mj,h⟩ := z
  exact ⟨i,mi,j,⟨mj.1,mj.2.trans u.inside.2⟩,h⟩

omit q' in
theorem after_ends (h : FinishEnds) : ThreeCases :=
  after_right fun {_ _ _ _ _ _ _ _ _} g v n s => g.by_ends v n s h

end
end Tame.Level
end

/-! ## Intrexagon.VisitHulls -/
section

/-!
# Excluding a neighborhood of each lower mark from the guarded hulls
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {I P Q D : Set ℝ} {u : Z}

/-- The entire germ avoids the interior, even at an endpoint of the exterior. -/
def GermCover (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  ∀ x y, x < y → Icc x y ⊆ P → ∀ j ∈ Q,
    (∀ i ∈ Icc x y, alt J K p j < alt J K p i) →
    ∀ᶠ u in 𝓝 j, proj J K p u ∉ interior (body J K p x y)

theorem GermCover.side (h : GermCover J K p P Q) : CoveredSide J K p P Q :=
  fun x y xy sub j mj a => (h x y xy sub j mj a).self_of_nhds

theorem GermCover.shrink (h : GermCover J K p P Q) (a : I ⊆ P) (b : D ⊆ Q) :
    GermCover J K p I D :=
  fun x y xy sub j mj => h x y xy (sub.trans a) j (b mj)

theorem Target.germ_right (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (la : L ≤ a) (ar : a < r) (rr : r ≤ R)
    (q : StraddleF J K p .plane a r) (n : ordinate J K p r ≠ 0) :
    GermCover J K p (Icc a r) (Ioc r R) := by
  intro x y xy sub j mj above
  have h := sub (left_mem_Icc.mpr xy.le)
  have k := sub (right_mem_Icc.mpr xy.le)
  have sep : SeparateLevels J K p .plane r j :=
    fun y => (n (y.1.resolve_right (by intro e; cases e))).elim
  exact q.bond.exclusion (q.ordinary n) s.lines s.absent h.1 xy k.2 mj.1
    (mj.2.trans_lt w.rp) (w.pl.trans_le (add_le_add_left la _))
    (fun _ m => w.live _ (Icc_subset_Icc la rr (sub m)))
    (w.live _ ⟨la.trans (ar.trans mj.1).le,mj.2⟩) above sep

theorem Target.germ_left (w : Target J K p L t R) (s : OrdinaryBase J K p)
    (ll : L ≤ l) (ld : l < d) (dr : d ≤ R)
    (q : StraddleB J K p .plane l d) (n : ordinate J K p l ≠ 0) :
    GermCover J K p (Icc l d) (Ico L l) := by
  have z := w.back.germ_right s.back (sub_le_sub_left dr _) (sub_lt_sub_left ld _)
    (sub_le_sub_left ll _) q.back ((back_ordinate _ _ _ _).trans_ne n)
  intro x y xy sub j mj above
  have m : Icc (backwards y) (backwards x) ⊆ Icc (backwards d) (backwards l) := by
    have X := sub (left_mem_Icc.mpr xy.le)
    have Y := sub (right_mem_Icc.mpr xy.le)
    exact Icc_subset_Icc (sub_le_sub_left Y.2 _) (sub_le_sub_left X.1 _)
  have high : ∀ i ∈ Icc (backwards y) (backwards x),
      alt J K.back (-p) (backwards j) < alt J K.back (-p) i := by
    intro i hi
    have y := above (backwards i) (by rw [← back_icc]; exact mem_image_of_mem _ hi)
    rw [← back_back i,alt,alt,back_ray,back_ray]
    exact y
  have e := z _ _ (sub_lt_sub_left xy _) m _ ⟨sub_lt_sub_left mj.2 _,sub_le_sub_left mj.1 _⟩ high
  filter_upwards [(back_cont.tendsto j).eventually e] with i hi
  rw [← back_body,← proj_backwards]
  exact hi

theorem GermCover.union (h : GermCover J K p P Q) (k : GermCover J K p P I) :
    GermCover J K p P (Q ∪ I) :=
  fun x y xy sub j mj => mj.elim (h x y xy sub j) (k x y xy sub j)

variable (q : ShortOrdinary J K p L a l t r R)
include q

theorem ShortOrdinary.guard_left (lb : l < b) (by' : b < y) (yr : y ≤ r)
    (f : Force J K p y b) (ny : ordinate J K p y ≠ 0) :
    GermCover J K p (Icc b y) (Ico L b) := by
  have n := f.1.on.symm.trans_ne ny
  exact q.tgt.germ_left q.sur (q.frame.left.trans lb).le by' (yr.trans q.frame.right.le) (f.B n) n

theorem ShortOrdinary.guard_right (nr : ordinate J K p r ≠ 0) :
    GermCover J K p (Icc l r) (Ioc r R) :=
  (q.tgt.germ_right q.sur q.la (q.al.trans_lt (q.lt.trans q.tr)) q.frame.right.le q.active nr).shrink
    (Icc_subset_Icc q.al le_rfl) Subset.rfl

variable (o : Tail J K p l t x r)
include o

theorem Tail.spanned (mc : c ∈ Ioo x r) (h : ¬ Unspanned J K p l c r) :
    ∃ b y, l < b ∧ c ∈ Ioo b y ∧ y ≤ r ∧ GermCover J K p (Icc b y) (wings L l r R) := by
  unfold Unspanned at h
  push Not at h
  obtain ⟨b,mb,y,my,f⟩ := h
  have n := (o.clear y ⟨(mc.1.trans my.1).le,my.2⟩).1
  have s := q.guard_left mb.1 (mb.2.trans my.1) my.2 f n
  have t := q.guard_right (o.clear r (right_mem_Icc.mpr o.bound.2.le)).1
  exact ⟨b,y,mb.1,⟨mb.2,my.1⟩,my.2,(s.shrink Subset.rfl
    (Ico_subset_Ico le_rfl mb.1.le)).union (t.shrink (Icc_subset_Icc mb.1.le my.2) Subset.rfl)⟩

structure SplitGuard (J : Camera) (K : Knot) (p L l b c y r R : ℝ) : Prop where
  lb : l < b
  mid : c ∈ Ioo b y
  yr : y < r
  left : GermCover J K p (Icc b c) (Ico L b)
  next : GermCover J K p (Icc c y) (Ico L c)
  whole : GermCover J K p (Icc b y) (Ioc r R)
  past : ∀ i ∈ Ioo l c, Unspanned J K p l i r → i ≤ b

theorem Tail.split_guard (no : ¬ Replaces J K p L l t x r R) (mc : c ∈ Ioo x r)
    (h : Unspanned J K p l c r) (low : alt J K p c < alt J K p r) :
    ∃ b y, SplitGuard J K p L l b c y r R := by
  obtain ⟨b,mb,f⟩ := o.incoming q no mc h
  obtain ⟨y,my,g⟩ := o.outgoing q no mc h low
  refine ⟨b,y,mb.1,⟨mb.2,my.1⟩,my.2,q.guard_left mb.1 mb.2 mc.2.le f
    (o.clear _ (Ioo_subset_Icc_self mc)).1,q.guard_left (mb.1.trans mb.2) my.1 my.2.le g
    (o.clear _ ⟨(mc.1.trans my.1).le,my.2.le⟩).1,
    (q.guard_right (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1).shrink
      (Icc_subset_Icc mb.1.le my.2.le) Subset.rfl,?_⟩
  intro i mi z
  exact le_of_not_gt (fun bi => z b ⟨mb.1,bi⟩ c ⟨mi.2,mc.2.le⟩ f)

theorem Tail.weak_pair (no : ¬ Replaces J K p L l t x r R) (mc : c ∈ Ioo x r)
    (h : Unspanned J K p l c r) (mi : i ∈ Ioo l c) (hi : Unspanned J K p l i r)
    (b : Bond J K p i c) : ¬ OrdinaryFull J K p i c :=
  fun f => no (o.replace q mc h (.inl (hi.forward mi mc.2.le ⟨b,f⟩)))

omit q o in
theorem SplitGuard.halves (g : SplitGuard J K p L l b c y r R) {y' : ℝ} (bi : b ≤ i) (ys : y' ≤ y) :
    GermCover J K p (Icc i c) (Ico L b) ∧ GermCover J K p (Icc c y') (Ico L b) :=
  ⟨g.left.shrink (Icc_subset_Icc bi le_rfl) Subset.rfl,
    g.next.shrink (Icc_subset_Icc le_rfl ys) (Ico_subset_Ico le_rfl g.mid.1.le)⟩

end
end Tame.Level
end

/-! ## Intrexagon.RemoteCaps -/
section

/-!
# Removing the adverse remote visits

For a guard at either end, Y contains the part of the middle missed by
the guard and W the remote wing. After the compact removals, two free
levels straddle the cut. Every remaining hit of Y is below both levels,
and every remaining hit of W is above both.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q B W : Set ℝ} {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

variable {Y : Set ℝ} {w : ℝ}

structure JointData (J : Camera) (K : Knot) (p L l t r R b : ℝ) (f : ℝ → Strip) : Prop
    extends MiddleData J K p L l t r R f where
  mark : b ∈ ({l,r} : Set ℝ)
  joint : SingleJoint f L l r R b
  original : AtFiber J K p f (Icc L R) (f b).2
  nz : (f b).2.2 ≠ 0

theorem PreparedPair.jointData (h : PreparedPair J K p L l t r R f)
    (d : proj J K p l ≠ proj J K p r) (m : b ∈ ({l,r} : Set ℝ))
    (n : ordinate J K p b ≠ 0) : JointData J K p L l t r R b f := by
  have y : (f l).2 ≠ (f r).2 := by
    rw [h.cuts _ (.inl rfl),h.cuts _ (.inr rfl)]
    exact d
  refine ⟨h.toMiddleData,m,h.frame.single y m,?_,?_⟩
  · rw [h.cuts _ m]
    exact (h.read b m n).fiber
  rw [h.cuts _ m]
  exact n

theorem JointData.ejected_at (h : JointData J K p L l t r R b f)
    (e : PairEjection f L l r R F (f b).2 B M) (a : M (f b) = f b) :
    JointData J K p L l t r R b (M ∘ f) := by
  refine ⟨h.ejected e,h.mark,h.joint.ejected h.frame e a,?_,?_⟩
  · rw [show (M ∘ f) b = f b from a]
    exact h.original.ejected e
  rw [show (M ∘ f) b = f b from a]
  exact h.nz

theorem JointData.same (h : JointData J K p L l t r R b f) :
    f b = Chord.image J K p b := h.original.here ⟨h.joint.mem,rfl⟩

theorem JointData.ne (h : JointData J K p L l t r R b f) (mi : i ∈ Ioo l r) : i ≠ b :=
  fun e => h.mark.elim (fun u => mi.1.ne (e.trans u).symm)
    (fun u => mi.2.ne (e.trans (mem_singleton_iff.mp u)))

/-- The exact two sets whose undesirable visits are weak with the mark. -/
structure RemoteSets (J : Camera) (K : Knot) (p L R b : ℝ) (Y W : Set ℝ) : Prop where
  cy : IsCompact Y
  cw : IsCompact W
  sy : Y ⊆ Icc L R
  sw : W ⊆ Icc L R
  my : b ∉ Y
  mw : b ∉ W
  ty : ∀ i ∈ Y, ¬ Force J K p b i
  tw : ∀ j ∈ W, ¬ Force J K p j b

structure OutsideGap (f : ℝ → Strip) (L R b : ℝ) (Y W : Set ℝ) (z w : ℝ) : Prop where
  lo : z < (f b).1
  hi : (f b).1 < w
  free_lo : GapAt f (Icc L R) (f b).2 z
  free_hi : GapAt f (Icc L R) (f b).2 w
  first : ∀ i ∈ Y, (f i).2 = (f b).2 → (f i).1 < z
  last : ∀ j ∈ W, (f j).2 = (f b).2 → w < (f j).1

def distant (f : ℝ → Strip) (b : ℝ) (Y W : Set ℝ) :=
  (Y ∩ (fun i => (f i).1) ⁻¹' Ici (f b).1) ∪ (W ∩ (fun j => (f j).1) ⁻¹' Iic (f b).1)

theorem RemoteSets.compact (q : RemoteSets J K p L R b Y W) (c : ContinuousOn f (Icc L R)) :
    IsCompact (distant f b Y W) :=
  (q.cy.of_isClosed_subset ((c.fst.mono q.sy).preimage_isClosed_of_isClosed
    q.cy.isClosed isClosed_Ici) inter_subset_left).union
  (q.cw.of_isClosed_subset ((c.fst.mono q.sw).preimage_isClosed_of_isClosed
    q.cw.isClosed isClosed_Iic) inter_subset_left)

theorem JointData.remote_removable (h : JointData J K p L l t r R b f)
    (q : RemoteSets J K p L R b Y W) :
    RemovableAt f (Icc L R) b (distant f b Y W) := by
  apply h.removable h.joint h.original h.nz
  intro i mi v
  have a : (f i).1 = alt J K p i := congrArg Prod.fst (h.original.here v)
  have c : (f b).1 = alt J K p b := congrArg Prod.fst h.same
  rcases mi with u|u
  · exact ⟨fun e => q.my (e ▸ u.1),q.ty _ u.1,
      fun g => (show (f b).1 ≤ (f i).1 from u.2).not_gt (a.trans_lt (g.1.lt.trans_eq c.symm))⟩
  exact ⟨fun e => q.mw (e ▸ u.1),
    fun g => (show (f i).1 ≤ (f b).1 from u.2).not_gt (c.trans_lt (g.1.lt.trans_eq a.symm)),q.tw _ u.1⟩

theorem RemoteSets.gap (q : RemoteSets J K p L R b Y W) (h : PairFrame f L l r R)
    (g : ∀ i ∈ visits f (Icc L R) (f b).2, i ∉ distant f b Y W) :
    ∃ z w, OutsideGap f L R b Y W z w := by
  have y := h.cont.mono q.sy
  have x := h.cont.mono q.sw
  have a (i) (m : i ∈ visits f Y (f b).2) : (f i).1 < (f b).1 :=
    lt_of_not_ge fun v => g i ⟨q.sy m.1,m.2⟩ (.inl ⟨m.1,v⟩)
  have c (j) (m : j ∈ visits f W (f b).2) : -(f j).1 < -(f b).1 :=
    neg_lt_neg (lt_of_not_ge fun v => g j ⟨q.sw m.1,m.2⟩ (.inr ⟨m.1,v⟩))
  obtain ⟨u,l0,v⟩ := compact_below (visits_compact q.cy y (f b).2)
    (y.fst.mono (fun _ m => m.1)) a
  obtain ⟨s,l1,d⟩ := compact_below (visits_compact q.cw x (f b).2)
    (x.fst.neg.mono (fun _ m => m.1)) c
  have gaps := (h.thin (f b).2).gaps isCompact_Icc h.cont h.inj
  obtain ⟨z,l,uz,zb⟩ := gaps.exists_between l0
  obtain ⟨w,r,bw,ws⟩ := gaps.exists_between (show (f b).1 < -s by linarith)
  refine ⟨z,w,zb,bw,l,r,fun i m e => (v i ⟨m,e⟩).trans uz,?_⟩
  intro i m e
  have a : -(f i).1 < s := d i ⟨m,e⟩
  linarith only [a,ws]

theorem JointData.cap (h : JointData J K p L l t r R b f) (q : RemoteSets J K p L R b Y W)
    (cf : IsClosed F) (fr : ColumnFree F (f b).2) (pos : 0 < δ) :
    ∃ M z w, Stack.Small M δ ∧ PairEjection f L l r R F (f b).2 (distant f b Y W) M ∧
      M (f b) = f b ∧ JointData J K p L l t r R b (M ∘ f) ∧ OutsideGap (M ∘ f) L R b Y W z w := by
  obtain ⟨M,s,e,v⟩ := h.eject_compact h.joint cf fr (q.compact h.frame.cont)
    (h.remote_removable q) pos
  have a := v.at_point h.joint.mem
  have g := h.ejected_at e a
  obtain ⟨z,w,j⟩ := q.gap g.frame (by
    intro i m
    have u : (M (f i)).2 = (f b).2 := m.2.trans (congrArg Prod.snd a)
    simpa only [distant,Function.comp_apply,e.height] using (e.removes i m.1 u).1)
  exact ⟨M,z,w,s,e,a,g,j⟩

theorem Repair.prepend (n : Repair (M ∘ f) I P Q b δ N)
    (a : PL.Made M) (k : ∀ x, (M x).1 = x.1) (fix : EqOn M id (wall (f b).2 δ))
    (e : M (f b) = f b) : Repair f I P Q b δ (M.trans N) := by
  have g := n.fixed
  rw [show (M ∘ f) b = f b from e] at g
  exact ⟨a.trans n.approx,fun x => (n.height _).trans (k _),fixed_trans fix g,
    n.thin,n.frame,n.clear⟩

end
end Tame.Level
end

/-! ## Intrexagon.UpperReserve -/
section

/-! # A separator against just the lower exterior part of the trace -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I Q D B W V : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

open Engulf
variable {U T : Set Z}

structure UpperReserve (f : ℝ → Strip) (I Q B : Set ℝ) (u : Z) (z : ℝ) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  core : ∀ i ∈ visits f I u, (f i).1 < z →
    ∀ᶠ s in 𝓝[I] i, s ∈ Q → (f s).2 ∈ closure U
  edge : ∀ i ∈ visits f I u, i ∈ B →
    z < (f i).1 ∧ ∀ᶠ s in 𝓝[I] i, (f s).2 ∉ U ∧ ((f s).2 ∈ closure U → (f s).2 ∈ T)

def CanLiftOff (f : ℝ → Strip) (I Q B : Set ℝ) (u : Z) (z : ℝ) :=
  IsClosed B ∧ ∃ U T, UpperReserve f I Q B u z U T

theorem JointData.lift_off (h : JointData J K p L l t r R b f)
    (a : CanLiftOff f (Icc L R) (wings L l r R) B (f b).2 z)
    (hi : (f b).1 < z) (gap : GapAt f (Icc L R) (f b).2 z)
    : ReservedAt f (Icc L R) (Ioo l r) (wings L l r R) b {b} ∅ B := by
  obtain ⟨cb,U,T,q⟩ := a
  have k := h.frame
  let W := {i | z < (f i).1}
  have stable : StableRank f (Icc L R) W (f b).2 :=
    stable_above k.cont.fst (fun _ m => gap _ m.1 m.2)
  have un := h.joint.uniform k h.weak W hi.not_gt stable
  have small := h.weak.small
  rw [← adverse_bad k.pieces] at small
  intro M F D e kept
  exact reserve_one (B := B) un k.whole k.cont k.inj small q.side q.sparse cb h.joint.mem hi.not_gt
    W Subset.rfl (by
      intro x m bx
      obtain ⟨y,hx⟩ := q.edge x m bx
      exact ((k.cont.fst x m.1).eventually (lt_mem_nhds y)).and hx) (by
      intro x m
      rcases (gap x m.1 m.2).lt_or_gt with y|y
      · right; left
        filter_upwards [(k.cont.fst x m.1).eventually (gt_mem_nhds y),q.core x m y]
          with _ ky g _ h t
        rcases t with t|t
        · exact (ky.not_gt (lt_trans h t.2.2)).elim
        exact g t.1
      exact .inl ((k.cont.fst x m.1).eventually (lt_mem_nhds y))) e kept

end
end Tame.Level
end

/-! ## Intrexagon.LiftMany -/
section

/-! # Finitely many upper removals above a common free height -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I B W V : Set ℝ} {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

theorem GapAt.after (q : GapAt f I u z) {S : ℝ → ℝ → Prop}
    (e : Eject f I S F u B M) : GapAt (M ∘ f) I u z := by
  intro i m y
  rw [Function.comp_apply,e.height]
  exact q i m (e.visits (show i ∈ visits (M ∘ f) I u from ⟨m,y⟩)).2

theorem OutsideGap.after {Y : Set ℝ} (q : OutsideGap f L R b Y W x y)
    (a : RemoteSets J K p L R b Y W)
    (e : PairEjection f L l r R F (f b).2 B M) (v : M (f b) = f b) :
    OutsideGap (M ∘ f) L R b Y W x y := by
  have z := congrArg Prod.snd v
  refine ⟨(congrArg Prod.fst v).symm ▸ q.lo,(congrArg Prod.fst v).symm ▸ q.hi,?_,?_,?_,?_⟩
  · rw [show (M ∘ f) b = f b from v]
    exact q.free_lo.after e
  · rw [show (M ∘ f) b = f b from v]
    exact q.free_hi.after e
  · intro i m k
    rw [Function.comp_apply,e.height]
    exact q.first i m (e.visits (show i ∈ visits (M ∘ f) (Icc L R) (f b).2 from
      ⟨a.sy m,k.trans z⟩)).2
  intro j m k
  rw [Function.comp_apply,e.height]
  exact q.last j m (e.visits (show j ∈ visits (M ∘ f) (Icc L R) (f b).2 from
    ⟨a.sw m,k.trans z⟩)).2

theorem JointData.lift_compact (h : JointData J K p L l t r R b f)
    (hi : (f b).1 < z) (gap : GapAt f (Icc L R) (f b).2 z)
     (cf : IsClosed F) (fr : ColumnFree F (f b).2)
    (k : IsCompact B) (loc : ∀ i ∈ B, i ∈ visits f (Icc L R) (f b).2 →
      ∃ V ∈ 𝓝 i, CanLiftOff f (Icc L R) (wings L l r R) V (f b).2 z) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ PairEjection f L l r R F (f b).2 B M ∧ Still f (Icc L R) M b := by
  refine ReservedCover.start ?_ h.frame.pieces h.frame.thin cf fr.free k pos
  intro i m y
  obtain ⟨V,n,g⟩ := loc i m y
  exact ⟨V,n,h.lift_off g hi gap⟩

end
end Tame.Level
end

/-! ## Intrexagon.InteriorCone -/
section

/-! # Local cone bounds at the boundary of a convex planar set -/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section
variable {H A B : Set Z} {u : Z} {a b : ℝ}

theorem frame_step (n : b ≠ 0) (x y : Z)
    (p : (frame a b n y).2 < (frame a b n x).2) :
    let d := (frame a b n x).2 - (frame a b n y).2
    let w := ((frame a b n x).1 - (frame a b n y).1) / d
    y + d • ((a+w,b) : Z) = x := by
  let G := frame a b n
  let d := (G x).2 - (G y).2
  let e := (G x).1 - (G y).1
  have z : d ≠ 0 := (sub_pos.mpr p).ne'
  have k : d * (e/d) = e := mul_div_cancel₀ e z
  change y + d • ((a+e/d,b) : Z) = x
  apply Prod.ext
  · change y.1 + d*(a + e/d) = x.1
    rw [mul_add,k]
    change y.1 + ((b⁻¹*x.2-b⁻¹*y.2)*a+((x.1-(a/b)*x.2)-(y.1-(a/b)*y.2))) = x.1
    simp only [div_eq_mul_inv]
    ring
  change y.2 + (b⁻¹*x.2-b⁻¹*y.2)*b = x.2
  field_simp
  <;> ring

theorem direction_inside (h : (interior H).Nonempty) (u : Z) :
    ∃ a b : ℝ, b ≠ 0 ∧ u + ((a,b) : Z) ∈ interior H := by
  obtain ⟨⟨x,y⟩,m⟩ := h
  have q : ∃ t, t ≠ u.2 ∧ (x,t) ∈ interior H := by
    by_cases e : y = u.2
    · subst y
      have l : ∀ᶠ t in 𝓝 u.2, (x,t) ∈ interior H :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (isOpen_interior.eventually_mem m)
      obtain ⟨a,b,⟨d,p⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp l
      obtain ⟨t,v,w⟩ := exists_between p
      exact ⟨t,v.ne',k ⟨d.trans v,w⟩⟩
    exact ⟨y,e,m⟩
  obtain ⟨t,n,y⟩ := q
  refine ⟨x-u.1,t-u.2,sub_ne_zero.mpr n,?_⟩
  rwa [show u + ((x-u.1,t-u.2) : Z) = (x,t) by
    exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)]

def Separates (H O : Set Z) (u : Z) : Prop :=
  ∃ r > 0, ∀ A B : Set Z, IsCompact A → IsCompact B → u ∈ A → u ∈ B →
      A ⊆ closedBall u r → B ⊆ closedBall u r → Disjoint A O → B ⊆ H →
      ∃ U, Side U u ∧ A ⊆ closure U ∧ Disjoint B U ∧ B ∩ closure U ⊆ A ∧ A \ B ⊆ U

/-- A single direction towards the common interior handles both pieces. -/
theorem separates_union {H₁ H₂ : Set Z} (c : Convex ℝ H₁) (d : Convex ℝ H₂)
    (h : (interior H₁ ∩ interior H₂).Nonempty) (u : Z) :
    Separates (H₁ ∪ H₂) (interior H₁ ∪ interior H₂) u := by
  rw [← interior_inter] at h
  obtain ⟨a,b,n,k⟩ := direction_inside h u
  let G := frame a b n
  have near : ∀ᶠ p : Z × ℝ in 𝓝 (u,0), p.1 + ((a+p.2,b) : Z) ∈ interior (H₁ ∩ H₂) := by
    have cg : Continuous (fun p : Z × ℝ => p.1 + ((a+p.2,b) : Z)) := by fun_prop
    apply (cg.tendsto (u,0)).eventually
    simpa only [add_zero] using isOpen_interior.eventually_mem k
  rw [nhds_prod_eq] at near
  obtain ⟨X,x,Y,y,q⟩ := mem_prod_iff.mp near
  obtain ⟨ρ,p,inY⟩ := Metric.mem_nhds_iff.mp y
  have g : ∀ᶠ t in 𝓝 u, (G t).2 ∈ Ioo ((G u).2-1/2) ((G u).2+1/2) :=
    (G.continuous.snd.tendsto _).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨r,pr,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem x g)
  refine ⟨r,pr,?_⟩
  intro A B ca cb ma mb sa sb da ib
  have con : Cone (G '' A) (G '' B) ρ⁻¹ := by
    rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩
    have hi := disjoint_left.mp da mi
    have hj := ib mj
    by_contra! bad
    let t := (G i).2-(G j).2
    let w := ((G i).1-(G j).1)/t
    have t0 : 0 < t := lt_of_le_of_lt (by positivity) bad
    have t1 : t ≤ 1 := by
      unfold t
      linarith only [(v (sa mi)).2.2,(v (sb mj)).2.1]
    have wY : w ∈ Y := by
      apply inY
      rw [mem_ball,Real.dist_eq,sub_zero]
      unfold w
      rw [abs_div,abs_of_pos t0,div_lt_iff₀ t0]
      exact (inv_mul_lt_iff₀ p).mp bad
    have b0 := q (show (j,w) ∈ X ×ˢ Y from ⟨(v (sb mj)).1,wY⟩)
    have target : j + ((a+w,b) : Z) ∈ interior H₁ ∩ interior H₂ := by
      rw [← interior_inter]
      exact b0
    have it : t ∈ Ioc (0:ℝ) 1 := ⟨t0,t1⟩
    apply hi
    rw [← frame_step (a := a) n i j (sub_pos.mp t0)]
    exact hj.elim (fun y => .inl (c.add_smul_mem_interior y target.1 it))
      (fun y => .inr (d.add_smul_mem_interior y target.2 it))
  obtain ⟨g,b⟩ := con.tight (inv_pos.mpr p).le (lt_add_one _) (ca.image G.continuous) (cb.image G.continuous)
    ⟨_,mem_image_of_mem _ ma⟩ ⟨_,mem_image_of_mem _ mb⟩
  obtain ⟨V,U,z⟩ := Clear.wall b
  have inc : A ⊆ closure U := by
    rw [z.front.co]
    exact fun _ a => disjoint_left.mp z.front.safe a
  refine ⟨U,(z.back.edge _ mb (inc ma)).1,inc,z.back.safe,
    fun i e => (z.back.edge i e.1 e.2).2.1,?_⟩
  intro i e
  by_contra out
  have h : i ∈ closure V := by rw [z.back.co]; exact out
  exact e.2 (z.front.edge _ e.1 h).2.1

theorem tight_hull_side (c : Convex ℝ H) (h : (interior H).Nonempty) (u : Z) :
    Separates H (interior H) u := by
  simpa only [union_self] using separates_union c c (by rwa [inter_self]) u

end
end Tame.Clear
end

/-! ## Intrexagon.OuterWitnesses -/
section

/-!
# A compact family of exterior witnesses

The closed side used to pin an upper band can be made to detect
every parameter germ which leaves a convex set. We choose one test
point for each basic interval and bound its distance to the central
projection by a sequence tending to zero. No new contacts on the
body are introduced away from the central projection.
-/
namespace Tame.Graph
open Set Topology Filter TopologicalSpace Metric Chord
noncomputable section

theorem exterior_witnesses {I : Set ℝ} {f : ℝ → Pt} (c : ContinuousOn f I)
    (H : Set Pt) (u : Pt) {ρ : ℝ} (p : 0 < ρ) :
    ∃ D : Set Pt, IsCompact D ∧ D ⊆ closedBall u ρ ∧ (∀ v ∈ D, v ∈ H → v = u) ∧
      ∀ x ∈ I, f x = u → (∃ᶠ s in 𝓝[I] x, f s ∉ H) →
        ∃ᶠ s in 𝓝[I] x, f s ∈ D ∧ f s ∉ H := by
  obtain ⟨B,k,_,base⟩ := exists_countable_basis ℝ
  obtain ⟨V,v,_⟩ := base.mem_nhds_iff.mp (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0:ℝ))
  obtain ⟨W,rfl⟩ := k.exists_eq_range ⟨V,v⟩
  obtain ⟨r,_,pr,tr⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let P (n : ℕ) (s : ℝ) := s ∈ W n ∧ s ∈ I ∧ f s ∉ H ∧ f s ∈ ball u (min ρ (r n))
  have each (n) : ∃ z : Pt, z ∈ ball u (min ρ (r n)) ∧ (z ∈ H → z = u) ∧
      ((∃ s, P n s) → ∃ s, P n s ∧ f s = z) := by
    by_cases m : ∃ s, P n s
    · obtain ⟨s,ms⟩ := m
      exact ⟨f s,ms.2.2.2,fun h => (ms.2.2.1 h).elim,fun _ => ⟨s,ms,rfl⟩⟩
    exact ⟨u,mem_ball_self (lt_min p (pr n)),fun _ => rfl,fun h => (m h).elim⟩
  choose z a b g using each
  have lim : Tendsto z atTop (𝓝 u) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [tr.eventually (gt_mem_nhds e)] with n h using
      (mem_ball.mp (a n)).trans ((min_le_right _ _).trans_lt h)
  refine ⟨insert u (range z),lim.isCompact_insert_range,?_,?_,?_⟩
  · rintro _ (rfl|⟨n,rfl⟩)
    · exact mem_closedBall_self p.le
    exact ball_subset_closedBall (ball_subset_ball (min_le_left _ _) (a n))
  · rintro _ (rfl|⟨n,rfl⟩) e
    · rfl
    exact b n e
  intro x mx eq freq
  rw [frequently_nhdsWithin_iff]
  apply frequently_iff.mpr
  intro U nh
  obtain ⟨_,⟨n,rfl⟩,m,sub⟩ := base.mem_nhds_iff.mp nh
  have nb : ball u (min ρ (r n)) ∈ 𝓝 (f x) := by rw [eq]; exact ball_mem_nhds _ (lt_min p (pr n))
  obtain ⟨s,out,v,i,d⟩ := (freq.and_eventually
    (inter_mem (mem_nhdsWithin_of_mem_nhds ((base.isOpen (mem_range_self n)).mem_nhds m))
      (inter_mem self_mem_nhdsWithin ((c x mx).eventually nb)))).exists
  obtain ⟨y,⟨l,k,o,_⟩,e⟩ := g n ⟨s,v,i,out,d⟩
  exact ⟨y,sub l,⟨.inr ⟨n,e.symm⟩,o⟩,k⟩

end
end Tame.Graph
end

/-! ## Intrexagon.UpperCone -/
section

/-! # Turning convex exclusion into a reserve above a free height -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {D B V : Set ℝ} {u v : Z} {H : Set Z}

open Engulf

theorem thin_point (u : Z) : Graph.Thin {u} := by
  refine ⟨fun _ => {u},fun _ => ⟨isCompact_singleton,isTotallyDisconnected_singleton⟩,?_⟩
  exact subset_iUnion (fun _ : ℕ => {u}) 0

def belowWing (f : ℝ → Strip) (L l r R z : ℝ) :=
  (Icc L l ∪ Icc r R) ∩ (fun i => (f i).1) ⁻¹' Iic z

theorem PairFrame.below_compact (h : PairFrame f L l r R) (z : ℝ) :
    IsCompact (Tip.shadow f (belowWing f L l r R z)) := by
  have c := h.cont.mono h.exterior
  have k : IsCompact (Icc L l ∪ Icc r R) := isCompact_Icc.union isCompact_Icc
  have v : IsCompact (belowWing f L l r R z) :=
    k.of_isClosed_subset (c.fst.preimage_isClosed_of_isClosed k.isClosed isClosed_Iic) inter_subset_left
  exact v.image_of_continuousOn (c.snd.mono inter_subset_left)

def upperContacts (f : ℝ → Strip) (L l r R : ℝ) :=
  ({(f l).2} ∪ {(f r).2}) ∪ ErrorFootprint f (Ioo l r) (wings L l r R)

theorem upperContacts.mem (m : i ∈ Ioo l r) (p : z < (f i).1)
    (a : (f i).2 ∈ Tip.shadow f (belowWing f L l r R z)) :
    (f i).2 ∈ upperContacts f L l r R := by
  obtain ⟨j,⟨mj,k⟩,e⟩ := a
  have y : (f j).1 < (f i).1 := lt_of_le_of_lt k p
  have b : j ∈ wings L l r R → (f i).2 ∈ upperContacts f L l r R :=
    fun n => .inr ⟨i,⟨m,j,n,y,e.symm⟩,rfl⟩
  rcases mj with h|h
  · rcases h.2.eq_or_lt with rfl|v
    · exact .inl (.inl e.symm)
    exact b (.inl ⟨h.1,v⟩)
  rcases h.1.eq_or_lt with rfl|v
  · exact .inl (.inr e.symm)
  exact b (.inr ⟨v,h.2⟩)

/-- The same side separates a high visit from the lower wing and
carries the exterior witnesses, whenever they are required. -/
theorem JointData.cone_side (h : JointData J K p L l t r R b f) {O : Set Z}
    (mi : i ∈ Ioo l r) (e : (f i).2 = u) (wi : z < (f i).1)
    (base : u ∈ Tip.shadow f (belowWing f L l r R z)) (out : u ∉ O)
    (sep' : Separates H O u) (op : IsOpen O) (subO : O ⊆ H)
    (near : ∀ᶠ j in 𝓝 i, (f j).2 ∈ H) :
    ∃ U, Side U u ∧ Graph.Thin (upperContacts f L l r R) ∧
      (∀ᶠ v in 𝓝 u, v ∈ Tip.shadow f (belowWing f L l r R z) → v ∉ O → v ∈ closure U) ∧
      (∀ x ∈ visits f (Icc L R) u, (∃ᶠ j in 𝓝[Icc L R] x, (f j).2 ∉ H) →
        ∃ᶠ j in 𝓝[Icc L R] x, (f j).2 ∈ U) ∧
      ∀ᶠ j in 𝓝 i, j ∈ Ioo l r ∧ z < (f j).1 ∧ (f j).2 ∉ U ∧
        ((f j).2 ∈ closure U → (f j).2 ∈ upperContacts f L l r R) := by
  let k := h.frame.pieces
  have ci := (k.cont i (k.first mi)).continuousAt
    (mem_of_superset (isOpen_Ioo.mem_nhds mi) k.first)
  obtain ⟨ρ,q,sep⟩ := sep'
  obtain ⟨D,cd,ds,dh,wit⟩ := Graph.exterior_witnesses k.cont.snd H u q
  let A₀ := (Tip.shadow f (belowWing f L l r R z) ∩ closedBall u ρ) \ O
  let A := A₀ ∪ D
  have ca : IsCompact A := (((h.frame.below_compact z).inter (isCompact_closedBall u ρ)).inter_right
    op.isClosed_compl).union cd
  have ma : u ∈ A₀ := ⟨⟨base,mem_closedBall_self q.le⟩,out⟩
  have trim : ∀ v ∈ A, v ∈ H → v ∈ A₀ := by
    rintro v (m|m) y
    · exact m
    rwa [dh _ m y]
  have nb : ∀ᶠ j in 𝓝 i, j ∈ Ioo l r ∧ z < (f j).1 ∧ (f j).2 ∈ H ∧
      (f j).2 ∈ closedBall u ρ := by
    filter_upwards [isOpen_Ioo.mem_nhds mi,ci.fst.eventually (lt_mem_nhds wi),near,
      ci.snd.eventually (show closedBall u ρ ∈ 𝓝 (f i).2 by rw [e]; exact closedBall_mem_nhds _ q)]
      with j m l y a using ⟨m,l,y,a⟩
  obtain ⟨d,v,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  let B := Tip.shadow f (closedBall i d)
  have sub : closedBall i d ⊆ Icc L R := fun _ x => k.first (s x).1
  have cb : IsCompact B := (isCompact_closedBall _ _).image_of_continuousOn (k.cont.snd.mono sub)
  have mb : u ∈ B := ⟨i,mem_closedBall_self v.le,e⟩
  have bh : B ⊆ H := by rintro _ ⟨j,m,rfl⟩; exact (s m).2.2.1
  obtain ⟨U,side,inc,dis,bnd,openU⟩ := sep A B ca cb (Or.inl ma) mb
    (union_subset (fun _ t => t.1.2) ds)
    (by rintro _ ⟨j,m,rfl⟩; exact (s m).2.2.2)
    (disjoint_left.mpr fun _ m y => (trim _ m (subO y)).2 y) bh
  refine ⟨U,side,thin_join (thin_join (thin_point _) (thin_point _)) h.weak.small,?_,?_,?_⟩
  · filter_upwards [closedBall_mem_nhds u q] with y m a o using inc (.inl ⟨⟨a,m⟩,o⟩)
  · intro x mx l0
    exact (wit x mx.1 mx.2 l0).mono fun _ m => openU ⟨.inr m.1,fun y => m.2 (bh y)⟩
  filter_upwards [closedBall_mem_nhds i v] with x m
  have y : (f x).2 ∈ B := ⟨x,m,rfl⟩
  exact ⟨(s m).1,(s m).2.1,disjoint_left.mp dis y,fun c =>
    upperContacts.mem (s m).1 (s m).2.1 (trim _ (bnd ⟨y,c⟩) (bh y)).1.1⟩


theorem JointData.rim (h : JointData J K p L l t r R b f)
    (p : (f b).1 < z) (guard : Shield f (wings L l r R) (f b).2 z H) :
    (f b).2 ∉ interior H := by
  intro e
  have v := (h.frame.joints b h.mark).2
  have b0 : ContinuousWithinAt f (wings L l r R) b :=
    (h.frame.cont b h.joint.mem).mono h.frame.pieces.last
  have : NeBot (𝓝[wings L l r R] b) := mem_closure_iff_nhdsWithin_neBot.mp v
  obtain ⟨i,m,a,c,d⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (s := wings L l r R) (a := b))).and ((b0.fst.eventually (gt_mem_nhds p)).and
      ((b0.snd.eventually guard).and (b0.snd.eventually (isOpen_interior.eventually_mem e))))).exists
  exact c _ m a.le rfl d

theorem JointData.upper_cone (h : JointData J K p L l t r R b f)
    (p : (f b).1 < z) (mi : i ∈ Ioo l r) (e : (f i).2 = (f b).2) (hi : z < (f i).1)
    (cv : Convex ℝ H) (big : (interior H).Nonempty)
    (guard : Shield f (wings L l r R) (f b).2 z H)
    (near : ∀ᶠ j in 𝓝[Icc L R] i, (f j).2 ∈ H) :
    ∃ V ∈ 𝓝 i, CanLiftOff f (Icc L R) (wings L l r R) V (f b).2 z := by
  let u := (f b).2
  have k := h.frame.pieces
  have n : Icc L R ∈ 𝓝 i := mem_of_superset (isOpen_Ioo.mem_nhds mi) k.first
  rw [nhdsWithin_eq_nhds.mpr n] at near
  have w := closed_wings (h.frame.joints _ h.mark).2
  obtain ⟨U,side,small,inc,_,edge⟩ := h.cone_side mi e hi ⟨b,⟨w,p.le⟩,rfl⟩ (h.rim p guard)
    (tight_hull_side cv big u) isOpen_interior interior_subset near
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (eventually_iff.mp (eventually_eventually_nhds.mpr edge))
  refine ⟨V,v,cl,U,_,side,small,?_,?_⟩
  · intro j m l
    have c := k.cont j m.1
    rw [← m.2] at guard inc
    filter_upwards [c.snd.eventually guard,c.fst.eventually (gt_mem_nhds l),
      c.snd.eventually inc] with x y a n w
    exact n ⟨x,⟨closed_wings (subset_closure w),a.le⟩,rfl⟩ (y x w a.le rfl)
  intro j _ m
  exact ⟨(sub m).self_of_nhds.2.1,
    ((sub m).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.2.2⟩

end
end Tame.Level
end

/-! ## Intrexagon.GuardWindow -/
section

/-! # Two heights delimit the part requiring convex protection -/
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

/-! ## Intrexagon.GuardHigh -/
section

/-!
# Removing all high conflicts at one ordinary guard

Conflicts above the upper free level form a compact set. The finite
one-sided removals dispose of these first. The remaining high conflicts
can then be pushed into their own convex hulls with shrinking supports.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B W : Set ℝ} {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

variable {w : ℝ} {Y : Set ℝ}

theorem JointData.compact_above (h : JointData J K p L l t r R b f)
    (p : (f b).1 < w) (a : GapAt f (Icc L R) (f b).2 w) :
    IsCompact (highErrors f (Ioo l r) (wings L l r R) (f b).2 w) := by
  let D := visits f (Icc l r) (f b).2
  let E := D ∩ (fun i => (f i).1) ⁻¹' Ici w
  let B := highErrors f (Ioo l r) (wings L l r R) (f b).2 w
  have c := h.frame.cont.mono h.frame.middle
  have k : IsCompact D := visits_compact isCompact_Icc c _
  have e : IsCompact E := k.of_isClosed_subset
    ((c.fst.mono (show D ⊆ Icc l r from fun _ m => m.1)).preimage_isClosed_of_isClosed
      k.isClosed isClosed_Ici) inter_subset_left
  have s : B ⊆ E := fun _ m => ⟨⟨Ioo_subset_Icc_self m.1.1,m.2.1⟩,m.2.2.le⟩
  refine e.of_isClosed_subset (isClosed_of_closure_subset ?_) s
  intro i m
  have d := closure_minimal s e.isClosed m
  have mi : i ∈ Icc L R := h.frame.middle d.1.1
  have u : (f i).2 = (f b).2 := d.1.2
  have t : w < (f i).1 := lt_of_le_of_ne d.2 (a _ mi u).symm
  have n : i ∉ ({l,r} : Set ℝ) := by
    intro b0
    have g := h.joint.only i b0 u
    exact (p.trans t).ne (congrArg (fun s => (f s).1) g.symm)
  have v : i ∈ Ioo l r :=
    ⟨d.1.1.1.lt_of_ne (fun b => n (.inl b.symm)),d.1.1.2.lt_of_ne (fun b => n (.inr b))⟩
  have out : i ∉ closure (wings L l r R) := fun g =>
    (closed_wings g).elim (fun y => v.1.not_ge y.2) (fun y => v.2.not_ge y.1)
  obtain ⟨ρ,pos,avoid⟩ := free_window h.frame.pieces v out
  have freq : ∃ᶠ j in 𝓝[Icc l r] i, j ∈ B :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp m).mono
      fun _ w => ⟨w,(s w).1.1⟩)
  obtain ⟨j,y,z⟩ := (freq.and_eventually
    ((c.fst i d.1.1).eventually (gt_mem_nhds (lt_add_of_pos_right (f i).1 pos)))).exists
  obtain ⟨⟨_,x,mx,l0,same⟩,f0,_⟩ := y
  have jx := u.trans (f0.symm.trans same)
  have low := avoid x mx (by rw [← jx,dist_self]; exact pos) (l0.trans z).le
  exact ⟨⟨v,x,mx,low.trans (sub_lt_self _ pos),jx⟩,u,t⟩

theorem GuardPlan.remove_upper (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (cf : IsClosed F) (fr : ColumnFree F (f b).2) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧
      PairEjection f L l r R F (f b).2 (highErrors f (Ioo l r) (wings L l r R) (f b).2 w) M ∧
      M (f b) = f b ∧ JointData J K p L l t r R b (M ∘ f) ∧
      OutsideGap (M ∘ f) L R b Y W z w ∧
      ∀ i ∈ highErrors (M ∘ f) (Ioo l r) (wings L l r R) ((M ∘ f) b).2 z,
        ((M ∘ f) i).1 < w := by
  obtain ⟨M,s,e,a⟩ := h.lift_compact g.hi g.free_hi cf fr (h.compact_above g.hi g.free_hi)
    (fun _ m _ => q.above h g m) pos
  have v := a.at_point h.joint.mem
  have o := h.ejected_at e v
  have d := g.after q.toRemoteSets e v
  refine ⟨M,s,e,v,o,d,?_⟩
  rintro i ⟨⟨mi,j,mj,lt,r⟩,u,_⟩
  have hi := h.frame.pieces.first mi
  have k := d.free_hi i hi u
  refine lt_of_not_ge fun y => ?_
  have bad := lt_of_le_of_ne y k.symm
  have u0 := u.trans (congrArg Prod.snd v)
  simp only [Function.comp_apply,e.height] at lt bad
  obtain ⟨x,y⟩ := e.keeps _ (h.frame.pieces.last mj) i hi ⟨mj,mi,lt⟩ r.symm
  have he : (f i).2 = (f j).2 := by
    simpa only [Function.comp_apply,y.at_point hi,x.at_point (h.frame.pieces.last mj)] using r
  exact (e.removes i hi u0).1 ⟨⟨mi,j,mj,lt,he⟩,(congrArg Prod.snd (y.at_point hi)).symm.trans u0,bad⟩

theorem GuardPlan.push_remaining (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (low : ∀ i ∈ highErrors f (Ioo l r) (wings L l r R) (f b).2 z, (f i).1 < w)
    (cf : IsClosed F) (fr : ColumnFree F (f b).2) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ HighPush f L b R (Ioo l r) (wings L l r R) z F
      (nearbyHull (proj J K p) (Ioo l r) b) M := by
  have k := h.frame
  let B := highErrors f (Ioo l r) (wings L l r R) (f b).2 z
  have s : B ⊆ visits f (Icc L R) (f b).2 := fun i m => ⟨k.pieces.first m.1.1,m.2.1⟩
  obtain ⟨M,v,u⟩ := push_targets k.cont isCompact_Icc k.inj (k.thin _)
    cf fr.free h.weak.small s (fun i m => q.below h g m (low i m)) pos
  exact ⟨M,v,u,g.free_lo,g.lo⟩

theorem GuardPlan.remove_high (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (g : OutsideGap f L R b Y W z w)
    (cf : IsClosed F) (fr : ColumnFree F (f b).2) (pos : 0 < δ) :
    ∃ M N, Stack.Small (M.trans N) δ ∧ PL.Made M ∧ (∀ v, (M v).1 = v.1) ∧ EqOn M id F ∧
      M (f b) = f b ∧ JointData J K p L l t r R b (M ∘ f) ∧ OutsideGap (M ∘ f) L R b Y W z w ∧
      HighPush (M ∘ f) L b R (Ioo l r) (wings L l r R) z F
        (nearbyHull (proj J K p) (Ioo l r) b) N := by
  obtain ⟨M,s,e,a,o,d,v⟩ := q.remove_upper h g cf fr (half_pos pos)
  have fr' : ColumnFree F ((M ∘ f) b).2 := by rwa [show (M ∘ f) b = f b from a]
  obtain ⟨N,r,u⟩ := q.push_remaining o d v cf fr' (half_pos pos)
  exact ⟨M,N,small_pair s r,e.approx,e.height,e.fixed,a,o,d,u⟩

end
end Tame.Level
end

/-! ## Intrexagon.TerminalSolved -/
section

/-!
# Ordinary terminal one-cut motions in both orientations
-/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Level
variable {A b C e p L t R ε δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Tame.Placed.Camera} {K : Knot} {M : Strip ≃ₜ Strip}
variable {Y : Set ℝ} {x y z a d l : ℝ} {H : Set Z}
variable {g : ℝ → Strip} {u : Z} {X : Set Z} {w γ ρ : ℝ}
variable {G : Z ≃ₜ Z}

theorem CutShift.framed (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q) (mb : b ∈ Icc A C) (q : WeakErrors g (Icc A C) P Q) :
    FramedErrors (M ∘ g) (Icc A C) P Q := by
  apply parallel_errors h q a.axis
  intro i m j n l e
  obtain ⟨x,y,_,p⟩ := a.survives h mb m n l e
  exact ⟨x,y,p⟩

theorem CutShift.no_cut (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q) (mb : b ∈ Icc A C) :
    ((M ∘ g) b).2 ∉ ErrorFootprint (M ∘ g) P Q := by
  rintro ⟨i,⟨m,j,n,l,e⟩,y⟩
  exact (a.survives h mb m n l e).2.2.1 y

theorem CutShift.thin (a : CutShift g A b C P Q F G M z w ρ γ X)
    (h : Pieces g (Icc A C) P Q) (thin : ∀ v, Thin g (Icc A C) v) (v : Z) : Thin (M ∘ g) (Icc A C) v := by
  apply thin_of_changed ordConnected_Icc thin
  intro s m n
  obtain ⟨_,_,y⟩ := (a.lift.inspect h.cont m).resolve_left fun k => n (k.at_point m)
  exact ⟨_,y⟩

theorem prepared : PreparedMoves := by
  intro J K p L t R A b C f g P Q Y F h δ pos
  obtain ⟨ε,e,stable⟩ := h.frame.stable
  have q := half_pos pos
  obtain ⟨G,M,z,w,ρ,γ,X,a,fix,m⟩ := shift_exists h (lt_min e q)
  have mb := Ioo_subset_Icc_self h.frame.cut
  have fr := stable M (fun x => (m x).trans_le (min_le_left _ _)) a.lift.fixed (a.thin h.frame.tk h.frame.thin)
  have y : (M ∘ g) t ∈ F → ((M ∘ g) t).2 ∉ ErrorFootprint (M ∘ g) P Q := by
    rintro pin ⟨i,⟨mi,j,mj,l,e⟩,hit⟩
    obtain ⟨x,y,_,s⟩ := a.survives h.frame.tk mb mi mj l e
    apply h.center (locked_image a.lift.fixed pin).2
    refine ⟨i,⟨mi,j,mj,x,y⟩,?_⟩
    have mt : t ∈ Icc A C := by
      rcases h.base.endpoints with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨h.base.target.lt.le,le_rfl⟩
      exact ⟨le_rfl,h.base.target.tr.le⟩
    have ct : (M (g t)).2 = (g t).2 := by
      rcases a.lift.inspect h.frame.tk.cont mt with v|⟨_,_,v⟩
      · rw [v.at_point mt]
      rw [v.self_of_nhdsWithin mt,fix]
    simp only [Function.comp_apply,ct] at hit
    rcases s with ⟨v,_⟩|⟨v,_⟩
    · rwa [v.at_point (h.frame.tk.first mi)] at hit
    exact G.injective (((v.here (h.frame.tk.first mi)).symm.trans hit).trans fix.symm)
  have w := a.framed h.frame.tk mb h.weak
  obtain ⟨N,d,s,k,o,x⟩ := w.open_motion fr y (a.no_cut h.frame.tk mb) _ q
  exact ⟨_,a.lift.approx.trans d,small_pair (fun u => (m u).trans_le (min_le_right _ _)) s,
    fixed_trans a.lift.fixed k,o,x⟩

theorem ordinary : OrdinaryMoves := fun h _ => prepared.clear h

end
end Tame.Clear

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section
variable {A b C e p L t R ε δ i j : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip} {m : Mode}

theorem Parted.center_height (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Chosen J K p t) : (f t).2.2 = 0 :=
  (congrArg Prod.snd (u.left.fixed (show t ∈ Icc L t from ⟨r.lt.le,le_rfl⟩))).trans (chosen_zero v)

theorem SignedCut.plane (h : SignedCut J K p .plane A b C P Q f F)
    (r : Target J K p L t R) (v : Survey J K p t .plane)
    (d : Graph.CleanPlane J K p) (ends : (A = L ∧ C = t) ∨ (A = t ∧ C = R))
    (a : HalfRead J K p f (Icc A C)) (fr : HalfFrame f A b C t P Q F)
    (fix : f t ∈ F) (z : (f t).2.2 = 0) : OpenMotion f A C P Q F := by
  have bounds : L ≤ A ∧ C ≤ R := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨le_rfl,r.tr.le⟩
    exact ⟨r.lt.le,le_rfl⟩
  have c : ContinuousOn (ordinate J K p) (Icc A C) :=
    r.cont_proj.snd.mono (Icc_subset_Icc bounds.1 bounds.2)
  obtain ⟨η,pη,fib⟩ := a.cut_fiber fr c
  obtain ⟨ρ,pρ,stable⟩ := fr.stable
  intro δ pos
  have hp := half_pos pos
  obtain ⟨γ,pg,gmin⟩ := exists_between (lt_min (lt_min hp pρ) pη)
  obtain ⟨⟨gd,gr⟩,ge⟩ := (lt_min_iff.mp gmin).imp_left lt_min_iff.mp
  obtain ⟨M,g,x,k⟩ := h.motion γ pg
  have frame := stable M (fun u => (g.short u).trans gr) g.fixed (g.thin _ _ Subset.rfl fr.thin)
  have tr := h.trace r v bounds.1 bounds.2 a fr.tk g x
  have data : OrdinaryData J K p L t R A b C (M ∘ f) P Q F :=
    ⟨r,v.base,d,ends,.inl h.source,frame,.inl (by simpa only [Function.comp_apply,g.fixed fix,id_eq] using fix),
      fun _ err => (tr.errors frame.tk d.sparse).off _ err
        ((congrArg (fun u : Strip => u.2.2) (g.fixed fix)).trans z),
      fun n e => n ((congrArg Prod.snd e.symm).trans
        ((congrArg (fun u : Strip => u.2.2) (g.fixed fix)).trans z)),
      tr,tr.errors frame.tk d.sparse,fib γ ge M g k⟩
  obtain ⟨N,u,s,y,o,ts⟩ := Clear.prepared.clear data _ hp
  exact ⟨M.trans N,g.appr.trans u,small_pair (fun u => (g.short u).trans gd) s,
    fixed_trans g.fixed y,o,ts⟩

theorem plane_guards (tip : TipRepair)
    (v : Survey J K p t .plane) (sp : Split J K p) (d : Graph.CleanPlane J K p) :
    GuardMotions J K p t .plane := by
  constructor
  · intro L R ε f b r u _ hb g
    obtain ⟨P,Q,h⟩ := g.signed r v sp u hb
    have frame := h.left_frame r v u sp hb
    have z := u.center_height r.toTarget v.reg.v
    have openLeft := h.plane r.toTarget v d (Or.inl ⟨rfl,rfl⟩)
      (u.read_left r.toTarget) frame u.split.zero.ge z
    exact (frame.finish tip openLeft).left
  intro L R ε f b r u _ hb g
  obtain ⟨P,Q,h⟩ := g.signed r v sp u hb
  have frame := h.right_frame r v u sp hb
  have z := u.center_height r.toTarget v.reg.v
  have openRight := h.plane r.toTarget v d (Or.inr ⟨rfl,rfl⟩)
    (u.read_right r v.reg.v) frame u.split.zero.le z
  exact (frame.finish tip openRight).right

theorem all_guards (tip : TipRepair)
    (v : Survey J K p t m) (sp : Split J K p) (d : Dust J K p m) :
    GuardMotions J K p t m := by
  cases m with
  | straight => exact tip.straight v sp
  | plane => exact plane_guards tip v sp (d rfl)

/-- Choose a single viewer with all the generic properties at once.
For ordered sides the independent guard motions already give the box. -/
theorem TwoCutMoves.cuts (two : TwoCutMoves) (tip : TipRepair) :
    CutCases := by
  intro J K t C m a no
  by_cases box : View.BoxAt K t
  · exact Eventually.of_forall fun _ _ _ => box
  filter_upwards [a.listed,a.all_layers,a.dust,split_generic a.1] with q list dc d sp v form
  have h : Survey J K q t m := ⟨v,list,dc v.v,no⟩
  have rev : ¬ View.BoxAt K.back (backwards t) := fun b => box (View.box_back_iff.mp b)
  have sb := split_back sp
  exact (two h box sp d.1).box (two h.back rev sb d.2) v.v sp
    (fun s => (all_guards tip h sp d.1).box v.v h.levels no sp d.1 s)
    (fun s => (all_guards tip h.back sb d.2).box v.v.back h.back.levels h.back.absent sb d.2 s)
    box form

end
end Tame.Level
end

/-! ## Intrexagon.ResidualRanks -/
section

/-!
# Residual errors with two cuts

Moving middle visits does not affect the open wings. A visit in an
adverse pair on the marked fiber is forced strictly below the free level.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P Q V : Set ℝ} {F : Set Strip} {M : Strip ≃ₜ Strip} {u v : Z} {Zon : ℝ → Set Z}

variable {A C e : ℝ}

theorem PairFrame.in_wing (h : PairFrame f L l r R) (mj : j ∈ wings L l r R) :
    ∀ᶠ s in 𝓝[Icc L R] j, s ∈ wings L l r R := by
  rcases mj with a|a
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a.2)]
      with s x y using Or.inl ⟨x.1,y⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds a.1)]
    with s x y using Or.inr ⟨y,x.2⟩

theorem PairFrame.ranked (h : PairFrame f L l r R) (m : b ∈ ({l,r} : Set ℝ)) :
    MarkedRanks f L b R (Ioo l r) (wings L l r R) := by
  refine ⟨h.pieces,?_,?_,disjoint_left.mpr ?_,fun _ j => h.in_wing j⟩
  · exact m.elim (fun x => x.symm ▸ h.cuts.1) (fun x => (mem_singleton_iff.mp x).symm ▸ h.cuts.2)
  · exact fun i => m.elim (fun x => i.1.ne x.symm) (fun x => i.2.ne x)
  exact fun _ i j => j.elim (fun a => i.1.not_ge a.2.le) (fun a => i.2.not_ge a.1.le)

end
end Tame.Level
end

/-! ## Intrexagon.WingTrace -/
section

/-!
# Compact traces near a cut

Closing either side can add only the two cuts. The height restriction
excludes the marked cut, and a small projected disk excludes the other.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {Q D B W : Set ℝ} {δ : ℝ}
  {u v : Z}

variable {T X E U : Set Z} {w ρ : ℝ}

theorem middle_away (m : i ∈ Icc l r) (n : i ∉ ({l,r} : Set ℝ)) : i ∈ Ioo l r :=
  ⟨m.1.lt_of_ne (fun e => n (.inl e.symm)),m.2.lt_of_ne (fun e => n (.inr e))⟩

theorem wing_away (m : i ∈ Icc L l ∪ Icc r R) (n : i ∉ ({l,r} : Set ℝ)) : i ∈ wings L l r R :=
  m.imp (fun v => ⟨v.1,v.2.lt_of_ne (fun e => n (.inl e))⟩)
    (fun v => ⟨v.1.lt_of_ne (fun e => n (.inr e.symm)),v.2⟩)

theorem PairFrame.trace_core (h : PairFrame g L l r R) (s : SingleJoint g L l r R b)
    (inc : Q ⊆ Icc L R) (edge : ∀ i ∈ closure Q, i ∉ ({l,r} : Set ℝ) → i ∈ Q)
    (cl : IsClosed B) (out : (g b).1 ∉ B) :
    ∃ D, IsCompact D ∧ D ⊆ {i ∈ Q | (g i).1 ∈ B} ∧
      ∀ᶠ v in 𝓝 (g b).2, v ∈ Tip.shadow g {i ∈ Q | (g i).1 ∈ B} → v ∈ Tip.shadow g D := by
  let S := closure Q ∩ (fun i => (g i).1) ⁻¹' B
  have sub := closure_minimal inc isClosed_Icc
  have c := h.cont.mono sub
  have k : IsCompact S := isCompact_Icc.of_isClosed_subset
    (c.fst.preimage_isClosed_of_isClosed isClosed_closure cl) (inter_subset_left.trans sub)
  have fin : (Tip.shadow g (S ∩ {l,r})).Finite :=
    ((finite_singleton r |>.insert l).subset inter_subset_right).image _
  have ex : (g b).2 ∉ Tip.shadow g (S ∩ {l,r}) := by
    rintro ⟨j,⟨m,n⟩,e⟩
    exact out (s.only _ n e ▸ m.2)
  obtain ⟨ρ,p,y⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (fin.isClosed.isOpen_compl.mem_nhds ex)
  let D := S ∩ (fun i => (g i).2) ⁻¹' closedBall (g b).2 ρ
  refine ⟨D,k.of_isClosed_subset
    ((c.snd.mono inter_subset_left).preimage_isClosed_of_isClosed k.isClosed isClosed_closedBall)
    inter_subset_left,fun i m => ⟨edge _ m.1.1 (fun n => y m.2 ⟨i,⟨m.1,n⟩,rfl⟩),m.1.2⟩,?_⟩
  filter_upwards [closedBall_mem_nhds (g b).2 p] with v a
  rintro ⟨j,m,rfl⟩
  exact ⟨j,⟨⟨subset_closure m.1,m.2⟩,a⟩,rfl⟩

theorem PairFrame.lower_core (h : PairFrame g L l r R) (s : SingleJoint g L l r R b)
    (l0 : z < (g b).1) :
    ∃ D, IsCompact D ∧ D ⊆ {i ∈ wings L l r R | (g i).1 ≤ z} ∧
      ∀ᶠ v in 𝓝 (g b).2, v ∈ Tip.shadow g {i ∈ wings L l r R | (g i).1 ≤ z} → v ∈ Tip.shadow g D :=
  h.trace_core s h.pieces.last (fun _ m => wing_away (closed_wings m)) isClosed_Iic l0.not_ge

end
end Tame.Level
end

/-! ## Intrexagon.PairedRegion -/
section

/-!
# Protected final intervals near a marked cut

The tip may have been displaced at its high visits. Tracking those
displacements in the original convex hulls retains the required shield.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P Q W : Set ℝ} {u v : Z} {H : Set Z}

variable {w a₀ a₁ : ℝ} {Y : Set ℝ}

theorem PairFrame.first_window (h : PairFrame g L l r R) (m : b ∈ ({l,r} : Set ℝ))
    {P : ℝ → Prop} (e : ∀ᶠ i in 𝓝[insert b (Ioo l r)] b, P i) :
    ∃ x y : ℝ, x < y ∧ Icc x y ⊆ insert b (Ioo l r) ∧ Icc x y ∈ 𝓝[insert b (Ioo l r)] b ∧
      (x = b ∨ y = b) ∧ (∀ i ∈ Icc x y, P i) := by
  have bm : b ∈ Icc l r := m.elim (fun a => a.symm ▸ left_mem_Icc.mpr h.gap.le)
    (fun a => (mem_singleton_iff.mp a).symm ▸ right_mem_Icc.mpr h.gap.le)
  have n : insert b (Ioo l r) ∈ 𝓝[Icc l r] b := near_between self_mem_nhdsWithin
  have ne : ∀ᶠ i in 𝓝[Icc l r] b, i ∈ insert b (Ioo l r) ∧ P i := by
    filter_upwards [n,mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp e)]
      with i v w using ⟨v,w v⟩
  obtain ⟨x,y,xy,_,v,edge,z⟩ := endpoint_window h.gap
    (m.imp Eq.symm fun e => (mem_singleton_iff.mp e).symm) ne
  exact ⟨x,y,xy,fun _ c => (z _ c).1,nhdsWithin_mono _ (insert_subset bm Ioo_subset_Icc_self) v,
    edge,fun _ c => (z _ c).2⟩

structure PairedTip (g : ℝ → Strip) (L l r R b : ℝ) : Prop where
  frame : PairFrame g L l r R
  mark : b ∈ ({l,r} : Set ℝ)
  joint : SingleJoint g L l r R b
  off : (g b).2.2 ≠ 0
  weak : WeakErrors g (Icc L R) (Ioo l r) (wings L l r R)
  buffer : ∃ z < (g b).1, ∀ s ∈ Ioo l r, (g s).2 = (g b).2 → (g s).1 < z
  region : TipProtected g b (Ioo l r) (wings L l r R)

theorem GuardPlan.region (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f)
    (gap : OutsideGap f L R b Y W a₀ a₁)
    (equ : EqOn g f (insert b (wings L l r R)))
    (tr : Traced J K p g (Icc L R) (Ioo l r) (wings L l r R))
    (tracks : Tracks g b (Ioo l r) (proj J K p)) :
    TipProtected g b (Ioo l r) (wings L l r R) := by
  apply TipProtected.of_shields h.dust h.survey.lines equ tr tracks
  intro z zb
  have n := h.joint.mem
  have za : z < alt J K p b := zb.trans_eq (congrArg Prod.fst h.same)
  have q0 : ∀ᶠ i in 𝓝[insert b (Ioo l r)] b, z < alt J K p i ∧ i ∉ Y :=
    mem_nhdsWithin_of_mem_nhds (inter_mem
      ((alt_ct (h.target.live b n)).eventually (lt_mem_nhds za))
      (q.cy.isClosed.isOpen_compl.mem_nhds q.my))
  obtain ⟨A,C,ac,d,k,_,inside⟩ := h.frame.first_window h.mark q0
  have sub : Icc A C ⊆ Icc L R := d.trans (insert_subset n h.frame.pieces.first)
  have ss : Icc A C ⊆ Icc x y := by
    intro i mi
    rcases d mi with e|e
    · rcases q.edge with a|a
      · rw [e,← a]; exact left_mem_Icc.mpr q.window.le
      rw [e,← a]; exact right_mem_Icc.mpr q.window.le
    exact Ioo_subset_Icc_self (q.starts i e (inside _ mi).2)
  have safe := q.protect h gap (zb.trans gap.hi).le ac ss
    (Eventually.of_forall fun _ _ _ a _ _ m => a.trans_lt (inside _ m).1)
  exact ⟨A,C,k,h.target.small (sub (left_mem_Icc.mpr ac.le)).1 (sub (right_mem_Icc.mpr ac.le)).2,
    fun _ x => h.target.live _ (sub x),safe⟩

end
end Tame.Level
end

/-! ## Intrexagon.PairedRoom -/
section

/-! # Separating a short middle tip from both wings -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b c d i j k x y z L l r R : ℝ} {g : ℝ → Strip} {D B W : Set ℝ} {δ : ℝ} {v : Z}
  {H : Set Z}

variable {w : ℝ} {T X : Set Z}

theorem PairedTip.zone (h : PairedTip g L l r R b)
    (low : z < (g b).1) (no : ∀ i ∈ (Ioo l r), (g i).2 = (g b).2 → (g i).1 < z)
    (thin : Graph.Thin T) :
    ∃ X, (∀ᶠ s in 𝓝[insert b (Ioo l r)] b, (g s).2 ∈ X) ∧
      ∀ δ > 0, ∃ G, Clearance (g b).2 X (belowTrace g (wings L l r R) b z) T δ G ∧ G (g b).2 ∉ T := by
  obtain ⟨D,kD,sub,core⟩ := h.frame.lower_core h.joint low
  refine h.region.zone (h.frame.ranked h.mark) h.frame.whole (h.frame.thin _)
    (fun e => h.frame.first_window h.mark e) kD
    (fun _ m => ⟨mem_insert_of_mem _ (sub m).1,(sub m).2⟩) ?_ low no thin
  filter_upwards [core] with v a
  rintro ⟨j,m,rfl⟩
  exact a ⟨j,⟨below_last m low,m.2⟩,rfl⟩

theorem PairFrame.room (h : PairFrame g L l r R)
    (lo : a < (g b).1) (hi : (g b).1 < d) :
    ∃ z w, (g b).1 ∈ Ioo z w ∧ a < z ∧ w < d ∧
      ∀ s ∈ visits g (Icc L R) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w := by
  have gaps := (h.thin (g b).2).gaps isCompact_Icc h.cont h.inj
  obtain ⟨z,l,az,zb⟩ := gaps.exists_between lo
  obtain ⟨w,r,bw,wd⟩ := gaps.exists_between hi
  refine ⟨z,w,⟨zb,bw⟩,az,wd,fun i v m => ?_⟩
  rw [closure_Ioo (zb.trans bw).ne] at m
  exact ⟨m.1.lt_of_ne (l _ v.1 v.2).symm,m.2.lt_of_ne (r _ v.1 v.2)⟩

theorem PairedTip.room (h : PairedTip g L l r R b) :
    ∃ z w, (g b).1 ∈ Ioo z w ∧
      (∀ s ∈ Ioo l r, (g s).2 = (g b).2 → (g s).1 < z) ∧
      (∀ s ∈ visits g (Icc L R) (g b).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w) := by
  obtain ⟨a,p,y⟩ := h.buffer
  obtain ⟨z,w,m,l,_,k⟩ := h.frame.room p (lt_add_one _)
  exact ⟨z,w,m,fun i s e => (y i s e).trans l,k⟩

theorem wall_safe {u : Z} (p : 0 < δ) :
    ∀ᶠ v in 𝓝 u, ∀ y ∈ Ioo z w, (y,v) ∉ wall u δ := by
  filter_upwards [ball_mem_nhds u p] with v m y _ using fun n => n m

end
end Tame.Level
end

/-! ## Intrexagon.PairedShift -/
section

/-! # A supported shift clears the marked fiber -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p a b d j k x y z L l r R : ℝ} {g : ℝ → Strip} {W : Set ℝ} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

theorem PairedTip.shift (h : PairedTip g L l r R b) (pos : 0 < δ) :
    ∃ G M z w ρ γ X, CutShift g L b R (Ioo l r) (wings L l r R)
      (wall (g b).2 δ) G M z w ρ γ X := by
  obtain ⟨z,w,m,low,k⟩ := h.room
  obtain ⟨X,tip,plan⟩ := h.zone m.1 low h.weak.small
  have sub : closure (Ioo l r) ⊆ Icc l r := closure_minimal Ioo_subset_Icc_self isClosed_Icc
  obtain ⟨G,M,ρ,γ,q,_⟩ := CutShift.make (h.frame.ranked h.mark) h.off
    (near_between (mem_of_superset self_mem_nhdsWithin sub))
    (fun i v n e => middle_away (sub v) (fun a => n (h.joint.only i a e)))
    m low k tip plan (wall_safe pos) pos
  exact ⟨G,M,_,_,_,_,X,q⟩

theorem PairedTip.repairable (h : PairedTip g L l r R b) : Repairable g L l r R b := by
  intro δ pos
  obtain ⟨G,M,z,w,ρ,γ,X,a⟩ := h.shift pos
  have k := h.frame.ranked h.mark
  exact ⟨M,a.lift.approx,a.lift.height,a.lift.fixed,a.thin k.tk h.frame.thin,
    a.framed k.tk k.mb h.weak,a.no_cut k.tk k.mb⟩

end
end Tame.Level
end

/-! ## Intrexagon.GuardRepair -/
section

/-!
# Composition of supported motions at a guarded joint

At each stage we fix the complement of the same open column. Thus
the composition is available at any prescribed support radius.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i k x y z L l r R : ℝ} {f : ℝ → Strip} {W : Set ℝ}
  {δ : ℝ} {M N : Strip ≃ₜ Strip} {u : Z}

variable {w : ℝ} {Y : Set ℝ}

theorem GuardPlan.finish_high (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (gap : OutsideGap f L R b Y W z w)
    (a : HighPush f L b R (Ioo l r) (wings L l r R) z (wall (f b).2 δ)
      (nearbyHull (proj J K p) (Ioo l r) b) M)
    (pos : 0 < δ) : ∃ A, Repair f (Icc L R) (Ioo l r) (wings L l r R) b δ A := by
  have k := h.frame.ranked h.mark
  have e := a.other k
  have last : (M ∘ f) b = f b := e (mem_insert _ _)
  have fr := h.frame.moved (a.thin ordConnected_Icc h.frame.thin)
  have tr := a.traced k h.traces
  have mid : MiddleData J K p L l t r R (M ∘ f) := ⟨h.target,h.survey,h.dust,fr,tr⟩
  suffices Repairable (M ∘ f) L l r R b by
    obtain ⟨N,s⟩ := this _ pos
    exact ⟨_,s.prepend a.approx a.height a.fixed last⟩
  by_cases hit : (f b).2 ∈ ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R)
  case neg => exact mid.repair_clear (by rwa [last])
  have joint : SingleJoint (M ∘ f) L l r R b := by
    refine ⟨k.mb,?_⟩
    intro i mi u
    have t := h.frame.ranked mi
    have fix : (M ∘ f) i = f i := by_contra fun d => t.off (a.change i t.mb d).piece
    apply h.joint.only i mi
    rwa [last,fix] at u
  have track := a.tracks k (h.original.view ⟨h.joint.mem,rfl⟩)
  apply PairedTip.repairable
  refine ⟨fr,h.mark,joint,by rw [last]; exact h.nz,mid.weak,?_,q.region h gap e tr track⟩
  rw [last]
  exact ⟨z,a.cut,a.low_band k hit⟩

theorem GuardPlan.after_gap (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) (gap : OutsideGap f L R b Y W z w) :
    Repairable f L l r R b := by
  intro δ pos
  obtain ⟨M,N,_,ap,k,fix,m,d,e,a⟩ :=
    q.remove_high h gap (wall_closed _ _) (wall_free _ pos) pos
  have ae : HighPush (M ∘ f) L b R (Ioo l r) (wings L l r R) z (wall ((M ∘ f) b).2 δ)
      (nearbyHull (proj J K p) (Ioo l r) b) N := by
    rw [show (M ∘ f) b = f b from m]
    exact a
  obtain ⟨A,c⟩ := q.finish_high d e ae pos
  exact ⟨_,c.prepend ap k fix m⟩

theorem GuardPlan.repairable (q : GuardPlan J K p L l r R b x y Y W)
    (h : JointData J K p L l t r R b f) : Repairable f L l r R b := by
  intro δ pos
  obtain ⟨M,z,w,_,a,m,d,e⟩ := h.cap q.toRemoteSets (wall_closed _ _) (wall_free _ pos) pos
  obtain ⟨N,c⟩ := q.after_gap d e δ pos
  exact ⟨_,c.prepend a.approx a.height a.fixed m⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryGuards -/
section

/-! # Local repairs from the left guard and the forward right guard -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j x y z L l r R : ℝ} {f g : ℝ → Strip} {B : Set ℝ}
  {v : Z}

theorem PreparedPair.repair_left (h : PreparedPair J K p L l t r R f)
    (e : OrdinaryEnds J K p L l t r R) : Repairable f L l r R l := by
  by_cases n : ordinate J K p l = 0
  · exact h.repair_clear (h.signed (.inl rfl) n)
  obtain ⟨d,m,z,limit,remote⟩ := e.left n
  have ld := e.times.1.trans_le m.1
  have ll := h.frame.left.le
  have rr := h.frame.right.le
  have lr := h.frame.gap
  have q : GuardPlan J K p L l r R l l d (Icc d r) (Icc r R) := by
    refine ⟨⟨isCompact_Icc,isCompact_Icc,Icc_subset_Icc (ll.trans ld.le) rr,
      Icc_subset_Icc (ll.trans lr.le) le_rfl,fun v => ld.not_ge v.1,
      fun v => lr.not_ge v.1,?_,?_⟩,ld,Or.inl rfl,Ioo_subset_Ioo le_rfl m.2.le,?_,?_⟩
    · intro i v y
      have ir := v.2.lt_of_ne (fun x => e.distinct (x ▸ y.1.same))
      exact (limit _ ⟨ld.trans_le v.1,ir⟩ y).not_ge v.1
    · intro j v y
      exact remote _ ⟨v.1.lt_of_ne (fun x => e.distinct (x.symm ▸ y.1.same.symm)),v.2⟩ y
    · exact fun _ a b => ⟨a.1,lt_of_not_ge fun x => b ⟨x,a.2.le⟩⟩
    intro x y xy s j v
    have t := v.1.resolve_right fun w => v.2 (Ioc_subset_Icc_self w)
    exact h.target.protect_left h.survey ll ld le_rfl (m.2.le.trans rr) (z.B n) n x y xy s j t
  exact q.repairable (h.jointData e.distinct (.inl rfl) n)

theorem PreparedPair.repair_forward (h : PreparedPair J K p L l t r R f)
    (dist : proj J K p l ≠ proj J K p r) (n : ordinate J K p r ≠ 0)
    (remote : ∀ j ∈ Ico L l, ¬ Force J K p j r)
    (g : ForwardAt J K p l r) : Repairable f L l r R r := by
  obtain ⟨i,m,z,limit⟩ := g
  have ll := h.frame.left.le
  have rr := h.frame.right.le
  have lr := h.frame.gap
  have q : GuardPlan J K p L l r R r i r (Icc l i) (Icc L l) := by
    refine ⟨⟨isCompact_Icc,isCompact_Icc,Icc_subset_Icc ll (m.2.le.trans rr),
      Icc_subset_Icc le_rfl (lr.le.trans rr),fun v => m.2.not_ge v.2,
      fun v => lr.not_ge v.2,?_,?_⟩,m.2,Or.inr rfl,Ioo_subset_Ioo m.1.le le_rfl,?_,?_⟩
    · intro j v y
      have lj := v.1.lt_of_ne (fun x => dist (x.symm ▸ y.1.same.symm))
      exact (limit _ ⟨lj,v.2.trans_lt m.2⟩ y).not_ge v.2
    · intro j v y
      exact remote _ ⟨v.1,v.2.lt_of_ne (fun x => dist (x ▸ y.1.same))⟩ y
    · exact fun _ a b => ⟨lt_of_not_ge (fun x => b ⟨a.1.le,x⟩),a.2⟩
    intro x y xy s j v
    have t := v.1.resolve_left fun w => v.2 (Ico_subset_Icc_self w)
    exact h.target.protect_right h.survey (ll.trans m.1.le) le_rfl m.2 rr
      (z.forward n) n x y xy s j t
  exact q.repairable (h.jointData dist (.inr rfl) n)

theorem PreparedPair.guarded (h : PreparedPair J K p L l t r R f)
    (e : OrdinaryEnds J K p L l t r R) :
    Repairable f L l r R l ∧
      (ordinate J K p r ≠ 0 → (∀ j ∈ Ico L l, ¬ Force J K p j r) →
        ForwardAt J K p l r → Repairable f L l r R r) :=
  ⟨h.repair_left e, h.repair_forward e.distinct⟩

end
end Tame.Level
end

/-! ## Intrexagon.Restore -/
section

/-!
# Restoring the geometry outside a narrow column

A restorable motion agrees, away from any prescribed smaller column,
with a motion whose residual adverse pairs have stationary germs.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p a b c i j k x y l r : ℝ} {f : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u v : Z}

def fence (u : Z) (δ a : ℝ) := wall u δ ∪ {x : Strip | x.1 ≤ a}

/-- Over the right cut, a compact part of the arc avoiding that cut
misses a whole closed interval of heights around its height. -/
theorem PairFrame.right_gap {L R : ℝ} (h : PairFrame f L l r R)
    (k : IsCompact I) (s : I ⊆ Icc L R) (n : r ∉ I) :
    ∃ z w, (f r).1 ∈ Ioo z w ∧ ∀ i ∈ I, (f i).2 = (f r).2 → (f i).1 ∉ Icc z w := by
  have e : f r ∉ f '' I := by
    rintro ⟨i,m,a⟩
    exact n (h.inj (s m) h.cuts.2 a ▸ m)
  have o := (k.image_of_continuousOn (h.cont.mono s)).isClosed.isOpen_compl
  have c : Continuous (fun x : ℝ => (x,(f r).2)) := continuous_id.prodMk continuous_const
  obtain ⟨z,w,_,u,b⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((o.preimage c).mem_nhds (show ((f r).1,(f r).2) ∈ (f '' I)ᶜ from e))
  exact ⟨z,w,Icc_mem_nhds_iff.mp u,fun i m y v => b v ⟨i,m,Prod.ext rfl y⟩⟩

theorem Horizontal.trans (a : Horizontal F M) (b : Horizontal F N) :
    Horizontal F (M.trans N) :=
  ⟨a.approx.trans b.approx,fun x => (b.height _).trans (a.height x),fixed_trans a.fixed b.fixed⟩

theorem Horizontal.symm (a : Horizontal F M) : Horizontal F M.symm := by
  refine ⟨a.approx.symm,?_,?_⟩
  · intro x
    exact (a.height (M.symm x)).symm.trans (congrArg Prod.fst (M.apply_symm_apply x))
  exact fun _ m => M.symm_apply_eq.mpr (a.fixed m).symm

variable {S : ℝ → ℝ → Prop}

theorem Restorable.footprint (a : Restorable f I (adverse f P Q) F u M)
    (k : Pieces f I P Q) : ErrorFootprint (M ∘ f) P Q ⊆ insert u (ErrorFootprint f P Q) := by
  rintro _ ⟨i,⟨m,j,n,l,e⟩,rfl⟩
  apply or_iff_not_imp_left.mpr
  intro y
  simp only [Function.comp_apply,a.height] at l e y ⊢
  obtain ⟨sj,si⟩ := a.rigid (k.last n) (k.first m) ⟨n,m,l⟩ e.symm (e.symm.trans_ne y) k.cont
  rw [si.at_point (k.first m),sj.at_point (k.last n)] at e
  exact ⟨i,⟨m,j,n,l,e⟩,(congrArg Prod.snd (si.at_point (k.first m))).symm⟩

theorem JointData.exhaust {J : Camera} {K : Knot} {t L R : ℝ} {B : Set ℝ}
    (h : JointData J K p L l t r R r f)
    (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f r).2)
    (v : ReservedCover f (Icc L R) (Ioo l r) (wings L l r R) r {r} ∅ B) :
    ∃ M, Exhausted f (Icc L R) (Ioo l r) (wings L l r R) r F B M ∧
      Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F (f r).2 M := by
  exact h.exhaust_cover h.joint cf fr v

end
end Tame.Level
end

/-! ## Intrexagon.OuterVisits -/
section

/-! # Removing low wing visits in the weak exterior alternative -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B : Set ℝ} {F : Set Strip} {ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

theorem JointData.outer_zone (h : JointData J K p L l t r R r f)
    (e : OuterWeak J K p L l r R) :
    ∃ z > (f r).1, RemovableAt f (Icc L R) r {j ∈ wings L l r R | (f j).1 ≤ z} := by
  obtain ⟨no,x,m,v⟩ := e
  let A := Icc L l ∪ Icc x R
  have s : A ⊆ Icc L R := union_subset
    (Icc_subset_Icc le_rfl (h.frame.gap.trans h.frame.right).le)
    (Icc_subset_Icc (h.frame.left.trans (h.frame.gap.trans m.1)).le le_rfl)
  obtain ⟨z,w,p,d⟩ := h.frame.right_gap (isCompact_Icc.union isCompact_Icc) s
    (fun a => a.elim (fun q => h.frame.gap.not_ge q.2) (fun q => m.1.not_ge q.1))
  refine ⟨w,p.2,h.removable h.joint h.original h.nz ?_⟩
  intro i mi ni
  have n := h.frame.gap
  refine ⟨mi.1.elim (fun g => (g.2.trans n).ne) (fun g => g.1.ne'),?_,no i mi.1⟩
  intro g
  have hi : (f r).1 < (f i).1 := by
    rw [h.same,h.original.here ni]
    exact g.1.lt
  have u : i ∉ A := fun a => d i a ni.2 ⟨(p.1.trans hi).le,mi.2⟩
  rcases mi.1 with q|q
  · exact u (Or.inl (Ico_subset_Icc_self q))
  exact v i ⟨q.1,lt_of_not_ge fun y => u (Or.inr ⟨y,q.2⟩)⟩ g

end
end Tame.Level
end

/-! ## Intrexagon.TrimSweep -/
section

/-!
# Clearing a punctured neighborhood with removable inner patches

The boundary of the chosen neighborhood contains no bad projection.
Restricting the motion to patches reaching beyond a smaller radius
preserves this boundary property.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z l r : ℝ} {g : ℝ → Strip}
  {I P D B V : Set ℝ} {F : Set Strip} {ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

variable {X U : Set Z} {S : ℝ → ℝ → Prop}

theorem quiet_window (k : IsCompact X) (q : IsTotallyDisconnected X)
    (o : IsOpen U) (m : u ∈ U) :
    ∃ V, IsOpen V ∧ u ∈ V ∧ V ⊆ U ∧ X ∩ closure V ⊆ V := by
  have thin : Graph.Thin X := ⟨fun _ => X,fun _ => ⟨k,q⟩,subset_iUnion (fun _ : ℕ => X) 0⟩
  obtain ⟨V,W,v,w,d,p,r,z⟩ := thin.separate (isClosed_singleton (x := u)) o.isClosed_compl
    (disjoint_singleton_left.mpr fun h => h m)
  have b : closure V ⊆ Wᶜ := closure_minimal (disjoint_left.mp d) w.isClosed_compl
  exact ⟨V,v,p rfl,fun _ h => by_contra fun n => b (subset_closure h) (r n),
    fun _ h => (z h.1).resolve_right (b h.2)⟩

theorem radial_offers {P : Set Z → Prop} (p : Offers X (U \ {u}) P) :
    Offers X (U \ {u}) (fun D => P D ∧ ∀ x ∈ D, ∀ y ∈ D, dist x u / 2 < dist y u) := by
  intro x v
  obtain ⟨V,w,k⟩ := p x v
  have d : 0 < dist x u := dist_pos.mpr v.2.2
  obtain ⟨r,l,h⟩ := exists_between (half_lt_self d)
  have c := (continuous_id.dist (continuous_const (y := u))).tendsto x
  refine ⟨_,inter_mem w (inter_mem ((c.div_const 2).eventually (gt_mem_nhds l))
    (c.eventually (lt_mem_nhds h))),?_⟩
  exact fun D o s => ⟨k D o (s.trans inter_subset_left),
    fun _ a _ b => lt_trans (s a).2.1 (s b).2.2⟩

theorem trim_sweep (k : IsCompact (closure (bad g I S)))
    (q : IsTotallyDisconnected (closure (bad g I S)))
    (o : IsOpen U) (front : closure (bad g I S) ∩ closure U ⊆ U)
    (offers : Offers (closure (bad g I S)) (U \ {u}) (Sweeps g I S F))
    (c : ContinuousOn g I) :
    ∃ D ⊆ U \ {u}, ∃ M, Sweep g I S F D (closure (bad g I S) ∩ (U \ {u})) M ∧
      ∀ ε > 0, ∃ D N, Sweep g I S F D (closure (bad g I S) ∩ closure D) N ∧
        OutsideAgree M N u ε ∧ D ⊆ (ball u (ε/2))ᶜ := by
  obtain ⟨ι,ct,K,Y,a⟩ := (radial_offers offers).family k q (o.sdiff isClosed_singleton) one_pos
  choose G b using fun i => (a.hold i).1 _ (a.comp i) (a.inside i)
  obtain ⟨M,s,act⟩ := place_sweeps a.op a.dis a.tail a.inside a.cover b c
  refine ⟨_,iUnion_subset a.loc,M,s,?_⟩
  intro ε pos
  let J : Set ι := {i | ¬ Y i ⊆ ball u ε}
  let D := ⋃ i : J, Y i.val
  have far : D ⊆ (ball u (ε/2))ᶜ := by
    intro y m l
    obtain ⟨i,yi⟩ := mem_iUnion.mp m
    exact i.property fun x h => mem_ball.mpr ((div_lt_div_iff_of_pos_right zero_lt_two).mp
      (((a.hold i).2 x h y yi).trans (mem_ball.mp l)))
  have cover : closure (bad g I S) ∩ closure D ⊆ ⋃ i : J, K i.val := by
    rintro v ⟨m,l⟩
    have sub : D ⊆ U := iUnion_subset fun i => (a.loc i.val).trans sdiff_subset
    have ne : v ≠ u := fun e => closure_minimal far isOpen_ball.isClosed_compl l
      (e.symm ▸ mem_ball_self (half_pos pos))
    obtain ⟨i,vk⟩ := mem_iUnion.mp (a.cover ⟨m,front ⟨m,closure_mono sub l⟩,ne⟩)
    obtain ⟨x,w,e⟩ := mem_closure_iff_nhds.mp l _ ((a.op i).mem_nhds (a.inside _ vk))
    obtain ⟨j,h⟩ := mem_iUnion.mp e
    have z : i = j.val := by_contra fun n => disjoint_left.mp (a.dis n) w h
    exact mem_iUnion.mpr ⟨j,z ▸ vk⟩
  obtain ⟨N,t,act'⟩ := place_sweeps (fun i : J => a.op i.val)
    (fun _ _ n => a.dis (Subtype.val_injective.ne n))
    (fun ε p => Subtype.val_injective.tendsto_cofinite.eventually (a.tail ε p))
    (fun i => a.inside i.val) cover (fun i => b i.val) c
  refine ⟨D,N,t,?_,far⟩
  intro x n
  by_cases z : x.2 ∈ ⋃ i, Y i
  · obtain ⟨i,h⟩ := mem_iUnion.mp z
    have w : i ∈ J := fun e => n (e ((stays_in_patch (b i).outside).mpr h) |>
      fun l => show (M x).2 ∈ ball u ε by rwa [act i _ h])
    exact (act i _ h).trans (act' ⟨i,w⟩ _ h).symm
  exact (s.outside _ z).trans (t.outside _ fun v => z (iUnion_subset
    (fun i : J => subset_iUnion Y i.val) v)).symm

end
end Tame.Level
end

/-! ## Intrexagon.RestoreSweep -/
section

/-! # The sweep can be undone at a smaller radius -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b c d i j k x y l r : ℝ} {f g : ℝ → Strip} {I D B : Set ℝ} {F : Set Strip}
  {ε : ℝ} {N : Strip ≃ₜ Strip} {u v : Z}

variable {S : ℝ → ℝ → Prop} {X O : Set Z} {A C : Strip ≃ₜ Strip}

/-- Glue a trimmed sweep to a stationary approximation of its input. -/
theorem restore_mask (c : ContinuousOn f I)
    (t : Sweep (A ∘ f) I S F O (closure (bad (A ∘ f) I S) ∩ closure O) C)
    (far : O ⊆ (ball u (ε/2))ᶜ)
    (agree : OutsideAgree A N u (ε/2)) (k : RigidPairs f I S N) :
    RigidPairs f I S (N.trans C) := by
  intro i mi j mj s eq
  have hit : (C (N (f i))).2 ∉ closure O := by
    intro h
    have same (x) (m : (C (N x)).2 ∈ closure O) : N x = A x := by
      apply agree.symm
      apply closure_minimal far isOpen_ball.isClosed_compl
      by_contra z
      exact z (by rwa [t.outside _ (fun w => z (subset_closure w))] at m)
    have e₁ := same (f i) h
    have e₂ := same (f j) (eq ▸ h)
    have b : (C (N (f i))).2 ∈ bad (C ∘ (A ∘ f)) I S :=
      ⟨_,mi,_,mj,s,by simp only [Function.comp_apply,← e₁],by
        simp only [Function.comp_apply,← e₂]; exact eq.symm⟩
    exact (t.reduces b).2 ⟨subset_closure (t.reduces b).1,h⟩
  have ex := t.outside (N (f i)) (fun m => hit (subset_closure ((stays_in_patch t.outside).mpr m)))
  have ey := t.outside (N (f j)) (fun m => hit (eq.symm ▸ subset_closure ((stays_in_patch t.outside).mpr m)))
  simp only [Homeomorph.trans_apply,ex,ey] at eq hit
  have still (s) (m : s ∈ I) (r : (N (f s)).2 ∉ closure O) : Still (N ∘ f) I C s := by
    filter_upwards [((N.continuous.comp_continuousOn c).snd _ m).eventually
      (isClosed_closure.isOpen_compl.mem_nhds r)] with j y using t.outside _ (fun k => y (subset_closure k))
  obtain ⟨x,y⟩ := k _ mi _ mj s eq
  exact ⟨x.trans (still _ mi hit),y.trans (still _ mj (by rwa [← eq]))⟩

theorem Restorable.swept (a : Restorable f I S F u A) (c : ContinuousOn f I)
    (ord : OrdConnected I) (sw : Sweep (A ∘ f) I S F O X C)
    (r : ∀ ε > 0, ∃ D N, Sweep (A ∘ f) I S F D (closure (bad (A ∘ f) I S) ∩ closure D) N ∧
      OutsideAgree C N u ε ∧ D ⊆ (ball u (ε/2))ᶜ) : Restorable f I S F u (A.trans C) := by
  refine ⟨a.toHorizontal.trans ⟨sw.approx,sw.height,sw.fixed⟩,sw.thin a.thin ord,?_⟩
  intro ε p
  obtain ⟨D,B,t,eq,far⟩ := r _ p
  obtain ⟨N,n,g,th,k⟩ := a.restore _ (half_pos p)
  have ht (v) : Thin ((N.trans B) ∘ f) I v := by
    by_cases y : v ∈ D
    · apply (t.thin a.thin ord v).of_subset ord
      intro i _ e
      have z : (N (f i)).2 ∈ D := (stays_in_patch t.outside).mp (e.symm ▸ y)
      exact (congrArg (fun x => (B x).2) (g.symm (far z))).symm.trans e
    apply (th v).of_subset ord
    intro i _ e
    have z : (N (f i)).2 ∉ D := fun b => y (e ▸ (stays_in_patch t.outside).mpr b)
    exact (congrArg Prod.snd (t.outside _ z)).symm.trans e
  refine ⟨_,n.trans ⟨t.approx,t.height,t.fixed⟩,?_,ht,restore_mask c t far g k⟩
  intro x m
  have q : C (A x) = B (A x) := eq m
  have l : (A x).2 ∉ ball u (ε/2) := by
    intro v
    have out := t.outside (A x) (fun y => far y v)
    exact m (by rw [Homeomorph.trans_apply,q,out]; exact ball_subset_ball (half_le_self p.le) v)
  exact q.trans (congrArg B (g l))

end
end Tame.Level
end

/-! ## Intrexagon.OuterClean -/
section

/-! # A punctured disk with no adverse pair near the ordinary right cut -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q D V : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

theorem Restorable.uniform (a : Restorable f (Icc L R)
    (adverse f (Ioo l r) (wings L l r R)) F u M)
    (h : PairFrame f L l r R) (w : WeakErrors f (Icc L R) (Ioo l r) (wings L l r R))
    (nv : v ≠ u) (nl : v ≠ (M (f l)).2) (nr : v ≠ (M (f r)).2) :
    UniformAt (M ∘ f) (Icc L R) (adverse f (Ioo l r) (wings L l r R)) v := by
  have k := h.moved a.thin
  have ra (i) (m : i ∈ visits (M ∘ f) (Icc L R) v) :=
    k.rank_at m.1 (show i ≠ l from fun e => nl (e ▸ m.2.symm))
      (show i ≠ r from fun e => nr (e ▸ m.2.symm))
  have e : adverse f (Ioo l r) (wings L l r R) =
      adverse (M ∘ f) (Ioo l r) (wings L l r R) := by
    ext i j; simp only [adverse,Function.comp_apply,a.height]
  rw [e]
  refine local_uniform k.pieces (k.ranked (b := l) (.inl rfl)).split
    (fun i m => (ra i m).mono fun _ y => y.1) (fun i m => (ra i m).mono fun _ y => y.2) ?_
  intro i mi j mj l0 eq onv
  simp only [Function.comp_apply,a.height] at l0 eq onv
  obtain ⟨x,y⟩ := a.rigid (h.pieces.last mj) (h.pieces.first mi) ⟨mj,mi,l0⟩
    eq.symm (onv.trans_ne nv) h.cont
  rw [x.at_point (h.pieces.last mj),y.at_point (h.pieces.first mi)] at eq
  exact ParallelAt.framed (G := Homeomorph.refl _) (.inl ⟨y,x⟩) (w.cones _ mi _ mj l0 eq)

/-- Exhaust the chosen visits and clear the punctured neighborhood once.
Both operations preserve the height of each mark. A surviving central
visit was already on the original fiber and lies outside the chosen set. -/
theorem JointData.clear_joint {B U : Set ℝ} (h : JointData J K p L l t r R r f)
    (cover : ReservedCover f (Icc L R) (Ioo l r) (wings L l r R) r {r} ∅ B)
    (cl : IsClosed U) (base : ∀ i ∈ Icc L R, (f i).1 ∉ U) (pos : 0 < δ) :
    ∃ M, Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
        (wall (f r).2 δ ∪ Prod.fst ⁻¹' U) (f r).2 M ∧
      M (f r) = f r ∧ SingleJoint (M ∘ f) L l r R r ∧
      (∀ i ∈ Icc L R, (M (f i)).2 = (f r).2 → i ∉ B) ∧
      ∀ᶠ v in 𝓝 (f r).2, v ∈ ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R) → v = (f r).2 := by
  let u := (f r).2
  let F := wall u δ ∪ (Prod.fst : Strip → ℝ) ⁻¹' U
  have cf : IsClosed F := (wall_closed _ _).union (cl.preimage continuous_fst)
  have free {g : ℝ → Strip} (e : ∀ i, (g i).1 = (f i).1)
      {v} (m : v ∈ ball u δ) : Clear.Free g (Icc L R) F v := by
    rintro i y (a|a)
    · exact a (by rw [y.2]; exact m)
    exact base i y.1 (by rw [← e i]; exact a)
  obtain ⟨A,a,q⟩ := h.exhaust cf (free (g := f) (fun _ => rfl) (mem_ball_self pos)) cover
  have frame := h.frame
  have weak := h.weak
  have fix := a.center
  let P := Ioo l r
  let Q := wings L l r R
  let S := adverse f P Q
  have k := frame.moved q.thin
  let X := closure (bad (A ∘ f) (Icc L R) S)
  let T : Set Z := {u,(A (f l)).2}
  have fin : T.Finite := (finite_singleton _).insert _
  have reg (v) (m : v ∉ T) : UniformAt (A ∘ f) (Icc L R) S v :=
    q.uniform frame weak (fun e => m (.inl e)) (fun e => m (.inr e)) (by
      rw [fix]; exact fun e => m (.inl e))
  have c : IsCompact X := compact_bad isCompact_Icc k.cont _
  have rel : adverse (A ∘ f) P Q = S := by
    ext i j; simp only [S,adverse,Function.comp_apply,q.height]
  have eq : bad (A ∘ f) (Icc L R) S = ErrorFootprint (A ∘ f) P Q := by
    rw [← rel,adverse_bad k.pieces]
  have thin : Graph.Thin (bad (A ∘ f) (Icc L R) S) := by
    rw [eq]
    obtain ⟨Y,y,v⟩ := thin_join (show Graph.Thin ({u} : Set Z) from
      ⟨fun _ => {u},fun _ => ⟨isCompact_singleton,isTotallyDisconnected_singleton⟩,
        subset_iUnion (fun _ : ℕ => {u}) 0⟩) weak.small
    exact ⟨Y,y,(q.footprint frame.pieces).trans (by rw [← singleton_union]; exact v)⟩
  have disc := thin_closure isCompact_Icc k.cont thin fin reg
  have n : u ≠ (A (f l)).2 := fun y => frame.gap.ne
    (h.joint.only l (.inl rfl) (a.fiber l frame.cuts.1 y.symm).1)
  obtain ⟨V,o,m,sub,front⟩ := quiet_window (u := u) c disc
    (isOpen_ball.inter (isClosed_singleton (x := (A (f l)).2)).isOpen_compl)
    ⟨mem_ball_self pos,n⟩
  have offer : Offers X (V \ {u}) (Sweeps (A ∘ f) (Icc L R) S F) := by
    intro v p
    have avoid : v ∉ T := fun y => y.elim (fun s => p.2.2 s) (fun s => (sub p.2.1).2 s)
    have fr := free (g := A ∘ f) (fun i => q.height (f i)) (sub p.2.1).1
    obtain ⟨ρ,r,w⟩ := (reg v avoid).sweep k.whole k.cont k.inj (k.thin _) cf fr thin
    exact ⟨ball v ρ,ball_mem_nhds _ r,fun D op d K ck j => w K D ck j op d⟩
  obtain ⟨D,s,M,b,trim⟩ := trim_sweep c disc o front offer k.cont
  have x := q.swept frame.cont ordConnected_Icc b trim
  have same : (A.trans M) (f r) = f r := by
    rw [Homeomorph.trans_apply,b.outside _ (fun v => (s v).2 (congrArg Prod.snd fix)),fix]
  have kept (i) (mi : i ∈ Icc L R) (t : ((A.trans M) (f i)).2 = u) :
      (f i).2 = u ∧ i ∉ B := by
    have n : (M (A (f i))).2 ∉ D := fun v => (s v).2 t
    rw [Homeomorph.trans_apply,b.outside _ (fun y => n ((stays_in_patch b.outside).mpr y))] at t
    exact a.fiber i mi t
  refine ⟨_,x,same,⟨frame.cuts.2,?_⟩,fun i m v => (kept i m v).2,?_⟩
  · intro i mi y
    simp only [Function.comp_apply,same] at y
    exact h.joint.only _ mi (kept i (frame.ranked mi).mb y).1
  have eq' : ErrorFootprint ((A.trans M) ∘ f) P Q = bad (M ∘ (A ∘ f)) (Icc L R) S := by
    have l : S = adverse ((A.trans M) ∘ f) P Q := by
      ext i j; simp only [S,adverse,Function.comp_apply,x.height]
    rw [l]
    exact (adverse_bad (frame.moved x.thin).pieces).symm
  filter_upwards [o.mem_nhds m] with v mv y
  have w := b.reduces (eq' ▸ y)
  exact by_contra fun n => w.2 ⟨subset_closure w.1,mv,n⟩

structure OuterClean (g : ℝ → Strip) (L l r R z : ℝ) : Prop where
  frame : PairFrame g L l r R
  joint : SingleJoint g L l r R r
  high : (g r).1 < z
  low : ∀ j ∈ wings L l r R, (g j).2 = (g r).2 → z < (g j).1
  clear : ∀ᶠ v in 𝓝 (g r).2, v ∈ ErrorFootprint g (Ioo l r) (wings L l r R) → v = (g r).2

theorem JointData.clean_outer (h : JointData J K p L l t r R r f)
    (e : OuterWeak J K p L l r R) (base : ∀ i ∈ Icc L R, a < (f i).1) (pos : 0 < δ) :
    ∃ M z, Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
      (fence (f r).2 δ a) (f r).2 M ∧ M (f r) = f r ∧ OuterClean (M ∘ f) L l r R z := by
  obtain ⟨z,p,d⟩ := h.outer_zone e
  obtain ⟨M,x,same,only,out,clear⟩ := h.clear_joint (h.removable_cover h.joint d)
    (isClosed_Iic (a := a)) (fun i m => (base i m).not_ge) pos
  refine ⟨M,z,x,same,h.frame.moved x.thin,only,?_,?_,?_⟩
  · rwa [Function.comp_apply,same]
  · intro i mi y
    simp only [Function.comp_apply,same] at y
    rw [Function.comp_apply,x.height]
    exact lt_of_not_ge fun l => out i (h.frame.pieces.last mi) y ⟨mi,l⟩
  simpa only [Function.comp_apply,same] using clear

end
end Tame.Level
end

/-! ## Intrexagon.PinnedReserve -/
section

/-! # Reserving only the wing at a cut, with all lower hits pinned -/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I B : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {T U : Set Z}
  {u : Z} {M : Strip ≃ₜ Strip}
variable {b : ℝ} {Q : Set ℝ}

structure PinReserve (f : ℝ → Strip) (I Q B : Set ℝ) (b : ℝ) (u : Z) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  miss : b ∉ B
  core : ∀ᶠ t in 𝓝[I] b, t ∈ Q → (f t).2 ∈ closure U
  pin : ∀ i ∈ visits f I u, (f i).1 < (f b).1 → ∃ᶠ s in 𝓝[I] i, (f s).2 ∈ U
  edge : ∀ s ∈ visits f I u, s ∈ B →
    ∀ᶠ t in 𝓝[I] s, (f t).2 ∉ U ∧ ((f t).2 ∈ closure U → (f t).2 ∈ T)

def CanPin (f : ℝ → Strip) (I Q B : Set ℝ) (b : ℝ) (u : Z) :=
  IsClosed B ∧ ∃ U T, PinReserve f I Q B b u U T


end
end Tame.Clear
end

/-! ## Intrexagon.MixedReserve -/
section

/-! # Local protection following any finite sequence of earlier removals -/
namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

variable {f : ℝ → Strip} {I B : Set ℝ} {R : ℝ → ℝ → Prop} {F : Set Strip} {T U : Set Z}
  {u : Z} {M : Strip ≃ₜ Strip}
variable {b z : ℝ} {P Q : Set ℝ}

def Backed (f : ℝ → Strip) (I Q : Set ℝ) (z : ℝ) (u : Z) (U : Set Z) (x : ℝ) :=
  (∀ᶠ t in 𝓝[I] x, (f t).1 < z → t ∈ Q → (f t).2 ∈ closure U) ∨
  (∀ᶠ t in 𝓝[I] x, (f t).2 = u → ∃ᶠ j in 𝓝[I] t, (f j).2 ∈ U)

structure Mixed (f : ℝ → Strip) (I P Q B : Set ℝ) (z : ℝ) (u : Z) (U T : Set Z) : Prop where
  side : Side U u
  sparse : Graph.Thin T
  core : ∀ x ∈ visits f I u, Backed f I Q z u U x
  edge : ∀ s ∈ visits f I u, s ∈ B →
    ∀ᶠ t in 𝓝[I] s, t ∈ P ∧ (f t).1 < z ∧ (f t).2 ∉ U ∧
      ((f t).2 ∈ closure U → (f t).2 ∈ T)

def CanMix (f : ℝ → Strip) (I P Q B : Set ℝ) (b : ℝ) (u : Z) :=
  IsClosed B ∧ ∃ z U T, z < (f b).1 ∧ Mixed f I P Q B z u U T


end
end Tame.Clear
end

/-! ## Intrexagon.JointExhaust -/
section

/-!
# A common exhaustion for interleaved local removals

Availability expresses stability after *any* finite sequence of
earlier legal motions. The limiting motion can still be replaced by
a finite one inside a small disk when the cut is moved away.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B V : Set ℝ} {F : Set Strip} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {v : Z}

abbrev Available (f : ℝ → Strip) (L l r R b : ℝ) (B : Set ℝ) :=
  ReservedAt f (Icc L R) (Ioo l r) (wings L l r R) b {b} ∅ B

def Clearable (f : ℝ → Strip) (L l r R b : ℝ) (B : Set ℝ) :=
  ∀ i ∈ B, i ∈ visits f (Icc L R) (f b).2 → ∃ V ∈ 𝓝 i, Available f L l r R b V

theorem MiddleData.pin_available (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (k : CanPin f (Icc L R) (wings L l r R) B b (f b).2) :
    Available f L l r R b B := by
  obtain ⟨cl,U,T,q⟩ := k
  have sm := h.weak.small
  rw [← adverse_bad h.frame.pieces] at sm
  obtain ⟨W,z,bv,o,k,high⟩ := Thin.windows (h.frame.thin _) h.frame.cont h.frame.inj
    isCompact_Icc ⟨s.mem,rfl⟩ cl q.miss q.core
  let H := {x ∈ W | z < (f x).1}
  have hi (x) (wx : x ∈ W) (gx : z < (f x).1) (mx : x ∈ visits f (Icc L R) (f b).2) :
      ∀ᶠ y in 𝓝[Icc L R] x, y ∈ H :=
    ((o x mx).mono fun _ h => h.mpr wx).and ((h.frame.cont.fst x mx.1).eventually (lt_mem_nhds gx))
  intro M F D e a
  exact reserve_one (B := B) (s.uniform h.frame h.weak W bv o) h.frame.whole h.frame.cont
    h.frame.inj sm q.side q.sparse cl s.mem bv
    H (sep_subset _ _) (by
      intro x mx bx
      have wx : x ∈ W := Classical.byContradiction fun n => (k x mx n).1 bx
      have gx := (high x wx).resolve_left fun low =>
        q.pin x mx low ((q.edge x mx bx).mono fun _ v => v.1)
      exact (hi x wx gx mx).and (q.edge x mx bx)) (by
      intro x mx
      by_cases xw : x ∉ W
      · right; left
        filter_upwards [(k x mx xw).2] with y ky _ h t
        rcases t with t|t
        · exact ((h.2.trans t.2.2).not_gt ky.1).elim
        exact ky.2 t.1
      replace xw := not_not.mp xw
      rcases high x xw with low|gx
      · right; right
        filter_upwards [self_mem_nhdsWithin,o x mx,
          (h.frame.cont.fst x mx.1).eventually (gt_mem_nhds low)] with y iy wy lt using
          ⟨wy.mpr xw,fun eq => q.pin y ⟨iy,eq⟩ lt⟩
      exact .inl (hi x xw gx mx)) e a

end
end Tame.Level
end

/-! ## Intrexagon.MixedEject -/
section

/-! # Realization with both types of protection -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i k x y z L l r R : ℝ} {f : ℝ → Strip} {D B : Set ℝ}
  {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {v : Z}

theorem MiddleData.mix_available (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (k : CanMix f (Icc L R) (Ioo l r) (wings L l r R) B b (f b).2) :
    Available f L l r R b B := by
  obtain ⟨cl,z,U,T,high,q⟩ := k
  have m : b ∈ visits f (Icc L R) (f b).2 := ⟨s.mem,rfl⟩
  have out : b ∉ B := fun n => high.not_gt ((q.edge _ m n).self_of_nhdsWithin m.1).2.1
  obtain ⟨W,_,bv,o,k,_⟩ := Thin.windows (h.frame.thin _) h.frame.cont h.frame.inj
    isCompact_Icc m cl out ((h.frame.cont.fst b m.1).eventually (lt_mem_nhds high))
  have sm := h.weak.small
  rw [← adverse_bad h.frame.pieces] at sm
  have dis := middle_disjoint L l r R
  intro M F D e a
  exact reserve_one (B := B) (s.uniform h.frame h.weak W bv o) h.frame.whole h.frame.cont
    h.frame.inj sm q.side q.sparse cl s.mem bv
    {x ∈ W | x ∈ Ioo l r ∧ (f x).1 < z} (sep_subset _ _) (by
      intro x mx bx
      have wx : x ∈ W := Classical.byContradiction fun n => (k x mx n).1 bx
      filter_upwards [o x mx,q.edge x mx bx] with y wy h
        using ⟨⟨wy.mpr wx,h.1,h.2.1⟩,h.2.2⟩) (by
      intro x mx
      right
      by_cases xw : x ∉ W
      · left
        filter_upwards [(k x mx xw).2] with y ky _ h t
        rcases t with t|t
        · exact (disjoint_left.mp dis h.2.1 t.1).elim
        exact ((t.2.2.trans h.2.2).not_gt ky.2).elim
      rcases q.core x mx with guard|pin
      · left
        filter_upwards [guard] with _ g _ h t
        rcases t with t|t
        · exact (disjoint_left.mp dis h.2.1 t.1).elim
        exact g (t.2.2.trans h.2.2) t.1
      exact .inr (((o x mx).mono fun _ h => h.mpr (not_not.mp xw)).and pin)) e a

end
end Tame.Level
end

/-! ## Intrexagon.PinnedCone -/
section

/-! # A tight side carrying witnesses from all lower bands -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {I D B V : Set ℝ} {u v : Z} {H : Set Z}

open Engulf

theorem JointData.pin_cone (h : JointData J K p L l t r R r f)
    (mi : i ∈ Ioo l r) (e : (f i).2 = (f r).2) (hi : (f r).1 < (f i).1)
    (cv : Convex ℝ H) (big : (interior H).Nonempty)
    (guard : ∀ᶠ j in 𝓝[>] r, (f j).2 ∉ interior H)
    (near : ∀ᶠ j in 𝓝 i, (f j).2 ∈ H)
    (esc : ∀ x ∈ visits f (Icc L R) (f r).2, (f x).1 < (f r).1 →
      ∃ᶠ j in 𝓝[Icc L R] x, (f j).2 ∉ H) :
    ∃ V ∈ 𝓝 i, CanPin f (Icc L R) (wings L l r R) V r (f r).2 := by
  let u := (f r).2
  let I := Icc L R
  have k := h.frame.pieces
  have br : I ∈ 𝓝 r := Icc_mem_nhds (h.frame.left.trans h.frame.gap) h.frame.right
  have cr := (k.cont r h.joint.mem).continuousAt br
  have out : u ∉ interior H := by
    intro bad
    obtain ⟨j,m,n⟩ := (guard.and ((cr.snd.eventually
      (isOpen_interior.eventually_mem bad)).filter_mono nhdsWithin_le_nhds)).exists
    exact m n
  obtain ⟨z,rz,zi⟩ := exists_between hi
  obtain ⟨U,side,small,inc,wit,edge⟩ := h.cone_side mi e zi
    ⟨r,⟨.inr ⟨le_rfl,h.frame.right.le⟩,rz.le⟩,rfl⟩ out
    (tight_hull_side cv big u) isOpen_interior interior_subset near
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (eventually_iff.mp (eventually_eventually_nhds.mpr edge))
  refine ⟨V,v,cl,U,_,side,small,fun m => lt_irrefl _ (sub m).self_of_nhds.1.2,?_,
    fun x mx l => wit x mx (esc x mx l),?_⟩
  · have avoid := eventually_nhdsWithin_iff.mp guard
    filter_upwards [mem_nhdsWithin_of_mem_nhds avoid,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h.frame.gap),
        mem_nhdsWithin_of_mem_nhds (cr.fst.eventually (gt_mem_nhds rz)),
        (cr.snd.eventually inc).filter_mono nhdsWithin_le_nhds]
      with j o l' y a mj
    have hit : j ∈ Ioc r R := mj.resolve_left fun m => l'.not_gt m.2
    exact a ⟨j,⟨.inr (Ioc_subset_Icc_self hit),y.le⟩,rfl⟩ (o hit.1)
  exact fun _ _ m => ((sub m).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.2.2

end
end Tame.Level
end

/-! ## Intrexagon.ShortUpper -/
section

/-! # The upper search at a short guard -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {V : Set ℝ} {u v : Z} {H : Set Z}

theorem ShortOrdinary.three (a : ShortOrdinary J K p L i l t r R) (s : Graph.CleanPlane J K p) :
    Graph.ThreeOn J K p (Icc L R) := by
  obtain ⟨m,n,rfl,rfl⟩ := a.bounds
  exact s.three m n

theorem JointData.short_available (h : JointData J K p L l t r R r f)
    (q : ShortOrdinary J K p L a l t r R) :
    Clearable f L l r R r (highErrors f (Ioo l r) (wings L l r R) (f r).2 (f r).1) := by
  rintro i ⟨⟨mi,j,mj,lt,e⟩,u,hi⟩ vi
  have k := h.frame.pieces
  have vr : r ∈ visits f (Icc L R) (f r).2 := ⟨h.joint.mem,rfl⟩
  have br : Icc L R ∈ 𝓝 r := Icc_mem_nhds (h.frame.left.trans h.frame.gap) h.frame.right
  have bi : Icc L R ∈ 𝓝 i := mem_of_superset (isOpen_Ioo.mem_nhds mi) k.first
  have ir : Bond J K p r i := by
    refine ⟨h.target.live r vr.1,h.target.live i vi.1,?_,?_⟩
    · rw [← (h.original.view vr).here vr.1,← (h.original.view vi).here vi.1,u]
    rw [h.original.here vr,h.original.here vi] at hi
    exact hi
  have nr : ordinate J K p r ≠ 0 :=
    (congrArg Prod.snd ((h.original.view vr).here vr.1).symm).trans_ne h.nz
  have g := h.traces i mi j mj lt e
  have v : ∀ᶠ y in 𝓝 i, y ∈ Ioo l r ∧ alt J K p r < alt J K p y :=
    inter_mem (isOpen_Ioo.mem_nhds mi) ((alt_ct ir.high).eventually (lt_mem_nhds ir.lt))
  obtain ⟨A,C,⟨mA,mC⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp v
  obtain ⟨d,ad,di⟩ := exists_between mA
  obtain ⟨z,iz,zc⟩ := exists_between mC
  have inc (y) (m : y ∈ Icc d z) := sub (show y ∈ Ioo A C from
    ⟨ad.trans_le m.1,m.2.trans_lt zc⟩)
  have dc := di.trans iz
  have sub' : Icc d z ⊆ Icc L R := fun _ m => k.first (inc _ m).1
  let H := body J K p d z
  have cv : Convex ℝ H := convex_convexHull ℝ _
  have big := h.dust.thick h.survey.lines g.aligned g.off g.weak
    (show i ∈ Ioo d z from ⟨di,iz⟩) (h.target.small (sub' (left_mem_Icc.mpr dc.le)).1
      (sub' (right_mem_Icc.mpr dc.le)).2) (fun _ m => h.target.live _ (sub' m))
  have cover : ∀ᶠ s in 𝓝 i, proj J K p s ∈ H :=
    (eventually_mem_set.mpr (Icc_mem_nhds di iz)).mono fun _ m => in_body _ _ _ m
  have guard : ∀ᶠ y in 𝓝[>] r, proj J K p y ∉ interior H := by
    obtain ⟨j,m,d0⟩ := isCompact_Icc.exists_isMinOn ⟨d,left_mem_Icc.mpr dc.le⟩
      (h.target.cont_alt.mono sub')
    filter_upwards [Ioc_mem_nhdsGT h.frame.right,mem_nhdsWithin_of_mem_nhds
      ((alt_ct ir.low).eventually (gt_mem_nhds (inc _ m).2))]
      with y my ly using (q.guard_right nr).side _ _ dc
        (fun _ m => Ioo_subset_Icc_self (inc _ m).1) y my (fun _ n => ly.trans_le (d0 n))
  have or := h.original.view vr
  have oi := h.original.view vi
  unfold SameView at or oi
  rw [nhdsWithin_eq_nhds.mpr br] at or
  rw [nhdsWithin_eq_nhds.mpr bi] at oi
  have guard' : ∀ᶠ j in 𝓝[>] r, (f j).2 ∉ interior H := by
    filter_upwards [or.filter_mono nhdsWithin_le_nhds,guard] with j e n
    exact e.symm ▸ n
  have near : ∀ᶠ j in 𝓝 i, (f j).2 ∈ H := by
    filter_upwards [oi,cover] with j e n using e.symm ▸ n
  have esc (x) (mx : x ∈ visits f (Icc L R) (f r).2) (l0 : (f x).1 < (f r).1) :
      ∃ᶠ j in 𝓝[Icc L R] x, (f j).2 ∉ H := by
    have xr : Bond J K p x r := by
      refine ⟨h.target.live x mx.1,ir.low,?_,?_⟩
      · rw [← (h.original.view mx).here mx.1,← (h.original.view vr).here vr.1,mx.2]
      rw [h.original.here mx,h.original.here vr] at l0
      exact l0
    by_contra no
    refine q.three h.dust mx.1 ir xr nr cv big cover ?_ guard
    filter_upwards [h.original.view mx,not_frequently.mp no] with j w v
    exact w ▸ not_not.mp v
  obtain ⟨V,n,p⟩ := h.pin_cone mi u hi cv big guard' near esc
  exact ⟨V,n,h.pin_available h.joint p⟩


end
end Tame.Level
end

/-! ## Intrexagon.MixedCone -/
section

/-!
# Removing a low visit using a union of protected convex pieces

The left wing may be included through its own protected germ,
or through points outside the union arbitrarily near every lower hit.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {Q : Set ℝ} {v : Z} {H : Set Z}

variable {O U : Set Z}

def ProtectedHits (J : Camera) (K : Knot) (p : ℝ) (Q : Set ℝ) (i r : ℝ) (O : Set Z) :=
  ∀ j ∈ Q, proj J K p j = proj J K p r → alt J K p j < alt J K p i →
    ∀ᶠ s in 𝓝 j, proj J K p s ∉ O

def EscapeLeft (J : Camera) (K : Knot) (p L l i r R : ℝ) (H : Set Z) :=
  ∀ j ∈ Ico L l, proj J K p j = proj J K p r → alt J K p j < alt J K p i →
    ∃ᶠ s in 𝓝[Icc L R] j, proj J K p s ∉ H

def TwoWays (J : Camera) (K : Knot) (p L l i r R : ℝ) (H O : Set Z) :=
  ProtectedHits J K p (Ioc r R) i r O ∧
    (ProtectedHits J K p (Ico L l) i r O ∨ EscapeLeft J K p L l i r R H)

theorem JointData.read_hit (h : JointData J K p L l t r R r f)
    (v : j ∈ visits f (Icc L R) (f r).2) : proj J K p j = proj J K p r := by
  have m : r ∈ visits f (Icc L R) (f r).2 := ⟨h.joint.mem,rfl⟩
  rw [← (h.original.view v).here v.1,← (h.original.view m).here m.1,v.2]

theorem JointData.backed (h : JointData J K p L l t r R r f)
    (vi : i ∈ visits f (Icc L R) (f r).2)
    (s : TwoWays J K p L l i r R H O)
    (w : ∀ j ∈ visits f (Icc L R) (f r).2, (∃ᶠ x in 𝓝[Icc L R] j, (f x).2 ∉ H) →
      ∃ᶠ x in 𝓝[Icc L R] j, (f x).2 ∈ U)
    (a : ∀ j ∈ visits f (Icc L R) (f r).2,
      ∀ᶠ x in 𝓝[Icc L R] j, (f x).1 < z → x ∈ wings L l r R → (f x).2 ∉ O → (f x).2 ∈ closure U)
    (high : z < (f r).1)
    (gap : ∀ j ∈ wings L l r R, (f j).2 = (f r).2 → (f j).1 ≤ z → (f j).1 < (f i).1)
    (j : ℝ) (m : j ∈ visits f (Icc L R) (f r).2) :
    Backed f (Icc L R) (wings L l r R) z (f r).2 U j := by
  by_cases y : j ∈ closure (wings L l r R)
  case neg =>
    left
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds y)]
      with x n _ v using (n (subset_closure v)).elim
  by_cases low : (f j).1 ≤ z
  case neg =>
    left
    filter_upwards [(h.frame.cont.fst _ m.1).eventually (lt_mem_nhds (not_le.mp low))]
      with x l t using (l.not_gt t).elim
  have opp : j ∈ wings L l r R := by
    have out (n : j ∈ ({l,r} : Set ℝ)) := high.not_ge ((h.joint.only j n m.2) ▸ low)
    rcases closed_wings y with g|g
    · exact .inl ⟨g.1,g.2.lt_of_ne (fun e => out (.inl e))⟩
    exact .inr ⟨g.1.lt_of_ne (fun e => out (.inr e.symm)),g.2⟩
  have lt : alt J K p j < alt J K p i := by
    have w := gap _ opp m.2 low
    rw [h.original.here m,h.original.here vi] at w
    exact w
  have ok (d : ∀ᶠ x in 𝓝 j, proj J K p x ∉ O) :
      ∀ᶠ x in 𝓝[Icc L R] j, (f x).1 < z → x ∈ wings L l r R → (f x).2 ∈ closure U := by
    filter_upwards [a _ m,mem_nhdsWithin_of_mem_nhds d,h.original.view m] with x b c e l v
    exact b l v (by rwa [e])
  rcases opp with o|o
  case inr => exact .inl (ok (s.1 _ o (h.read_hit m) lt))
  rcases s.2 with k|k
  · exact .inl (ok (k _ o (h.read_hit m) lt))
  right
  have l0 := gap _ (.inl o) m.2 low
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds o.2),
    (h.frame.cont.fst _ m.1).eventually (gt_mem_nhds l0)] with x mx xl l e
  have vx : x ∈ visits f (Icc L R) (f r).2 := ⟨mx,e⟩
  rw [h.original.here vx,h.original.here vi] at l
  apply w x vx
  exact ((k x ⟨mx.1,xl⟩ (h.read_hit vx) l).and_eventually (h.original.view vx)).mono
    fun y a => by rw [a.2]; exact a.1

end
end Tame.Level
end

/-! ## Intrexagon.LowerCone -/
section

/-! # A lower visit with two types of shield can be removed -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I D B V : Set ℝ} {u v : Z} {H : Set Z}

variable {O : Set Z}

def Removable (f : ℝ → Strip) (L l r R i : ℝ) :=
  ∃ V ∈ 𝓝 i, Available f L l r R r V

theorem JointData.lower_cone (h : JointData J K p L l t r R r f)
    (mi : i ∈ Ioo l r) (e : (f i).2 = (f r).2) (hi : (f i).1 < (f r).1)
    (ma' : a ∈ Ico L l) (ea : (f a).2 = (f r).2) (ha : (f a).1 < (f i).1)
    (sep' : Separates H O (f r).2) (op : IsOpen O) (subO : O ⊆ H)
    (near : ∀ᶠ j in 𝓝 i, (f j).2 ∈ H)
    (plan : TwoWays J K p L l i r R H O) : Removable f L l r R i := by
  let u := (f r).2
  let I := Icc L R
  have k := h.frame.pieces
  have bi : I ∈ 𝓝 i := mem_of_superset (isOpen_Ioo.mem_nhds mi) k.first
  have ci := (k.cont i (k.first mi)).continuousAt bi
  have va : a ∈ visits f I u := ⟨k.last (.inl ma'),ea⟩
  have vi : i ∈ visits f I u := ⟨k.first mi,e⟩
  have out : u ∉ O := by
    have ha' := ha
    rw [h.original.here va,h.original.here vi] at ha'
    have e : proj J K p a = u := ((h.original.view va).here va.1).symm.trans ea
    intro m
    have vv := (h.target.cont_proj _ va.1).eventually (op.eventually_mem (e.symm ▸ m))
    rcases plan.2 with b|b
    · exact (b _ ma' (h.read_hit va) ha').self_of_nhds (e.symm ▸ m)
    obtain ⟨j,n,v⟩ := ((b _ ma' (h.read_hit va) ha').and_eventually vv).exists
    exact n (subO v)
  have no : i ∉ closure (wings L l r R) := fun ci =>
    (closed_wings ci).elim (fun z => mi.1.not_ge z.2) (fun z => mi.2.not_ge z.1)
  obtain ⟨γ,pg,gap⟩ := free_window k mi no
  obtain ⟨z,iz,y⟩ := exists_between (lt_min hi (lt_add_of_pos_right (f i).1 pg))
  obtain ⟨zr,zu⟩ := lt_min_iff.mp y
  let w := (f i).1-γ
  have da : dist (f a).2 (f i).2 < γ := by rwa [ea,e,dist_self]
  have aw : (f a).1 < w := gap _ (.inl ma') da (ha.trans (iz.trans zu)).le
  have wi : w < (f i).1 := sub_lt_self _ pg
  obtain ⟨U,side,small,inc,wit,edge⟩ := h.cone_side mi e wi
    ⟨a,⟨.inl (Ico_subset_Icc_self ma'),aw.le⟩,ea⟩ out sep' op subO near
  obtain ⟨V,v,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (eventually_iff.mp (eventually_eventually_nhds.mpr (edge.and (ci.fst.eventually (gt_mem_nhds iz)))))
  refine ⟨V,v,h.mix_available h.joint ⟨cl,z,U,_,zr,side,small,?_,?_⟩⟩
  · refine h.backed vi plan wit ?_ zr ?_
    · intro x mx
      have y := k.cont.snd x mx.1
      rw [ContinuousWithinAt,mx.2] at y
      filter_upwards [y.eventually inc,y.eventually (ball_mem_nhds _ pg)] with j n m l t v
      have a := gap _ t (by rw [e]; exact m) (l.trans zu).le
      exact n ⟨j,⟨closed_wings (subset_closure t),a.le⟩,rfl⟩ v
    intro x mx g b
    exact (gap _ mx (by rwa [g,e,dist_self]) (b.trans zu.le)).trans wi
  intro j _ m
  exact ((sub m).filter_mono nhdsWithin_le_nhds).mono fun _ a => ⟨a.1.1,a.2,a.1.2.2⟩

end
end Tame.Level
end

/-! ## Intrexagon.VisitRanks -/
section

/-!
# Ordering visits over the last fiber by time and height
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x z L l r R : ℝ} {m : Mode} {u : Z}

def LowVisit (J : Camera) (K : Knot) (p x c r : ℝ) :=
  c ∈ Ioo x r ∧ proj J K p c = proj J K p r ∧ alt J K p c < alt J K p r

def BelowLeft (J : Camera) (K : Knot) (p L l r : ℝ) :=
  {j ∈ Icc L l | proj J K p j = proj J K p r ∧ alt J K p j ≤ alt J K p r}

variable (q : ShortOrdinary J K p L a l t r R)
include q

theorem ShortOrdinary.below_compact : IsCompact (BelowLeft J K p L l r) := by
  have li := Icc_subset_Icc (le_refl L) ((q.lt.trans q.tr).trans q.frame.right).le
  have a := (q.tgt.cont_proj.mono li).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := proj J K p r))
  have b := (q.tgt.cont_alt.mono li).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Iic (a := alt J K p r))
  refine (isCompact_Icc (a := L) (b := l)).of_isClosed_subset ?_ (fun _ h => h.1)
  convert a.inter b using 1
  ext
  simp [BelowLeft,and_assoc,and_left_comm,and_comm]

theorem ShortOrdinary.below_guard (nr : ordinate J K p r ≠ 0) (m : j ∈ BelowLeft J K p L l r) :
    j ∈ Ico L l ∧ Bond J K p j r := by
  have h := m.1.2.trans_lt (q.lt.trans q.tr)
  have u := q.tgt.live _ ⟨m.1.1,h.le.trans q.frame.right.le⟩
  refine ⟨⟨m.1.1,m.1.2.lt_of_ne ?_⟩,u,q.active.bond.high,m.2.1,
    m.2.2.lt_of_ne (q.tgt.diff_alt q.sur.faithful m.1.1 h q.frame.right.le m.2.1)⟩
  rintro rfl
  exact q.distinct_ordinary (.inr nr) m.2.1

theorem ShortOrdinary.above_left (nr : ordinate J K p r ≠ 0) :
    ∀ᶠ i in 𝓝 r, ∀ j ∈ BelowLeft J K p L l r, alt J K p j < alt J K p i := by
  have m : a ∈ BelowLeft J K p L l r := ⟨⟨q.la,q.al⟩,q.active.bond.same,q.active.bond.lt.le⟩
  have inc : BelowLeft J K p L l r ⊆ Icc L R :=
    fun _ h => ⟨h.1.1,h.1.2.trans ((q.lt.trans q.tr).trans q.frame.right).le⟩
  obtain ⟨j,mj,hi⟩ := q.below_compact.exists_isMaxOn ⟨_,m⟩ (q.tgt.cont_alt.mono inc)
  have s := (q.below_guard nr mj).2.lt
  filter_upwards [(alt_ct q.active.bond.high).eventually (lt_mem_nhds s)] with i z k mk
  exact (hi mk).trans_lt z

variable (o : Tail J K p l t x r)
include o

theorem Tail.early_left (h : LowVisit J K p x c r) :
    ∀ j ∈ BelowLeft J K p L l r, alt J K p j < alt J K p c →
      Bond J K p j c ∧ ¬ OrdinaryFull J K p j c := by
  intro j mj low
  have z := q.below_guard (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1 mj
  have lc := q.lt.trans (o.bound.1.trans h.1.1)
  have b : Bond J K p j c :=
    ⟨z.2.low,q.tgt.live _ ⟨(q.frame.left.trans lc).le,(h.1.2.trans q.frame.right).le⟩,
      z.2.same.trans h.2.1.symm,low⟩
  exact ⟨b,fun a => o.remote q h.1 z.1 ⟨b,a⟩⟩

theorem Tail.pair (no : ¬ Replaces J K p L l t x r R)
    (hi : LowVisit J K p x i r) (ui : Unspanned J K p l i r)
    (hc : LowVisit J K p x c r) (uc : Unspanned J K p l c r)
    (ic : i < c) (z : alt J K p i < alt J K p c) :
    Bond J K p i c ∧ ¬ OrdinaryFull J K p i c := by
  have li := q.lt.trans (o.bound.1.trans hi.1.1)
  have le := (q.frame.left.trans li).le
  have cr := (hc.1.2.trans q.frame.right).le
  have b : Bond J K p i c :=
    ⟨q.tgt.live _ ⟨le,ic.le.trans cr⟩,q.tgt.live _ ⟨le.trans ic.le,cr⟩,
      hi.2.1.trans hc.2.1.symm,z⟩
  exact ⟨b,o.weak_pair q no hc.1 uc ⟨li,ic⟩ ui b⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrderedVisits -/
section

/-!
# Inserting a free visit between two retained visits
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {g : ℝ → Strip} {P : Set ℝ} {u v : Z}

structure PriorVisit (J : Camera) (K : Knot) (p L l i c r : ℝ) : Prop where
  time : i ∈ Ioo l c
  weak : Bond J K p i c ∧ ¬ OrdinaryFull J K p i c
  above : ∀ j ∈ BelowLeft J K p L l r, alt J K p j < alt J K p i
  buffer : ∃ k ∈ Ioo i c, Unspanned J K p l k r

theorem PriorVisit.lt_start (h : PriorVisit J K p L l i c r)
    (g : SplitGuard J K p L l b c y r R) : i < b := by
  obtain ⟨k,m,u⟩ := h.buffer
  exact m.1.trans_le (g.past k ⟨h.time.1.trans m.1,m.2⟩ u)

theorem PriorVisit.both (h : PriorVisit J K p L l i c r) (ll : L ≤ l)
    (g : SplitGuard J K p L l b c y r R) (bx : b ≤ x) (xc : x < c)
    (cz : c < z) (zy : z ≤ y) (high : ∀ j ∈ Icc x z, alt J K p i < alt J K p j) :
    ∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p x c) ∧
      proj J K p j ∉ interior (body J K p c z) := by
  have m : i ∈ Ico L b := ⟨ll.trans h.time.1.le,h.lt_start g⟩
  obtain ⟨w,v⟩ := g.halves bx zy
  exact (w _ _ xc Subset.rfl _ m (fun _ u => high _ ⟨u.1,u.2.trans cz.le⟩)).and
    (v _ _ cz Subset.rfl _ m (fun _ u => high _ ⟨xc.le.trans u.1,u.2⟩))

variable (q : ShortOrdinary J K p L a l t r R)
variable (o : Tail J K p l t x r)
include q o

/-- A cofinal family of free visits supplies a fixed earlier witness
for every sufficiently late member of the family. -/
theorem Tail.witness (no : ¬ Replaces J K p L l t x r R) {P : ℝ → Prop}
    (many : ∃ᶠ i in 𝓝 r, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r) :
    ∃ i, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r ∧
      ∀ᶠ c in 𝓝 r, LowVisit J K p x c r → Unspanned J K p l c r → PriorVisit J K p L l i c r := by
  have nr := (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1
  obtain ⟨i,⟨p',m,u⟩,h⟩ := (many.and_eventually (q.above_left nr)).exists
  obtain ⟨k,⟨_,v,g⟩,ik⟩ := (many.and_eventually (Ioi_mem_nhds m.1.2)).exists
  refine ⟨i,p',m,u,?_⟩
  filter_upwards [Ioi_mem_nhds v.1.2,
    (alt_ct q.active.bond.high).eventually (lt_mem_nhds m.2.2)] with c kc z mc uc
  have ic := lt_trans (show i < k from ik) (show k < c from kc)
  exact ⟨⟨q.lt.trans (o.bound.1.trans m.1.1),ic⟩,o.pair q no m u mc uc ic z,h,k,⟨ik,kc⟩,g⟩

/-- Any cofinal subclass admits arbitrarily late ordered pairs. The second
member carries its two shields. The first has a full neighborhood outside
both interiors whenever the height restriction holds. -/
theorem Tail.two_visits (no : ¬ Replaces J K p L l t x r R) {P : ℝ → Prop}
    (many : ∃ᶠ i in 𝓝 r, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r) :
    ∃ i, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r ∧
      ∃ᶠ c in 𝓝 r, P c ∧ LowVisit J K p x c r ∧ Unspanned J K p l c r ∧
        PriorVisit J K p L l i c r ∧ ∃ b y, SplitGuard J K p L l b c y r R := by
  obtain ⟨i,s,h,v,e⟩ := o.witness q no many
  refine ⟨i,s,h,v,(many.and_eventually e).mono ?_⟩
  rintro c ⟨⟨g,m,u⟩,w⟩
  exact ⟨g,m,u,w m u,o.split_guard q no m.1 u m.2.2⟩

omit q o in
theorem SplitGuard.shorten (g : SplitGuard J K p L l b c y r R)
    (h : PriorVisit J K p L l i c r) (ll : L ≤ l) (V : Set ℝ) (v : V ∈ 𝓝 c) :
    ∃ X Y : ℚ, c ∈ Ioo (X:ℝ) Y ∧ Icc (X:ℝ) Y ⊆ V ∩ Ioo b y ∧
      (∀ j ∈ Icc (X:ℝ) Y, alt J K p i < alt J K p j) ∧
      (∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p X c) ∧
         proj J K p j ∉ interior (body J K p c Y)) := by
  have w := inter_mem (inter_mem v (isOpen_Ioo.mem_nhds g.mid))
    ((alt_ct h.weak.1.high).eventually (lt_mem_nhds h.weak.1.lt))
  obtain ⟨a,d,⟨ac,cd⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp w
  obtain ⟨X,ax,xc⟩ := exists_rat_btwn ac
  obtain ⟨Y,cy,yd⟩ := exists_rat_btwn cd
  have inc := (Icc_subset_Ioo ax yd).trans s
  have big (j) (m : j ∈ Icc (X:ℝ) Y) : alt J K p i < alt J K p j := (inc m).2
  have xy := (xc.trans cy).le
  exact ⟨X,Y,⟨xc,cy⟩,fun _ m => (inc m).1,big,
    h.both ll g (inc (left_mem_Icc.mpr xy)).1.2.1.le xc cy
      (inc (right_mem_Icc.mpr xy)).1.2.2.le big⟩

end
end Tame.Level
end

/-! ## Intrexagon.LateVisit -/
section

/-! # The geometric alternatives at a late return -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c i j x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P Q B V : Set ℝ} {u v : Z} {H : Set Z}

structure Late (J : Camera) (K : Knot) (p L a l t x c r R : ℝ) (f : ℝ → Strip) : Prop where
  data : JointData J K p L l t r R r f
  short : ShortOrdinary J K p L a l t r R
  tail : Tail J K p l t x r
  low : LowVisit J K p x c r
  bound : alt J K p a < alt J K p c
  start : f a = Chord.image J K p a
  ret : f c = Chord.image J K p c

variable (h : Late J K p L a l t x c r R f)
include h

theorem Late.mid : c ∈ Ioo l r :=
  ⟨h.short.lt.trans (h.tail.bound.1.trans h.low.1.1),h.low.1.2⟩

theorem Late.al : a ∈ Ico L l := by
  refine ⟨h.short.la,h.short.al.lt_of_ne ?_⟩
  intro e
  exact (h.tail.clear _ (right_mem_Icc.mpr h.tail.bound.2.le)).2
    (h.short.active.bond.same.symm.trans (congrArg _ e))

theorem Late.finish : f r = Chord.image J K p r :=
  h.data.original.here ⟨h.data.joint.mem,rfl⟩

theorem Late.thick (mc : c ∈ Ioo i j) (s : Icc i j ⊆ Icc L R) :
    (interior (body J K p i j)).Nonempty := by
  have m : a ∈ BelowLeft J K p L l r := ⟨Ico_subset_Icc_self h.al,h.short.active.bond.same,
    h.short.active.bond.lt.le⟩
  have b := h.tail.early_left h.short h.low _ m h.bound
  have l0 := mc.1.trans mc.2
  exact h.data.dust.thick h.data.survey.lines b.1
    (h.tail.clear _ (Ioo_subset_Icc_self h.low.1)).1 b.2 mc
    (h.short.tgt.small (s (left_mem_Icc.mpr l0.le)).1 (s (right_mem_Icc.mpr l0.le)).2)
    (fun _ m => h.short.tgt.live _ (s m))

theorem Late.window : ∃ V ∈ 𝓝 c, V ⊆ Ioo l r ∧ ∀ j ∈ wings L l r R,
    proj J K p j = proj J K p r → alt J K p j < alt J K p c →
      ∀ i ∈ V, alt J K p j < alt J K p i := by
  have no : c ∉ closure (wings L l r R) := fun ci =>
    (closed_wings ci).elim (fun z => h.mid.1.not_ge z.2) (fun z => h.mid.2.not_ge z.1)
  obtain ⟨ρ,pos,gap⟩ := free_window h.short.frame.pieces h.mid no
  have fc := h.short.tgt.live _ (h.short.frame.pieces.first h.mid)
  refine ⟨Ioo l r ∩ {i | alt J K p c - ρ < alt J K p i},
    inter_mem (isOpen_Ioo.mem_nhds h.mid) ((alt_ct fc).eventually (lt_mem_nhds
      (sub_lt_self _ pos))),inter_subset_left,?_⟩
  intro j mj e l i mi
  have v : dist (proj J K p j) (proj J K p c) < ρ := by rwa [e,h.low.2.1,dist_self]
  exact (gap _ mj v (l.trans (lt_add_of_pos_right _ pos)).le).trans mi.2

theorem Late.removable {O : Set Z} (op : IsOpen O) (subO : O ⊆ H)
    (sep : ∀ u, Separates H O u)
    (near : ∀ᶠ j in 𝓝 c, proj J K p j ∈ H)
    (plan : TwoWays J K p L l c r R H O) : Removable f L l r R c := by
  have e : (f c).2 = (f r).2 := by rw [h.ret,h.finish]; exact h.low.2.1
  have ec : c ∈ visits f (Icc L R) (f r).2 := ⟨h.data.frame.pieces.first h.mid,e⟩
  have oc := h.data.original.view ec
  unfold SameView at oc
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (isOpen_Ioo.mem_nhds h.mid)
    h.data.frame.pieces.first)] at oc
  exact h.data.lower_cone h.mid e (by rw [h.ret,h.finish]; exact h.low.2.2) h.al
    (by rw [h.start,h.finish]; exact h.short.active.bond.same)
    (by rw [h.start,h.ret]; exact h.bound) (sep _) op subO
    ((oc.and near).mono fun j y => y.1.symm ▸ y.2) plan

omit h in
def Room (J : Camera) (K : Knot) (p L l c r R : ℝ) (V : Set ℝ) :=
  V ⊆ Ioo l r ∧ ∀ j ∈ wings L l r R, proj J K p j = proj J K p r →
    alt J K p j < alt J K p c → ∀ i ∈ V, alt J K p j < alt J K p i

omit h in
theorem Room.guard (g : Room J K p L l c r R V) (s : Icc i j ⊆ V)
    (q : GermCover J K p P Q) (ij : i < j) (m : Icc i j ⊆ P) (a : B ⊆ Q)
    (b : B ⊆ wings L l r R) : ProtectedHits J K p B c r (interior (body J K p i j)) :=
  fun x mx e l => q _ _ ij m x (a mx) (fun _ t => g.2 x (b mx) e l _ (s t))

theorem Late.whole (mc : c ∈ Ioo i j) (s : Icc i j ⊆ V) (g : Room J K p L l c r R V)
    (left : ProtectedHits J K p (Ico L l) c r (interior (body J K p i j)) ∨
      EscapeLeft J K p L l c r R (body J K p i j)) : Removable f L l r R c := by
  have right := h.short.guard_right (h.tail.clear _ (right_mem_Icc.mpr h.tail.bound.2.le)).1
  have big := h.thick mc ((s.trans g.1).trans h.short.frame.pieces.first)
  exact h.removable isOpen_interior interior_subset (tight_hull_side (convex_convexHull ℝ _) big)
    ((eventually_mem_set.mpr (Icc_mem_nhds mc.1 mc.2)).mono fun _ m => in_body _ _ _ m)
    ⟨g.guard s right (mc.1.trans mc.2) ((s.trans g.1).trans Ioo_subset_Icc_self)
      Subset.rfl subset_union_right,left⟩

theorem Late.spanned (n : ¬ Unspanned J K p l c r) : Removable f L l r R c := by
  obtain ⟨V,v,g⟩ := h.window
  change Room J K p L l c r R V at g
  obtain ⟨b,y,_,m,_,e⟩ := h.tail.spanned h.short h.low.1 n
  obtain ⟨i,j,_,mem,inc⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem v (isOpen_Ioo.mem_nhds m))
  have ⟨ic,cj⟩ := Icc_mem_nhds_iff.mp mem
  have t := inc.trans inter_subset_left
  exact h.whole ⟨ic,cj⟩ t g (.inl (g.guard t e (ic.trans cj)
    ((inc.trans inter_subset_right).trans Ioo_subset_Icc_self) subset_union_left subset_union_left))

end
end Tame.Level
end

/-! ## Intrexagon.LateChoice -/
section

/-! # Combining the two half hulls, or testing the earlier visit -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D V : Set ℝ} {u v : Z}

variable (h : Late J K p L a l t x c r R f)
include h

theorem Late.overlap (g : SplitGuard J K p L l b c y r R)
    (mc : c ∈ Ioo i j) (s : Icc i j ⊆ V ∩ Ioo b y)
    (d : Room J K p L l c r R V)
    (over : (interior (body J K p i c) ∩ interior (body J K p c j)).Nonempty) :
    Removable f L l r R c := by
  have ij := mc.1.trans mc.2
  have bi := (s (left_mem_Icc.mpr ij.le)).2.1.le
  have jy := (s (right_mem_Icc.mpr ij.le)).2.2.le
  have s' : Icc i j ⊆ V := s.trans inter_subset_left
  have sl : Icc i c ⊆ Icc i j := Icc_subset_Icc le_rfl mc.2.le
  have sr : Icc c j ⊆ Icc i j := Icc_subset_Icc mc.1.le le_rfl
  have all := d.guard s' g.whole ij (Icc_subset_Icc bi jy) Subset.rfl subset_union_right
  obtain ⟨u,v⟩ := g.halves bi jy
  have lo : Ico L l ⊆ Ico L b := Ico_subset_Ico le_rfl g.lb.le
  have a1 := d.guard (sl.trans s') u mc.1 Subset.rfl lo subset_union_left
  have a2 := d.guard (sr.trans s') v mc.2 Subset.rfl lo subset_union_left
  have cv : Convex ℝ (body J K p i c) := convex_convexHull ℝ _
  have cv' : Convex ℝ (body J K p c j) := convex_convexHull ℝ _
  refine h.removable (isOpen_interior.union isOpen_interior)
    (union_subset_union interior_subset interior_subset) (separates_union cv cv' over)
    ?_ ⟨?_,.inl ?_⟩
  · filter_upwards [Icc_mem_nhds mc.1 mc.2] with w m
    exact (le_total w c).imp (fun e => in_body _ _ _ ⟨m.1,e⟩) (fun e => in_body _ _ _ ⟨e,m.2⟩)
  · intro w mw e l
    filter_upwards [all w mw e l] with z n
    exact fun m => m.elim
      (fun b => n (interior_mono (convexHull_mono (image_mono sl)) b))
      (fun b => n (interior_mono (convexHull_mono (image_mono sr)) b))
  intro w mw e l
  filter_upwards [a1 w mw e l,a2 w mw e l] with z n k using fun m => m.elim n k

theorem Late.by_prior {A D : ℝ} (g : PriorVisit J K p L l i c r)
    (mc : c ∈ Ioo A D) (s : Icc A D ⊆ V)
    (d : Room J K p L l c r R V)
    (miss : ∀ᶠ j in 𝓝[>] i, proj J K p j ∉ interior (body J K p A D)) :
    Removable f L l r R c := by
  refine h.whole mc s d (.inr ?_)
  intro j mj e l
  have nj := h.short.frame.pieces.last (.inl mj)
  have n := (congrArg Prod.snd g.weak.1.same).trans_ne
    (h.tail.clear _ (Ioo_subset_Icc_self h.low.1)).1
  have b : Bond J K p j i := ⟨h.short.tgt.live _ nj,g.weak.1.low,
    e.trans (g.weak.1.same.trans h.low.2.1).symm,
    g.above _ ⟨Ico_subset_Icc_self mj,e,(l.trans h.low.2.2).le⟩⟩
  have big := h.thick mc ((s.trans d.1).trans h.short.frame.pieces.first)
  by_contra no
  exact h.short.three h.data.dust nj g.weak.1 b n (convex_convexHull ℝ _) big
    ((eventually_mem_set.mpr (Icc_mem_nhds mc.1 mc.2)).mono fun _ m => in_body _ _ _ m)
    ((not_frequently.mp no).mono fun _ a => not_not.mp a) miss

end
end Tame.Level
end

/-! ## Intrexagon.LateCorner -/
section

/-! # Any rational corner is already removable -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j x y z L l r R : ℝ} {f g : ℝ → Strip}
  {V : Set ℝ} {v : Z}

theorem ShortOrdinary.no_twins (h : ShortOrdinary J K p L a l t r R) (d : Graph.CleanPlane J K p) :
    Graph.NoTwins J K p (Icc L R) := by
  obtain ⟨m,n,rfl,rfl⟩ := h.bounds
  exact d.corners m n

theorem Late.corner (h : Late J K p L a l t x c r R f) (w : Graph.Corner J K p c) :
    Removable f L l r R c := by
  obtain ⟨m,n,ne,y⟩ := w
  obtain ⟨V,v,g⟩ := h.window
  change Room J K p L l c r R V at g
  obtain ⟨i,j,mc,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem v y)
  obtain ⟨i',ii,ic⟩ := exists_between mc.1
  obtain ⟨j',cj,jj⟩ := exists_between mc.2
  have inc := (Icc_subset_Ioo ii jj).trans s
  refine h.whole ⟨ic,cj⟩ (inc.trans inter_subset_left) g (.inr ?_)
  intro z mz e l
  have mc := h.short.frame.pieces.first h.mid
  have m0 := h.short.frame.pieces.last (.inl mz)
  have b : Bond J K p z c := ⟨h.short.tgt.live _ m0,h.short.tgt.live _ mc,
    e.trans h.low.2.1.symm,l⟩
  by_contra q
  refine h.short.no_twins h.data.dust m n ne b (h.tail.clear _ (Ioo_subset_Icc_self h.low.1)).1
    m0 mc (y.filter_mono nhdsWithin_le_nhds) ?_
  let S := {x | Graph.form m n (proj J K p c) ≤ Graph.form m n x}
  have cv : Convex ℝ S := convex_halfSpace_ge (Graph.form m n).isLinear _
  have sub : body J K p i' j' ⊆ S := convexHull_min (by
    rintro _ ⟨i,mi,rfl⟩
    exact (inc mi).2) cv
  exact (not_frequently.mp q).mono fun _ v => sub (not_not.mp v)

end
end Tame.Level
end

/-! ## Intrexagon.SliceSupport -/
section

/-! # Supporting a convex set from below in either horizontal orientation -/
namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S A B H : Set Pt} {z q d v : Pt} {σ m s x y r : ℝ}

def X (σ : ℝ) (p : Pt) := σ * p.1

theorem rep (n : σ ≠ 0) (φ : Pt →L[ℝ] ℝ) (z : Pt) :
    φ z = φ (σ⁻¹,0) * X σ z + φ (0,1) * z.2 := by
  have e : X σ z • ((σ⁻¹,0) : Pt) + z.2 • ((0,1) : Pt) = z := by
    ext <;> simp [X]
    field_simp
  calc
    _ = φ (X σ z • ((σ⁻¹,0) : Pt) + z.2 • ((0,1) : Pt)) := congrArg φ e.symm
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (X σ z),mul_comm z.2]

theorem support (c : Convex ℝ H) (o : (0:Pt) ∈ H) (n : σ ≠ 0)
    (md : d ∈ H) (xz : 0 < X σ z) (xd : X σ z < X σ d)
    (mq : q ∈ H) (eq : X σ q = X σ z) (above : z.2 < q.2) (out : z ∉ interior H) :
    ∃ s : ℝ, ∀ t ∈ H, z.2 + s * (X σ t - X σ z) ≤ t.2 := by
  by_cases big : (interior H).Nonempty
  · obtain ⟨φ,a⟩ := supports_at c big out
    let A := φ (σ⁻¹,0)
    let B := φ (0,1)
    have le (t) (m : t ∈ H) : A * X σ t + B * t.2 ≤ A * X σ z + B * z.2 := by
      rw [← rep n,← rep n]
      exact a.le t m
    have b : B < 0 := by
      have l := le q mq
      rw [eq] at l
      have y : B ≤ 0 := le_of_not_gt fun p =>
        (le_of_add_le_add_left l).not_gt (mul_lt_mul_of_pos_left above p)
      apply y.lt_of_ne
      intro zero
      have v := le 0 o
      have k := le d md
      rw [zero,zero_mul,zero_mul,add_zero,add_zero,show X σ 0 = 0 by simp [X],mul_zero] at v
      rw [zero,zero_mul,zero_mul,add_zero,add_zero] at k
      have a0 : A = 0 := by
        rcases lt_trichotomy A 0 with l|l|l
        · exact (v.not_gt (mul_neg_of_neg_of_pos l xz)).elim
        · exact l
        exact (k.not_gt (mul_lt_mul_of_pos_left xd l)).elim
      obtain ⟨t,m⟩ := big
      have e := a.lt _ m
      rw [rep n φ t,rep n φ z] at e
      change A * _ + B * _ < A * _ + B * _ at e
      simp [a0,zero] at e
    refine ⟨A / (-B),fun t m => ?_⟩
    have g := le t m
    have p := neg_pos.mpr b
    rw [← le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ p]
    rw [mul_sub,mul_comm (t.2-z.2),neg_mul,mul_sub,neg_sub,sub_le_iff_le_add,
      sub_add_eq_add_sub,le_sub_iff_add_le]
    exact g.trans_eq (add_comm _ _)
  refine ⟨q.2 / X σ q,fun t m => ?_⟩
  have k := Section.collinear c big o mq m
  rw [sub_zero,sub_zero,det,sub_eq_zero] at k
  have xq : 0 < X σ q := eq.symm ▸ xz
  have y : q.2 / X σ q * X σ t = t.2 := by
    rw [div_mul_eq_mul_div,div_eq_iff xq.ne',X,X,mul_left_comm,← k,mul_comm t.2,mul_assoc]
  rw [mul_sub,y,← eq,div_mul_cancel₀ _ xq.ne',add_sub_left_comm]
  exact add_le_of_nonpos_right (sub_nonpos.mpr above.le)

theorem above_plane (c : ∀ t ∈ S, r + s * X σ t ≤ t.2) (p : z ∈ interior (convexHull ℝ S)) :
    r + s * X σ z < z.2 := by
  have cv : Convex ℝ {t : Pt | r + s * X σ t ≤ t.2} := by
    simpa only [form_apply,X,neg_mul,mul_assoc,one_mul,neg_add_eq_sub,le_sub_iff_add_le] using
      convex_halfSpace_ge (form (-s * σ) 1).isLinear r
  have l := convexHull_min (show S ⊆ {t : Pt | r + s * X σ t ≤ t.2} from fun _ m => c _ m) cv
  have ct : Continuous (fun t : ℝ => (z.1,t)) := continuous_const.prodMk continuous_id
  have h : ∀ᶠ t in 𝓝 z.2, (z.1,t) ∈ convexHull ℝ S :=
    (ct.tendsto z.2).eventually (mem_interior_iff_mem_nhds.mp p)
  obtain ⟨t,ht,lt⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Iio z.2))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact lt_of_le_of_lt (show r + s * X σ z ≤ t from l (a := (z.1,t)) ht) lt

end
end Tame.Slice
end

/-! ## Intrexagon.SliceChord -/
section

/-! # Short abscissae and the two slopes on a branch -/
namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S H : Set Pt} {z q d v : Pt} {σ m s x y : ℝ}

@[simp] theorem X_zero : X σ (0:Pt) = 0 := mul_zero _

structure Branch (S : Set Pt) : Prop where
  zero : (0:Pt) ∈ S
  conn : IsPreconnected S

structure Blocks (S : Set Pt) (z : Pt) : Prop where
  out : z ∉ interior (convexHull ℝ S)
  over : ∀ t ∈ S, t.1 = z.1 → z.2 < t.2

theorem Branch.above (b : Branch S) (a : Blocks S z) (n : σ ≠ 0)
    (md : d ∈ S) (xz : 0 < X σ z) (xd : X σ z < X σ d) :
    ∃ q ∈ S, X σ q = X σ z ∧ z.2 < q.2 := by
  have c : Continuous (X σ) := continuous_const.mul continuous_fst
  obtain ⟨q,m,e⟩ := b.conn.intermediate_value b.zero md c.continuousOn
    (show X σ z ∈ Icc _ _ from ⟨by simpa using xz.le,xd.le⟩)
  exact ⟨q,m,e,a.over _ m (mul_left_cancel₀ n e)⟩

theorem Branch.lower (b : Branch S) (a : Blocks S z) (n : σ ≠ 0)
    (md : d ∈ S) (xz : 0 < X σ z) (xd : X σ z < X σ d) :
    ∃ s : ℝ, z.2 ≤ s * X σ z ∧ ∀ t ∈ S, z.2 + s * (X σ t - X σ z) ≤ t.2 := by
  obtain ⟨q,m,e,h⟩ := b.above a n md xz xd
  have o := subset_convexHull ℝ S b.zero
  obtain ⟨s,k⟩ := support (convex_convexHull ℝ S) o n (subset_convexHull ℝ S md)
    xz xd (subset_convexHull ℝ S m) e h a.out
  have v := k _ o
  rw [X_zero,zero_sub,mul_neg,← sub_eq_add_neg] at v
  exact ⟨s,sub_nonpos.mp v,fun _ y => k _ (subset_convexHull ℝ S y)⟩

/-- A support at z lying below the origin bounds every longer chord
from the origin, including those used for the triangle test. -/
theorem chord_le (a : 0 < X σ z) (b : X σ z < X σ d)
    (u : z.2 ≤ s * X σ z) (v : z.2 + s * (X σ d - X σ z) ≤ d.2) :
    z.2 / X σ z ≤ d.2 / X σ d := by
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ a).mpr u) (sub_nonneg.mpr b.le)
  rw [mul_sub,div_mul_cancel₀ _ a.ne',sub_le_iff_le_add'] at l
  exact (le_div_iff₀ (a.trans b)).mpr (l.trans v)

theorem Branch.chord (b : Branch S) (a : Blocks S z) (n : σ ≠ 0)
    (md : d ∈ S) (xz : 0 < X σ z) (xd : X σ z < X σ d) :
    z.2 / X σ z ≤ d.2 / X σ d := by
  obtain ⟨s,h,v⟩ := b.lower a n md xz xd
  exact chord_le xz xd h (v _ md)

theorem scale_into (c : Convex ℝ H) (o : (0:Pt) ∈ H)
    (m : q ∈ H) (p : 0 < x) (l : x < X σ q) :
    ∃ t ∈ H, X σ t = x ∧ t.2 = (x / X σ q) * q.2 := by
  have pos := p.trans l
  let a := x / X σ q
  have b := c m o (div_pos p pos).le (sub_nonneg.mpr ((div_lt_one pos).mpr l).le)
    (add_sub_cancel _ _)
  rw [smul_zero,add_zero] at b
  refine ⟨_,b,?_,rfl⟩
  rw [show X σ (a • q) = a * X σ q from mul_left_comm _ _ _]
  exact div_mul_cancel₀ _ pos.ne'

theorem wedge (o : (0:Pt) ∈ S) (md : d ∈ S) (mq : q ∈ S)
    (n : σ ≠ 0) (p : 0 < X σ z) (a : X σ z < X σ d) (b : X σ z < X σ q)
    (l : d.2 / X σ d < z.2 / X σ z) (h : z.2 / X σ z < q.2 / X σ q) :
    z ∈ interior (convexHull ℝ S) := by
  have c := convex_convexHull ℝ S
  have o' := subset_convexHull ℝ S o
  obtain ⟨t,mt,e,ht⟩ := scale_into c o' (subset_convexHull ℝ S mq) p b
  have v : z.2 < t.2 := by
    rw [ht,div_mul_eq_mul_div,lt_div_iff₀ (p.trans b)]
    rw [div_lt_div_iff₀ p (p.trans b)] at h
    rwa [mul_comm (X σ z)]
  by_contra out
  obtain ⟨s,k⟩ := support c o' n (subset_convexHull ℝ S md) p a mt e v out
  have y := k _ o'
  rw [X_zero,zero_sub,mul_neg,← sub_eq_add_neg] at y
  exact l.not_ge (chord_le p a (sub_nonpos.mp y) (k _ (subset_convexHull ℝ S md)))

end
end Tame.Slice
end

/-! ## Intrexagon.SliceGap -/
section

/-!
# Convexification across a joint with disjoint half interiors

In each orientation either a branch is flat, or one branch has a
positive angular gap from the limiting slope. In that case a support
for the other branch remains a support for the whole hull.
-/
namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S A B : Set Pt} {z q d u v : Pt} {σ m s x y r : ℝ}

def Fan (S : Set Pt) (σ m : ℝ) :=
  ∀ s > m, ∃ p ∈ S, 0 < X σ p ∧ p.2 < s * X σ p

def Rises (S : Set Pt) (σ m : ℝ) :=
  ∃ p ∈ S, 0 < X σ p ∧ m * X σ p < p.2

def Floor (S : Set Pt) (σ m : ℝ) :=
  ∀ p ∈ S, m * X σ p ≤ p.2

def LocalGap (A B : Set Pt) (σ : ℝ) :=
  ∀ᶠ z in 𝓝 (0 : Pt), Blocks A z → Blocks B z → 0 < X σ z →
    z ∉ interior (convexHull ℝ (A ∪ B))

theorem Floor.strict (f : Floor S σ m) (v : z ∈ interior (convexHull ℝ S)) :
    m * X σ z < z.2 :=
  (zero_add _).symm.trans_lt (above_plane (r := 0)
    (s := m) (σ := σ) (fun _ h => by rw [zero_add]; exact f _ h) v)

theorem LocalGap.symm (g : LocalGap A B σ) : LocalGap B A σ := by
  filter_upwards [g] with z h b a x
  rw [union_comm]
  exact h a b x

theorem Fan.overlap (n : σ ≠ 0) (o : (0:Pt) ∈ A) (p : (0:Pt) ∈ B)
    (f : Fan A σ m) (g : Fan B σ m) (a : Rises A σ m) (b : Rises B σ m) :
    (interior (convexHull ℝ A) ∩ interior (convexHull ℝ B)).Nonempty := by
  obtain ⟨u,mu,xu,hu⟩ := a
  obtain ⟨v,mv,xv,hv⟩ := b
  obtain ⟨s,ms,r⟩ := exists_between (lt_min ((lt_div_iff₀ xu).mpr hu) ((lt_div_iff₀ xv).mpr hv))
  obtain ⟨d,md,xd,ld⟩ := f s ms
  obtain ⟨e,me,xe,le⟩ := g s ms
  obtain ⟨x,px,l⟩ := exists_between (lt_min (lt_min xu xv) (lt_min xd xe))
  let z : Pt := (x/σ,s*x)
  have eq : X σ z = x := mul_div_cancel₀ x n
  have sz : z.2 / X σ z = s := by rw [eq]; exact mul_div_cancel_right₀ s px.ne'
  have h := (lt_min_iff.mp l)
  have k := lt_min_iff.mp h.1
  have j := lt_min_iff.mp h.2
  have q := lt_min_iff.mp r
  refine ⟨z,wedge o md mu n (px.trans_eq eq.symm) (eq.trans_lt j.1)
    (eq.trans_lt k.1) ?_ ?_,wedge p me mv n (px.trans_eq eq.symm) (eq.trans_lt j.2)
    (eq.trans_lt k.2) ?_ ?_⟩
  · rw [sz]; exact (div_lt_iff₀ xd).mpr ld
  · rw [sz]; exact q.1
  · rw [sz]; exact (div_lt_iff₀ xe).mpr le
  rw [sz]; exact q.2

theorem flat_gap (n : σ ≠ 0) (f : Floor (A ∪ B) σ m) (a : Branch A)
    (u : Fan A σ m) (e : ¬ Rises A σ m) : LocalGap A B σ := by
  obtain ⟨d,md,p,_⟩ := u _ (lt_add_one m)
  have c : Continuous (X σ) := continuous_const.mul continuous_fst
  filter_upwards [c.continuousAt (gt_mem_nhds (show X σ 0 < X σ d by simpa using p))]
    with z l h _ x v
  obtain ⟨q,mq,eq,y⟩ := a.above h n md x l
  exact e ⟨q,mq,eq.symm ▸ x,by rw [eq]; exact (f.strict v).trans y⟩

theorem tilted_gap (n : σ ≠ 0) (f : Floor (A ∪ B) σ m) (a : Branch A)
    (u : Fan A σ m) (e : ¬ Fan B σ m) : LocalGap A B σ := by
  unfold Fan at e
  push Not at e
  obtain ⟨α,g,up⟩ := e
  obtain ⟨d,md,p,h⟩ := u α g
  have c : Continuous (X σ) := continuous_const.mul continuous_fst
  have ct : Continuous (fun z => m * X σ z + α * (X σ d - X σ z)) := by fun_prop
  have near : d.2 < m * X σ 0 + α * (X σ d - X σ 0) := by simpa using h
  filter_upwards [c.continuousAt (gt_mem_nhds (show X σ 0 < X σ d by simpa using p)),
    ct.continuousAt (lt_mem_nhds near)] with z dx bound v _ x bad
  have q := f.strict bad
  obtain ⟨s,k,y⟩ := a.lower v n md x dx
  have ms := lt_of_mul_lt_mul_right (q.trans_le k) x.le
  have sa : s < α := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr dx.le)
    exact lt_of_add_lt_add_left (((add_le_add q.le le_rfl).trans (y d md)).trans_lt bound)
  have lower : ∀ t ∈ A ∪ B, (z.2-s*X σ z) + s*X σ t ≤ t.2 := by
    rintro t (mt|mt)
    · simpa only [mul_sub,← add_sub_assoc,sub_add_eq_add_sub] using y t mt
    have good : s*X σ t ≤ t.2 := by
      rcases le_or_gt (X σ t) 0 with l|l
      · exact (mul_le_mul_of_nonpos_right ms.le l).trans (f t (.inr mt))
      exact (mul_le_mul_of_nonneg_right sa.le l.le).trans (up _ mt l)
    exact (add_le_of_nonpos_left (sub_nonpos.mpr k)).trans good
  have no := above_plane lower bad
  rw [sub_add_cancel] at no
  exact lt_irrefl _ no

theorem gap (n : σ ≠ 0) (f : Floor (A ∪ B) σ m) (a : Branch A) (b : Branch B)
    (u : Fan (A ∪ B) σ m) (d : Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B))) :
    LocalGap A B σ := by
  have fb : Floor (B ∪ A) σ m := by rwa [union_comm]
  by_cases fa : Fan A σ m
  · by_cases g : Fan B σ m
    · by_cases ra : Rises A σ m
      · have none : ¬ Rises B σ m := fun rb => (fa.overlap n a.zero b.zero g ra rb).ne_empty
          (disjoint_iff_inter_eq_empty.mp d)
        exact (flat_gap n fb b g none).symm
      exact flat_gap n f a fa ra
    exact tilted_gap n f a fa g
  have v : Fan B σ m := by
    unfold Fan at fa
    push Not at fa
    obtain ⟨r,p,off⟩ := fa
    intro s l
    obtain ⟨z,mz,x,h⟩ := u _ (lt_min l p)
    have g : z.2 < r * X σ z := h.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) x.le)
    exact ⟨z,mz.resolve_left (fun k => g.not_ge (off _ k x)),x,
      h.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) x.le)⟩
  exact (tilted_gap n fb b v fa).symm

end
end Tame.Slice
end

/-! ## Intrexagon.SliceSlopes -/
section

/-! # The supporting slope at a noncorner joint -/
namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S A B : Set Pt} {z q d u v : Pt} {σ m s x y r : ℝ}

structure Visits (A B : Set Pt) : Prop where
  first : Branch A
  last : Branch B
  upright : ∀ t ∈ A ∪ B, t.1 = 0 → 0 ≤ t.2
  right : ∃ t ∈ A ∪ B, 0 < t.1
  left : ∃ t ∈ A ∪ B, t.1 < 0
  down : ∀ m : ℚ, ∃ t ∈ A ∪ B, t.2 < (m:ℝ) * t.1
  up : ∀ (r : ℝ), 0 < r → ∀ m : ℚ, ∃ z : Pt,
    Blocks A z ∧ Blocks B z ∧ |z.1| < r ∧ (m:ℝ) * z.1 < z.2

@[simp] theorem posX (t : Pt) : X 1 t = t.1 := one_mul _
@[simp] theorem negX (t : Pt) : X (-1) t = -t.1 := neg_one_mul _

variable (g : Visits A B)
include g

theorem Visits.chord (a : Blocks A z) (b : Blocks B z) (n : σ ≠ 0)
    (md : d ∈ A ∪ B) (xz : 0 < X σ z) (xd : X σ z < X σ d) :
    z.2 / X σ z ≤ d.2 / X σ d :=
  md.elim (fun m => g.first.chord a n m xz xd) (fun m => g.last.chord b n m xz xd)

theorem Visits.ordered (l : q ∈ A ∪ B) (r : d ∈ A ∪ B) (n : q.1 < 0) (p : 0 < d.1) :
    q.2 / q.1 ≤ d.2 / d.1 := by
  by_contra! bad
  obtain ⟨m,a,b⟩ := exists_rat_btwn bad
  obtain ⟨z,u,v,x,h⟩ := g.up _ (lt_min (neg_pos.mpr n) p) m
  have y := abs_lt.mp x
  rcases lt_trichotomy z.1 0 with k|k|k
  · have c := g.chord u v (neg_ne_zero.mpr one_ne_zero) l (by simpa using k)
      (by simp only [negX]; linarith only [y.1,min_le_left (-q.1) d.1])
    rw [negX,negX,div_neg,div_neg,neg_le_neg_iff] at c
    exact ((div_lt_iff_of_neg k).mpr h).not_ge (b.le.trans c)
  · rw [k,mul_zero] at h
    exact h.not_gt (u.over _ g.first.zero k.symm)
  have c := g.chord u v one_ne_zero r (by simpa using k)
    (by simp only [posX]; exact y.2.trans_le (min_le_right _ _))
  rw [posX,posX] at c
  exact ((lt_div_iff₀ k).mpr h).not_ge (c.trans a.le)

theorem Visits.slope :
    ∃ m, Floor (A ∪ B) 1 m ∧ Fan (A ∪ B) 1 m ∧ Fan (A ∪ B) (-1) (-m) := by
  let S := {x | ∃ t ∈ A ∪ B, 0 < t.1 ∧ t.2 / t.1 = x}
  obtain ⟨d,md,p⟩ := g.right
  have sn : S.Nonempty := ⟨_,d,md,p,rfl⟩
  have lower (q : Pt) (mq : q ∈ A ∪ B) (n : q.1 < 0) : q.2 / q.1 ∈ lowerBounds S := by
    rintro _ ⟨t,mt,k,rfl⟩
    exact g.ordered mq mt n k
  obtain ⟨q,mq,n⟩ := g.left
  have bd : BddBelow S := ⟨_,lower q mq n⟩
  let m := sInf S
  have f : Floor (A ∪ B) 1 m := by
    intro t mt
    rw [posX]
    rcases lt_trichotomy t.1 0 with k|k|k
    · exact (div_le_iff_of_neg k).mp (le_csInf sn (lower _ mt k))
    · rw [k,mul_zero]; exact g.upright _ mt k
    exact (le_div_iff₀ k).mp (csInf_le bd ⟨t,mt,k,rfl⟩)
  refine ⟨m,f,?_,?_⟩
  · intro s h
    obtain ⟨_,⟨t,mt,k,rfl⟩,l⟩ := exists_lt_of_csInf_lt sn h
    exact ⟨t,mt,by simpa using k,by rw [posX]; exact (div_lt_iff₀ k).mp l⟩
  intro s h
  obtain ⟨a,ha,ka⟩ := exists_rat_btwn (show -s < m by linarith)
  obtain ⟨z,mz,y⟩ := g.down a
  have l := f z mz
  rw [posX] at l
  have x : z.1 < 0 := lt_of_not_ge (fun k => y.not_ge
    ((mul_le_mul_of_nonneg_right ka.le k).trans l))
  refine ⟨z,mz,by simpa using x,?_⟩
  rw [negX]
  linarith only [y,mul_lt_mul_of_neg_right ha x]

theorem Visits.exclusion (d : Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B))) :
    ∀ᶠ z in 𝓝 (0:Pt), Blocks A z → Blocks B z →
      z ∉ interior (convexHull ℝ (A ∪ B)) := by
  obtain ⟨m,f,a,b⟩ := g.slope
  have k : Floor (A ∪ B) (-1) (-m) := by
    intro t mt
    simpa only [negX,neg_mul_neg,posX] using f t mt
  filter_upwards [gap one_ne_zero f g.first g.last a d,
    gap (neg_ne_zero.mpr one_ne_zero) k g.first g.last b d] with z u v j l
  rcases lt_trichotomy z.1 0 with m|m|m
  · exact v j l (by simpa using m)
  · intro w
    have no := f.strict w
    rw [posX,m,mul_zero] at no
    exact no.not_gt (j.over _ g.first.zero m.symm)
  exact u j l (by simpa using m)

end
end Tame.Slice
end

/-! ## Intrexagon.SliceFrame -/
section

/-! # Centered rational coordinates for two visits -/
namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S : Set Pt} {z d u v : Pt} {m s y : ℝ}

variable {a b : ℚ} {J : Camera} {K : Knot} {p i j : ℝ}

def axes (a b : ℚ) (n : (b:ℝ) ≠ 0) (u : Pt) : Pt ≃ₜ Pt :=
  (Clear.frame a b n).trans (Homeomorph.subRight (shear a b u))

theorem axes_val (n : (b:ℝ) ≠ 0) (t : Pt) :
    axes a b n u t = shear a b t - shear a b u := rfl

@[simp] theorem axes_self (n : (b:ℝ) ≠ 0) :
    axes a b n u u = 0 := sub_self _

theorem axes_hull (n : (b:ℝ) ≠ 0) (S : Set Pt) :
    axes a b n u '' convexHull ℝ S = convexHull ℝ (axes a b n u '' S) := by
  let L : Pt →ₗ[ℝ] Pt := (form 1 (-(a:ℝ)/b)).prod (form 0 (b:ℝ)⁻¹)
  have h (p v : Pt) : axes a b n u (v +ᵥ p) = L v +ᵥ axes a b n u p := by
    change axes a b n u (v+p) = (form 1 (-(a:ℝ)/b) v,form 0 (b:ℝ)⁻¹ v) + axes a b n u p
    ext <;> simp only [axes_val,shear,form_apply,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add] <;> ring
  exact (AffineMap.mk (axes a b n u) L h).image_convexHull S

theorem axes_interior (n : (b:ℝ) ≠ 0) (S : Set Pt) :
    axes a b n u '' interior (convexHull ℝ S) =
      interior (convexHull ℝ (axes a b n u '' S)) := by
  rw [Homeomorph.image_interior,axes_hull]

theorem axes_form (n : (b:ℝ) ≠ 0) (s m : ℚ) (t : Pt) :
    form s m (axes a b n u t) =
    form s (((m-s*a)/b : ℚ):ℝ) t - form s (((m-s*a)/b : ℚ):ℝ) u := by
  simp only [axes_val,shear,form_apply,Prod.fst_sub,Prod.snd_sub,Rat.cast_inv,
    Rat.cast_sub,Rat.cast_mul,div_eq_mul_inv]
  ring

theorem swing (nc : ¬ Corner J K p i) (e : proj J K p i = u)
    (a b : ℚ) (n : (b:ℝ) ≠ 0) (s m : ℚ) (d : (s:ℝ) ≠ 0 ∨ (m:ℝ) ≠ 0) :
    ∃ᶠ j in 𝓝 i, form s m (axes a b n u (proj J K p j)) < 0 := by
  by_contra h
  apply nc
  refine ⟨s,(m-s*a)/b,?_,?_⟩
  · by_cases y : (s:ℝ) = 0
    · right
      simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,y,zero_mul,sub_zero]
      exact div_ne_zero (d.resolve_left (not_not.mpr y)) n
    exact .inl y
  filter_upwards [not_frequently.mp h] with j z
  rw [axes_form] at z
  rw [e]
  exact sub_nonneg.mp (not_lt.mp z)

theorem vertical (n : (b:ℝ) ≠ 0) {M : ℝ}
    (v : ConeBound (look J a b) K p M i j)
    (e : (axes a b n u (proj J K p i)).1 = (axes a b n u (proj J K p j)).1) :
    (axes a b n u (proj J K p i)).2 ≤ (axes a b n u (proj J K p j)).2 := by
  unfold ConeBound at v
  rw [proj_look,proj_look] at v
  simp only [axes_val,Prod.fst_sub,sub_left_inj] at e
  rw [e,sub_self,abs_zero,mul_zero] at v
  exact sub_le_sub_right (sub_nonpos.mp v) _
  
end
end Tame.Slice
end

/-! ## Intrexagon.SliceMarks -/
section

/-! # Density of off-contact marks and production of the slice data -/
namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {A B : Set Pt} {z q d u v : Pt} {m s x y r : ℝ}

variable {a b : ℚ} {J : Camera} {K : Knot} {p i j L c R : ℝ} {T : Set Pt}

theorem away (sp : Split J K p) (d : Thin T) (f : front J K p i) :
    ∃ᶠ j in 𝓝 i, proj J K p j ∉ T := by
  by_contra bad
  obtain ⟨x,y,⟨xi,iy⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((f.near tendsto_const_nhds tendsto_id).1.and (not_frequently.mp bad))
  have v (t) (m : t ∈ Ioo x y) : front J K p t := (k m).1
  have h := isPreconnected_Ioo.image (proj J K p) (fun t m =>
    (view_ct (v t m)).continuousWithinAt)
  have q := d.disconnected _ (show proj J K p '' Ioo x y ⊆ T from by
    rintro _ ⟨t,m,rfl⟩
    exact not_not.mp (k m).2) h
  obtain ⟨a,xa,ai⟩ := exists_rat_btwn xi
  obtain ⟨b,ab,bi⟩ := exists_rat_btwn (lt_min ai (lt_add_one (a:ℝ)))
  have ma : (a:ℝ) ∈ Ioo x y := ⟨xa,ai.trans iy⟩
  have mb : (b:ℝ) ∈ Ioo x y := ⟨xa.trans ab,(bi.trans_le (min_le_left _ _)).trans iy⟩
  exact sp a b ab (bi.trans_le (min_le_right _ _)) (v _ ma) (v _ mb)
    (q (mem_image_of_mem _ ma) (mem_image_of_mem _ mb))

theorem avoid_thin (sp : Split J K p) (d : Thin T) (f : front J K p i)
    {P : Pt → Prop} (op : IsOpen {t | P t}) (v : ∃ᶠ j in 𝓝 i, P (proj J K p j)) :
    ∃ᶠ j in 𝓝 i, P (proj J K p j) ∧ proj J K p j ∉ T := by
  refine frequently_iff.mpr ?_
  intro V hv
  obtain ⟨U,s,o,m⟩ := mem_nhds_iff.mp hv
  obtain ⟨t,p,e,l⟩ := (v.and_eventually ((f.near tendsto_const_nhds tendsto_id).1.and
    (o.eventually_mem m))).exists
  have ft : front J K _ t := e
  obtain ⟨j,k,h,y⟩ := ((away sp d ft).and_eventually
    (((view_ct ft).eventually (op.eventually_mem p)).and (o.eventually_mem l))).exists
  exact ⟨j,s y,h,k⟩

theorem upper_data (n : (b:ℝ) ≠ 0) (e : proj J K p c = u)
    (v : Icc L R ∈ 𝓝 c) (nc : ¬ Corner J K p c)
    (s : A = (axes a b n u ∘ proj J K p) '' Icc L R) :
    (∃ t ∈ A, 0 < t.1) ∧ (∃ t ∈ A, t.1 < 0) ∧
    (∀ m : ℚ, ∃ t ∈ A, t.2 < (m:ℝ) * t.1) := by
  subst A
  refine ⟨?_,?_,?_⟩
  · obtain ⟨j,l,jm⟩ := ((swing nc e a b n (-1) 0 (by norm_num)).and_eventually v).exists
    refine ⟨_,mem_image_of_mem _ jm,?_⟩
    simpa [form_apply] using l
  · obtain ⟨j,l,jm⟩ := ((swing nc e a b n 1 0 (by norm_num)).and_eventually v).exists
    refine ⟨_,mem_image_of_mem _ jm,?_⟩
    simpa [form_apply] using l
  intro s
  obtain ⟨j,l,jm⟩ := ((swing nc e a b n (-s) 1 (by norm_num)).and_eventually v).exists
  refine ⟨_,mem_image_of_mem _ jm,?_⟩
  simp only [form_apply,Rat.cast_neg,Rat.cast_one,one_mul] at l
  simp only [Function.comp_apply]
  linarith only [l]

theorem branch_data (n : (b:ℝ) ≠ 0) (e : proj J K p c = u)
    (cv : ContinuousOn (proj J K p) (Icc L R)) (m : c ∈ Icc L R) :
    Branch ((axes a b n u ∘ proj J K p) '' Icc L R) :=
  ⟨⟨c,m,by rw [Function.comp_apply,e,axes_self]⟩,isPreconnected_Icc.image _
    ((axes _ _ _ _).continuous.comp_continuousOn cv)⟩

theorem under_data (sp : Split J K p) (d : Thin T) (n : (b:ℝ) ≠ 0)
    (f : front J K p i) (e : proj J K p i = u) (nc : ¬ Corner J K p i)
    (ok : ∀ᶠ j in 𝓝 i, proj J K p j ∉ T →
      Blocks A (axes a b n u (proj J K p j)) ∧ Blocks B (axes a b n u (proj J K p j))) :
    ∀ r > 0, ∀ m : ℚ, ∃ z : Pt,
      Blocks A z ∧ Blocks B z ∧ |z.1| < r ∧ (m:ℝ) * z.1 < z.2 := by
  intro r h m
  have freq := swing nc e a b n m (-1) (by norm_num)
  have op : IsOpen {t | form m (-1:ℚ) (axes a b n u t) < 0} := by
    simp only [form_apply]
    exact isOpen_lt (by fun_prop) continuous_const
  have cv := ((axes a b n u).continuous.continuousAt.comp (view_ct f)).fst.abs
  have l : ∀ᶠ j in 𝓝 i, |(axes a b n u (proj J K p j)).1| < r := by
    exact cv.eventually (gt_mem_nhds (by simpa only [Function.comp_apply,e,axes_self,
      Prod.fst_zero,abs_zero] using h : |((axes a b n u ∘ proj J K p) i).1| < r))
  obtain ⟨j,⟨y,t⟩,k,g⟩ := ((avoid_thin sp d f op freq).and_eventually (ok.and l)).exists
  refine ⟨_,(k t).1,(k t).2,g,?_⟩
  simp only [form_apply,Rat.cast_neg,Rat.cast_one] at y
  linarith only [y]

end
end Tame.Slice
end

/-! ## Intrexagon.SliceCut -/
section

/-! # Interior exclusion at a weak earlier visit preceding a split guard -/
namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {A B : Set Pt} {q d w u v : Pt} {m x y r : ℝ}

variable {a b : ℚ} {J : Camera} {K : Knot} {p i j L c R M : ℝ} {T : Set Pt}

theorem interior_axes (n : (b:ℝ) ≠ 0) (L R : ℝ) :
    axes a b n u '' interior (body J K p L R) =
      interior (convexHull ℝ ((axes a b n u ∘ proj J K p) '' Icc L R)) := by
  rw [body,axes_interior,image_image]
  rfl

theorem blocks_half (n : (b:ℝ) ≠ 0)
    (out : proj J K p j ∉ interior (body J K p L R))
    (v : ∀ k ∈ Icc L R, ConeBound (look J a b) K p M j k ∧ proj J K p j ≠ proj J K p k) :
    Blocks ((axes a b n u ∘ proj J K p) '' Icc L R) (axes a b n u (proj J K p j)) := by
  constructor
  · rw [← interior_axes]
    exact fun m => out (((axes _ _ _ _).injective.mem_set_image).mp m)
  rintro _ ⟨k,m,rfl⟩ e
  refine (vertical n (v _ m).1 e.symm).lt_of_ne ?_
  exact fun y => (v _ m).2 ((axes _ _ _ _).injective (Prod.ext e.symm y))

theorem cut_aux (sp : Split J K p) (d : Thin T) (n : (b:ℝ) ≠ 0)
    (h : Bond J K p i c) (ni : ¬ Corner J K p i) (nc : ¬ Corner J K p c)
    (mc : c ∈ Ioo L R) (cv : ContinuousOn (proj J K p) (Icc L R))
    (test : ∀ᶠ j in 𝓝 i, ∀ k ∈ Icc L R, ConeBound (look J a b) K p M j k ∧
        (proj J K p j = proj J K p k → proj J K p j ∈ T))
    (avoid : ∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p L c) ∧
      proj J K p j ∉ interior (body J K p c R))
    (sep : Disjoint (interior (body J K p L c)) (interior (body J K p c R))) :
    ∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p L R) := by
  let u := proj J K p c
  let G := axes a b n u
  let F := G ∘ proj J K p
  let A := F '' Icc L c
  let B := F '' Icc c R
  have sl : Icc L c ⊆ Icc L R := Icc_subset_Icc le_rfl mc.2.le
  have sr : Icc c R ⊆ Icc L R := Icc_subset_Icc mc.1.le le_rfl
  have eq : A ∪ B = F '' Icc L R := by
    unfold A B
    rw [← image_union,Icc_union_Icc_eq_Icc mc.1.le mc.2.le]
  have dc : Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) := by
    unfold A B F G
    rw [← interior_axes,← interior_axes]
    exact disjoint_image_of_injective G.injective sep
  have ok : ∀ᶠ j in 𝓝 i, proj J K p j ∉ T → Blocks A (F j) ∧ Blocks B (F j) := by
    filter_upwards [test,avoid] with j k e v
    have l (w) (m : w ∈ Icc L R) := And.intro (k w m).1 (mt (k w m).2 v)
    exact ⟨blocks_half n e.1 (fun _ t => l _ (sl t)),blocks_half n e.2 (fun _ t => l _ (sr t))⟩
  have x := upper_data n (a := a) (u := u) rfl (Icc_mem_nhds mc.1 mc.2) nc eq
  have data : Visits A B := by
    refine ⟨branch_data n rfl (cv.mono sl) (right_mem_Icc.mpr mc.1.le),
      branch_data n rfl (cv.mono sr) (left_mem_Icc.mpr mc.2.le),?_,x.1,x.2.1,x.2.2,
      under_data sp d n h.low h.same ni ok⟩
    rw [eq]
    rintro _ ⟨k,m,rfl⟩ e
    have zi : G (proj J K p i) = 0 := by rw [h.same]; exact axes_self n
    have l := vertical (u := u) n (test.self_of_nhds _ m).1
      ((congrArg Prod.fst zi).trans e.symm)
    change (G _).2 ≤ (G _).2 at l
    rw [zi] at l
    exact l
  have cont : Tendsto F (𝓝 i) (𝓝 0) := by
    have e : F i = 0 := by simp [F,G,h.same,u]
    rw [← e]
    exact G.continuous.continuousAt.comp (view_ct h.low)
  by_contra bad
  have freq := (not_eventually.mp bad).mono fun j m => not_not.mp m
  obtain ⟨j,⟨inH,y⟩,blk,off⟩ := ((avoid_thin sp d h.low (P := fun t => t ∈
    interior (body J K p L R)) isOpen_interior freq).and_eventually
      (ok.and (cont.eventually (data.exclusion dc)))).exists
  apply off (blk y).1 (blk y).2
  rw [eq]
  unfold F G
  rw [← interior_axes]
  exact mem_image_of_mem _ inH

theorem product_patch {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {a : α} {b : β} {P Q : α → β → Prop} (p : ∀ᶠ w in 𝓝 (a,b), P w.1 w.2)
    (q : ∀ᶠ w in 𝓝 (a,b), Q w.1 w.2) :
    ∃ V ∈ 𝓝 b, ∀ᶠ j in 𝓝 a, ∀ k ∈ V, P j k ∧ Q j k := by
  have l := p.and q
  rw [nhds_prod_eq] at l
  obtain ⟨U,u,V,v,k⟩ := mem_prod_iff.mp l
  exact ⟨V,v,(eventually_mem_set.mpr u).mono fun i mj j mi => k (show (i,j) ∈ U ×ˢ V from ⟨mj,mi⟩)⟩

theorem cut (sp : Split J K p) (d : SparsePlane J K p)
    (h : Bond J K p i c) (g : ¬ OrdinaryFull J K p i c) (nz : ordinate J K p i ≠ 0)
    (ni : ¬ Corner J K p i) (nc : ¬ Corner J K p c) :
    ∃ V ∈ 𝓝 c, ∀ L R : ℝ, c ∈ Ioo L R → Icc L R ⊆ V →
      (∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p L c) ∧
        proj J K p j ∉ interior (body J K p c R)) →
      Disjoint (interior (body J K p L c)) (interior (body J K p c R)) →
      ∀ᶠ j in 𝓝 i, proj J K p j ∉ interior (body J K p L R) := by
  obtain ⟨a,b,m,n,y⟩ := rational_test h.low h.high h.same g
  obtain ⟨V,v,k⟩ := product_patch (P := ConeBound (look J a b) K p m)
    (Q := fun x y => proj J K p x = proj J K p y → proj J K p x ∈ weak J K p (ordinary J K p))
    y (h.patch nz g)
  refine ⟨V ∩ {x | front J K p x},inter_mem v
    (h.high.near tendsto_const_nhds tendsto_id).1,?_⟩
  intro L R mc sub
  refine cut_aux (T := weak J K p (ordinary J K p)) sp d n (a := a) (M := m) h ni nc mc
    (fun _ w => (view_ct (sub w).2).continuousWithinAt) ?_
  filter_upwards [k] with j mj i mi using mj i (sub mi).1

end
end Tame.Slice
end

/-! ## Intrexagon.LateRemoval -/
section

/-!
# All sufficiently late lower visits admit interleaved removal

If failures accumulate, select two of them with the earlier weak
comparison. The two half hulls either share an interior point or
exclude the earlier visit from the interior of the whole hull.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {P D B V : Set ℝ} {v : Z}

variable (h : PreparedPair J K p L l t r R f) (q : ShortOrdinary J K p L a l t r R)
  (o : Tail J K p l t x r)
include h q o

theorem PreparedPair.late :
    ∀ᶠ c in 𝓝 r, LowVisit J K p x c r → Late J K p L a l t x c r R f := by
  have n := (o.clear _ (right_mem_Icc.mpr o.bound.2.le)).1
  have s := h.read _ (.inr rfl) n
  have ma := q.frame.exterior (.inl ⟨q.la,q.al⟩)
  have m : a ∈ BelowLeft J K p L l r :=
    ⟨⟨q.la,q.al⟩,q.active.bond.same,q.active.bond.lt.le⟩
  filter_upwards [q.above_left n] with c y v
  have mc := q.frame.pieces.first ⟨q.lt.trans (o.bound.1.trans v.1.1),v.1.2⟩
  exact ⟨h.jointData (q.distinct_ordinary (.inr n)) (.inr rfl) n,q,o,v,y _ m,
    (s _ ma (.inr q.active.bond.same)).self_of_nhdsWithin ma,
    (s _ mc (.inr v.2.1)).self_of_nhdsWithin mc⟩

theorem PreparedPair.late_removal (no : ¬ Replaces J K p L l t x r R) :
    ∀ᶠ c in 𝓝 r, LowVisit J K p x c r → Removable f L l r R c := by
  by_contra bad
  let P (c : ℝ) := ¬ Removable f L l r R c ∧ Late J K p L a l t x c r R f
  have many : ∃ᶠ i in 𝓝 r, P i ∧ LowVisit J K p x i r ∧ Unspanned J K p l i r := by
    refine ((not_eventually.mp bad).and_eventually (h.late q o)).mono ?_
    intro i m
    obtain ⟨v,g⟩ := not_imp.mp m.1
    have k := m.2 v
    exact ⟨⟨g,k⟩,v,Classical.byContradiction fun y => g (k.spanned y)⟩
  obtain ⟨i,⟨fi,ki⟩,_,_,later⟩ := o.two_visits q no many
  obtain ⟨c,⟨fc,kc⟩,_,_,prior,b,y,guard⟩ := later.exists
  have test := prior.weak
  obtain ⟨D,d,check⟩ := Slice.cut h.survey.split
    h.dust.sparse test.1 test.2 (o.clear i (Ioo_subset_Icc_self ki.low.1)).1
    (fun n => fi (ki.corner n)) (fun n => fc (kc.corner n))
  obtain ⟨V,v,g⟩ := kc.window
  obtain ⟨A,B,m,s,_,miss⟩ := guard.shorten prior q.frame.left.le (V ∩ D) (inter_mem v d)
  by_cases z : (interior (body J K p A c) ∩ interior (body J K p c B)).Nonempty
  · exact fc (kc.overlap guard m (fun _ n => ⟨(s n).1.1,(s n).2⟩) g z)
  have a0 := check _ _ m (fun _ n => (s n).1.2) miss
    (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp z))
  exact fc (kc.by_prior prior m (fun _ n => (s n).1.1) g (a0.filter_mono nhdsWithin_le_nhds))

end
end Tame.Level
end

/-! ## Intrexagon.ShortSearch -/
section

/-!
# Exhausting upper conflicts while the right cut stays put

All finite stages preserve the germ of the cut.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {W V : Set ℝ} {F : Set Strip} {ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z}

theorem JointData.exhaust_upper (h : JointData J K p L l t r R r f)
    (q : ShortOrdinary J K p L a l t r R)
    (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f r).2) :
    ∃ M, Exhausted f (Icc L R) (Ioo l r) (wings L l r R) r F
        (highErrors f (Ioo l r) (wings L l r R) (f r).2 (f r).1) M ∧
      Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F (f r).2 M ∧
      ∀ i ∈ conflicts (M ∘ f) (Ioo l r) (wings L l r R),
        (M (f i)).2 = (f r).2 → (M (f i)).1 < (f r).1 := by
  obtain ⟨M,e,b⟩ := h.exhaust cf fr (h.short_available q)
  refine ⟨M,e,b,?_⟩
  rintro i ⟨mi,j,mj,lt,s⟩ u
  have vi := h.frame.pieces.first mi
  have vj := h.frame.pieces.last mj
  simp only [Function.comp_apply,e.height] at lt s ⊢
  obtain ⟨i0,out⟩ := e.fiber i vi u
  have j0 := (e.fiber j vj (s.symm.trans u)).1
  have ne : (f i).1 ≠ (f r).1 := fun l0 => mi.2.ne (h.frame.inj vi h.joint.mem (Prod.ext l0 i0))
  exact ne.lt_or_gt.resolve_right fun y => out ⟨⟨mi,j,mj,lt,i0.trans j0.symm⟩,i0,y⟩

end
end Tame.Level
end

/-! ## Intrexagon.LateSearch -/
section

/-! # A strict height gap after removing the late returns -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D V : Set ℝ} {F : Set Strip} {M : Strip ≃ₜ Strip} {u v : Z}

/-- A gap on the old, remote arc leaves only two tests near the cut.
The upper visits conflict with the guard and the lower ones are late. -/
theorem PreparedPair.last_zone (h : PreparedPair J K p L l t r R f)
    (n : ordinate J K p r ≠ 0) (e : LastVisits J K p L l t r R) :
    ∃ z < (f r).1, Clearable f L l r R r {i ∈ Ioo l r | z ≤ (f i).1} := by
  obtain ⟨a,q⟩ := e.short
  obtain ⟨x,o,no⟩ := e.last
  obtain ⟨w,mw,y⟩ := e.guard
  have d := h.jointData (q.distinct_ordinary (.inr n)) (.inr rfl) n
  have vr : r ∈ visits f (Icc L R) (f r).2 := ⟨d.joint.mem,rfl⟩
  have m0 := h.frame.pieces.last (.inl mw)
  have v := (h.read _ (.inr rfl) n w m0 (.inr y.1.same)).self_of_nhdsWithin m0
  have l0 : (f w).1 < (f r).1 := by rw [v,d.original.here vr]; exact y.1.lt
  have e0 : (f w).2 = (f r).2 := by rw [v,d.original.here vr]; exact y.1.same
  obtain ⟨b,b',⟨br,rb⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.late_removal q o no)
  let k := max x b
  have kr : k < r := max_lt o.bound.2 br
  obtain ⟨z,w',p,gap⟩ := h.frame.right_gap isCompact_Icc
    (Icc_subset_Icc h.frame.left.le (kr.trans h.frame.right).le)
    (fun m => kr.not_ge m.2)
  refine ⟨z,p.1,?_⟩
  rintro i ⟨mi,lo⟩ vi
  have ne : (f i).1 ≠ (f r).1 := fun a => mi.2.ne (h.frame.inj vi.1 vr.1 (Prod.ext a vi.2))
  rcases ne.lt_or_gt with lt|gt
  · have ki : k < i := lt_of_not_ge fun u =>
      gap i ⟨mi.1.le,u⟩ vi.2 ⟨lo,(lt.trans p.2).le⟩
    obtain ⟨xi,bi⟩ := max_lt_iff.mp ki
    rw [d.original.here vi,d.original.here vr] at lt
    exact s (show i ∈ Ioo b b' from ⟨bi,mi.2.trans rb⟩)
      ⟨⟨xi,mi.2⟩,d.read_hit vi,lt⟩
  exact d.short_available q i ⟨⟨mi,w,.inl mw,l0.trans gt,vi.2.trans e0.symm⟩,vi.2,gt⟩ vi

end
end Tame.Level
end

/-! ## Intrexagon.InnerClean -/
section

/-! # Clearing the punctured disk after the lower search -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a i j x y z L l r R : ℝ} {f g : ℝ → Strip} {I : Set ℝ}
  {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

def ceiling (u : Z) (δ a : ℝ) := wall u δ ∪ {x : Strip | a ≤ x.1}

structure InnerClean (g : ℝ → Strip) (L l r R z : ℝ) : Prop where
  frame : PairFrame g L l r R
  joint : SingleJoint g L l r R r
  high : z < (g r).1
  low : ∀ j ∈ Ioo l r, (g j).2 = (g r).2 → (g j).1 < z
  clear : ∀ᶠ v in 𝓝 (g r).2, v ∈ ErrorFootprint g (Ioo l r) (wings L l r R) → v = (g r).2

theorem PreparedPair.clean_inner (h : PreparedPair J K p L l t r R f) (n : ordinate J K p r ≠ 0)
    (e : LastVisits J K p L l t r R) (base : ∀ i ∈ Icc L R, (f i).1 < a) (pos : 0 < δ) :
    ∃ M z, Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
      (ceiling (f r).2 δ a) (f r).2 M ∧ M (f r) = f r ∧ InnerClean (M ∘ f) L l r R z := by
  obtain ⟨z,p,d⟩ := h.last_zone n e
  obtain ⟨_,s⟩ := e.short
  have k := h.jointData (s.distinct_ordinary (.inr n)) (.inr rfl) n
  obtain ⟨M,x,same,only,out,clear⟩ := k.clear_joint d
    (isClosed_Ici (a := a)) (fun i m => (base i m).not_ge) pos
  refine ⟨M,z,x,same,h.frame.moved x.thin,only,?_,?_,?_⟩
  · rwa [Function.comp_apply,same]
  · intro i mi y
    simp only [Function.comp_apply,same] at y
    rw [Function.comp_apply,x.height]
    exact lt_of_not_ge fun l => out i (h.frame.pieces.first mi) y ⟨mi,l⟩
  simpa only [Function.comp_apply,same] using clear

end
end Tame.Level
end

/-! ## Intrexagon.UpperRestore -/
section

/-!
# Undoing only one side of a horizontal motion

On the empty height collar we can compress the unused half
of the motion by conjugating with a two-piece linear change of height.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p a b c d j k x y z w L l r : ℝ} {f g : ℝ → Strip} {F : Set Strip} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u : Z} {H : Set Z}

/-- Conjugating by a change of height keeps the chosen levels and fixes
those sent into the stationary part of the motion. -/
theorem Horizontal.compress {H : Strip ≃ₜ Strip} {keep clear : Set ℝ}
    (h : Horizontal F M) (fix : EqOn M id (wall u ε)) (k : PL.Rising H) (c : PL.Both H)
    (level : ∀ x y, x.1 = y.1 → (H x).1 = (H y).1)
    (hi : ∀ x, x.1 ∈ keep → H x = x) (lo : ∀ x, x.1 ∈ clear → H x ∈ F) :
    ∃ N, Horizontal (wall u ε) N ∧ (∀ x, x.1 ∈ clear → N x = x) ∧
      ∀ x, x.1 ∈ keep → N x = M x := by
  let N := (H.trans M).trans H.symm
  have make (x) (e : M (H x) = H x) : N x = x := by
    simp only [N,Homeomorph.trans_apply,e,Homeomorph.symm_apply_apply]
  refine ⟨N,⟨(c.made.trans h.approx).trans c.made.symm,?_,?_⟩,
    fun x n => make x (h.fixed (lo x n)),?_⟩
  · intro x
    have eq : (H (N x)).1 = (H x).1 := by
      simp only [N,Homeomorph.trans_apply,Homeomorph.apply_symm_apply,h.height]
    have d := eq.trans (level x (x.1,(N x).2) rfl)
    have h' : N x = (x.1,(N x).2) := H.injective (Prod.ext d (by rw [k.base,k.base]))
    exact (congrArg Prod.fst h' : (N x).1 = (x.1,(N x).2).1)
  · intro x m
    exact make x (fix (show H x ∈ wall u ε from fun y => m (by rwa [← k.base x])))
  intro x e
  simp only [N,Homeomorph.trans_apply,hi x e]
  exact H.symm_apply_eq.mpr (hi _ (by rw [h.height]; exact e)).symm

theorem Horizontal.upper (motion : Horizontal (fence u δ a) M)
    (fix : EqOn M id (wall u ε)) (p : z < w) :
    ∃ N, Horizontal (wall u ε) N ∧ (∀ x, x.1 ≤ z → N x = x) ∧ ∀ x, w ≤ x.1 → N x = M x := by
  obtain ⟨c,e,r⟩ := exists_gt (max 1 ((w-a)/(w-z))) |>.imp fun _ => max_lt_iff.mp
  have m : w-a < c * (w-z) := (div_lt_iff₀ (sub_pos.mpr p)).mp r
  obtain ⟨G,g,y,j⟩ := PL.Rising.fit c (w-c*w) (zero_lt_one.trans e) (0 : Z →L[ℝ] ℝ)
  have slope (x : Strip) : (G x).1 = w - c * (w - x.1) := by
    rw [j,zero_apply,add_zero,mul_sub,sub_sub_eq_add_sub,add_comm,sub_add_eq_add_sub]
  have idr : PL.Rising (Homeomorph.refl Strip) := ⟨fun _ => rfl,fun _ _ _ l => l⟩
  obtain ⟨H,h,b,_,f⟩ := idr.symm.join g.symm (PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).symm y.symm
  refine motion.compress (keep := Ici w) (clear := Iic z) fix h.symm b.symm ?_ ?_ ?_
  · intro x y n
    rw [f,f]
    change min x.1 (G x).1 = min y.1 (G y).1
    rw [slope,slope,n]
  · intro x n
    refine Prod.ext ?_ (h.symm.base x)
    rw [f]
    change min x.1 (G x).1 = x.1
    rw [slope]
    apply min_eq_left
    rw [le_sub_comm]
    simpa only [one_mul] using mul_le_mul_of_nonpos_right e.le (sub_nonpos.mpr n)
  intro x n
  right
  change (H.symm x).1 ≤ a
  rw [f]
  apply min_le_of_right_le
  change (G x).1 ≤ a
  rw [slope,sub_le_comm]
  exact m.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left n w) (zero_le_one.trans e.le))

theorem Horizontal.lower (motion : Horizontal (ceiling u δ a) M)
    (fix : EqOn M id (wall u ε)) (p : w < z) :
    ∃ N, Horizontal (wall u ε) N ∧ (∀ x, z ≤ x.1 → N x = x) ∧ ∀ x, x.1 ≤ w → N x = M x := by
  let J := (ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ Z)
  let S := J.toHomeomorph
  let back (D : Strip ≃ₜ Strip) := (S.trans D).trans S
  have twice (x) : S (S x) = x := Prod.ext (neg_neg x.1) rfl
  have reflect {D : Strip ≃ₜ Strip} {F : Set Strip} (h : Horizontal F D) :
      Horizontal (S ⁻¹' F) (back D) := by
    have a := (PL.linear J).made
    refine ⟨(a.trans h.approx).trans a,fun x => ?_,fun x hx => ?_⟩
    · exact (congrArg Neg.neg (h.height (S x))).trans (neg_neg x.1)
    exact (congrArg S (h.fixed hx)).trans (twice x)
  have r := reflect motion
  have upper : Horizontal (fence u δ (-a)) (back M) :=
    ⟨r.approx,r.height,r.fixed.mono (by
      rintro x (m|m)
      · exact Or.inl m
      exact Or.inr (show a ≤ -x.1 from le_neg.mp (show x.1 ≤ -a from m)))⟩
  obtain ⟨N,n,lo,hi⟩ := upper.upper (reflect (show Horizontal (wall u ε) M from
    ⟨motion.approx,motion.height,fix⟩)).fixed (neg_lt_neg p)
  refine ⟨back N,reflect n,fun x e => (congrArg S (lo (S x) (neg_le_neg e))).trans (twice x),?_⟩
  intro x e
  change S (N (S x)) = M x
  rw [hi _ (neg_le_neg e)]
  change S (S (M (S (S x)))) = _
  rw [twice,twice]

end
end Tame.Level
end

/-! ## Intrexagon.OuterTrace -/
section

/-! # A short exterior tip and a compact upper middle trace -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {P D : Set ℝ} {δ : ℝ} {u v : Z}

variable {w z₀ ρ : ℝ} {X : Set Z}

def aboveTrace (g : ℝ → Strip) (P : Set ℝ) (w : ℝ) :=
  Tip.shadow g {i ∈ P | w ≤ (g i).1}

theorem _root_.Tame.Clear.Clearance.avoids {X E T : Set Z} {u : Z} {G : Z ≃ₜ Z} {d : ℝ}
    (h : Clearance u X E T d G) (hit : u ∈ E) (v) (hv : v ∈ X) : G v ≠ u := by
  intro e
  have m : G v ∈ E := e.symm ▸ hit
  have vu := (h.stays v hv m).1.symm.trans e
  subst v
  exact h.cut m

/-- A single adverse visit witnesses that the cut is on the opposing
trace. Separating the traces moves the cut at the same time. -/
theorem PairFrame.clear_tip (h : PairFrame g L l r R) {x y : ℝ} {E : Set Z} {U : Set ℝ}
    (lt : x < y) (last : x = r ∨ y = r) (inside : Icc x y ⊆ Icc L R)
    (kd : IsCompact D) (inc : D ⊆ Icc L R)
    (core : ∀ᶠ v in 𝓝 (g r).2, v ∈ E → v ∈ Tip.shadow g D) (hit : (g r).2 ∈ E)
    (region : ∀ j ∈ D, ∀ᶠ s in 𝓝[Icc L R] j, s ∈ U)
    (good : ∀ᶠ i in 𝓝[Icc x y] r, ((g i).2 = (g r).2 → i = r) ∧
      ∀ j ∈ U, (g i).2 = (g j).2 → (g i).2 = (g r).2) :
    ∃ X, (∀ᶠ i in 𝓝[Icc x y] r, (g i).2 ∈ X) ∧ (g r).2 ∈ X ∧
      ∀ δ > 0, ∃ G, Clearance (g r).2 X E {(g r).2} δ G ∧ G (g r).2 ∉ ({(g r).2} : Set Z) := by
  have m : r ∈ Icc x y := last.elim (fun e => e ▸ left_mem_Icc.mpr lt.le)
    (fun e => e ▸ right_mem_Icc.mpr lt.le)
  obtain ⟨a,b,ab,sub,n,k⟩ := Tip.window lt m good
  have mr := mem_of_mem_nhdsWithin m n
  let X := Tip.shadow g (Icc a b)
  have mx : (g r).2 ∈ X := ⟨_,mr,rfl⟩
  have edge : a = r ∨ b = r := last.imp
    (fun e => le_antisymm mr.1 (e.symm.trans_le (sub (left_mem_Icc.mpr ab.le)).1))
    (fun e => le_antisymm ((sub (right_mem_Icc.mpr ab.le)).2.trans_eq e) mr.2)
  have sx : Tip.SoleTip X (g r).2 :=
    ⟨_,a,r,b,ab,edge,h.cont.snd.mono (sub.trans inside),rfl,rfl,fun _ q => (k _ q).1⟩
  refine ⟨X,?_,mx,fun δ pos => local_clearance core ?_ pos⟩
  · filter_upwards [n] with i mi using ⟨i,mi,rfl⟩
  intro γ d
  have near (i) (mi : i ∈ D) :
      ∀ᶠ j in 𝓝[Icc L R] i, (g j).2 ∈ X → (g j).2 = (g r).2 := by
    filter_upwards [region i mi] with j mj
    rintro ⟨s,q,e⟩
    exact e.symm.trans ((k s q).2 _ mj e)
  obtain ⟨G,u⟩ := straight_trace h.whole h.cont (h.thin _) kd inc sx mx near {(g r).2} d
  exact ⟨G,u,fun e => u.cut ((mem_singleton_iff.mp e).symm ▸ core.self_of_nhds hit)⟩

theorem OuterClean.tip (h : OuterClean g L l r R z₀) (bw : (g r).1 < w)
    (hit : (g r).2 ∈ aboveTrace g (Ioo l r) w) :
    ∃ X, (∀ᶠ i in 𝓝[Icc r R] r, (g i).2 ∈ X) ∧ (g r).2 ∈ X ∧
      ∀ δ > 0, ∃ G, Clearance (g r).2 X (aboveTrace g (Ioo l r) w) {(g r).2} δ G ∧
        G (g r).2 ∉ ({(g r).2} : Set Z) := by
  have sub : Icc r R ⊆ Icc L R := Icc_subset_Icc (h.frame.left.trans h.frame.gap).le le_rfl
  have c := h.frame.cont.mono sub
  have m := left_mem_Icc.mpr h.frame.right.le
  obtain ⟨a,p,y⟩ := exists_between (lt_min bw h.high)
  obtain ⟨aw,az⟩ := lt_min_iff.mp y
  obtain ⟨D,kd,s,t⟩ := h.frame.trace_core h.joint h.frame.pieces.first
    (fun _ m => middle_away (closure_minimal Ioo_subset_Icc_self isClosed_Icc m))
    (isClosed_Ici (a := w)) bw.not_ge
  have inc : D ⊆ Icc L R := fun _ e => h.frame.pieces.first (s e).1
  refine h.frame.clear_tip (U := {j ∈ Ioo l r | a < (g j).1}) h.frame.right (.inl rfl)
    sub kd inc t hit ?_ ?_
  · intro i mi
    exact (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (s mi).1))).and
      ((h.frame.cont.fst i (inc mi)).eventually (lt_mem_nhds (aw.trans_le (s mi).2)))
  filter_upwards [self_mem_nhdsWithin,(c.fst _ m).eventually (gt_mem_nhds p),
    (c.snd _ m).eventually h.clear] with i mi y clear
  rcases mi.1.eq_or_lt with e|e
  · subst i; exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  have q : i ∈ wings L l r R := .inr ⟨e,mi.2⟩
  exact ⟨fun eq => ((h.low i q eq).not_gt (y.trans az)).elim,
    fun j hj eq => clear ⟨j,⟨hj.1,i,q,y.trans hj.2,eq.symm⟩,eq.symm⟩⟩

end
end Tame.Level
end

/-! ## Intrexagon.OuterResult -/
section

/-! # One displacement for a tip on either side of the cut -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a b c d i j k x y z L l r R : ℝ} {g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip}
  {v : Z}

variable {γ ρ w : ℝ} {G : Z ≃ₜ Z} {X : Set Z}

section
variable (s : Align g (Icc L R) univ (Ioo z w) (wall (g r).2 δ) (g r).2 γ ρ G M)
include s

theorem _root_.Tame.Clear.Align.inside (m : (M (g i)).2 ∈ closedBall (g r).2 γ) :
    (g i).2 ∈ closedBall (g r).2 γ := by
  by_cases a : (g i).2 ∈ ball (g r).2 γ
  · exact ball_subset_closedBall a
  rwa [s.outside _ a] at m

theorem _root_.Tame.Clear.Align.acts (mi : i ∈ Icc L R) (b : (M (g i)).2 ∈ closedBall (g r).2 γ)
    (m : (g i).1 ∈ Ioo z w) : (M (g i)).2 = G (g i).2 :=
  (s.site _ mi (closedBall_subset_ball s.lt (s.inside b))
    (subset_closure m)).2.2.self_of_nhdsWithin mi

/-- The same shift clears both ends of its open height interval. -/
theorem _root_.Tame.Clear.Align.shifted (h : PairFrame g L l r R) (d : 0 < γ)
    (mark : (g r).1 ∈ Ioo z w) (miss : G (g r).2 ≠ (g r).2) :
    PairFrame (M ∘ g) L l r R ∧
    ((M (g r)).2 ∈ ball (g r).2 γ ∧ (M (g r)).2 ≠ (g r).2) ∧
    Tip.MissHeight (M ∘ g) (Icc L R) (g r).2 z ∧ Tip.MissHeight (M ∘ g) (Icc L R) (g r).2 w := by
  have c : (M (g r)).2 ∈ ball (g r).2 γ := s.stays.mpr (mem_ball_self d)
  have e := s.acts h.cuts.2 (ball_subset_closedBall c) mark
  have zw := mark.1.trans mark.2
  have free (i) (m : i ∈ Icc L R) (y : (M (g i)).2 = (g r).2)
      (a : (M (g i)).1 ∈ Icc z w) : (M (g i)).1 ∈ Ioo z w := by
    have b : (M (g i)).2 ∈ ball (g r).2 γ := y.symm ▸ mem_ball_self d
    rw [s.height] at a ⊢
    exact (s.site _ m (ball_subset_ball s.lt.le (s.stays.mp b))
      (by rw [closure_Ioo zw.ne]; exact a)).2.1
  refine ⟨h.moved ?_,⟨c,e.trans_ne miss⟩,?_,?_⟩
  · apply thin_of_changed ordConnected_Icc h.thin
    intro i mi ne
    exact ⟨_,((s.inspect h.cont mi).resolve_left (fun x => ne (x.at_point mi))).2.2⟩
  · intro i m y a
    exact a.symm.not_lt (free i m y (a.symm ▸ left_mem_Icc.mpr zw.le)).1
  intro i m y a
  exact a.not_lt (free i m y (a.symm ▸ right_mem_Icc.mpr zw.le)).2
end

def outerClosed (L l r R : ℝ) := Icc L l ∪ Icc r R

theorem wings_closed_in : wings L l r R ⊆ outerClosed L l r R :=
  union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self

-- In an adverse pair, one mark belongs to the side D being cleared.
-- If that mark is outside the moving height interval, both stay fixed.
-- Otherwise the opposite mark either follows the same injective map
-- or lies on the trace E against which the tip was cleared.
theorem PairFrame.shift_tip {D V : Set ℝ} {E : Set Z} (h : PairFrame g L l r R)
    (pos : 0 < δ) (mark : (g r).1 ∈ Ioo z w)
    (room : ∀ s ∈ visits g (Icc L R) (g r).2, (g s).1 ∈ closure (Ioo z w) → (g s).1 ∈ Ioo z w)
    (clean : ∀ᶠ v in 𝓝 (g r).2, v ∈ ErrorFootprint g (Ioo l r) (wings L l r R) → v = (g r).2)
    (kd : IsCompact D) (sub : D ⊆ Icc L R) (op : IsOpen V) (away : Disjoint V (Ioo z w))
    (side : ∀ i ∈ D, i ≠ r → (g i).2 = (g r).2 → (g i).1 ∈ V)
    (tip : ∀ᶠ i in 𝓝[D] r, (g i).2 ∈ X)
    (hit : (g r).2 ∈ E)
    (plan : ∀ d > 0, ∃ G, Clearance (g r).2 X E {(g r).2} d G ∧ G (g r).2 ∉ ({(g r).2} : Set Z))
    (pairs : let test (i j : ℝ) := i ∈ D ∧ ((g i).1 ∈ V → (g j).1 ∈ V) ∧
        ((g i).1 ∈ Ioo z w → (g j).1 ∉ Ioo z w → (g j).2 ∈ E)
      ∀ i ∈ Ioo l r, ∀ j ∈ wings L l r R, (g j).1 < (g i).1 → test i j ∨ test j i) :
    ∃ γ M, Horizontal (wall (g r).2 δ) M ∧ PairFrame (M ∘ g) L l r R ∧
      EqOn M id (wall (g r).2 γ) ∧ ((M (g r)).2 ∈ ball (g r).2 γ ∧ (M (g r)).2 ≠ (g r).2) ∧
      (∀ v ∈ closedBall (g r).2 γ, v ∈ ErrorFootprint (M ∘ g) (Ioo l r) (wings L l r R) →
        v = (g r).2) ∧
      (∀ i ∈ D, (M (g i)).2 = (g r).2 → (M (g i)).1 ∈ V) ∧
      (∀ x : Strip, x.1 ∈ V → M x = x) ∧
      Tip.MissHeight (M ∘ g) (Icc L R) (g r).2 z ∧ Tip.MissHeight (M ∘ g) (Icc L R) (g r).2 w := by
  obtain ⟨a,pa,disk⟩ := tip_disk kd (h.cont.mono sub) op mark side tip
  obtain ⟨d,pd,ok⟩ := Metric.nhds_basis_closedBall.mem_iff.mp clean
  obtain ⟨γ,ρ,G,M,s,pg,ga,gd,push,miss⟩ := lift_tip h.cont room plan (wall_safe pos) pa pd
  obtain ⟨frame,move,lo,hi⟩ := s.shifted h pg mark miss
  have fixed (x : Strip) (v : x.1 ∈ V) := s.off x (fun y => disjoint_left.mp away v y)
  have in_disk (i) (m : i ∈ D) (b : (M (g i)).2 ∈ closedBall (g r).2 γ) :=
    disk i m (closedBall_subset_ball ga (s.inside b))
  refine ⟨γ,M,⟨s.approx,s.height,s.fixed⟩,frame,fun _ => s.outside _,move,?_,?_,fixed,lo,hi⟩
  · rintro _ m ⟨i,⟨mi,j,mj,lt,e⟩,rfl⟩
    simp only [Function.comp_apply,s.height] at lt e m ⊢
    have n : (M (g j)).2 ∈ closedBall (g r).2 γ := e ▸ m
    have old (eq : (g i).2 = (g j).2) : (g i).2 = (g r).2 :=
      ok (closedBall_subset_closedBall gd.le (s.inside m)) ⟨i,⟨mi,j,mj,lt,eq⟩,rfl⟩
    have same {i j : ℝ} (mi : i ∈ Icc L R) (mj : j ∈ Icc L R) (ne : i ≠ r)
        (m : (M (g i)).2 ∈ closedBall (g r).2 γ) (n : (M (g j)).2 ∈ closedBall (g r).2 γ)
        (e : (M (g i)).2 = (M (g j)).2)
        (old : (g i).2 = (g j).2 → (g i).2 = (g r).2)
        (t : i ∈ D ∧ ((g i).1 ∈ V → (g j).1 ∈ V) ∧
          ((g i).1 ∈ Ioo z w → (g j).1 ∉ Ioo z w → (g j).2 ∈ E)) :
        (M (g i)).2 = (g r).2 := by
      rcases in_disk i t.1 m with v|⟨a,x⟩
      · rw [fixed _ v,fixed _ (t.2.1 v)] at e
        rw [fixed _ v]
        exact old e
      have act := s.acts mi m a
      apply (disjoint_left.mp away (side _ t.1 ne (old ?_)) a).elim
      by_cases b : (g j).1 ∈ Ioo z w
      · exact G.injective (act.symm.trans (e.trans (s.acts mj n b)))
      rw [s.off _ b] at e
      have y := e.symm.trans act
      exact (push.stays _ x (y ▸ t.2.2 a b)).1.symm.trans y.symm
    rcases pairs i mi j mj lt with t|t
    · exact same (h.pieces.first mi) (h.pieces.last mj) mi.2.ne m n e old t
    exact e.trans (same (h.pieces.last mj) (h.pieces.first mi) (h.not_cut mj (.inr rfl)).symm
      n m e.symm (fun v => v.trans (old v.symm)) t)
  intro i mi eq
  rw [s.height]
  have b : (M (g i)).2 ∈ closedBall (g r).2 γ := eq.symm ▸ mem_closedBall_self pg.le
  rcases in_disk i mi b with v|⟨a,x⟩
  · exact v
  exact (push.avoids hit _ x ((s.acts (sub mi) b a).symm.trans eq)).elim

end
end Tame.Level
end

/-! ## Intrexagon.ShiftCollar -/
section

/-! # A free height collar at the old projection -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {B : Set ℝ} {δ ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

variable {w γ : ℝ}

/-- The compact curve misses the point at height w. One empty ball
gives a collar for either choice of the side on which to restore. -/
theorem shift_collar {D V : Set ℝ} (c : ContinuousOn g (Icc L R))
    (free : Tip.MissHeight g (Icc L R) u w) (ne : v ≠ u)
    (k : IsCompact D) (sub : D ⊆ Icc L R) (op : IsOpen V)
    (side : ∀ i ∈ D, (g i).2 = u → (g i).1 ∈ V) :
    ∃ ε > 0, ε < dist v u ∧
      (∀ i ∈ Icc L R, (g i).2 ∈ closedBall u ε → (g i).1 < w-ε ∨ w+ε < (g i).1) ∧
      ∀ i ∈ D, (g i).2 ∈ closedBall u ε → (g i).1 ∈ V := by
  obtain ⟨d,p,gap⟩ := free.room isCompact_Icc c
  obtain ⟨a,q,mem⟩ := Tip.localize (p := fun j => (g j).1 ∈ V) k (c.snd.mono sub)
    (fun i m e => (c.fst.mono sub i m).eventually (op.mem_nhds (side i m e)))
  obtain ⟨ε,pos,h⟩ := exists_between (lt_min (dist_pos.mpr ne) (lt_min p q))
  obtain ⟨ex,h'⟩ := lt_min_iff.mp h
  obtain ⟨x,y⟩ := lt_min_iff.mp h'
  refine ⟨ε,pos,ex,?_,fun _ m t => mem _ m (closedBall_subset_ball y t)⟩
  intro i m t
  have b := x.trans_le (gap i m ((mem_closedBall.mp t).trans_lt x))
  rcases lt_abs.mp b with l|l
  · left; linarith
  right; linarith

theorem rigid_clear (h : MiddleData J K p L l t r R f)
    (y : Horizontal (wall (f r).2 δ) M)
    (th : ∀ v, Thin (M ∘ f) (Icc L R) v)
    (k : RigidPairs f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) M)
    (m : ((M ∘ f) r).2 ∉ ErrorFootprint (M ∘ f) (Ioo l r) (wings L l r R)) :
    Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ M :=
  ⟨y.approx,y.height,y.fixed,th,k.framed y.height h.frame.pieces h.weak,m⟩

end
end Tame.Level
end

/-! ## Intrexagon.OuterRepair -/
section

/-! # Restoring a shifted cut on either side of a free collar -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {D B V : Set ℝ} {F : Set Strip} {δ ε : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

variable {w γ : ℝ} {A C : Strip ≃ₜ Strip}

theorem outside_shift (s : EqOn M id (wall u ε)) {x : Strip}
    (v : ε < dist (M x).2 u) : M x = x :=
  M.injective (s (show M x ∈ wall u ε from not_lt.mpr v.le))

/-- The restoration is the same above and below the collar. On the open
height interval U the correcting map is stationary. On V it restores the
finite motion. Both marks of a surviving adverse pair near the axis lie in V. -/
theorem finish_shift {U : Set ℝ} (h : MiddleData J K p L l t r R f)
    (q : Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F (f r).2 A)
    (sub : wall (f r).2 δ ⊆ F) (fix : A (f r) = f r)
    (hm : Horizontal (wall ((A ∘ f) r).2 δ) M) (frame : PairFrame (M ∘ A ∘ f) L l r R)
    (wm : EqOn M id (wall ((A ∘ f) r).2 γ))
    (move : (M ((A ∘ f) r)).2 ∈ ball ((A ∘ f) r).2 γ ∧ (M ((A ∘ f) r)).2 ≠ ((A ∘ f) r).2)
    (clean : ∀ v ∈ closedBall ((A ∘ f) r).2 γ,
      v ∈ ErrorFootprint (M ∘ A ∘ f) (Ioo l r) (wings L l r R) → v = ((A ∘ f) r).2)
    (pe : 0 < ε)
    (ex : ε < dist (M ((A ∘ f) r)).2 ((A ∘ f) r).2) (oV : IsOpen V)
    (empty : ∀ i ∈ Icc L R, (M (A (f i))).2 ∈ closedBall ((A ∘ f) r).2 ε →
      (M (A (f i))).1 ∈ U ∨ (M (A (f i))).1 ∈ V)
    (near : ∀ i j, adverse (M ∘ A ∘ f) (Ioo l r) (wings L l r R) i j →
      (M (A (f i))).2 ∈ closedBall ((A ∘ f) r).2 ε → (M (A (f j))).2 ∈ closedBall ((A ∘ f) r).2 ε →
      (M (A (f i))).1 ∈ V ∧ (M (A (f j))).1 ∈ V)
    (patch : ∀ {D}, Horizontal F D → EqOn D id (wall (f r).2 ε) →
      ∃ C, Horizontal (wall (f r).2 ε) C ∧ (∀ x, x.1 ∈ U → C x = x) ∧
        ∀ x, x.1 ∈ V → C (M x) = D x) :
    ∃ B, Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ B := by
  let u := (f r).2
  have eq : (A ∘ f) r = f r := fix
  rw [eq] at hm wm move clean ex empty near
  have eg := ex.trans (mem_ball.mp move.1)
  have ed : ε < δ := by
    apply ex.trans
    by_contra! bad
    have e : M (f r) = f r := M.injective (hm.fixed (show M (f r) ∈ wall u δ from not_lt.mpr bad))
    exact move.2 (congrArg Prod.snd e)
  obtain ⟨N,n,agr,tn,k⟩ := q.restore _ pe
  have d := q.toHorizontal.symm.trans n
  have wd : EqOn (A.symm.trans N) id (wall u ε) := by
    intro x m
    have l : A (A.symm x) ∈ wall u ε := by rwa [A.apply_symm_apply]
    exact (agr l).symm.trans (A.apply_symm_apply x)
  obtain ⟨C,j,lo,hi⟩ := patch d wd
  let B := A.trans M
  let H := B.trans C
  have ha : Horizontal (wall u δ) A := ⟨q.approx,q.height,q.fixed.mono sub⟩
  have hb := ha.trans hm
  have hc : Horizontal (wall u δ) C :=
    ⟨j.approx,j.height,fun _ m => j.fixed (fun p => m (ball_subset_ball ed.le p))⟩
  have hh : Horizontal (wall u δ) H := hb.trans hc
  have c := h.frame.cont
  have b := B.continuous.comp_continuousOn c
  have h0 := H.continuous.comp_continuousOn c
  have close (i) (m : i ∈ Icc L R) (p : (B (f i)).1 ∈ V) :
      H ∘ f =ᶠ[𝓝[Icc L R] i] N ∘ f := by
    filter_upwards [(b.fst i m).eventually (oV.mem_nhds p)] with y a
    change (M (A (f y))).1 ∈ V at a
    rw [hm.height] at a
    change C (M (A (f y))) = N (f y)
    rw [hi _ a,Homeomorph.trans_apply,A.symm_apply_apply]
  have out (x : Strip) (l : ε < dist (H x).2 u) : H x = B x := outside_shift j.fixed l
  have far (x : Strip) (l : γ < dist (H x).2 u) : H x = N x := by
    have e := out x (eg.trans l)
    have z : H x = A x := e.trans (outside_shift (x := A x) wm (by rwa [← show H x = M (A x) from e]))
    exact z.trans (agr (show A x ∈ wall u ε by rw [← z]; exact not_lt.mpr (eg.trans l).le))
  have away (i) (m : i ∈ Icc L R) (p : γ < dist (H (f i)).2 u) :
      H ∘ f =ᶠ[𝓝[Icc L R] i] N ∘ f := by
    filter_upwards [((h0.snd i m).tendsto.dist tendsto_const_nhds).eventually (lt_mem_nhds p)]
      with a d using far _ d
  have inside (x : Strip) (p : dist (H x).2 u ≤ ε) : (B x).2 ∈ closedBall u ε := by
    by_cases t : (B x).2 ∈ ball u ε
    · exact ball_subset_closedBall t
    have e : H x = B x := j.fixed t
    exact mem_closedBall.mpr (by rwa [← e])
  have th (v) : Thin (H ∘ f) (Icc L R) v := by
    apply (frame.thin v).preserve ordConnected_Icc
    intro i m right e ne
    have moved : H (f i) ≠ B (f i) := fun y => ne ((congrArg Prod.snd y).symm.trans e)
    have l := (empty i m (ball_subset_closedBall
      (show (B (f i)).2 ∈ ball u ε from by_contra fun z => moved (j.fixed z)))).resolve_left
      (fun y => moved (lo _ y))
    exact ((tn v).frequently_ne right |>.and_eventually
      ((close i m l).filter_mono (nhdsWithin_le_of_mem right))).mono fun _ z b =>
        z.1 ((congrArg Prod.snd z.2).symm.trans b)
  refine ⟨H,rigid_clear h hh th ?_ ?_⟩
  · intro i mi j mj t v
    have ord : adverse (M ∘ A ∘ f) (Ioo l r) (wings L l r R) i j := by
      refine ⟨t.1,t.2.1,?_⟩
      change (B (f i)).1 < (B (f j)).1
      rw [hb.height,hb.height]
      exact t.2.2
    have both : (H ∘ f =ᶠ[𝓝[Icc L R] i] N ∘ f) ∧ (H ∘ f =ᶠ[𝓝[Icc L R] j] N ∘ f) := by
      by_cases l : dist (H (f i)).2 u ≤ ε
      · obtain ⟨x,y⟩ := near i j ord (inside _ l) (inside _ (by rwa [← v]))
        exact ⟨close _ mi x,close _ mj y⟩
      have p := lt_of_not_ge l
      have ei := out (f i) p
      have ej := out (f j) (by rwa [← v])
      have far : γ < dist (H (f i)).2 u := by
        by_contra! z
        have b : (B (f i)).2 = (B (f j)).2 := by rwa [← ei,← ej]
        have k : (B (f i)).2 = u := clean _ (mem_closedBall.mpr (by rwa [← ei]))
          ⟨j,⟨ord.2.1,i,ord.1,ord.2.2,b.symm⟩,b.symm⟩
        exact (pe.trans p).ne' (by rw [ei,k,dist_self])
      exact ⟨away _ mi far,away _ mj (by rwa [← v])⟩
    obtain ⟨x,y⟩ := both
    have vi : H (f i) = N (f i) := x.self_of_nhdsWithin mi
    have vj : H (f j) = N (f j) := y.self_of_nhdsWithin mj
    obtain ⟨p,d⟩ := k _ mi _ mj t (by rwa [← vi,← vj])
    exact ⟨(x.and p).mono fun _ a => a.1.trans a.2,(y.and d).mono fun _ a => a.1.trans a.2⟩
  have center : H (f r) = M (f r) := by
    have m : B (f r) = M (f r) := congrArg M fix
    exact (show C (B (f r)) = B (f r) from
      j.fixed (show B (f r) ∈ wall u ε by rw [m]; exact not_lt.mpr ex.le)).trans m
  rintro ⟨i,⟨mi,j,mj,l,e⟩,v⟩
  have g : (H (f i)).2 = (M (f r)).2 := v.trans (congrArg Prod.snd center)
  have y : (H (f j)).2 = (M (f r)).2 := e.symm.trans g
  have ei := out (f i) (by rw [g]; exact ex)
  have ej := out (f j) (by rw [y]; exact ex)
  apply move.2
  apply clean _ (ball_subset_closedBall move.1)
  simp only [Function.comp_apply,ei,ej] at l e
  exact ⟨i,⟨mi,j,mj,l,e⟩,(congrArg Prod.snd ei).symm.trans g⟩

/-- When the marked projection is already clear no shift is needed. -/
theorem Restorable.repair (q : Restorable f (Icc L R)
    (adverse f (Ioo l r) (wings L l r R)) F (f r).2 A)
    (h : MiddleData J K p L l t r R f) (sub : wall (f r).2 δ ⊆ F) (fix : A (f r) = f r)
    (hit : ((A ∘ f) r).2 ∉ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)) :
    Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ A := by
  refine rigid_clear h ⟨q.approx,q.height,fun _ m => q.fixed (sub m)⟩
    q.thin ?_ hit
  intro j mj i mi a g
  refine q.rigid mj mi a g ?_ h.frame.cont
  intro y
  apply hit
  have l0 : ((A ∘ f) j).1 < ((A ∘ f) i).1 := by
    simp only [Function.comp_apply,q.height]
    exact a.2.2
  exact ⟨i,⟨a.2.1,j,a.1,l0,g.symm⟩,g.symm.trans (y.trans (congrArg Prod.snd fix).symm)⟩

theorem finish_outer_shift (h : MiddleData J K p L l t r R f)
    (q : Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
      (fence (f r).2 δ a) (f r).2 A)
    (fix : A (f r) = f r)
    (pos : 0 < δ) (s : OuterClean (A ∘ f) L l r R b)
    (err : ((A ∘ f) r).2 ∈ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)) :
    ∃ B, Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ B := by
  let g := A ∘ f
  obtain ⟨z,w,m,_,wl,k⟩ := s.frame.room (sub_one_lt _) s.high
  have hit : (g r).2 ∈ aboveTrace g (Ioo l r) w := by
    obtain ⟨i,⟨mi,j,mj,l0,e⟩,p⟩ := err
    exact ⟨i,⟨mi,((wl.trans (s.low j mj (e.symm.trans p))).trans l0).le⟩,p⟩
  obtain ⟨X,tip,_,plan⟩ := s.tip m.2 hit
  have start : Icc r R ∈ 𝓝[outerClosed L l r R] r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.frame.gap)]
      with i v y using v.resolve_left fun a => y.not_ge a.2
  obtain ⟨γ,M,hor,frame,off,move,clear,after,fixed,_,free⟩ :=
    s.frame.shift_tip (V := Ioi w) pos m k s.clear (isCompact_Icc.union isCompact_Icc)
      s.frame.exterior isOpen_Ioi (disjoint_left.mpr fun _ h a => a.2.not_gt h)
      (fun i v n e => wl.trans (s.low _ (wing_away v (fun t => n (s.joint.only i t e))) e))
      (tip.filter_mono (nhdsWithin_le_of_mem start)) hit plan (by
        dsimp only
        intro i mi j mj lt
        refine Or.inr ⟨wings_closed_in mj,fun u => lt_trans u lt,fun a v => ?_⟩
        exact ⟨i,⟨mi,le_of_not_gt (fun p => v ⟨a.1.trans lt,p⟩)⟩,rfl⟩)
  obtain ⟨ε,pe,ex,empty,outer⟩ := shift_collar frame.cont free move.2
    (isCompact_Icc.union isCompact_Icc) frame.exterior isOpen_Ioi after
  have zw := sub_lt_self w pe
  refine finish_shift (U:=Iio (w-ε)) (V:=Ioi w) h q (fun _ m => .inl m) fix
    hor frame off move clear pe ex isOpen_Ioi ?_ ?_ ?_
  · exact fun i m u => (empty i m u).imp_right ((lt_add_of_pos_right _ pe).trans ·)
  · intro i j v m _
    have b : w < _ := outer i (wings_closed_in v.1) m
    exact ⟨b,b.trans v.2.2⟩
  intro D d wd
  obtain ⟨C,j,lo,hi⟩ := d.upper wd zw
  exact ⟨C,j,fun x b => lo x (le_of_lt b),fun x b => by rw [fixed x b,hi x (le_of_lt b)]⟩

end
end Tame.Level
end

/-! ## Intrexagon.InnerTrace -/
section

/-! # Separating the short middle tip from the lower exterior trace -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p t a c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip} {Q D : Set ℝ} {δ : ℝ} {u v : Z}

variable {w z₀ : ℝ} {X : Set Z}

def lowTraceAt (g : ℝ → Strip) (Q : Set ℝ) (w : ℝ) :=
  Tip.shadow g {i ∈ Q | (g i).1 ≤ w}

theorem InnerClean.tip (h : InnerClean g L l r R z₀) (bw : w < (g r).1)
    (hit : (g r).2 ∈ lowTraceAt g (wings L l r R) w) :
    ∃ X, (∀ᶠ i in 𝓝[Icc l r] r, (g i).2 ∈ X) ∧ (g r).2 ∈ X ∧
      ∀ δ > 0, ∃ G, Clearance (g r).2 X (lowTraceAt g (wings L l r R) w) {(g r).2} δ G ∧
        G (g r).2 ∉ ({(g r).2} : Set Z) := by
  have c := h.frame.cont.mono h.frame.middle
  have m := right_mem_Icc.mpr h.frame.gap.le
  obtain ⟨a,y,p⟩ := exists_between (max_lt bw h.high)
  obtain ⟨aw,az⟩ := max_lt_iff.mp y
  obtain ⟨D,kd,s,t⟩ := h.frame.lower_core h.joint bw
  have inc : D ⊆ Icc L R := fun _ e => h.frame.pieces.last (s e).1
  refine h.frame.clear_tip (U := {j ∈ wings L l r R | (g j).1 < a}) h.frame.gap (.inr rfl)
    h.frame.middle kd inc t hit ?_ ?_
  · intro i mi
    exact (h.frame.in_wing (s mi).1).and
      ((h.frame.cont.fst i (inc mi)).eventually (gt_mem_nhds ((s mi).2.trans_lt aw)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h.frame.gap),
    (c.fst _ m).eventually (lt_mem_nhds p),(c.snd _ m).eventually h.clear] with i mi l0 y clear
  rcases mi.2.eq_or_lt with e|e
  · subst i; exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  have q : i ∈ Ioo l r := ⟨l0,e⟩
  exact ⟨fun eq => ((h.low i q eq).not_gt (az.trans y)).elim,
    fun j hj eq => clear ⟨i,⟨q,j,hj.1,hj.2.trans y,eq⟩,rfl⟩⟩

end
end Tame.Level
end

/-! ## Intrexagon.InnerRepair -/
section

/-! # Restoring all the lower comparisons across a free collar -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b d i j x z L l r R : ℝ} {f : ℝ → Strip} {D B V : Set ℝ}
  {δ ε : ℝ} {M : Strip ≃ₜ Strip} {v : Z}

variable {w γ : ℝ} {A C : Strip ≃ₜ Strip}

theorem finish_inner_shift (h : MiddleData J K p L l t r R f)
    (q : Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R))
      (ceiling (f r).2 δ a) (f r).2 A)
    (fix : A (f r) = f r)
    (pos : 0 < δ) (s : InnerClean (A ∘ f) L l r R b)
    (err : ((A ∘ f) r).2 ∈ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)) :
    ∃ B, Repair f (Icc L R) (Ioo l r) (wings L l r R) r δ B := by
  let g := A ∘ f
  obtain ⟨z,w,m,wl,_,k⟩ := s.frame.room s.high (lt_add_one _)
  have hit : (g r).2 ∈ lowTraceAt g (wings L l r R) z := by
    obtain ⟨i,⟨mi,j,mj,l0,e⟩,p⟩ := err
    exact ⟨j,⟨mj,(l0.trans ((s.low i mi p).trans wl)).le⟩,e.symm.trans p⟩
  obtain ⟨X,tip,_,plan⟩ := s.tip m.1 hit
  obtain ⟨γ,M,hor,frame,off,move,clear,after,fixed,free,_⟩ :=
    s.frame.shift_tip (V := Iio z) pos m k s.clear isCompact_Icc s.frame.middle
      isOpen_Iio (disjoint_left.mpr fun _ h a => a.1.not_gt h)
      (fun i v n e => (s.low _ (middle_away v (fun t => n (s.joint.only i t e))) e).trans wl)
      tip hit plan (by
        dsimp only
        intro i mi j mj lt
        refine Or.inl ⟨Ioo_subset_Icc_self mi,fun u => lt_trans lt u,fun a v => ?_⟩
        exact ⟨j,⟨mj,le_of_not_gt (fun p => v ⟨p,lt.trans a.2⟩)⟩,rfl⟩)
  obtain ⟨ε,pe,ex,empty,outer⟩ := shift_collar frame.cont free move.2
    isCompact_Icc frame.middle isOpen_Iio after
  have zw := lt_add_of_pos_right z pe
  refine finish_shift (U:=Ioi (z+ε)) (V:=Iio z) h q (fun _ m => .inl m) fix
    hor frame off move clear pe ex isOpen_Iio ?_ ?_ ?_
  · exact fun i m u => (empty i m u).symm.imp_right (·.trans (sub_lt_self _ pe))
  · intro i j v _ m
    have b : _ < z := outer j (Ioo_subset_Icc_self v.2.1) m
    exact ⟨v.2.2.trans b,b⟩
  intro D d wd
  obtain ⟨C,j,lo,hi⟩ := d.lower wd zw
  exact ⟨C,j,fun x b => lo x (le_of_lt b),fun x b => by rw [fixed x b,hi x (le_of_lt b)]⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryOuter -/
section

/-! # Weak lower exterior visits and a weak adjacent wing suffice -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a d i j k y z L l r R : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u v : Z}

theorem PreparedPair.right_outer (h : PreparedPair J K p L l t r R f)
    (d : proj J K p l ≠ proj J K p r) (n : ordinate J K p r ≠ 0)
    (e : OuterWeak J K p L l r R) : Repairable f L l r R r := by
  intro δ pos
  have v := h.jointData d (.inr rfl) n
  obtain ⟨i,m,y⟩ := isCompact_Icc.exists_isMinOn ⟨r,h.frame.cuts.2⟩ h.frame.cont.fst
  have base (j) (mj : j ∈ Icc L R) : (f i).1 - 1 < (f j).1 :=
    (sub_lt_self _ one_pos).trans_le (y mj)
  obtain ⟨A,z,q,fix,s⟩ := v.clean_outer e base pos
  by_cases hit : ((A ∘ f) r).2 ∈ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)
  · exact finish_outer_shift h.toMiddleData q fix pos s hit
  exact ⟨A,q.repair h.toMiddleData (fun _ m => .inl m) fix hit⟩

theorem PreparedPair.right_ordinary (h : PreparedPair J K p L l t r R f)
    (d : proj J K p l ≠ proj J K p r) (n : ordinate J K p r ≠ 0)
    (e : RightOrdinary J K p L l r R) : Repairable f L l r R r := by
  obtain ⟨p,m|m|m⟩ := e
  · exact h.repair_forward d n p m
  · exact h.right_weak d n m
  exact h.right_outer d n m

theorem PreparedPair.except_last (h : PreparedPair J K p L l t r R f)
    (e : OrdinaryEnds J K p L l t r R)
    (finish : ordinate J K p r ≠ 0 → LastVisits J K p L l t r R → Repairable f L l r R r) :
    OpenLow f L l r R := by
  have d : (f l).2 ≠ (f r).2 := by
    rw [h.cuts _ (.inl rfl),h.cuts _ (.inr rfl)]
    exact e.distinct
  apply h.frame.of_repairs d (h.repair_left e)
  by_cases n : ordinate J K p r = 0
  · exact h.repair_clear (h.signed (.inr rfl) n)
  exact (e.right n).elim (h.right_ordinary e.distinct n) (finish n)

end
end Tame.Level
end

/-! ## Intrexagon.FinishEnds -/
section

/-! # The last-visit repair and the ordinary end theorem -/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a i j k y z L l r R : ℝ} {f g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u : Z}

theorem PreparedPair.right_last (h : PreparedPair J K p L l t r R f)
    (n : ordinate J K p r ≠ 0)
    (e : LastVisits J K p L l t r R) : Repairable f L l r R r := by
  intro δ pos
  obtain ⟨i,m,y⟩ := isCompact_Icc.exists_isMaxOn ⟨r,h.frame.cuts.2⟩ h.frame.cont.fst
  have base (j) (mj : j ∈ Icc L R) : (f j).1 < (f i).1 + 1 :=
    (y mj).trans_lt (lt_add_one _)
  obtain ⟨A,z,q,fix,s⟩ := h.clean_inner n e base pos
  by_cases hit : ((A ∘ f) r).2 ∈ ErrorFootprint (A ∘ f) (Ioo l r) (wings L l r R)
  · exact finish_inner_shift h.toMiddleData q fix pos s hit
  exact ⟨A,q.repair h.toMiddleData (fun _ m => .inl m) fix hit⟩

theorem finish_ends : FinishEnds :=
  fun e h => h.except_last e h.right_last

end
end Tame.Level
end

end
