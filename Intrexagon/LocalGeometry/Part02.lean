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
public import Intrexagon.LocalGeometry.Part01

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.Crossing -/
section

/-!
# The two tests for interleaved rays in a planar viewing arc

The viewer is generic relative to a compact subset. The last mark is
allowed to move on the surrounding open interval. No connectedness of
the compact subset is assumed.
-/
namespace Tame.Support
open Placed Horizontal Filter Topology Set
noncomputable section

variable {K : Knot} {J : Camera} {I : Set ℝ} {i j k l p x : ℝ}

theorem Ordered.windows (o : Ordered i j k l p) (hp : I ∈ 𝓝 p) :
    ∃ A ∈ 𝓝 i, ∃ B ∈ 𝓝 j, ∃ E ∈ 𝓝 k, ∃ D ∈ 𝓝 l, ∃ U ∈ 𝓝 p, U ⊆ I ∧ Cyclic A B E D U := by
  obtain ⟨a,ia,aj⟩ := exists_between o.ij
  obtain ⟨b,jb,bk⟩ := exists_between o.jk
  obtain ⟨c,kc,cl⟩ := exists_between o.kl
  obtain ⟨d,ld,dp⟩ := exists_between o.lp
  obtain ⟨m,pm,mi⟩ := exists_between o.pi
  refine ⟨Ioo (m-1) a,Ioo_mem_nhds (by linarith only [mi]) ia,
    Ioo a b,Ioo_mem_nhds aj jb,Ioo b c,Ioo_mem_nhds bk kc,Ioo c d,Ioo_mem_nhds cl ld,
    Ioo d m ∩ I,inter_mem (Ioo_mem_nhds dp pm) hp,inter_subset_right,?_⟩
  rintro u ⟨mu,ua⟩ v ⟨av,vb⟩ w ⟨bw,wc⟩ z ⟨cz,zd⟩ q ⟨⟨dq,qm⟩,_⟩
  exact ⟨ua.trans av,vb.trans bw,wc.trans cz,zd.trans dq,
    qm.trans (by linarith only [mu])⟩

theorem Ready.first (h : Ready J K I p) (z : Linked J K i j k l p)
    (jx : j < x) (xk : x < k) (pos : 0 < signal J K p x)
    (av : Available₁ (signal J K p) i j k l) : Minor.HasCertificate K := by
  obtain ⟨A,a,B,b,E,c,D,d,U,u,sub,ord⟩ := z.toOrdered.windows
    h.room
  obtain ⟨J',eq,ok⟩ := h.arrange z a (inter_mem b (Iio_mem_nhds jx))
    (inter_mem c (Ioi_mem_nhds xk)) d u sub
  refine ok.first ?_ ?_ (by rwa [eq]) ?_
  · exact fun w aw y by' r er s ds q uq => ord w aw.2 y by'.2.1 r er.2.1 s ds.2 q uq
  · exact fun _ by' _ er => ⟨by'.2.2,er.2.2⟩
  · intro w aw y by' r er s ds
    rw [eq]
    exact ⟨av.1.imp ds.1.2.1 by'.1.2.2,av.2.imp aw.1.2.1 er.1.2.2⟩

theorem Ready.second (h : Ready J K I p) (z : Linked J K i j k l p)
    (ix : i < x) (xj : x < j) (pos : 0 < signal J K p x)
    (av : Available₂ (signal J K p) i j k l) : Minor.HasCertificate K := by
  obtain ⟨A,a,B,b,E,c,D,d,U,u,sub,ord⟩ := z.toOrdered.windows
    h.room
  obtain ⟨J',eq,ok⟩ := h.arrange z (inter_mem a (Iio_mem_nhds ix))
    (inter_mem b (Ioi_mem_nhds xj)) c d u sub
  refine ok.second ?_ ?_ (by rwa [eq]) ?_
  · exact fun w aw y by' r er s ds q uq => ord w aw.2.1 y by'.2.1 r er.2 s ds.2 q uq
  · exact fun _ aw _ by' => ⟨aw.2.2,by'.2.2⟩
  · intro w aw y by' r er s ds
    rw [eq]
    exact av.imp (fun q => ⟨ds.1.2.1 q.1,q.2.imp aw.1.2.1 er.1.2.2⟩)
      (fun q => ⟨by'.1.2.2 q.1,q.2.imp aw.1.2.2 er.1.2.1⟩)

def Tests (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ i j k l x : ℝ, Linked J K i j k l p → 0 < signal J K p x →
    ((j < x ∧ x < k ∧ Available₁ (signal J K p) i j k l) ∨
     (i < x ∧ x < j ∧ Available₂ (signal J K p) i j k l)) → Minor.HasCertificate K

end
end Tame.Support
end

/-! ## Intrexagon.Reverse -/
section

/-!
# Reversing the order of marks on a continuous knot
-/
namespace Tame
open Filter Topology Set Placed
noncomputable section

def Knot.back (K : Knot) : Knot where
  curve t := K.curve (-t)
  periodic t := by dsimp only; rw [neg_add,← sub_eq_add_neg,K.periodic.sub_eq]
  continuous := K.continuous.comp continuous_neg
  embedded := by
    rintro x ⟨hx,xl⟩ y ⟨hy,yl⟩ eq
    rcases lt_trichotomy x y with l|e|r
    · exact (Ray.knot_distinct K (neg_lt_neg l) (by linarith) eq.symm).elim
    · exact e
    · exact (Ray.knot_distinct K (neg_lt_neg r) (by linarith) eq).elim

variable {K : Knot} {C : Set ℝ}

theorem Minor.HasCertificate.back (h : Minor.HasCertificate K.back) : Minor.HasCertificate K := by
  obtain ⟨t,s,mem,hex⟩ := h
  apply Minor.of_cyclic K (fun i => -t i.rev)
  · exact fun _ _ lt => neg_lt_neg (s (Fin.rev_lt_rev.mpr lt))
  · change -(t 0) < -(t 5) + 1
    linarith only [(mem 0).1,(mem 5).2]
  have rev : ∀ i : Fin 6, i.rev = -(i+1) := by decide
  simpa only [Function.comp_def,Knot.back,rev] using hex.reverse.rotate 1

def revSet (C : Set ℝ) := (Homeomorph.neg ℝ) '' C

namespace Support

def backwards (t : ℝ) := -1 - t

theorem back_order : StrictAnti backwards := fun _ _ h => sub_lt_sub_left h _

theorem back_add_one (x : ℝ) : backwards x + 1 = -x := by
  rw [backwards,sub_add_eq_add_sub,neg_add_cancel,zero_sub]

theorem back_lt_neg {t p : ℝ} : backwards t < -p ↔ p < t+1 := by
  rw [backwards,sub_eq_add_neg,← neg_add,neg_lt_neg_iff,add_comm]

theorem neg_lt_back_add {p t : ℝ} : -p < backwards t + 1 ↔ t < p := by
  rw [back_add_one,neg_lt_neg_iff]

theorem back_span {a b : ℝ} : backwards a < backwards b + 1 ↔ b < a + 1 := by
  rw [back_add_one,back_lt_neg]

theorem back_cont : Continuous backwards := continuous_const.sub continuous_id

theorem back_ray (K : Knot) (p t : ℝ) : ray K.back (-p) (backwards t) = ray K p t := by
  simp [ray,Knot.back,backwards,K.periodic t]

theorem back_signal (J : Camera) (K : Knot) (p t : ℝ) :
    signal J K.back (-p) (backwards t) = signal J K p t := by
  simp [signal,back_ray]

variable {J : Camera} {p t x a i j k l : ℝ}

theorem back_on (h : AtPlane J K p t x a) : AtPlane J K.back (-p) (backwards t) x a :=
  ⟨h.height,by rw [back_ray]; exact h.denom,by rw [back_ray]; exact h.horiz,
    by rw [back_signal]; exact h.level⟩

theorem Ordered.reversed (o : Ordered a b c d p) :
    Ordered (backwards d) (backwards c) (backwards b) (backwards a) (-p) := by
  obtain ⟨ab,bc,cd,dp,pa⟩ := o
  exact ⟨back_order cd,back_order bc,back_order ab,back_lt_neg.mpr pa,neg_lt_back_add.mpr dp⟩

theorem Linked.back (z : Linked J K i j k l p) :
    Linked J K.back (backwards l) (backwards k) (backwards j) (backwards i) (-p) := by
  obtain ⟨o,x,y,a,b,c,d,ai,bj,ck,dl,ac,db⟩ := z
  exact ⟨o.reversed,y,x,d,c,b,a,back_on dl,back_on ck,back_on bj,back_on ai,db,ac⟩

theorem back_plus (h : Plus (signal J K p) t) :
    Plus (signal J K.back (-p)) (backwards t) := by
  apply (back_cont.tendsto t).frequently
  simpa [Plus,back_signal] using h

theorem back_minus (h : Minus (signal J K p) t) :
    Minus (signal J K.back (-p)) (backwards t) := by
  apply (back_cont.tendsto t).frequently
  simpa [Minus,back_signal] using h

end Support
end
end Tame
end

/-! ## Intrexagon.BothOrders -/
section

/-!
# Both orientations and both transverse signs

A third interval for the additional mark is obtained by reversing the
source order. Negating the transverse form supplies the tests for the
opposite side of the plane at the very same viewer.
-/
namespace Tame.Support
open Placed Filter Topology Set
noncomputable section

def Permitted (g : ℝ → ℝ) (i j k l x : ℝ) :=
  (j < x ∧ x < k ∧ Available₁ g i j k l) ∨
  (i < x ∧ x < j ∧ Available₂ g i j k l) ∨
  (k < x ∧ x < l ∧ Available₂ g l k j i)

def Success (g : ℝ → ℝ) (i j k l : ℝ) := ∃ x, 0 < g x ∧ Permitted g i j k l x

def Rules (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ i j k l, Linked J K i j k l p →
    Success (signal J K p) i j k l ∨ Success (-(signal J K p)) i j k l → Minor.HasCertificate K

def opposite (J : Camera) : Camera := ⟨J.L,J.X,-J.Y⟩

variable {J : Camera} {K : Knot} {p x i j k l : ℝ}

theorem opposite_signal (J : Camera) (K : Knot) (p : ℝ) :
    signal (opposite J) K p = -(signal J K p) := by
  funext u
  simp [signal,opposite]

theorem Faithful.opposite (f : Faithful J) : Faithful (Support.opposite J) :=
  fun u a b c => f u a b (by simpa [Support.opposite] using c)

theorem Linked.opposite (z : Linked J K i j k l p) : Linked (Support.opposite J) K i j k l p := by
  have rel {u a b} (h : AtPlane J K p u a b) : AtPlane (Support.opposite J) K p u a b :=
    ⟨h.height,h.denom,h.horiz,by rw [opposite_signal,Pi.neg_apply,h.level,neg_zero]⟩
  obtain ⟨o,x,y,a,b,c,d,h₁,h₂,h₃,h₄,ac,db⟩ := z
  exact ⟨o,x,y,a,b,c,d,rel h₁,rel h₂,rel h₃,rel h₄,ac,db⟩

theorem success_test (h : Tests J K p) (r : Tests J K.back (-p))
    (z : Linked J K i j k l p) (s : Success (signal J K p) i j k l) :
    Minor.HasCertificate K := by
  obtain ⟨x,pos,ok⟩ := s
  rcases ok with a | b | ⟨kx,xl,av⟩
  · exact h i j k l x z pos (Or.inl a)
  · exact h i j k l x z pos (Or.inr b)
  · apply Minor.HasCertificate.back
    apply r _ _ _ _ (backwards x) z.back (by rwa [back_signal])
    refine Or.inr ⟨back_order xl,back_order kx,?_⟩
    exact av.imp (fun q => ⟨back_plus q.1,q.2.imp back_plus back_minus⟩)
      (fun q => ⟨back_minus q.1,q.2.imp back_minus back_plus⟩)

end
end Tame.Support
end

/-! ## Intrexagon.Guard -/
section

/-!
# The sign rule when two pairs lie on one level

A positive initial sign occurs on every initial segment of the gap
which is not entirely on the level. No first return to the level or
first excursion of fixed sign is assumed.
-/
namespace Tame.Support
open Placed Filter Topology Set
noncomputable section

def Initial (g : ℝ → ℝ) (j l : ℝ) :=
  (∃ x ∈ Ioo j l, g x ≠ 0) ∧
  ∀ r ∈ Ioc j l, (∃ x ∈ Ioo j r, g x ≠ 0) → ∃ x ∈ Ioo j r, 0 < g x

def Far (g : ℝ → ℝ) (a c : ℝ) := Plus g a ∨ Minus g c
def Full (g : ℝ → ℝ) (a c : ℝ) := Far g a c ∧ Far (-g) a c

variable {J : Camera} {K : Knot} {g : ℝ → ℝ} {p i j k l : ℝ}

@[simp] theorem plus_neg (g : ℝ → ℝ) (i : ℝ) : Plus (-g) i ↔ Minus g i := by
  simp [Plus,Minus]
@[simp] theorem minus_neg (g : ℝ → ℝ) (i : ℝ) : Minus (-g) i ↔ Plus g i := by
  simp [Plus,Minus]

private theorem force_side (jk : j < k) (kl : k < l) (gk : g k = 0) (init : Initial g j l)
    (miss : ¬ ∃ x ∈ Ioo j k, 0 < g x) (mk : Minus g k) :
    Plus g k ∧ ∃ x ∈ Ioo k l, g x < 0 := by
  have flat (x) (hx : x ∈ Ioo j k) : g x = 0 := by
    by_contra ne
    exact miss (init.2 k ⟨jk,kl.le⟩ ⟨x,hx,ne⟩)
  have every (v) (kv : k < v) : ∃ x ∈ Ioo j v, g x < 0 := by
    obtain ⟨x,xm,neg⟩ := frequently_iff.mp mk (Ioo_mem_nhds jk kv)
    exact ⟨x,xm,neg⟩
  have near : ∀ v, k < v → v ≤ l → ∃ x ∈ Ioo j v, 0 < g x := by
    intro v kv vl
    obtain ⟨x,hx,nx⟩ := every v kv
    exact init.2 v ⟨jk.trans kv,vl⟩ ⟨x,hx,nx.ne⟩
  constructor
  · unfold Plus
    rw [frequently_iff]
    intro U hU
    obtain ⟨a,b,⟨ak,kb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨x,⟨jx,xb⟩,pos⟩ := near (min b l) (lt_min kb kl) (min_le_right _ _)
    have kx : k ≤ x := le_of_not_gt fun xk => miss ⟨x,⟨jx,xk⟩,pos⟩
    exact ⟨x,sub ⟨ak.trans_le kx,xb.trans_le (min_le_left _ _)⟩,pos⟩
  · obtain ⟨x,⟨jx,xl⟩,neg⟩ := every l kl
    have kx : k < x := by
      rcases lt_trichotomy k x with e|rfl|e
      · exact e
      · exact (neg.ne gk).elim
      · exact (neg.ne (flat x ⟨jx,e⟩)).elim
    exact ⟨x,⟨kx,xl⟩,neg⟩

theorem same_level (jk : j < k) (kl : k < l) (gk : g k = 0)
    (init : Initial g j l) (av : Available₁ g i j k l) :
    Success g i j k l ∨ Success (-g) i j k l := by
  by_cases mid : ∃ x ∈ Ioo j k, 0 < g x
  · obtain ⟨x,⟨jx,xk⟩,pos⟩ := mid
    exact Or.inl ⟨x,pos,Or.inl ⟨jx,xk,av⟩⟩
  rcases av.2 with pi | mk
  · obtain ⟨x,⟨jx,xl⟩,pos⟩ := init.2 l ⟨jk.trans kl,le_rfl⟩ init.1
    have kx : k < x := by
      rcases lt_trichotomy k x with e|rfl|e
      · exact e
      · exact (pos.ne' gk).elim
      · exact (mid ⟨x,⟨jx,e⟩,pos⟩).elim
    exact Or.inl ⟨x,pos,Or.inr (Or.inr ⟨kx,xl,Or.inl ⟨pi,av.1⟩⟩)⟩
  · obtain ⟨pk,x,⟨kx,xl⟩,neg⟩ := force_side jk kl gk init mid mk
    right
    refine ⟨x,by simpa using neg,Or.inr (Or.inr ⟨kx,xl,Or.inr ?_⟩)⟩
    simpa using And.intro pk av.1

theorem Rules.guard (h : Rules J K p) (z : Linked J K i j k l p)
    (init : Initial (signal J K p) j l)
    (near : Far (signal J K p) l j) (far : Far (signal J K p) i k) :
    Minor.HasCertificate K := by
  obtain ⟨_,_,_,_,_,_,_,_,on,_⟩ := z.two
  exact h i j k l z (same_level z.jk z.kl on.level init ⟨near,far⟩)

end
end Tame.Support
end

/-! ## Intrexagon.FullRules -/
section

/-!
# Two full pairs on the same level

An extra mark off the level may be anywhere in the open interval
between the extreme marks. In the absence of such a point, the two
extreme marks have both signs and are endpoints of a flat interval.
-/
namespace Tame.Support
open Placed Set Filter Topology
noncomputable section

variable {g : ℝ → ℝ} {i j k l p x : ℝ} {J : Camera} {K : Knot}

theorem Full.neg (h : Full g i k) : Full (-g) i k := ⟨h.2,by simpa using h.1⟩

theorem outer (h : Far g l j) (f : Full g i k) : Available₂ g i j k l := by
  rcases h with p|m
  · exact Or.inl ⟨p,f.1⟩
  · exact Or.inr ⟨m,by simpa [Far] using f.2⟩

theorem after (gk : g k = 0) (h : Far g i k) (f : Full g l j)
    (jx : j < x) (xl : x < l) (pos : 0 < g x) : Success g i j k l := by
  refine ⟨x,pos,?_⟩
  rcases lt_trichotomy x k with q|rfl|q
  · exact Or.inl ⟨jx,q,f.1,h⟩
  · exact (pos.ne' gk).elim
  · exact Or.inr (Or.inr ⟨q,xl,outer h f⟩)

theorem extra (gj : g j = 0) (gk : g k = 0) (h : Full g i k) (f : Full g l j)
    (ix : i < x) (xl : x < l) (pos : 0 < g x) : Success g i j k l := by
  rcases lt_trichotomy x j with q|rfl|q
  · exact ⟨x,pos,Or.inr (Or.inl ⟨ix,q,outer f.1 h⟩)⟩
  · exact (pos.ne' gj).elim
  · exact after gk h.1 f q xl pos

def End (g : ℝ → ℝ) (i : ℝ) :=
  Plus g i ∧ Minus g i ∧
  ((∃ r > i, ∀ u ∈ Icc i r, g u = 0) ∨ (∃ r < i, ∀ u ∈ Icc r i, g u = 0))

private theorem full_end (f : Full g i k) (flat : ∀ u ∈ Icc j l, g u = 0)
    (jk : j < k) (kl : k < l) : Plus g i ∧ Minus g i := by
  have eq : ∀ᶠ u in 𝓝 k, g u = 0 :=
    (eventually_mem_set.mpr (Icc_mem_nhds jk kl)).mono flat
  have e : Minus g i ∨ Plus g k := by simpa [Far] using f.2
  exact ⟨f.1.resolve_right (fun m => (m.and_eventually eq).exists.elim
    (fun _ z => z.1.ne z.2)),e.resolve_right (fun p => (p.and_eventually eq).exists.elim
    (fun _ z => z.1.ne' z.2))⟩

theorem ends (o : Ordered i j k l p) (h : Full g i k) (f : Full g l j)
    (flat : ∀ u ∈ Icc i l, g u = 0) : End g i ∧ End g l := by
  have a := full_end h flat (o.ij.trans o.jk) o.kl
  have b := full_end f flat o.ij (o.jk.trans o.kl)
  have il := o.ij.trans (o.jk.trans o.kl)
  exact ⟨⟨a.1,a.2,Or.inl ⟨_,il,flat⟩⟩,⟨b.1,b.2,Or.inr ⟨_,il,flat⟩⟩⟩

theorem Rules.flat (r : Rules J K p) (z : Linked J K i j k l p)
    (h : Full (signal J K p) i k) (f : Full (signal J K p) l j)
    (no : ¬ Minor.HasCertificate K) : ∀ u ∈ Icc i l, signal J K p u = 0 := by
  obtain ⟨_,_,_,_,_,_,a,b,c,d,_,_⟩ := z.two
  rintro x ⟨ix,xl⟩
  rcases ix.eq_or_lt with rfl|ix
  · exact a.level
  rcases xl.eq_or_lt with rfl|xl
  · exact d.level
  by_contra ne
  apply no
  apply r i j k l z
  rcases lt_or_gt_of_ne ne with neg|pos
  · right
    exact extra (by simp [b.level]) (by simp [c.level]) h.neg f.neg ix xl (by simpa using neg)
  · exact Or.inl (extra b.level c.level h f ix xl pos)

end
end Tame.Support
end

/-! ## Intrexagon.Listed -/
section

/-!
# Countable fixed ends for the common support-line test

Each nondegenerate zero interval has an interior rational. A point of
departure into either sign cannot be interior to any such interval.
-/
namespace Tame.Support
open Placed Horizontal Set Filter Topology
noncomputable section

def listed (g : ℝ → ℝ) := {i | (∃ᶠ u in 𝓝 i, g u ≠ 0) ∧
  ((∃ r > i, ∀ u ∈ Icc i r, g u = 0) ∨ (∃ r < i, ∀ u ∈ Icc r i, g u = 0))}

def extended (g : ℝ → ℝ) := family g ∪ (fun i => {i}) '' listed g

variable {g : ℝ → ℝ} {i j k r s p x a : ℝ} {J : Camera} {K : Knot} {V : Set ℝ}

theorem End.list (h : End g i) : i ∈ listed g :=
  ⟨h.1.mono (fun _ v => v.ne'),h.2.2⟩

private theorem outside (h : ∃ᶠ u in 𝓝 j, g u ≠ 0)
    (eq : ∀ u ∈ Icc i k, g u = 0) (ij : i < j) (jk : j < k) : False := by
  obtain ⟨u,hu,ne⟩ := frequently_iff.mp h (Icc_mem_nhds ij jk)
  exact ne (eq u hu)

theorem listed_countable (g : ℝ → ℝ) : (listed g).Countable := by
  let A (q : ℚ) := {i : ℝ | (∃ᶠ u in 𝓝 i, g u ≠ 0) ∧ i < q ∧ ∀ u ∈ Icc i (q:ℝ), g u = 0}
  let B (q : ℚ) := {i : ℝ | (∃ᶠ u in 𝓝 i, g u ≠ 0) ∧ (q:ℝ) < i ∧ ∀ u ∈ Icc (q:ℝ) i, g u = 0}
  have a (q : ℚ) : (A q).Subsingleton := by
    rintro i ⟨di,hi,ei⟩ j ⟨dj,hj,ej⟩
    exact le_antisymm (le_of_not_gt fun ji => outside di ej ji hi)
      (le_of_not_gt fun ij => outside dj ei ij hj)
  have b (q : ℚ) : (B q).Subsingleton := by
    rintro i ⟨di,hi,ei⟩ j ⟨dj,hj,ej⟩
    exact le_antisymm (le_of_not_gt fun ji => outside dj ei hj ji)
      (le_of_not_gt fun ij => outside di ej hi ij)
  have ct : ((⋃ q, A q) ∪ (⋃ q, B q)).Countable :=
    (countable_iUnion fun q => (a q).countable).union (countable_iUnion fun q => (b q).countable)
  apply ct.mono
  rintro i ⟨di,⟨j,ij,h⟩|⟨j,ji,h⟩⟩
  · obtain ⟨q,iq,qj⟩ := exists_rat_btwn ij
    exact Or.inl (mem_iUnion.mpr ⟨q,di,iq,fun u m => h u ⟨m.1,m.2.trans qj.le⟩⟩)
  · obtain ⟨q,jq,qi⟩ := exists_rat_btwn ji
    exact Or.inr (mem_iUnion.mpr ⟨q,di,qi,fun u m => h u ⟨jq.le.trans m.1,m.2⟩⟩)

theorem pinned (h : AtPlane J K p i x a) (li : i ∈ listed (signal J K p)) :
    Mark J K p (extended (signal J K p)) {i} i x a := by
  refine ⟨h,mem_singleton _,?_,{i},Or.inr ⟨i,li,rfl⟩,Eventually.of_forall fun _ => Iff.rfl⟩
  rintro u (rfl : u = i)
  exact h.level

theorem localized (h : AtPlane J K p i x a) (v : V ∈ 𝓝 i) :
    Mark J K p (extended (signal J K p)) (keep (signal J K p) i ∩ V) i x a := by
  obtain ⟨o,m,f,R,u,e⟩ := mark_near h v
  exact ⟨o,m,f,R,Or.inl u,e⟩

theorem pinned_fixed (h : AtPlane J K p i x a) (s r : ℝ) :
    ¬ Movable (sites (reframe J s r) K p {i}) (change x s r,a) := by
  intro mv
  obtain ⟨y,⟨v,(rfl : v = i),e⟩,lt⟩ := mv.1.exists
  have f := reframed h s r
  have ht : y.2 = a := mul_right_cancel₀ (positive f).ne' (e.denom.trans f.denom.symm)
  have eq := e.horiz
  rw [ht,f.horiz] at eq
  exact lt.ne eq.symm

end
end Tame.Support
end

/-! ## Intrexagon.LevelEnds -/
section

/-!
# The countable list on a distinguished plane

An endpoint may be isolated in the whole level or just among the marks
admitting both signs. In the latter case a non-endpoint admits other
two-sign marks arbitrarily near it on either side.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def ends (S : Set ℝ) : Set ℝ :=
  {x | x ∈ S ∧ ((∃ u < x, ∀ y ∈ Ioo u x, y ∉ S) ∨ (∃ v > x, ∀ y ∈ Ioo x v, y ∉ S))}

theorem ends_countable (S : Set ℝ) : (ends S).Countable := by
  let L (u : ℚ) := {x ∈ S | u < x ∧ ∀ y ∈ Ioo (u:ℝ) x, y ∉ S}
  let R (v : ℚ) := {x ∈ S | x < v ∧ ∀ y ∈ Ioo x (v:ℝ), y ∉ S}
  have l (u) : (L u).Subsingleton := by
    rintro x ⟨a,b,c⟩ y ⟨d,e,f⟩
    exact le_antisymm (le_of_not_gt fun h => c _ ⟨e,h⟩ d)
      (le_of_not_gt fun h => f _ ⟨b,h⟩ a)
  have r (v) : (R v).Subsingleton := by
    rintro x ⟨a,b,c⟩ y ⟨d,e,f⟩
    exact le_antisymm (le_of_not_gt fun h => f _ ⟨h,b⟩ a)
      (le_of_not_gt fun h => c _ ⟨h,e⟩ d)
  have ct : ((⋃ u, L u) ∪ ⋃ v, R v).Countable :=
    (countable_iUnion fun u => (l u).countable).union (countable_iUnion fun v => (r v).countable)
  apply ct.mono
  rintro x ⟨a,⟨u,b,c⟩|⟨v,b,c⟩⟩
  · obtain ⟨q,uq,qx⟩ := exists_rat_btwn b
    exact Or.inl (mem_iUnion.mpr ⟨q,a,qx,fun y h => c y ⟨uq.trans h.1,h.2⟩⟩)
  · obtain ⟨q,xq,qv⟩ := exists_rat_btwn b
    exact Or.inr (mem_iUnion.mpr ⟨q,a,xq,fun y h => c y ⟨h.1,h.2.trans qv⟩⟩)

def bothSet (g : ℝ → ℝ) := {u | g u = 0 ∧ Plus g u ∧ Minus g u}
def pins (g : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  insert t (ends {u | g u = 0} ∪ ends (bothSet g) ∪ listed g)

def catalog (g : ℝ → ℝ) (t : ℝ) : Set (Set ℝ) :=
  family g ∪ (fun i => {i}) '' pins g t

theorem catalog_countable (g : ℝ → ℝ) (t : ℝ) : (catalog g t).Countable :=
  (family_countable g).union (((((ends_countable _).union (ends_countable _)).union
    (listed_countable g)).insert t).image _)

variable {g : ℝ → ℝ} {i a b t : ℝ}

theorem center (g : ℝ → ℝ) (t : ℝ) : t ∈ pins g t := mem_insert _ _

theorem pin_left (gi : g i = 0) (l : a < i) (off : ∀ u ∈ Ioo a i, g u ≠ 0) :
    i ∈ pins g t :=
  Or.inr (Or.inl (Or.inl ⟨gi,Or.inl ⟨a,l,off⟩⟩))

theorem pin_right (gi : g i = 0) (r : i < b) (off : ∀ u ∈ Ioo i b, g u ≠ 0) :
    i ∈ pins g t :=
  Or.inr (Or.inl (Or.inl ⟨gi,Or.inr ⟨b,r,off⟩⟩))

theorem unpinned {S : Set ℝ} (m : i ∈ S) (h : i ∉ ends S) :
    (∀ a < i, ∃ x ∈ Ioo a i, x ∈ S) ∧ (∀ b > i, ∃ x ∈ Ioo i b, x ∈ S) := by
  constructor
  · intro a ai
    by_contra! no
    exact h ⟨m,Or.inl ⟨a,ai,no⟩⟩
  · intro b ib
    by_contra! no
    exact h ⟨m,Or.inr ⟨b,ib,no⟩⟩

theorem edge_right (cg : Continuous g) (ab : a < b) (pa : 0 < g a) (gb : g b = 0) :
    ∃ i ∈ Ioc a b, g i = 0 ∧ i ∈ pins g t ∧ Plus g i := by
  obtain ⟨i,⟨⟨ai,ib⟩,gi⟩,first⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq cg (continuous_const (y := (0:ℝ))))).exists_isLeast
      (show (Icc a b ∩ {x | g x = 0}).Nonempty from ⟨b,⟨ab.le,le_rfl⟩,gb⟩)
  have l : a < i := ai.lt_of_ne (by rintro rfl; exact pa.ne' gi)
  have pos (u) (hu : u ∈ Ioo a i) : 0 < g u := by
    by_contra! n
    obtain ⟨v,⟨av,vu⟩,gv⟩ := intermediate_value_Icc' hu.1.le cg.continuousOn
      (show (0:ℝ) ∈ Icc (g u) (g a) from ⟨n,pa.le⟩)
    exact (vu.trans_lt hu.2).not_ge (first ⟨⟨av,vu.trans (hu.2.le.trans ib)⟩,gv⟩)
  refine ⟨i,⟨l,ib⟩,gi,pin_left gi l (fun u hu => (pos u hu).ne'),?_⟩
  apply frequently_iff.mpr
  intro S m
  obtain ⟨x,y,⟨xi,iy⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨u,h,k⟩ := exists_between (max_lt xi l)
  exact ⟨u,sub ⟨(le_max_left _ _).trans_lt h,k.trans iy⟩,pos u ⟨(le_max_right _ _).trans_lt h,k⟩⟩

theorem edge_left (cg : Continuous g) (ab : a < b) (ga : g a = 0) (pb : 0 < g b) :
    ∃ i ∈ Ico a b, g i = 0 ∧ i ∈ pins g t ∧ Plus g i := by
  obtain ⟨i,⟨⟨ai,ib⟩,gi⟩,last⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq cg (continuous_const (y := (0:ℝ))))).exists_isGreatest
      (show (Icc a b ∩ {x | g x = 0}).Nonempty from ⟨a,⟨le_rfl,ab.le⟩,ga⟩)
  have r : i < b := ib.lt_of_ne (by rintro rfl; exact pb.ne' gi)
  have pos (u) (hu : u ∈ Ioo i b) : 0 < g u := by
    by_contra! n
    obtain ⟨v,⟨uv,vb⟩,gv⟩ := intermediate_value_Icc hu.2.le cg.continuousOn
      (show (0:ℝ) ∈ Icc (g u) (g b) from ⟨n,pb.le⟩)
    exact (hu.1.trans_le uv).not_ge (last ⟨⟨(ai.trans hu.1.le).trans uv,vb⟩,gv⟩)
  refine ⟨i,⟨ai,r⟩,gi,pin_right gi r (fun u hu => (pos u hu).ne'),?_⟩
  apply frequently_iff.mpr
  intro S m
  obtain ⟨x,y,⟨xi,iy⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨u,h,k⟩ := exists_between (lt_min iy r)
  exact ⟨u,sub ⟨xi.trans h,k.trans_le (min_le_left _ _)⟩,pos u ⟨h,k.trans_le (min_le_right _ _)⟩⟩

end
end Tame.Level
end

/-! ## Intrexagon.OnLevel -/
section

/-!
# Two different horizontal scales on a level

The marks may range over a totally disconnected set. First choose w,
and only then a positive displacement v smaller than w/(n+1).
The time and height errors need merely tend to zero.
-/
namespace Tame.Level
open Filter Topology Set Metric Placed Horizontal
noncomputable section

def Moves (J : Camera) (K : Knot) (p t x z s : ℝ) :=
  ∀ ε > 0, ∃ v u y, 0 < v ∧ v < ε ∧ dist u t < ε ∧ dist y z < ε ∧
    AtPlane J K p u (x+s*v) y

def Free (J : Camera) (K : Knot) (p t x z : ℝ) :=
  ∀ S ∈ 𝓝 t, Movable (sites J K p S) (x,z)

variable {J : Camera} {K : Knot} {p t x z s q r y : ℝ}

theorem Free.both (h : Free J K p t x z) :
    Moves J K p t x z (-1) ∧ Moves J K p t x z 1 := by
  constructor <;> intro ε pos
  · obtain ⟨b,nb,⟨u,hu,atB⟩,lt⟩ := frequently_iff.mp
      (h _ (ball_mem_nhds t pos)).1 (ball_mem_nhds (x,z) pos)
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at nb
    refine ⟨x-b.1,u,b.2,sub_pos.mpr lt,?_,hu,nb.2,?_⟩
    · simpa only [dist_comm b.1 x,Real.dist_eq,abs_of_pos (sub_pos.mpr lt)] using nb.1
    · rw [show x+ -1*(x-b.1) = b.1 by ring]
      exact atB
  · obtain ⟨b,nb,⟨u,hu,atB⟩,lt⟩ := frequently_iff.mp
      (h _ (ball_mem_nhds t pos)).2 (ball_mem_nhds (x,z) pos)
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at nb
    refine ⟨b.1-x,u,b.2,sub_pos.mpr lt,?_,hu,nb.2,?_⟩
    · simpa only [Real.dist_eq,abs_of_pos (sub_pos.mpr lt)] using nb.1
    · rw [show x+1*(b.1-x) = b.1 by ring]
      exact atB

structure Motion (J : Camera) (K : Knot) (p t x z s : ℝ) (v : ℕ → ℝ) where
  u : ℕ → ℝ
  h : ℕ → ℝ
  time : Tendsto u atTop (𝓝 t)
  height : Tendsto h atTop (𝓝 z)
  mark : ∀ n, AtPlane J K p (u n) (x+s*v n) (h n)

def Small (v : ℕ → ℝ) := Tendsto v atTop (𝓝 0) ∧ ∀ n, 0 < v n

theorem Moves.choose (m : Moves J K p t x z s) (w : ℕ → ℝ) (pw : ∀ n, 0 < w n) :
    ∃ v, Small v ∧ Nonempty (Motion J K p t x z s (fun n => v n * w n)) := by
  choose u j b pu lu tj zb e using fun n => m (min (scale n) (scale n*w n))
    (lt_min (scale_pos n) (mul_pos (scale_pos n) (pw n)))
  let v n := u n / w n
  have pos n : 0 < v n := div_pos (pu n) (pw n)
  refine ⟨v,⟨scale_tendsto (fun n => ?_),pos⟩,⟨j,b,scale_tendsto (fun n => (lt_min_iff.mp (tj n)).1),
    scale_tendsto (fun n => (lt_min_iff.mp (zb n)).1),?_⟩⟩
  · rw [Real.dist_eq,sub_zero,abs_of_pos (pos n)]
    exact (div_lt_iff₀ (pw n)).mpr (lt_min_iff.mp (lu n)).2
  · intro n
    dsimp only [v]
    rw [div_mul_cancel₀ _ (pw n).ne']
    exact e n

theorem Moves.single (m : Moves J K p t x z s) :
    ∃ w, Small w ∧ Nonempty (Motion J K p t x z s w) := by
  simpa only [mul_one] using m.choose (fun _ => 1) (fun _ => one_pos)

theorem Moves.pair (m : Moves J K p t x z s) (b : Moves J K p q x y r) :
    ∃ w v, Small w ∧ Small v ∧ Nonempty (Motion J K p t x z s w) ∧
      Nonempty (Motion J K p q x y r (fun n => v n*w n)) := by
  obtain ⟨w,sm,mm⟩ := m.single
  obtain ⟨v,sv,mb⟩ := b.choose w sm.2
  exact ⟨w,v,sm,sv,mm,mb⟩

end
end Tame.Level
end

/-! ## Intrexagon.LevelGeneric -/
section

/-!
# Generic supporting lines through a listed mark

The only condition on a viewing point in this file is avoidance of
the countable common supporting lines from the ordinary planar test.
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

def NoTies (J : Camera) (K : Knot) (p t : ℝ) :=
  Clean (J.X ∘ K.curve) (J.L ∘ K.curve) (catalog (signal J K p) t) p

variable {J : Camera} {K : Knot} {i j p t x z y s : ℝ} {S : Set ℝ}

theorem pins_neg (g : ℝ → ℝ) (t : ℝ) : pins (-g) t = pins g t := by
  have e : bothSet (-g) = bothSet g := by
    ext i
    simp [bothSet,and_comm]
  have h : listed (-g) = listed g := by ext i; simp [listed]
  simp [pins,e,h]

theorem catalog_neg (g : ℝ → ℝ) (t : ℝ) : catalog (-g) t = catalog g t := by
  have eq : keep (-g) = keep g := by
    funext u
    ext i
    simp [keep,and_comm]
  simp [catalog,family,eq,pins_neg]

theorem flip_mark (m : AtPlane J K p i x z) : AtPlane (opposite J) K p i x z :=
  ⟨m.height,m.denom,m.horiz,by rw [opposite_signal,Pi.neg_apply,m.level,neg_zero]⟩

theorem NoTies.flip (h : NoTies J K p t) : NoTies (opposite J) K p t := by
  unfold NoTies
  rw [opposite_signal,catalog_neg]
  exact h

theorem pinpoint (m : AtPlane J K p i x z) (h : i ∈ pins (signal J K p) t) :
    Mark J K p (catalog (signal J K p) t) {i} i x z := by
  refine ⟨m,mem_singleton _,?_,{i},Or.inr ⟨i,h,rfl⟩,Eventually.of_forall fun _ => Iff.rfl⟩
  rintro u (rfl : u = i)
  exact m.level

theorem near_mark (m : AtPlane J K p i x z) (h : S ∈ 𝓝 i) :
    Mark J K p (catalog (signal J K p) t) (keep (signal J K p) i ∩ S) i x z := by
  obtain ⟨o,v,f,R,u,e⟩ := mark_near m h
  exact ⟨o,v,f,R,Or.inl u,e⟩

theorem NoTies.distinct (h : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y)
    (pin : i ∈ pins (signal J K p) t) : j ∉ pins (signal J K p) t := by
  intro same
  exact pinned_fixed n 1 x ((Clean.movable h (pinpoint m pin) (pinpoint n same) ne one_ne_zero x).resolve_left
    (pinned_fixed m _ _))

private theorem larger {W : Set ℝ} (sub : W ⊆ S) {b : Pt}
    (m : Movable (sites J K p W) b) : Movable (sites J K p S) b := by
  have inc : sites J K p W ⊆ sites J K p S := by
    rintro a ⟨i,w,o⟩
    exact ⟨i,sub w,o⟩
  exact ⟨m.1.mono (fun _ q => ⟨inc q.1,q.2⟩),m.2.mono (fun _ q => ⟨inc q.1,q.2⟩)⟩

theorem NoTies.free (h : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y)
    (pin : i ∈ pins (signal J K p) t) (ns : s ≠ 0) :
    Free (reframe J s x) K p j (change x s x) y :=
  fun W w => larger inter_subset_right ((Clean.movable h (pinpoint m pin) (near_mark n w)
    ne ns x).resolve_left (pinned_fixed m _ _))

/-- Use the switch as horizontal origin and the other listed mark as unit.
The two marks on the switch line can still move in either direction. -/
theorem NoTies.unit_frame {q d X u e : ℝ} (r : NoTies J K p t)
    (mb : AtPlane J K p i x z) (mq : AtPlane J K p q X u)
    (mh : AtPlane J K p j x y) (md : AtPlane J K p d x e)
    (pin : i ∈ pins (signal J K p) t) (ne : X ≠ x) (hy : z ≠ y) (he : z ≠ e) :
    let s := (X-x)⁻¹
    let F := reframe J s x
    AtPlane F K p i 0 z ∧ AtPlane F K p q 1 u ∧
    AtPlane F K p j 0 y ∧ AtPlane F K p d 0 e ∧ Free F K p j 0 y ∧ Free F K p d 0 e := by
  have h := sub_ne_zero.mpr ne
  have ns := inv_ne_zero h
  simp only [← show change x (X-x)⁻¹ x = 0 by simp [change],
    ← show change X (X-x)⁻¹ x = 1 by simp [change,h]]
  exact ⟨reframed mb _ _,reframed mq _ _,reframed mh _ _,reframed md _ _,
    r.free mb mh hy pin ns,r.free mb md he pin ns⟩

theorem NoTies.one (h : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y) (ns : s ≠ 0) :
    Free (reframe J s x) K p i (change x s x) z ∨
    Free (reframe J s x) K p j (change x s x) y := by
  by_contra! bad
  unfold Free at bad
  push Not at bad
  obtain ⟨⟨U,u,nu⟩,⟨V,v,nv⟩⟩ := bad
  rcases Clean.movable h (near_mark m u) (near_mark n v) ne ns x with l | r
  · exact nu (larger inter_subset_right l)
  exact nv (larger inter_subset_right r)

end
end Tame.Level
end

/-! ## Intrexagon.Twice -/
section

/-!
# Two ordered displacements at a single parameter

The scale sequence is shared with any other marks. We pass to a
subsequence, so neither monotonicity nor a quantitative modulus of
continuity is needed.
-/
namespace Tame.Placed
open Set Filter Topology Metric
noncomputable section

def Brackets (g : ℝ → ℝ) (S : Set ℝ) :=
  (∃ i ∈ S, g i < 0) ∧ (∃ j ∈ S, 0 < g j)

def Oscillates (g : ℝ → ℝ) (t : ℝ) :=
  (∀ r < t, Brackets g (Ioo r t)) ∨ (∀ r > t, Brackets g (Ioo t r))

def Twice (g : ℝ → ℝ) (t v w : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ u y : ℝ,
    dist u t < ε ∧ dist y t < ε ∧ u < y ∧ g u = scale k * v ∧ g y = scale k * w

variable {g : ℝ → ℝ} {t r s v w a b c : ℝ}

theorem Brackets.values (h : Brackets g (Ioo r s)) (cg : Continuous g) (v : ℝ) :
    ∀ᶠ k in atTop, ∃ u ∈ Ioo r s, g u = scale k * v := by
  obtain ⟨⟨i,ir,gi⟩,⟨j,jr,gj⟩⟩ := h
  have ht : Tendsto (fun k => scale k * v) atTop (𝓝 0) := by
    simpa only [zero_mul] using scale_small.mul_const v
  filter_upwards [ht.eventually (Icc_mem_nhds gi gj)] with k hk
  exact isPreconnected_Ioo.intermediate_value ir jr cg.continuousOn hk

theorem Oscillates.windows (h : Oscillates g t) {ε : ℝ} (e : 0 < ε) :
    ∃ a b c : ℝ, t-ε ≤ a ∧ c ≤ t+ε ∧ Brackets g (Ioo a b) ∧ Brackets g (Ioo b c) := by
  rcases h with l|r
  · obtain ⟨⟨i,im,ni⟩,⟨j,jm,pj⟩⟩ := l (t-ε) (sub_lt_self _ e)
    obtain ⟨b,hb,bt⟩ := exists_between (max_lt im.2 jm.2)
    exact ⟨t-ε,b,t,le_rfl,(lt_add_of_pos_right _ e).le,
      ⟨⟨i,⟨im.1,(le_max_left _ _).trans_lt hb⟩,ni⟩,
       ⟨j,⟨jm.1,(le_max_right _ _).trans_lt hb⟩,pj⟩⟩,l b bt⟩
  · obtain ⟨⟨i,im,ni⟩,⟨j,jm,pj⟩⟩ := r (t+ε) (lt_add_of_pos_right _ e)
    obtain ⟨b,tb,bh⟩ := exists_between (lt_min im.1 jm.1)
    exact ⟨t,b,t+ε,(sub_lt_self _ e).le,le_rfl,r b tb,
      ⟨i,⟨bh.trans_le (min_le_left _ _),im.2⟩,ni⟩,
      ⟨j,⟨bh.trans_le (min_le_right _ _),jm.2⟩,pj⟩⟩

theorem Oscillates.twice (h : Oscillates g t) (cg : Continuous g) (v w : ℝ) : Twice g t v w := by
  intro ε e
  obtain ⟨a,b,c,ha,hc,l,r⟩ := h.windows e
  filter_upwards [l.values cg v,r.values cg w] with k hl hr
  obtain ⟨u,⟨au,ub⟩,gu⟩ := hl
  obtain ⟨y,⟨by',yc⟩,gy⟩ := hr
  have left := ha.trans_lt au
  have right := yc.trans_le hc
  have uy := ub.trans by'
  refine ⟨u,y,?_,?_,uy,gu,gy⟩
  · rw [← mem_ball,Real.ball_eq_Ioo]
    exact ⟨left,uy.trans right⟩
  · rw [← mem_ball,Real.ball_eq_Ioo]
    exact ⟨left.trans uy,right⟩

theorem left_oscillation (hr : t < r) (flat : ∀ i ∈ Icc t r, g i = 0)
    (pg : Plus g t) (ng : Minus g t) : Oscillates g t := by
  left
  intro a at'
  obtain ⟨i,⟨ai,ir⟩,ni⟩ := frequently_iff.mp ng (Ioo_mem_nhds at' hr)
  obtain ⟨j,⟨aj,jr⟩,pj⟩ := frequently_iff.mp pg (Ioo_mem_nhds at' hr)
  exact ⟨⟨i,⟨ai,lt_of_not_ge fun ti => ni.ne (flat i ⟨ti,ir.le⟩)⟩,ni⟩,
    ⟨j,⟨aj,lt_of_not_ge fun tj => pj.ne' (flat j ⟨tj,jr.le⟩)⟩,pj⟩⟩

theorem Twice.sequence (h : Twice g t v w) :
    ∃ (k : ℕ → ℕ) (u y : ℕ → ℝ), Tendsto k atTop atTop ∧ Tendsto u atTop (𝓝 t) ∧
    Tendsto y atTop (𝓝 t) ∧ ∀ i, u i < y i ∧ g (u i) = scale (k i) * v ∧
      g (y i) = scale (k i) * w := by
  have ex (i : ℕ) : ∃ k ≥ i, ∃ u y : ℝ, dist u t < scale i ∧ dist y t < scale i ∧
      u < y ∧ g u = scale k * v ∧ g y = scale k * w := by
    obtain ⟨k,ik,q⟩ := ((eventually_ge_atTop i).and (h _ (scale_pos i))).exists
    exact ⟨k,ik,q⟩
  choose k ik u y p using ex
  exact ⟨k,u,y,tendsto_atTop_mono ik tendsto_id,scale_tendsto (fun i => (p i).1),
    scale_tendsto (fun i => (p i).2.1),fun i => (p i).2.2⟩

theorem AtPlane.pair {J : Camera} {K : Knot} {p x z : ℝ} (h : AtPlane J K p t x z)
    (two : Twice (signal J K p) t (z⁻¹*v) (z⁻¹*w)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Pair K p (J.stretch ∘ k) t t (mark x z v) (mark x z w) := by
  obtain ⟨k,u,y,hk,hu,hy,e⟩ := two.sequence
  exact ⟨k,hk,⟨u,fun _ => z,hu,fun _ => h.height,
      h.limit (k := k) hu (Eventually.of_forall fun i => (e i).2.1)⟩,
    ⟨y,fun _ => z,hy,fun _ => h.height,
      h.limit (k := k) hy (Eventually.of_forall fun i => (e i).2.2)⟩,
    Eventually.of_forall fun i => (e i).1⟩

theorem continuous_signal (J : Camera) (K : Knot) (p : ℝ) : Continuous (signal J K p) :=
  J.Y.continuous.comp (K.continuous.sub continuous_const)

end
end Tame.Placed
end

/-! ## Intrexagon.SplitTrack -/
section

/-!
# Limit at a split parameter

The two signs can occur on opposite sides in time, or both signs can
oscillate on one side. In the latter case both orders are available.
-/
namespace Tame.Level
open Set Filter Topology Matrix Minor Placed
noncomputable section

def Switch (g : ℝ → ℝ) (t σ : ℝ) : Prop :=
  Oscillates g t ∨ ((∀ a < t, ∃ x ∈ Ioo a t, 0 < σ * g x) ∧
    (∀ b > t, ∃ x ∈ Ioo t b, σ * g x < 0))

variable {g : ℝ → ℝ} {t σ v w : ℝ}

theorem Switch.twice (h : Switch g t σ) (zero : g t = 0) (cg : Continuous g)
    (a : 0 < σ*v) (b : σ*w < 0) : Twice g t v w := by
  rcases h with o|⟨l,r⟩
  · exact o.twice cg v w
  intro ε pos
  have left := sub_lt_self t pos
  have right := lt_add_of_pos_right t pos
  obtain ⟨x,⟨lx,xt⟩,p⟩ := l _ left
  obtain ⟨y,⟨ty,ry⟩,n⟩ := r _ right
  filter_upwards [signed_hit isPreconnected_Ioc (right_mem_Ioc.mpr left) zero cg
    ⟨lx,xt.le⟩ p a scale_small scale_pos,
    signed_hit isPreconnected_Ico (left_mem_Ico.mpr right) zero cg ⟨ty.le,ry⟩
      (show 0 < -σ*g y by simpa using n) (show 0 < -σ*w by simpa using b)
      scale_small scale_pos] with k ⟨u,hu,ne,e⟩ ⟨q,hq,_,e'⟩
  refine ⟨u,q,?_,?_,(hu.2.lt_of_ne ne).trans_le hq.1,e,e'⟩
  · rw [← Metric.mem_ball,Real.ball_eq_Ioo]
    exact ⟨hu.1,hu.2.trans_lt right⟩
  · rw [← Metric.mem_ball,Real.ball_eq_Ioo]
    exact ⟨left.trans_le hq.1,hq.2⟩

/-- With transverse coordinate unchanged, use the same normalization
as for the four-point placement. -/
theorem shift_mark (b a x z y : ℝ) :
    baseline a b 0 0 (mark x z y) = mark x (z-interp x a b) y := by
  rw [baseline_mark,show interp x 0 0 = 0 by simp [interp],sub_zero]

def frameAt (J : Camera) (b a : ℝ) (k : ℕ → ℕ) (i : ℕ) : Hom :=
  (baseline a b 0 0).comp (J.stretch (k i))

namespace Track
variable {J : Camera} {K : Knot} {p x z b a dx dz : ℝ} {k : ℕ → ℕ}

def viewer (K : Knot) (p : ℝ) (J : Camera) (b a : ℝ) (k : ℕ → ℕ) :
    Track K p (frameAt J b a k) p eye :=
  origin K p (fun i => (congrArg (baseline a b 0 0) (J.view (k i))).trans (baseline_infty a b 0 0 1 0))

theorem relative (h : AtPlane J K p t x z) (can : Can (signal J K p) t v)
    (hk : Tendsto k atTop atTop) (ex : x = dx) (ez : z-interp dx a b = dz) :
    Nonempty (Track K p (frameAt J b a k) t (mark dx dz v)) := by
  obtain ⟨T⟩ := (h.reach can).reindex hk
  rw [← ez,← ex,← shift_mark]
  exact ⟨T.map (baseline a b 0 0)⟩

theorem double (h : AtPlane J K p t x z) (two : Switch (signal J K p) t σ)
    (av : 0 < σ*v) (bw : σ*w < 0) (ez : z-interp x a b = dz) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∃ A : Track K p (frameAt J b a k) t (mark x dz v),
      ∃ B : Track K p (frameAt J b a k) t (mark x dz w), A.Earlier B := by
  have av' : 0 < σ*(z⁻¹*v) := by
    rw [mul_left_comm]
    exact mul_pos (inv_pos.mpr h.height) av
  have bw' : σ*(z⁻¹*w) < 0 := by
    rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr h.height) bw
  obtain ⟨m,hm,A,B,ab⟩ := h.pair (two.twice h.level (continuous_signal J K p) av' bw')
  refine ⟨m,hm,?_⟩
  rw [← ez,← shift_mark,← shift_mark]
  exact ⟨A.map (baseline a b 0 0),B.map (baseline a b 0 0),ab⟩

end Track
end
end Tame.Level
end

/-! ## Intrexagon.ChordModel -/
section

/-!
# One chord crossing: a rescaled determinant calculation

Geometry in the transverse plane uses the product coordinates (x,y).
All rows are (1,x,height,y) as in Placed. Write A = C + ε U in the
projection. Of the nine minors needed, two must be divided by ε.
-/
namespace Tame.Chord
open Minor Placed Matrix Filter Topology
noncomputable section

abbrev Pt := ℝ × ℝ
def det (u v : Pt) := u.1*v.2-u.2*v.1
end
end Tame.Chord

namespace Tame.Graph
open Chord
noncomputable section

def form (a b : ℝ) : Pt →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

theorem form_apply (a b : ℝ) (u : Pt) : form a b u = a * u.1 + b * u.2 := rfl

end
end Tame.Graph

namespace Tame.Chord
open Minor Placed Matrix Filter Topology
noncomputable section

theorem det_turn (B X : Pt) : det B X = -det X B := by
  rw [det,det,neg_sub,mul_comm X.2,mul_comm X.1]

theorem det_form (P V : Pt) : det P V = Graph.form V.2 (-V.1) P := by
  rw [Graph.form_apply,neg_mul,← sub_eq_add_neg,mul_comm V.2,mul_comm V.1]
  rfl

theorem det_right_form (V P : Pt) : det V P = Graph.form (-V.2) V.1 P := by
  rw [Graph.form_apply,neg_mul,add_comm,← sub_eq_add_neg]
  rfl

theorem det_scale (B X : Pt) (u : ℝ) : det (u • B) X = u*det B X := by
  rw [det_form,det_form B,map_smul]
  rfl

theorem det_self (X : Pt) : det X X = 0 := by simp [det,mul_comm]

theorem det_mix {U X D : Pt} {a b : ℝ} (e : U = a • X + b • D) :
    -det U D = a * det D X ∧ det U X = b * det D X := by
  have pair (Y : Pt) : det U Y = a * det X Y + b * det D Y := by
    rw [e,det_form,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← det_form,← det_form]
  rw [pair D,pair X,det_self,det_self,mul_zero,mul_zero,zero_add,add_zero,det_turn X,mul_neg,neg_neg]
  exact ⟨rfl,rfl⟩

theorem det_sub_base (A B C D : Pt) :
    det (A-B) D = det (A-C) D - det (B-C) D := by
  rw [det_form,det_form,det_form,← map_sub,sub_sub_sub_cancel_right]

theorem det_sub_target (A B C D : Pt) :
    det D (A-B) = det D (A-C) - det D (B-C) := by
  rw [det_right_form,det_right_form,det_right_form,← map_sub,sub_sub_sub_cancel_right]

/-- Resolve a planar displacement into the two reference directions. -/
theorem expand_det (V Y W : Pt) : det Y W • V + det V Y • W = det V W • Y := by
  apply Prod.ext <;> simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem det_corner (A B C : Pt) : det (A-B) (C-B) = -det (A-C) (B-C) := by
  rw [det_turn,det_form,map_sub,neg_sub,← map_sub,← det_form,det_turn (B-C),
    det_sub_base A B C,det_self,sub_zero]

theorem det_cycle (A B C : Pt) : det (A-B) (C-B) = det (C-A) (B-A) := by
  rw [det_turn,det_corner,neg_neg]

def row (u : Pt) (a : ℝ) := mark u.1 a u.2

def f (B C D : Pt) := det (B-C) (D-C)
def s (X C D : Pt) := -det (X-C) (D-C)
def t (B X C : Pt) := det (B-C) (X-C)
def q (B X C D : Pt) := f B C D + s X C D - t B X C
def r (B X C D : Pt) (b x c d : ℝ) :=
  x*f B C D + b*s X C D - d*t B X C - c*q B X C D

structure Cross (B X C D : Pt) (b x c d : ℝ) : Prop where
  above : 0 < f B C D * r B X C D b x c d
  first : 0 < f B C D * s X C D
  second : 0 < f B C D * t B X C
  third : 0 < f B C D * q B X C D

def Inside (X C D U : Pt) :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ U = α • (X-C) + β • (D-C)

def model (B X C D U : Pt) (a b x c d ε : ℝ) : Rows :=
  ![row (C + ε • U) a,row B b,row X x,row C c,row D d,eye]

variable {B X C D U : Pt} {a b x c d ε : ℝ}

theorem q_area (B X C D : Pt) : q B X C D = det (B-X) (D-X) := by
  rw [q,f,s,t,det_sub_target D X C,det_sub_base B X C,det_sub_base B X C (X-C),
    det_self,sub_zero,sub_eq_add_neg (det (B-C) (D-C))]

/-- The projection of a finite triple is its signed area. -/
theorem tri_area (A B C : Pt) (a b c : ℝ) :
    planarMinor (row A a) (row B b) (row C c) = -det (A-B) (C-B) := by
  simp [planarMinor,row,mark,triple,Tame.Chord.det]
  ring

theorem eye_split (A B C : Pt) (a b c : ℝ) :
    volume (row A a) (row B b) (row C c) eye = det (A-B) (C-B) ∧
    volume (row A a) (row B b) eye (row C c) = -det (A-B) (C-B) := by
  have z (X Y : Row) : planarMinor X Y eye = 0 ∧ planarMinor X eye Y = 0 := by
    simp [planarMinor,eye,triple]
  simp [by_height,tri_area,z]
  simp [eye]

theorem volume_r (B X C D : Pt) (b x c d : ℝ) :
    volume (row B b) (row X x) (row C c) (row D d) = r B X C D b x c d := by
  rw [by_height,tri_area,tri_area,tri_area,tri_area,det_corner B X C,r,q_area,s,t,f]
  simp only [neg_neg,mul_neg,sub_neg_eq_add]
  rw [add_comm (-(_ * _)),← sub_eq_add_neg,sub_right_comm]
  rfl

/-- Four of the selected minors involve the moving vertex. The two
that vanish at the crossing give the two direction tests. -/
theorem expansion (B X C D U : Pt) (a b x c d ε : ℝ) :
    let l := -det U (D-C)
    let m := -det U (B-C)
    let n := det U (X-C)
    minors (model B X C D U a b x c d ε) =
      (f B C D,ε*l,
        (c-a)*f B C D + ε*((d-c)*m-(b-c)*l),
        s X C D,t B X C,q B X C D,r B X C D b x c d,ε*n,t B X C - ε*(n+m)) := by
  simp [minors,base,model,four,eye_split,volume_r]
  refine ⟨rfl,det_scale _ _ _,?_,rfl,?_,(q_area _ _ _ _).symm,?_,?_⟩
  · simp only [r,q,f,s,t,add_sub_cancel_left,det_scale]
    ring
  · rw [det_corner,neg_neg]; rfl
  · rw [det_corner,neg_neg,add_sub_cancel_left,det_scale]
  rw [det_corner,neg_neg,← q_area _ _ C, q,f,s,t,t,add_sub_cancel_left,det_scale,
    det_scale,det_turn (X-C)]
  ring

theorem Cross.swap (h : Cross B X C D b x c d) : Cross X B C D x b c d := by
  have g : f X C D = -s X C D := by simp [f,s]
  have p : s B C D = -f B C D := rfl
  have w : t X B C = -t B X C := det_turn _ _
  have u : q X B C D = -q B X C D := by unfold q; rw [g,p,w]; ring
  have v : r X B C D x b c d = -r B X C D b x c d := by
    unfold r; rw [g,p,w,u]; ring
  have pos {x : ℝ} (a : 0 < f B C D*x) : 0 < s X C D * x := by
    rcases mul_pos_iff.mp h.first with ⟨l,m⟩|⟨l,m⟩
    · exact mul_pos m (pos_of_mul_pos_right a l.le)
    exact mul_pos_of_neg_of_neg m (neg_of_mul_pos_right a l.le)
  constructor
  · rw [g,v,neg_mul_neg]; exact pos h.above
  · rw [g,p,neg_mul_neg,mul_comm]; exact h.first
  · rw [g,w,neg_mul_neg]; exact pos h.second
  · rw [g,u,neg_mul_neg]; exact pos h.third

end
end Tame.Chord

namespace Tame.Placed
open Minor Chord
noncomputable section

/-- With the viewer in either of the last two rows, only one area survives. -/
theorem eye_areas (x y z a b c u v w : ℝ) :
    volume (mark x a u) (mark y b v) (mark z c w) eye =
      (x-y)*(w-v) - (u-v)*(z-y) ∧
    volume (mark x a u) (mark y b v) eye (mark z c w) =
      -((x-y)*(w-v) - (u-v)*(z-y)) :=
  eye_split (x,u) (y,v) (z,w) a b c

/-- Expand in the four heights. Each coefficient is the signed area of the opposite triangle. -/
theorem four_marks (x y z t a b c d u v w s : ℝ) :
    volume (mark x a u) (mark y b v) (mark z c w) (mark t d s) =
      b*((x-z)*(s-w)-(u-w)*(t-z)) + a*(-((y-z)*(s-w)-(v-w)*(t-z))) -
        d*((x-z)*(v-w)-(u-w)*(y-z)) - c*((x-y)*(s-v)-(u-v)*(t-y)) := by
  have e := volume_r (x,u) (y,v) (z,w) (t,s) a b c d
  rw [r,q_area] at e
  exact e

end
end Tame.Placed
end

/-! ## Intrexagon.LevelHinge -/
section

/-!
# The hinge model in Section 7

The transverse displacements are chosen independently of both
moving heights. After factoring, only the inequalities with uncertain
signs need to be checked at the limit.
-/
namespace Tame.Level.Hinge
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (H D p w : ℝ) : Rows :=
  ![mark 0 0 (p*w),mark 0 0 (-2*w),mark 1 0 2,
    mark (-p*w) H 0,mark w (-D) 0,eye]

set_option maxHeartbeats 2000000 in
theorem tests {H D : ℝ} (high : 0 < H) (low : 0 < D)
    {z d p w : ℕ → ℝ} (cz : Tendsto z atTop (𝓝 H)) (cd : Tendsto d atTop (𝓝 D))
    (cp : Tendsto p atTop (𝓝 0)) (cw : Tendsto w atTop (𝓝 0))
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    ∀ᶠ i in atTop, Test (model (z i) (d i) (p i) (w i)) := by
  have good (H D p w : ℝ) (pos : 0 < p) (pw : 0 < w) (hh : 0 < H-D*p)
      (hd : 0 < D-w*H) (posD : 0 < D) (sm : 0 < 1-p*w) :
      Test (model H D p w) := by
    have eq : minors (model H D p w) =
        (2*w^2*(p+1),p*w^2*(p+1),w^2*(p+2)*(H-D*p),
          2*w*(p+1),2*w*(p+1+p*w),2*w^2,
          2*w*((D-w*H)+p*D*(1+w)),p*w*(1-p*w),w*(p+2)) := by
      simp [minors,base,model,four,eye_areas,four_marks]
      repeat' apply And.intro
      all_goals ring
    apply test_expansion 1 eq <;> rw [one_mul] <;> positivity
  filter_upwards [(cd.mul cp).eventually_lt cz (by simpa using high),
    (cw.mul cz).eventually_lt cd (by simpa using low),cd.eventually_const_lt low,
    (cp.mul cw).eventually_lt_const (show 0*0 < (1:ℝ) by norm_num)] with i b c d e
  exact good _ _ _ _ (hp i) (hw i) (sub_pos.mpr b) (sub_pos.mpr c) d (sub_pos.mpr e)

end
end Tame.Level.Hinge
end

/-! ## Intrexagon.LevelAfter -/
section

/-!
# The departure after a split model in Section 7

The transverse displacements are chosen independently of both
moving heights. After factoring, only the inequalities with uncertain
signs need to be checked at the limit.
-/
namespace Tame.Level.After
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (H D p w : ℝ) : Rows :=
  ![mark 0 0 (-2*p*w),mark 0 0 1,mark w H 0,mark (p*w) (-D) 0,
    eye,mark 1 0 1]

set_option maxHeartbeats 2000000 in
theorem tests {H D : ℝ} (high : 0 < H) (low : 0 < D)
    {z d p w : ℕ → ℝ} (cz : Tendsto z atTop (𝓝 H)) (cd : Tendsto d atTop (𝓝 D))
    (cp : Tendsto p atTop (𝓝 0)) (cw : Tendsto w atTop (𝓝 0))
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    ∀ᶠ i in atTop, Test (model (z i) (d i) (p i) (w i)) := by
  have good (H D p w : ℝ) (pos : 0 < p) (pw : 0 < w) (sm : 0 < 1-2*p*w)
      (hh : 0 < H) (lt : 0 < 1-p)
      (hd : 0 < D)
      (g : 0 < D-p*(2*D+H)) :
      Test (model H D p w) := by
    have eq : minors (model H D p w) =
        (1,p*w*(1-2*p*w),p*w*(1+2*p*w),
          w*(1-p),(D+H),1,w*(1-p),
          w*((D-p*(2*D+H))+2*p*w*(D+H*p)),(1+2*p*w)*H) := by
      simp [minors,base,model,four,eye_areas,four_marks]
      repeat' apply And.intro
      all_goals ring
    apply test_expansion 1 eq <;> rw [one_mul] <;> positivity
  have g := (cp.mul ((cd.const_mul 2).add cz)).eventually_lt cd (by simpa using low)
  filter_upwards [((cp.const_mul 2).mul cw).eventually_lt_const (show 2*0*0 < (1:ℝ) by norm_num),
    cz.eventually_const_lt high,cp.eventually_lt_const zero_lt_one,cd.eventually_const_lt low,g]
    with i m v l r s
  exact good _ _ _ _ (hp i) (hw i) (sub_pos.mpr m) v (sub_pos.mpr l) r (sub_pos.mpr s)

end
end Tame.Level.After
end

/-! ## Intrexagon.LevelBefore -/
section

/-!
# The departure before a split model in Section 7

The transverse displacements are chosen independently of both
moving heights. After factoring, only the inequalities with uncertain
signs need to be checked at the limit.
-/
namespace Tame.Level.Before
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (H D p w : ℝ) : Rows :=
  ![mark (-p*w) (-D) 0,mark 1 0 (-1),mark (-w) H 0,mark 0 0 1,
    mark 0 0 (-1),eye]

set_option maxHeartbeats 2000000 in
theorem tests {H D : ℝ} (high : 0 < H) (low : 0 < D)
    {z d p w : ℕ → ℝ} (cz : Tendsto z atTop (𝓝 H)) (cd : Tendsto d atTop (𝓝 D))
    (cp : Tendsto p atTop (𝓝 0)) (cw : Tendsto w atTop (𝓝 0))
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    ∀ᶠ i in atTop, Test (model (z i) (d i) (p i) (w i)) := by
  have good (H D p w : ℝ) (pos : 0 < p) (pw : 0 < w) (sm : 0 < 1-p)
      (hd : 0 < D) (hh : 0 < H) :
      Test (model H D p w) := by
    have eq : minors (model H D p w) =
        (-2,-(2*p*w),-(2*D),
          -(2*w),-(1+2*w),-1,-(2*H),-(w*(1-p)),-(w*(1-p))) := by
      simp [minors,base,model,four,eye_areas,four_marks]
      repeat' apply And.intro
      all_goals ring
    apply test_expansion (-1) eq <;> rw [neg_one_mul,neg_neg] <;> positivity
  filter_upwards [cp.eventually_lt_const zero_lt_one,cd.eventually_const_lt low,
    cz.eventually_const_lt high] with i l h e
  exact good _ _ _ _ (hp i) (hw i) (sub_pos.mpr l) h e

end
end Tame.Level.Before
end

/-! ## Intrexagon.LevelPeak -/
section

/-!
# The peak model in Section 7

The transverse displacements are chosen independently of both
moving heights. After factoring, only the inequalities with uncertain
signs need to be checked at the limit.
-/
namespace Tame.Level.Peak
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (H D p w : ℝ) : Rows :=
  ![mark (p*w) (-D) 0,mark 0 0 1,mark 0 0 (-1),mark 1 0 1,mark (-w) (-H) 0,eye]

set_option maxHeartbeats 2000000 in
theorem tests {H D : ℝ} (high : 0 < H) (low : H < D)
    {z d p w : ℕ → ℝ} (cz : Tendsto z atTop (𝓝 H)) (cd : Tendsto d atTop (𝓝 D))
    (cp : Tendsto p atTop (𝓝 0)) (cw : Tendsto w atTop (𝓝 0))
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    ∀ᶠ i in atTop, Test (model (z i) (d i) (p i) (w i)) := by
  have good (H D p w : ℝ) (pos : 0 < p) (pw : 0 < w) (sm : 0 < 1-2*p*w)
      (hd : 0 < D-H) (hh : 0 < H) :
      Test (model H D p w) := by
    have eq : minors (model H D p w) =
        (1,w*(p+1),D-H,1+2*w,
          2,2*w,2*H,1-2*p*w,2*p*w) := by
      simp [minors,base,model,four,eye_areas,four_marks,pw.ne']
      repeat' apply And.intro
      all_goals ring
    apply test_expansion 1 eq <;> rw [one_mul] <;> positivity
  filter_upwards [((cp.const_mul 2).mul cw).eventually_lt_const (show 2*0*0 < (1:ℝ) by norm_num),
    cz.eventually_lt cd low,cz.eventually_const_lt high] with i l h e
  exact good _ _ _ _ (hp i) (hw i) (sub_pos.mpr l) (sub_pos.mpr h) e

end
end Tame.Level.Peak
end

/-! ## Intrexagon.LevelSelection -/
section

/-!
# Selection of actual configurations without a determinant hypothesis

The moving sites range over arbitrary subsets of the level. The other
sites stay fixed until the final transverse rescaling at the switch. Both fixed marks lie at height zero after subtracting their affine line.
-/
namespace Tame.Level
open Filter Topology Minor Placed
noncomputable section

variable {J : Camera} {K : Knot} {p b h d q z u y e : ℝ}

/-- The line through the two fixed heights tends to the switch height. -/
private theorem line_at_switch (z u : ℝ) {x : ℕ → ℝ} {c : ℝ}
    (h : Tendsto x atTop (𝓝 c)) (e : c = 0) :
    Tendsto (fun i => interp (x i) u z) atTop (𝓝 z) := by
  subst c
  simpa [interp] using ((h.const_sub 1).mul_const z).add (h.mul_const u)

theorem Hinge.inscribed (b_q : b < q) (q_h : q < h) (h_d : h < d) (d_p : d < p) (p_b : p < b+1)
    (hb : AtPlane J K p b 0 z) (sw : Switch (signal J K p) b (1))
    (hq : AtPlane J K p q 1 u) (plus : Plus (signal J K p) q)
    (ht : Moves J K p h 0 y (-1)) (dl : Moves J K p d 0 e (1))
    (high : z < y) (low : e < z) : Minor.HasCertificate K := by
  obtain ⟨w,r,⟨cw,pw⟩,⟨cr,pr⟩,⟨L⟩,⟨T⟩⟩ := dl.pair ht
  have test := Hinge.tests (sub_pos.mpr high) (sub_pos.mpr low)
    (T.height.sub (line_at_switch z u (cr.neg.mul cw) (by simp)))
    ((line_at_switch z u cw rfl).sub L.height) cr cw pr pw
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,
    T.time.eventually_const_lt q_h,
    T.time.eventually_lt L.time h_d,
    L.time.eventually_lt_const d_p] with i check o₂ o₃ o₄
  have ri := pr i
  have wi := pw i
  obtain ⟨k,hk,B,C,bc⟩ := Track.double (a := u) (b := z) (dz := 0) (v := r i*w i) (w := -2*w i) hb sw
    (by positivity) (by simp only [one_mul,neg_mul,neg_lt_zero]; positivity)
    (by simp [interp])
  obtain ⟨Q⟩ := Track.relative (a := u) (b := z) (dz := 0) hq (plus.can (v := 2) (by positivity)) hk rfl (by simp [interp])
  obtain ⟨T⟩ := Track.relative (a := u) (b := z) (dx := -r i*w i)
    (T.mark i) (Can.zero _ _) hk (by simp [neg_mul]) rfl
  obtain ⟨L⟩ := Track.relative (a := u) (b := z) (dx := w i)
    (L.mark i) (Can.zero _ _) hk (by simp) (neg_sub ..).symm
  let P := Track.viewer K p J z u k
  exact B.finish C Q T L P bc (C.earlier Q b_q) (Q.earlier T o₂)
    (T.earlier L o₃) (L.earlier P o₄) p_b check

theorem After.inscribed (q_b : q < b) (b_h : b < h) (h_d : h < d) (d_p : d < p) (p_q : p < q+1)
    (hb : AtPlane J K p b 0 z) (sw : Switch (signal J K p) b (-1))
    (hq : AtPlane J K p q 1 u) (plus : Plus (signal J K p) q)
    (ht : Moves J K p h 0 y (1)) (dl : Moves J K p d 0 e (1))
    (high : z < y) (low : e < z) : Minor.HasCertificate K := by
  obtain ⟨w,r,⟨cw,pw⟩,⟨cr,pr⟩,⟨T⟩,⟨L⟩⟩ := ht.pair dl
  have test := After.tests (sub_pos.mpr high) (sub_pos.mpr low)
    (T.height.sub (line_at_switch z u cw rfl))
    ((line_at_switch z u (cr.mul cw) (by simp)).sub L.height) cr cw pr pw
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,
    T.time.eventually_const_lt b_h,
    T.time.eventually_lt L.time h_d,
    L.time.eventually_lt_const d_p] with i check o₂ o₃ o₄
  have ri := pr i
  have wi := pw i
  obtain ⟨k,hk,B,C,bc⟩ := Track.double (a := u) (b := z) (dz := 0) (v := -2*r i*w i) (w := 1) hb sw
    (by simp only [neg_mul,one_mul,neg_neg]; positivity) (by norm_num)
    (by simp [interp])
  obtain ⟨Q⟩ := Track.relative (a := u) (b := z) (dz := 0) hq (plus.can (v := 1) (by positivity)) hk rfl (by simp [interp])
  obtain ⟨T⟩ := Track.relative (a := u) (b := z) (dx := w i)
    (T.mark i) (Can.zero _ _) hk (by simp) rfl
  obtain ⟨L⟩ := Track.relative (a := u) (b := z) (dx := r i*w i)
    (L.mark i) (Can.zero _ _) hk (by simp) (neg_sub ..).symm
  let P := Track.viewer K p J z u k
  exact B.finish C T L P Q.next bc (C.earlier T o₂) (T.earlier L o₃)
    (L.earlier P o₄) (P.earlier Q.next p_q) (add_lt_add_left q_b 1) check

theorem Before.inscribed (d_q : d < q) (q_h : q < h) (h_b : h < b) (b_p : b < p) (p_d : p < d+1)
    (hb : AtPlane J K p b 0 z) (sw : Switch (signal J K p) b (1))
    (hq : AtPlane J K p q 1 u) (minus : Minus (signal J K p) q)
    (ht : Moves J K p h 0 y (-1)) (dl : Moves J K p d 0 e (-1))
    (high : z < y) (low : e < z) : Minor.HasCertificate K := by
  obtain ⟨w,r,⟨cw,pw⟩,⟨cr,pr⟩,⟨T⟩,⟨L⟩⟩ := ht.pair dl
  have test := Before.tests (sub_pos.mpr high) (sub_pos.mpr low)
    (T.height.sub (line_at_switch z u cw.neg (by simp)))
    ((line_at_switch z u (cr.neg.mul cw) (by simp)).sub L.height) cr cw pr pw
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,
    L.time.eventually_lt_const d_q,
    T.time.eventually_const_lt q_h,
    T.time.eventually_lt_const h_b,
    (L.time.add_const 1).eventually_const_lt p_d] with i check o₁ o₂ o₃ o₅
  obtain ⟨k,hk,B,C,bc⟩ := Track.double (a := u) (b := z) (dz := 0) (v := 1) (w := -1) hb sw
    (by norm_num) (by norm_num)
    (by simp [interp])
  obtain ⟨Q⟩ := Track.relative (a := u) (b := z) (dz := 0) hq (minus.can (v := -1) (by norm_num)) hk rfl (by simp [interp])
  obtain ⟨T⟩ := Track.relative (a := u) (b := z) (dx := -w i)
    (T.mark i) (Can.zero _ _) hk (by simp) rfl
  obtain ⟨L⟩ := Track.relative (a := u) (b := z) (dx := -r i*w i)
    (L.mark i) (Can.zero _ _) hk (by simp [neg_mul]) (neg_sub ..).symm
  let P := Track.viewer K p J z u k
  exact L.finish Q T B C P (L.earlier Q o₁) (Q.earlier T o₂) (T.earlier B o₃)
    bc (C.earlier P b_p) o₅ check

theorem Peak.inscribed (d_b : d < b) (b_q : b < q) (q_h : q < h) (h_p : h < p) (p_d : p < d+1)
    (hb : AtPlane J K p b 0 z) (sw : Switch (signal J K p) b (1))
    (hq : AtPlane J K p q 1 u) (plus : Plus (signal J K p) q)
    (ht : Moves J K p h 0 y (-1)) (dl : Moves J K p d 0 e (1))
    (high : y < z) (low : e < y) : Minor.HasCertificate K := by
  obtain ⟨w,r,⟨cw,pw⟩,⟨cr,pr⟩,⟨T⟩,⟨L⟩⟩ := ht.pair dl
  have test := Peak.tests (sub_pos.mpr high) (sub_lt_sub_left low z)
    ((line_at_switch z u cw.neg (by simp)).sub T.height)
    ((line_at_switch z u (cr.mul cw) (by simp)).sub L.height) cr cw pr pw
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,
    L.time.eventually_lt_const d_b,
    T.time.eventually_const_lt q_h,
    T.time.eventually_lt_const h_p,
    (L.time.add_const 1).eventually_const_lt p_d] with i check o₁ o₃ o₄ o₅
  obtain ⟨k,hk,B,C,bc⟩ := Track.double (a := u) (b := z) (dz := 0) (v := 1) (w := -1) hb sw
    (by norm_num) (by norm_num)
    (by simp [interp])
  obtain ⟨Q⟩ := Track.relative (a := u) (b := z) (dz := 0) hq (plus.can (v := 1) (by positivity)) hk rfl (by simp [interp])
  obtain ⟨T⟩ := Track.relative (a := u) (b := z) (dx := -w i)
    (T.mark i) (Can.zero _ _) hk (by simp) (neg_sub ..).symm
  obtain ⟨L⟩ := Track.relative (a := u) (b := z) (dx := r i*w i)
    (L.mark i) (Can.zero _ _) hk (by simp) (neg_sub ..).symm
  let P := Track.viewer K p J z u k
  exact L.finish B C Q T P (L.earlier B o₁) bc (C.earlier Q b_q)
    (Q.earlier T o₃) (T.earlier P o₄) o₅ check

end
end Tame.Level
end

/-! ## Intrexagon.PeakExclusion -/
section

/-!
# A two-sided oscillation is impossible at a peak

We use only the two prescribed lower marks and one excursion in the
right interval. No conclusion about a first departure is needed.
-/
namespace Tame.Level
open Support Placed Set Topology Filter
noncomputable section

variable {J : Camera} {K : Knot} {p b i q x z X u h d y e t : ℝ} {g : ℝ → ℝ}

theorem NoTies.away (r : NoTies J K p t) (f : Faithful J)
    (m : AtPlane J K p b x z) (n : AtPlane J K p q X u)
    (bp : b ∈ pins (signal J K p) t) (qp : q ∈ pins (signal J K p) t)
    (bq : b < q) (qb : q < b+1) : X ≠ x := by
  rintro rfl
  exact r.distinct m n (f.distinct m n bq qb) bp qp

theorem osc_neg (o : Oscillates g t) : Oscillates (-g) t := by
  have neg (S : Set ℝ) (b : Brackets g S) : Brackets (-g) S := by
    simpa [Brackets] using And.intro b.2 b.1
  rcases o with h|h
  · exact Or.inl fun _ k => neg _ (h _ k)
  exact Or.inr fun _ k => neg _ (h _ k)

theorem NoTies.peak_pos (r : NoTies J K p t) (f : Faithful J)
    (db : d < b) (bi : b < i) (ih : i < h) (hp : h < p) (pd : p < d+1)
    (mb : AtPlane J K p b x z) (mh : AtPlane J K p h x y) (md : AtPlane J K p d x e)
    (pb : b ∈ pins (signal J K p) t) (pos : 0 < signal J K p i)
    (osc : Oscillates (signal J K p) b)
    (front : ∀ v ∈ Ioo b h, 0 < J.L (ray K p v)) (ey : e < y) (yz : y < z) :
    Minor.HasCertificate K := by
  obtain ⟨q,⟨iq,qh⟩,zero,pq,plus⟩ :=
    edge_right (t := t) (continuous_signal J K p) ih pos mh.level
  have lt := qh.lt_of_ne fun eq => r.distinct mb mh yz.ne' pb (eq ▸ pq)
  have bq := bi.trans iq
  obtain ⟨X,u,mq⟩ : ∃ X u, AtPlane J K p q X u :=
    ⟨_,_,site zero (front q ⟨bq,lt⟩)⟩
  have ne := r.away f mb mq pb pq bq (by linarith)
  obtain ⟨B,Q,_,_,th,td⟩ := r.unit_frame mb mq mh md pb ne yz.ne' (ey.trans yz).ne'
  exact Peak.inscribed db bq lt hp pd B (Or.inl osc) Q plus th.both.1 td.both.2 yz ey

theorem NoTies.peak (r : NoTies J K p t) (f : Faithful J)
    (db : d < b) (hp : h < p) (pd : p < d+1)
    (mb : AtPlane J K p b x z) (mh : AtPlane J K p h x y) (md : AtPlane J K p d x e)
    (pb : b ∈ pins (signal J K p) t)
    (off : ∃ i ∈ Ioo b h, signal J K p i ≠ 0)
    (front : ∀ v ∈ Ioo b h, 0 < J.L (ray K p v)) (ey : e < y) (yz : y < z)
    (absent : ¬ Minor.HasCertificate K) : ¬ Oscillates (signal J K p) b := by
  intro osc
  obtain ⟨i,⟨bi,ih⟩,nz⟩ := off
  rcases nz.lt_or_gt with n|a
  · have pin : b ∈ pins (signal (opposite J) K p) t := by rwa [opposite_signal,pins_neg]
    apply absent
    exact r.flip.peak_pos f.opposite db bi ih hp pd (flip_mark mb) (flip_mark mh)
      (flip_mark md) pin (by simpa [opposite_signal] using n)
      (by rw [opposite_signal]; exact osc_neg osc) front ey yz
  exact absent (r.peak_pos f db bi ih hp pd mb mh md pb a osc front ey yz)

end
end Tame.Level
end

/-! ## Intrexagon.GapModel -/
section

/-!
# The two-departure model on a gap

The ratio of the first transverse coordinate to the next one
is large. Keep the first coordinate fixed and give both positive
transverse marks the same small value. The minors are polynomials
with a common sign at the limit after removing positive factors.
-/
namespace Tame.Gap
open Minor Placed Matrix Set Topology Filter
noncomputable section

def model (a c U V H D M Y R W t : ℝ) : Rows :=
  ![mark a U (-M),mark c V Y,mark (t*W) H 0,mark (t*R) (-D) 0,eye,mark 0 0 Y]

/-- Extract the common factors of the seven minors that vanish at zero. -/
theorem expansion (a c U V H D M k R W t : ℝ) :
    minors (model a c U V H D M (k*t) R W t) =
    (k*t*(-c), t*(k*a-M*R-k*R*t),
      M*(-c+t*R)+k*t*(-a+t*R), k*t^2*(W-R),
      k*t*((-c)*(D+H)+t*(W-R)*V), k*t*(-c),k*t^2*(W-R),
      t*((M+k*t)*(D*W+H*R)-k*(a*(D+H)-t*(W-R)*U)),
      (M+k*t)*((-c)*H+t*W*V) - k*t*(a*V-c*U)) := by
  simp [minors,base,model,four,eye_areas,four_marks]
  repeat' apply And.intro
  all_goals ring

end
end Tame.Gap
end

/-! ## Intrexagon.GapLimit -/
section

/-!
# The two limiting minors on a gap

Even when the viewer moves, one choice of transverse sizes reduces both
competing expressions to positive multiples of W − R at the limit.
-/
namespace Tame.Gap
open Minor Placed Set Topology Filter
noncomputable section

theorem limit {a c U V H D R W : ℝ} {ι : Type} {l : Filter ι}
    {x y u v h d t : ι → ℝ}
    (pa : 0 < a) (ph : 0 < H) (pd : 0 < D) (hr : 0 ≤ R)
    (sum : R+W = 1) (side : 0 < (-c)*(W-R))
    (ca : Tendsto x l (𝓝 a)) (cc : Tendsto y l (𝓝 c))
    (cu : Tendsto u l (𝓝 U)) (cv : Tendsto v l (𝓝 V))
    (ch : Tendsto h l (𝓝 H)) (cd : Tendsto d l (𝓝 D))
    (ct : Tendsto t l (𝓝 0)) (ps : ∀ᶠ i in l, 0 < t i) :
    ∃ M k : ℝ, 0 < M ∧ 0 < k ∧ ∀ᶠ i in l, Test
      (model (x i) (y i) (u i) (v i) (h i) (d i) M (k*t i) R W (t i)) := by
  let M := 2*a*(D+H)
  let k := D+2*H*R
  have pk : 0 < k := by unfold k; positivity
  have pm : 0 < M := by unfold M; positivity
  have first : k*a-M*R = a*D*(W-R) := by unfold M k; rw [eq_sub_of_add_eq' sum]; ring
  have last : M*(D*W+H*R)-k*(a*(D+H)) = a*D*(D+H)*(W-R) := by
    unfold M k
    rw [eq_sub_of_add_eq' sum]
    ring
  have sq := mul_self_pos.mpr (left_ne_zero_of_mul side.ne')
  have more {x y : ℝ} (hx : 0 < x) (hy : 0 < (-c)*y) : 0 < (-c)*(x*y) :=
    by rw [mul_left_comm]; exact mul_pos hx hy
  have right {x : ℝ} (p : 0 < x) : 0 < (-c)*((-c)*x) :=
    by rw [← mul_assoc]; exact mul_pos sq p
  let checks (x y u v h d t : ℝ) :=
    0 < (-c)*(-y) ∧ 0 < (-c)*(k*x-M*R-k*R*t) ∧
    0 < (-c)*(M*(-y+t*R)+k*t*(-x+t*R)) ∧
    0 < (-c)*((-y)*(d+h)+t*(W-R)*v) ∧
    0 < (-c)*((M+k*t)*(d*W+h*R)-k*(x*(d+h)-t*(W-R)*u)) ∧
    0 < (-c)*((M+k*t)*((-y)*h+t*W*v)-k*t*(x*v-y*u))
  have good : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ in 𝓝 ((a,c),(U,V),(H,D),0),
      checks z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2.1.1 z.2.2.1.2 z.2.2.2 := by
    unfold checks
    repeat' apply Eventually.and
    all_goals
      refine continuousAt_const.eventually_lt (by fun_prop) ?_
      simp only [mul_zero,zero_mul,sub_zero,add_zero,first,last]
    · exact sq
    · exact more (mul_pos pa pd) side
    · exact more pm sq
    · exact right (add_pos pd ph)
    · exact more (by positivity) side
    exact more pm (right ph)
  refine ⟨M,k,pm,pk,?_⟩
  have lim := (ca.prodMk_nhds cc).prodMk_nhds
    ((cu.prodMk_nhds cv).prodMk_nhds ((ch.prodMk_nhds cd).prodMk_nhds ct))
  filter_upwards [ps,lim.eventually good] with i p ⟨cy,e,g,j,b,l⟩
  have m := mul_pos pk p
  have n := more (mul_pos pk (pow_pos p 2)) side
  exact test_expansion (-c) (expansion _ _ _ _ _ _ _ _ _ _ _)
    (more m cy) (more p e) g n (more m j) (more m cy) n (more p b) l

end
end Tame.Gap
end

/-! ## Intrexagon.GapWitness -/
section

/-!
# Two ordered departures in one gap

Both departures may be made at the same limiting source parameter.
The shift for all six tracks is the location of B, including when the
two gap tracks split at their own common center away from B.
-/
namespace Tame.Level
open Filter Topology Placed Minor Matrix
noncomputable section

def Stagger (g : ℝ → ℝ) (q s : ℝ) :=
  (q < s ∧ Minus g q ∧ Plus g s) ∨ (q = s ∧ Switch g q (-1))

variable {J : Camera} {K : Knot} {p q s b h d z a c U V H D R W M Y t : ℝ}

private theorem interp_same (x z : ℝ) : interp x z z = z := by
  unfold interp
  ring

theorem Stagger.tracks (st : Stagger (signal J K p) q s)
    (hq : AtPlane J K p q a U) (hs : AtPlane J K p s c V)
    (neg : M < 0) (pos : 0 < Y) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∃ Q : Track K p (frameAt J z z k) q (mark a (U-z) M),
      ∃ S : Track K p (frameAt J z z k) s (mark c (V-z) Y), Q.Earlier S := by
  rcases st with ⟨lt,minus,plus⟩|⟨rfl,sw⟩
  · obtain ⟨Q⟩ := Track.relative (a := z) (b := z) (dz := U-z)
      hq (minus.can neg) tendsto_id rfl (by rw [interp_same])
    obtain ⟨S⟩ := Track.relative (a := z) (b := z) (dz := V-z)
      hs (plus.can pos) tendsto_id rfl (by rw [interp_same])
    exact ⟨id,tendsto_id,Q,S,Q.earlier S lt⟩
  · have uv := mul_right_cancel₀ (Support.positive hq).ne' (hq.denom.trans hs.denom.symm)
    obtain rfl : U = V := uv
    obtain rfl : a = c := hq.horiz.symm.trans hs.horiz
    exact Track.double (a := z) hq sw (by simpa using neg) (by simpa using pos)
      (by rw [interp_same])

theorem gap_realize (bq : b < q) (sh : s < h) (h_d : h < d) (dp : d < p) (pb : p < b+1)
    (hb : AtPlane J K p b 0 z) (plus : Plus (signal J K p) b)
    (hq : AtPlane J K p q a U) (hs : AtPlane J K p s c V)
    (st : Stagger (signal J K p) q s)
    (hh : AtPlane J K p h (t*W) H) (hd : AtPlane J K p d (t*R) D)
    (pm : 0 < M) (py : 0 < Y)
    (test : Test (Gap.model a c (U-z) (V-z) (H-z) (z-D) M Y R W t)) : Minor.HasCertificate K := by
  obtain ⟨k,hk,Q,S,qs⟩ := st.tracks (z := z) hq hs (neg_neg_of_pos pm) py
  obtain ⟨T⟩ := Track.relative (a := z) (b := z) (dz := H-z) hh (Can.zero _ _) hk rfl (by simp [interp_same])
  obtain ⟨L⟩ := Track.relative (a := z) (b := z) (dz := -(z-D)) hd (Can.zero _ _) hk rfl (by rw [interp_same,neg_sub])
  obtain ⟨B⟩ := Track.relative (a := z) (b := z) (dz := 0) hb (plus.can py) hk rfl (by simp [interp_same])
  let P := Track.viewer K p J z z k
  exact Q.finish S T L P B.next qs (S.earlier T sh) (T.earlier L h_d)
    (L.earlier P dp) (P.earlier B.next pb) (add_lt_add_left bq 1) test

end
end Tame.Level
end

/-! ## Intrexagon.GapSelection -/
section

/-!
# Two departures in a gap

If Q₂ is on the same side of the vertical line through B as Q₁, only
the lower mark has to move. Otherwise only the higher mark has to move.
Treat the stationary point as a constant motion. The same limit and
ordering argument then handles both choices.
-/
namespace Tame.Level
open Filter Topology Placed Minor Matrix
noncomputable section

variable {J : Camera} {K : Knot} {p q s b h d z C U V y e : ℝ}

def stationary {t : ℕ → ℝ} (hh : AtPlane J K p h 0 y) :
    Motion J K p h 0 y 0 t :=
  ⟨fun _ => h,fun _ => y,tendsto_const_nhds,tendsto_const_nhds,
    fun _ => by simpa only [zero_mul,add_zero] using hh⟩

private theorem gap_motion (bq : b < q) (sh : s < h) (h_d : h < d) (dp : d < p) (pb : p < b+1)
    (hb : AtPlane J K p b 0 z) (plus : Plus (signal J K p) b)
    (hq : AtPlane J K p q 1 U) (hs : AtPlane J K p s C V)
    (st : Stagger (signal J K p) q s)
    {t : ℕ → ℝ} {R W : ℝ} (small : Small t)
    (T : Motion J K p h 0 y W t) (L : Motion J K p d 0 e R t)
    (hr : 0 ≤ R) (sum : R+W = 1) (side : 0 < (-C)*(W-R))
    (ph : z < y) (pd : e < z) : Minor.HasCertificate K := by
  obtain ⟨M,r,pm,pr,test⟩ := Gap.limit zero_lt_one (sub_pos.mpr ph) (sub_pos.mpr pd)
    hr sum side tendsto_const_nhds tendsto_const_nhds
    (tendsto_const_nhds (x := U-z)) (tendsto_const_nhds (x := V-z))
    (T.height.sub_const z) (L.height.const_sub z) small.1 (Eventually.of_forall small.2)
  obtain ⟨i,check,j,k,l⟩ := (test.and ((T.time.eventually_const_lt sh).and
    ((T.time.eventually_lt L.time h_d).and (L.time.eventually_lt_const dp)))).exists
  have high : AtPlane J K p (T.u i) (t i*W) (T.h i) := by
    simpa only [zero_add,mul_comm W] using T.mark i
  have low : AtPlane J K p (L.u i) (t i*R) (L.h i) := by
    simpa only [zero_add,mul_comm R] using L.mark i
  exact gap_realize bq j k l pb hb plus hq hs st high low pm (mul_pos pr (small.2 i)) check

theorem gap_positive (bq : b < q) (sh : s < h) (h_d : h < d) (dp : d < p) (pb : p < b+1)
    (hb : AtPlane J K p b 0 z) (plus : Plus (signal J K p) b)
    (hq : AtPlane J K p q 1 U) (hs : AtPlane J K p s C V)
    (st : Stagger (signal J K p) q s)
    (hh : AtPlane J K p h 0 y) (md : Moves J K p d 0 e 1)
    (pc : 0 < C) (ph : z < y) (pd : e < z) :
    Minor.HasCertificate K := by
  obtain ⟨_,sm,⟨L⟩⟩ := md.single
  exact gap_motion bq sh h_d dp pb hb plus hq hs st sm (stationary hh) L
    zero_le_one (add_zero _) (by simpa using pc) ph pd

theorem gap (bq : b < q) (sh : s < h) (h_d : h < d) (dp : d < p) (pb : p < b+1)
    (hb : AtPlane J K p b 0 z) (plus : Plus (signal J K p) b)
    (hq : AtPlane J K p q 1 U) (hs : AtPlane J K p s C V)
    (st : Stagger (signal J K p) q s)
    (hh : AtPlane J K p h 0 y) (hd : AtPlane J K p d 0 e)
    (mh : Moves J K p h 0 y 1) (md : Moves J K p d 0 e 1)
    (pc : 0 ≠ C) (ph : z < y) (pd : e < z) :
    Minor.HasCertificate K := by
  rcases pc.lt_or_gt with c|c
  · exact gap_positive bq sh h_d dp pb hb plus hq hs st hh md c ph pd
  · obtain ⟨_,sm,⟨T⟩⟩ := mh.single
    exact gap_motion bq sh h_d dp pb hb plus hq hs st sm T (stationary hd)
      le_rfl (zero_add _) (by simpa using c) ph pd

end
end Tame.Level
end

/-! ## Intrexagon.ReverseLevel -/
section

/-!
# Reversal and polarity of one-sided signs
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {g : ℝ → ℝ} {i a b p x y s : ℝ} {J : Camera} {K : Knot}

def Left (g : ℝ → ℝ) (i : ℝ) := ∀ a < i, ∃ u ∈ Ioo a i, 0 < g u
def Right (g : ℝ → ℝ) (i : ℝ) := ∀ b > i, ∃ u ∈ Ioo i b, 0 < g u

theorem Plus.sides (h : Placed.Plus g i) (z : g i = 0) : Left g i ∨ Right g i := by
  by_contra! bad
  unfold Left Right at bad
  push Not at bad
  obtain ⟨⟨a,l,hl⟩,⟨b,r,hr⟩⟩ := bad
  obtain ⟨u,⟨au,ub⟩,pos⟩ := frequently_iff.mp h (Ioo_mem_nhds l r)
  rcases lt_trichotomy u i with h|rfl|h
  · exact pos.not_ge (hl _ ⟨au,h⟩)
  · exact pos.ne' z
  · exact pos.not_ge (hr _ ⟨h,ub⟩)

theorem Left.plus (l : Left g i) : Plus g i := by
  apply frequently_iff.mpr
  intro S m
  obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨u,⟨v,w⟩,p⟩ := l _ ai
  exact ⟨u,sub ⟨v,w.trans ib⟩,p⟩

theorem Right.plus (r : Right g i) : Plus g i := by
  apply frequently_iff.mpr
  intro S m
  obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨u,⟨v,w⟩,p⟩ := r _ ib
  exact ⟨u,sub ⟨ai.trans v,w⟩,p⟩

theorem left_osc (l : Left g i) (n : Left (-g) i) : Oscillates g i := by
  left
  intro a ai
  exact ⟨by simpa using n a ai,l a ai⟩

theorem right_osc (l : Right g i) (n : Right (-g) i) : Oscillates g i := by
  right
  intro b ib
  exact ⟨by simpa using n b ib,l b ib⟩

theorem switch_pos : Switch g i 1 ↔ Oscillates g i ∨ Left g i ∧ Right (-g) i := by
  simp [Switch,Left,Right]

theorem switch_neg : Switch g i (-1) ↔ Oscillates g i ∨ Left (-g) i ∧ Right g i := by
  simp [Switch,Left,Right]

theorem both_cases (h : i ∈ bothSet g) :
    (Left g i ∧ Left (-g) i) ∨ (Right g i ∧ Right (-g) i) ∨
    (Left g i ∧ Right (-g) i) ∨ (Left (-g) i ∧ Right g i) := by
  have a := Plus.sides h.2.1 h.1
  have b := Plus.sides ((plus_neg _ _).mpr h.2.2) (by simp [h.1])
  tauto

theorem both_switch (h : i ∈ bothSet g) : Switch g i 1 ∨ Switch g i (-1) := by
  rw [switch_pos,switch_neg]
  rcases both_cases h with ⟨a,b⟩|⟨a,b⟩|c|d
  · exact Or.inl (Or.inl (left_osc a b))
  · exact Or.inl (Or.inl (right_osc a b))
  · exact Or.inl (Or.inr c)
  · exact Or.inr (Or.inr d)

theorem switch_flip (h : Switch g i (-1)) : Switch (-g) i 1 := by
  rw [switch_pos,neg_neg]
  exact (switch_neg.mp h).imp osc_neg id

theorem back_back (t : ℝ) : backwards (backwards t) = t := sub_sub_cancel _ _

theorem reverse_icc (m : i ∈ Icc (backwards b) (backwards a)) : backwards i ∈ Icc a b :=
  ⟨le_sub_comm.mp m.2,sub_le_comm.mp m.1⟩

theorem reverse_ico (m : i ∈ Ico (backwards b) (backwards a)) : backwards i ∈ Ioc a b :=
  ⟨lt_sub_comm.mp m.2,sub_le_comm.mp m.1⟩

theorem reverse_ioc (m : i ∈ Ioc (backwards b) (backwards a)) : backwards i ∈ Ico a b :=
  ⟨le_sub_comm.mp m.2,sub_lt_comm.mp m.1⟩

theorem back_tendsto (i : ℝ) : Tendsto backwards (𝓝 (backwards i)) (𝓝 i) := by
  simpa only [back_back] using back_cont.tendsto (backwards i)

theorem reverse_ray (K : Knot) (p i : ℝ) : ray K.back (-p) i = ray K p (backwards i) := by
  simpa only [back_back] using back_ray K p (backwards i)

theorem back_left (l : Left (signal J K p) i) :
    Right (signal J K.back (-p)) (backwards i) := by
  intro b ib
  obtain ⟨u,⟨x,y⟩,pos⟩ := l (backwards b) (sub_lt_comm.mp ib)
  exact ⟨backwards u,⟨back_order y,sub_lt_comm.mp x⟩,by rwa [back_signal]⟩

theorem back_right (r : Right (signal J K p) i) :
    Left (signal J K.back (-p)) (backwards i) := by
  intro a ai
  obtain ⟨u,⟨x,y⟩,pos⟩ := r (backwards a) (lt_sub_comm.mp ai)
  exact ⟨backwards u,⟨lt_sub_comm.mp y,back_order x⟩,by rwa [back_signal]⟩

theorem back_osc (o : Oscillates (signal J K p) i) :
    Oscillates (signal J K.back (-p)) (backwards i) := by
  rcases o with h|h
  · apply right_osc
    · exact back_left (fun a k => (h a k).2)
    rw [← opposite_signal]
    apply back_left
    rw [opposite_signal]
    exact fun a k => by simpa using (h a k).1
  apply left_osc
  · exact back_right (fun a k => (h a k).2)
  rw [← opposite_signal]
  apply back_right
  rw [opposite_signal]
  exact fun a k => by simpa using (h a k).1

theorem back_switch (h : Switch (signal J K p) i 1) :
    Switch (signal J K.back (-p)) (backwards i) (-1) := by
  rw [switch_neg]
  rcases switch_pos.mp h with o|⟨l,r⟩
  · exact Or.inl (back_osc o)
  right
  refine ⟨?_,back_left l⟩
  rw [← opposite_signal]
  apply back_right
  rwa [opposite_signal]

theorem Moves.back (m : Moves J K p i x y s) :
    Moves J K.back (-p) (backwards i) x y s := by
  intro ε pos
  obtain ⟨v,u,z,a,b,c,d,h⟩ := m ε pos
  refine ⟨v,backwards u,z,a,b,?_,d,back_on h⟩
  simpa only [backwards,dist_sub_left] using c

end
end Tame.Level
end

/-! ## Intrexagon.RemoteFrame -/
section

/-!
# The three collinear marks of the remote-point argument

D is the lowest mark, H the highest, and B the last in source order.
The arrows of time are reversed only when a sign test requires it.
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

structure Remote (J : Camera) (K : Knot) (p t d h b x e y z : ℝ) : Prop where
  clean : NoTies J K p t
  faithful : Faithful J
  dh : d < h
  hb : h < b
  bp : b < p
  pd : p < d+1
  lower : AtPlane J K p d x e
  upper : AtPlane J K p h x y
  mid : AtPlane J K p b x z
  low : e < z
  high : z < y
  front : ∀ v ∈ Ioo d b, 0 < J.L (ray K p v)

variable {J : Camera} {K : Knot} {p t d h b x e y z a i q u X : ℝ}
  {g : ℝ → ℝ}

theorem Remote.flip (v : Remote J K p t d h b x e y z) :
    Remote (opposite J) K p t d h b x e y z :=
  ⟨v.clean.flip,v.faithful.opposite,v.dh,v.hb,v.bp,v.pd,flip_mark v.lower,flip_mark v.upper,
    flip_mark v.mid,v.low,v.high,v.front⟩

theorem pin_flip (pin : b ∈ pins (signal J K p) t) : b ∈ pins (signal (opposite J) K p) t := by
  rwa [opposite_signal,pins_neg]

theorem left_endpoint (cg : Continuous g) (ai : a < i) (neg : g a ≤ 0) (pos : 0 < g i) :
    ∃ q ∈ Ico a i, g q = 0 ∧ q ∈ pins g t ∧ Plus g q := by
  obtain ⟨v,⟨av,vi⟩,z⟩ := intermediate_value_Icc ai.le cg.continuousOn
    (show (0:ℝ) ∈ Icc (g a) (g i) from ⟨neg,pos.le⟩)
  have ne : v ≠ i := by rintro rfl; exact pos.ne' z
  obtain ⟨q,⟨vq,qi⟩,hq⟩ := edge_left (t := t) cg (vi.lt_of_ne ne) z pos
  exact ⟨q,⟨av.trans vq,qi⟩,hq⟩

theorem right_endpoint (cg : Continuous g) (ai : a < i) (pos : 0 < g a) (neg : g i ≤ 0) :
    ∃ q ∈ Ioc a i, g q = 0 ∧ q ∈ pins g t ∧ Plus g q := by
  obtain ⟨v,⟨av,vi⟩,z⟩ := intermediate_value_Icc' ai.le cg.continuousOn
    (show (0:ℝ) ∈ Icc (g i) (g a) from ⟨neg,pos.le⟩)
  have ne : a ≠ v := by rintro rfl; exact pos.ne' z
  obtain ⟨q,⟨aq,qv⟩,hq⟩ := edge_right (t := t) cg (av.lt_of_ne ne) pos z
  exact ⟨q,⟨aq,qv.trans vi⟩,hq⟩

theorem Remote.before (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (sw : Switch (signal J K p) b 1)
    (di : d < i) (ih : i < h) (neg : signal J K p i < 0) : Minor.HasCertificate K := by
  have gi : 0 < (-(signal J K p)) i := by simpa using neg
  have gh : (-(signal J K p)) h = 0 := by simp [v.upper.level]
  obtain ⟨q,⟨iq,qh⟩,gz,pq,pl⟩ := edge_right (t := t) (continuous_signal J K p).neg ih gi gh
  rw [pins_neg] at pq
  have lt := qh.lt_of_ne fun eq => v.clean.distinct v.mid v.upper v.high.ne pin (eq ▸ pq)
  have dq := di.trans iq
  have qb := lt.trans v.hb
  obtain ⟨X,u,m⟩ : ∃ X u, AtPlane J K p q X u :=
    ⟨_,_,site (by simpa using gz) (v.front q ⟨dq,qb⟩)⟩
  have ne := v.clean.away v.faithful m v.mid pq pin qb
    (by linarith only [dq,v.pd,v.bp])
  obtain ⟨B,Q,_,_,th,td⟩ :=
    v.clean.unit_frame v.mid m v.upper v.lower pin ne.symm v.high.ne v.low.ne'
  exact Before.inscribed dq lt v.hb v.bp v.pd B sw Q ((plus_neg _ _).mp pl)
    th.both.1 td.both.1 v.high v.low

theorem Remote.after (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (sw : Switch (signal J K p) b 1)
    (r : Right (-(signal J K p)) b) (bi : b < i) (ip : i < p)
    (front : ∀ u ∈ Ioo b i, 0 < J.L (ray K p u))
    (pos : 0 < signal J K p i) : Minor.HasCertificate K := by
  obtain ⟨a,⟨ba,ai⟩,n⟩ := r i bi
  obtain ⟨q,⟨aq,qi⟩,zero,pq,plus⟩ := left_endpoint (t := t) (continuous_signal J K p)
    ai (le_of_lt (by simpa using n)) pos
  have bq := ba.trans_le aq
  have qp := qi.trans ip
  obtain ⟨X,u,m⟩ : ∃ X u, AtPlane J K p q X u :=
    ⟨_,_,site zero (front q ⟨bq,qi⟩)⟩
  have ne := v.clean.away v.faithful v.mid m pin pq bq
    (by linarith only [v.dh,v.hb,qp,v.pd])
  obtain ⟨B,Q,_,_,th,td⟩ :=
    v.clean.unit_frame v.mid m v.upper v.lower pin ne v.high.ne v.low.ne'
  apply Minor.HasCertificate.back
  exact After.inscribed (back_order bq) (back_order v.hb) (back_order v.dh)
    (back_lt_neg.mpr v.pd) (neg_lt_back_add.mpr qp) (back_on B) (back_switch sw)
    (back_on Q) (back_plus plus) th.both.2.back td.both.2.back
    v.high v.low

end
end Tame.Level
end

/-! ## Intrexagon.RemoteListed -/
section

/-!
# The remote-mark rule when the middle height is listed

The conclusion states the two strict one-sided sign restrictions and
the exclusion of the respective signs in the two remote intervals.
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t d h b x e y z a i q u : ℝ} {g : ℝ → ℝ}

theorem edge_pair (cg : Continuous g) (l : Left g b) (n : Left (-g) b) (hb : h < b) :
    ∃ q r, h < q ∧ q < r ∧ r < b ∧ g q = 0 ∧ g r = 0 ∧
      q ∈ pins g t ∧ r ∈ pins g t ∧ Plus g q ∧ Minus g r := by
  obtain ⟨a,⟨ha,ab⟩,pa⟩ := l h hb
  obtain ⟨i,⟨ai,ib⟩,ni⟩ := n a ab
  obtain ⟨j,⟨ij,jb⟩,pj⟩ := l i ib
  obtain ⟨q,⟨aq,qi⟩,qz,qp,plus⟩ := right_endpoint (t := t) cg ai pa (le_of_lt (by simpa using ni))
  obtain ⟨r,⟨ir,rj⟩,rz,rp,minus⟩ := right_endpoint (t := t) cg.neg ij ni
    (le_of_lt (by simpa using pj))
  exact ⟨q,r,ha.trans aq,qi.trans_lt ir,rj.trans_lt jb,qz,by simpa using rz,qp,
    by rwa [pins_neg] at rp,(plus),by simpa using minus⟩

theorem Remote.left (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (l : Left (signal J K p) b)
    (n : Left (-(signal J K p)) b) : Minor.HasCertificate K := by
  obtain ⟨q,r,hq,qr,rb,qz,rz,qp,rp,plus,minus⟩ := edge_pair (t := t)
    (continuous_signal J K p) l n v.hb
  have qb := qr.trans rb
  have dq := v.dh.trans hq
  obtain ⟨A,U,mr⟩ : ∃ A U, AtPlane J K p r A U :=
    ⟨_,_,site rz (v.front r ⟨dq.trans qr,rb⟩)⟩
  obtain ⟨C,V,mq⟩ : ∃ C V, AtPlane J K p q C V :=
    ⟨_,_,site qz (v.front q ⟨dq,qb⟩)⟩
  have ne := (v.clean.away v.faithful mr v.mid rp pin rb
    (by linarith only [dq,qr,v.pd,v.bp])).symm
  have nc := v.clean.away v.faithful mq v.mid qp pin qb (by linarith only [dq,v.pd,v.bp])
  obtain ⟨B,Q,H,D,th,td⟩ :=
    v.clean.unit_frame v.mid mr v.upper v.lower pin ne v.high.ne v.low.ne'
  have P := reframed mq (A-x)⁻¹ x
  have nc' : 0 ≠ change C (A-x)⁻¹ x := by
    simp [change,sub_ne_zero.mpr ne,sub_ne_zero.mpr nc.symm]
  apply Minor.HasCertificate.back
  have st : Stagger (signal J K.back (-p)) (backwards r) (backwards q) :=
    Or.inl ⟨back_order qr,back_minus minus,back_plus plus⟩
  exact gap (back_order rb) (back_order hq) (back_order v.dh)
    (back_lt_neg.mpr v.pd) (neg_lt_back_add.mpr v.bp) (back_on B) (back_plus l.plus)
    (back_on Q) (back_on P) st (back_on H) (back_on D)
    th.both.2.back td.both.2.back nc' v.high v.low

def Restricted (g : ℝ → ℝ) (d h b c : ℝ) :=
  Left g b ∧ Right (-g) b ∧ (∀ i ∈ Ioo b c, g i ≤ 0) ∧ (∀ i ∈ Ioo d h, 0 ≤ g i)

variable {c : ℝ}

theorem Remote.restricted (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (sw : Switch (signal J K p) b 1)
    (l : Left (signal J K p) b) (r : Right (-(signal J K p)) b)
    (cp : c ≤ p) (front : ∀ u ∈ Ioo b c, 0 < J.L (ray K p u))
    (absent : ¬ Minor.HasCertificate K) : Restricted (signal J K p) d h b c := by
  refine ⟨l,r,?_,?_⟩
  · rintro i ⟨bi,ic⟩
    exact le_of_not_gt fun gi => absent (v.after pin sw r bi (ic.trans_le cp)
      (fun u hu => front u ⟨hu.1,hu.2.trans ic⟩) gi)
  rintro i ⟨di,ih⟩
  exact le_of_not_gt fun gi => absent (v.before pin sw di ih gi)

theorem Remote.listed (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t) (both : b ∈ bothSet (signal J K p))
    (bc : b < c) (cp : c ≤ p) (front : ∀ u ∈ Ioo b c, 0 < J.L (ray K p u))
    (absent : ¬ Minor.HasCertificate K) :
    Restricted (signal J K p) d h b c ∨ Restricted (-(signal J K p)) d h b c := by
  rcases both_cases both with ⟨l,n⟩|⟨r,n⟩|⟨l,n⟩|⟨l,n⟩
  · exact (absent (v.left pin l n)).elim
  · obtain ⟨i,⟨bi,ic⟩,pos⟩ := r c bc
    exact (absent (v.after pin (Or.inl (right_osc r n)) n bi (ic.trans_le cp)
      (fun u hu => front u ⟨hu.1,hu.2.trans ic⟩) pos)).elim
  · exact Or.inl (v.restricted pin (switch_pos.mpr (Or.inr ⟨l,n⟩)) l n cp front absent)
  right
  rw [← opposite_signal]
  exact v.flip.restricted (pin_flip pin) (switch_pos.mpr (Or.inr (by
    rw [opposite_signal,neg_neg]; exact ⟨l,n⟩))) (by rwa [opposite_signal])
    (by rwa [opposite_signal,neg_neg]) cp front absent

end
end Tame.Level
end

/-! ## Intrexagon.RemotePartner -/
section

/-!
# Finding a second two-sign mark off the sight line

If the middle height is not listed, the two-sign set accumulates on
both sides. Two such marks interior to the gap cannot both be extremal
on this set. This argument does not assume an interval of two-sign marks.
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t d h b x e y z a i j : ℝ} {S : Set ℝ}

theorem zero_only (_m : AtPlane J K p i x z) (pin : i ∈ bothSet (signal J K p))
    (all : ∀ u ∈ S, u ∈ bothSet (signal J K p) → ∀ X Y, AtPlane J K p u X Y → X = x) :
    ¬ Movable (sites (reframe J 1 x) K p (keep (signal J K p) i ∩ S)) (change x 1 x,z) := by
  intro mv
  obtain ⟨w,⟨v,⟨⟨zero,pl,mn⟩,vs⟩,on⟩,lt⟩ := mv.1.exists
  have act : AtPlane J K p v (w.2 * J.X (ray K p v)) w.2 :=
    ⟨on.height,on.denom,rfl,zero⟩
  have eq := all v vs ⟨zero,pl pin.2.1,mn pin.2.2⟩ _ _ act
  have h := (reframed act 1 x).horiz
  rw [eq] at h
  exact lt.ne (on.horiz.symm.trans h)

theorem Remote.partner (v : Remote J K p t d h b x e y z)
    (not_pin : b ∉ pins (signal J K p) t) (both : b ∈ bothSet (signal J K p)) :
    ∃ q ∈ Ioo h b, q ∈ bothSet (signal J K p) ∧
      ∃ X U, AtPlane J K p q X U ∧ X ≠ x := by
  by_contra! all
  have m : b ∉ ends (bothSet (signal J K p)) :=
    fun r => not_pin (Or.inr (Or.inl (Or.inr r)))
  obtain ⟨i,ii,si⟩ := (unpinned both m).1 h v.hb
  obtain ⟨j,⟨ij,jb⟩,sj⟩ := (unpinned both m).1 i ii.2
  have jj : j ∈ Ioo h b := ⟨ii.1.trans ij,jb⟩
  have on (k) (mem : k ∈ Ioo h b) (sk : k ∈ bothSet (signal J K p)) :
      ∃ Z, AtPlane J K p k x Z := by
    have ok := site sk.1 (v.front k ⟨v.dh.trans mem.1,mem.2⟩)
    have eq := all k mem sk _ _ ok
    rw [eq] at ok
    exact ⟨_,ok⟩
  obtain ⟨a,mi⟩ := on i ii si
  obtain ⟨c,mj⟩ := on j jj sj
  have ne := v.faithful.distinct mi mj ij (by linarith only [v.dh,ii.1,jb,v.bp,v.pd])
  rcases Clean.movable v.clean (near_mark mi (isOpen_Ioo.mem_nhds ii))
    (near_mark mj (isOpen_Ioo.mem_nhds jj)) ne one_ne_zero x with l|r
  · exact zero_only mi si all l
  exact zero_only mj sj all r

end
end Tame.Level
end

/-! ## Intrexagon.CamMotion -/
section

/-!
# Centering the camera at a moving sight line

The horizontal coordinate of B is initially zero. A small positive
slope through B points towards a displaced higher mark. The new camera
keeps B at zero and gives a positive displacement to the lower mark D.
-/
namespace Tame.Level.Pan
open Support Filter Topology Set Placed Horizontal
noncomputable section

def cam (J : Camera) (z s : ℝ) : Camera := ⟨J.L,J.X + (s*z) • J.L,J.Y⟩
def den (r y : ℝ) := 1 - r*y
def alt (r y : ℝ) := y / den r y
def project (z s r y X : ℝ) := (X+s*(z-y))/den r y

variable {J : Camera} {K : Knot} {p v i z s r y X : ℝ}

theorem unchanged (g : signal J K p v = 0) (z s : ℝ) :
    signal (cam J z s) K v = signal J K p := by
  funext u
  change J.Y (ray K v u) = J.Y (ray K p u)
  rw [change_origin K p,map_sub,show J.Y (ray K p v) = 0 from g,sub_zero]

theorem adjust (g : signal J K p v = 0) (hs : J.X (ray K p v) = s*(1-z*r))
    (hr : J.L (ray K p v) = r) (m : AtPlane J K p i X y) (live : 0 < den r y) :
    AtPlane (cam J z s) K v i (project z s r y X) (alt r y) := by
  refine ⟨div_pos m.height live,?_,?_,by rw [unchanged g]; exact m.level⟩
  · change y / den r y * J.L (ray K v i) = 1
    rw [change_origin K p,map_sub,hr,div_mul_eq_mul_div,div_eq_iff live.ne']
    unfold den
    linarith only [m.denom]
  · simp only [alt,project,cam,add_apply,
      smul_apply,smul_eq_mul]
    rw [change_origin K p,map_sub,map_sub,hs,hr,div_mul_eq_mul_div]
    congr 1
    linear_combination m.horiz + s*z*m.denom

theorem centered (g : signal J K p v = 0) (hs : J.X (ray K p v) = s*(1-z*r))
    (hr : J.L (ray K p v) = r) (m : AtPlane J K p i 0 z) (live : 0 < den r z) :
    AtPlane (cam J z s) K v i 0 (alt r z) := by
  simpa only [project,sub_self,mul_zero,add_zero,zero_div] using adjust g hs hr m live

theorem higher (g : signal J K p v = 0) (hs : J.X (ray K p v) = s*(1-z*r))
    (hr : J.L (ray K p v) = r) (m : AtPlane J K p i X y) (live : 0 < den r y)
    (eq : X = s*(y-z)) : AtPlane (cam J z s) K v i 0 (alt r y) := by
  have e : project z s r y X = 0 := by unfold project; rw [eq]; ring
  rw [← e]
  exact adjust g hs hr m live

variable {w a b : ℕ → ℝ}

theorem limits (cr : Tendsto a atTop (𝓝 0)) (cy : Tendsto b atTop (𝓝 y)) :
    (∀ᶠ n in atTop, 0 < den (a n) (b n)) ∧
    Tendsto (fun n => alt (a n) (b n)) atTop (𝓝 y) := by
  have h : Tendsto (fun n => den (a n) (b n)) atTop (𝓝 1) := by
    simpa only [den,zero_mul,sub_zero] using (cr.mul cy).const_sub 1
  exact ⟨h.eventually (lt_mem_nhds one_pos),
    by simpa only [div_one,alt,Pi.div_def] using cy.div h one_ne_zero⟩

theorem lim_project (z y X : ℝ) (cs : Tendsto w atTop (𝓝 0))
    (cr : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => project z (w n) (a n) y X) atTop (𝓝 X) := by
  have h : Tendsto (fun n => den (a n) y) atTop (𝓝 1) := by
    simpa only [den,zero_mul,sub_zero] using (cr.mul_const y).const_sub 1
  simpa only [zero_mul,add_zero,div_one,project,Pi.div_def] using
    ((cs.mul_const (z-y)).const_add X).div h one_ne_zero

theorem slopes (m : Small w) (cy : Tendsto b atTop (𝓝 y)) (h : z < y) :
    ∃ u : ℕ → ℝ, Small u ∧ ∀ᶠ n in atTop, w n = u n*(b n-z) := by
  have pos : 0 < (y-z)/2 := half_pos (sub_pos.mpr h)
  have lt : (y-z)/2 < y-z := half_lt_self (sub_pos.mpr h)
  let d n := max ((y-z)/2) (b n-z)
  have pd n : 0 < d n := pos.trans_le (le_max_left _ _)
  have cd : Tendsto d atTop (𝓝 (y-z)) := by
    simpa only [max_eq_right lt.le] using
      (tendsto_const_nhds (x := (y-z)/2)).max (cy.sub_const z)
  refine ⟨fun n => w n / d n,⟨?_,fun n => div_pos (m.2 n) (pd n)⟩,?_⟩
  · simpa only [zero_div,Pi.div_def] using m.1.div cd (sub_pos.mpr h).ne'
  filter_upwards [(cy.sub_const z).eventually (lt_mem_nhds lt)] with n hn
  dsimp only [d]
  rw [max_eq_right (le_of_lt hn),div_mul_cancel₀ _ (pos.trans hn).ne']

theorem viewers (plus : Plus (J.X ∘ ray K p) p)
    (flat : ∀ᶠ i in 𝓝 p, signal J K p i = 0) (z : ℝ) (m : Small w) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 p) ∧
      Tendsto (fun n => J.L (ray K p (u n))) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, signal J K p (u n) = 0 ∧
        J.X (ray K p (u n)) = w n * (1-z*J.L (ray K p (u n))) := by
  let d i := 1-z*J.L (ray K p i)
  let slope i := J.X (ray K p i) / max (1/2) (d i)
  have cp : Continuous (ray K p) := K.continuous.sub continuous_const
  have cd : Continuous d := continuous_const.sub (continuous_const.mul (J.L.continuous.comp cp))
  have pos (i) : 0 < max (1/2) (d i) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have cs : Continuous slope :=
    (J.X.continuous.comp cp).div (continuous_const.max cd) (fun i => (pos i).ne')
  have pp : Plus slope p := plus.mono fun i h => div_pos h (pos i)
  have zero : slope p = 0 := by simp [slope,ray]
  obtain ⟨u,cu,e⟩ := (pp.can one_pos).approach zero cs m.1 m.2
  have cl : Tendsto (fun n => J.L (ray K p (u n))) atTop (𝓝 0) := by
    have c := ((J.L.continuous.comp cp).tendsto p).comp cu
    simpa only [Function.comp_def,ray,sub_self,map_zero] using c
  have wide : 1/2 < d p := by norm_num [d,ray]
  refine ⟨u,cu,cl,?_⟩
  filter_upwards [e,cu.eventually flat,cu.eventually ((cd.tendsto p).eventually (lt_mem_nhds wide))]
    with n hn hn' hd
  refine ⟨hn',?_⟩
  unfold slope at hn
  have pd := pos (u n)
  rw [max_eq_right hd.le] at hn pd
  rw [mul_one] at hn
  exact (div_eq_iff pd.ne').mp hn

end
end Tame.Level.Pan
end

/-! ## Intrexagon.MovingGap -/
section

/-!
# A changing viewer supplies the missing horizontal variation

The two gap marks have the same limiting parameter. We choose the viewer
by the intermediate value theorem, preserving the signal of every mark.
The gap calculation allows all six in-plane coordinates to converge.
-/
namespace Tame.Level.Pan
open Support Filter Topology Set Placed Minor
noncomputable section

variable {J : Camera} {K : Knot} {p d h b q e y z A U M Y t : ℝ}

theorem last_step (dh : d < h) (hq : h < q) (qb : q < b) (bp : b < p) (pd : p < d+1)
    (mb : AtPlane J K p b 0 z) (mq : AtPlane J K p q A U)
    (mh : AtPlane J K p h 0 y) (md : AtPlane J K p d t e)
    (plus : Plus (signal J K p) b) (sw : Switch (signal J K p) q 1)
    (pm : 0 < M) (py : 0 < Y)
    (test : Test (Gap.model A A (U-z) (U-z) (y-z) (z-e) M Y 1 0 t)) :
    Minor.HasCertificate K := by
  apply Minor.HasCertificate.back
  exact gap_realize (back_order qb) (back_order hq) (back_order dh) (back_lt_neg.mpr pd)
    (neg_lt_back_add.mpr bp) (back_on mb) (back_plus plus) (back_on mq) (back_on mq)
    (Or.inr ⟨rfl,back_switch sw⟩) (by simpa using back_on mh) (by simpa using back_on md) pm py test

theorem moving_gap (dh : d < h) (hq : h < q) (qb : q < b) (bp : b < p) (pd : p < d+1)
    (mb : AtPlane J K p b 0 z) (mq : AtPlane J K p q A U)
    (mh : Moves J K p h 0 y 1) (md : AtPlane J K p d 0 e)
    (plus : Plus (signal J K p) b) (sw : Switch (signal J K p) q 1)
    (toward : 0 < A) (ez : e < z) (zy : z < y)
    (shear : Plus (J.X ∘ ray K p) p)
    (flat : ∀ᶠ i in 𝓝 p, signal J K p i = 0) : Minor.HasCertificate K := by
  obtain ⟨w,small,⟨T⟩⟩ := mh.single
  obtain ⟨s,ss,eq⟩ := slopes small T.height zy
  obtain ⟨v,cv,cr,ok⟩ := viewers shear flat z ss
  let r i := J.L (ray K p (v i))
  have hi := sub_pos.mpr zy
  have lo := sub_pos.mpr ez
  obtain ⟨pz,cz⟩ := limits cr (tendsto_const_nhds (x := z))
  obtain ⟨py,cy⟩ := limits cr T.height
  obtain ⟨pe,ce⟩ := limits cr (tendsto_const_nhds (x := e))
  obtain ⟨pu,cu⟩ := limits cr (tendsto_const_nhds (x := U))
  have ca := lim_project z U A ss.1 cr
  have ct := lim_project z e 0 ss.1 cr
  have pt : ∀ᶠ i in atTop, 0 < project z (s i) (r i) e 0 := by
    filter_upwards [pe] with i live
    exact div_pos (by rw [zero_add]; exact mul_pos (ss.2 i) lo) live
  obtain ⟨M,g,pm,pg,test⟩ := Gap.limit (R := 1) (W := 0) (c := A) toward hi lo
    zero_le_one (add_zero _) (by simpa using toward) ca ca (cu.sub cz) (cu.sub cz)
    (cy.sub cz) (cz.sub ce) ct pt
  suffices ∀ᶠ _i : ℕ in atTop, Minor.HasCertificate K from this.exists.choose_spec
  filter_upwards [test,pt,pz,py,pe,pu,ok,eq,T.time.eventually (lt_mem_nhds dh),
    T.time.eventually (gt_mem_nhds hq),cv.eventually (lt_mem_nhds bp),
    cv.eventually (gt_mem_nhds pd)] with i check small' lz ly le lu o ee di iq bv vd
  have hs : J.X (ray K p (v i)) = s i*(1-z*r i) := o.2
  have sig := unchanged o.1 z (s i)
  have ti : AtPlane J K p (T.u i) (w i) (T.h i) := by
    simpa only [zero_add,one_mul] using T.mark i
  exact last_step di iq qb bv vd (centered o.1 hs rfl mb lz)
    (adjust o.1 hs rfl mq lu) (higher o.1 hs rfl ti ly ee) (adjust o.1 hs rfl md le)
    (by rwa [sig]) (by rwa [sig]) pm (mul_pos pg small') check

end
end Tame.Level.Pan
end

/-! ## Intrexagon.RemoteFree -/
section

/-!
# A remote two-sign mark is forced onto the countable list

Either the lower mark moves towards the second two-sign mark, or the
upper mark moves and the viewer follows the new sight line.
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t d h b x e y z s q A U c : ℝ}

theorem NoTies.pan (r : NoTies J K p t) (m : AtPlane J K p d x e) (nz : s ≠ 0) :
    Moves (reframe J s x) K p d 0 e 1 ∨ Plus ((reframe J s x).X ∘ ray K p) p := by
  have md (u) : keep (signal J K p) u ∈ catalog (signal J K p) t :=
    Or.inl (mem_range_self _)
  have pp : signal J K p p = 0 := by simp [signal,ray]
  have sep : (J.L ∘ K.curve) d ≠ (J.L ∘ K.curve) p := by
    intro eq
    have h := positive m
    simp only [ray,map_sub,show J.L (K.curve d) = J.L (K.curve p) from eq,
      sub_self,lt_self_iff_false] at h
  have po : value (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) p = 0 := by
    simp [through_apply,signed,ray]
  have eq := (through_apply J K p x d).trans (on_line m)
  rcases Clean.one r (md d) (md p) po sep ⟨m.level,id,id⟩ ⟨pp,id,id⟩ eq po with lo|hi
  · left
    have f : Free (reframe J s x) K p d (change x s x) e := by
      intro S l
      have vv : Varies (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x)
          (keep (signal J K p) d ∩ S) d := by
        refine ⟨(lo.1.and_eventually l).mono ?_,(lo.2.and_eventually l).mono ?_⟩
        all_goals exact fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩
      have mv := Varies.moves (S := keep (signal J K p) d ∩ S) m (fun _ h => h.1.1) vv nz x
      have sub : sites (reframe J s x) K p (keep (signal J K p) d ∩ S) ⊆
          sites (reframe J s x) K p S := by
        rintro _ ⟨u,j,k⟩
        exact ⟨u,j.2,k⟩
      exact ⟨mv.1.mono (fun _ h => ⟨sub h.1,h.2⟩),mv.2.mono (fun _ h => ⟨sub h.1,h.2⟩)⟩
    simpa only [change,sub_self,mul_zero] using f.both.2
  right
  simp only [Varies,through_apply] at hi
  have same (u : ℝ) : ((reframe J s x).X ∘ ray K p) u = s*signed J K p x u := by
    simp [reframe,signed]
  rcases nz.lt_or_gt with n|a
  · exact hi.1.mono fun u g => (same u).symm ▸ mul_pos_of_neg_of_neg n g.2
  exact hi.2.mono fun u g => (same u).symm ▸ mul_pos a g.2

theorem Remote.unlisted_pos (v : Remote J K p t d h b x e y z)
    (hq : h < q) (qb : q < b) (mq : AtPlane J K p q A U) (ne : A ≠ x)
    (plus : Plus (signal J K p) b) (sw : Switch (signal J K p) q 1)
    (flat : ∀ᶠ u in 𝓝 p, signal J K p u = 0) : Minor.HasCertificate K := by
  have nz := inv_ne_zero (sub_ne_zero.mpr ne)
  let R := reframe J (A-x)⁻¹ x
  have zero : change x (A-x)⁻¹ x = 0 := by simp [change]
  have mb := reframed v.mid (A-x)⁻¹ x
  have mh := reframed v.upper (A-x)⁻¹ x
  have md := reframed v.lower (A-x)⁻¹ x
  have mq' : AtPlane R K p q 1 U := by
    simpa only [change,inv_mul_cancel₀ (sub_ne_zero.mpr ne)] using reframed mq (A-x)⁻¹ x
  rw [zero] at mb mh md
  by_cases low : Moves R K p d 0 e 1
  · apply Minor.HasCertificate.back
    exact gap_positive (back_order qb) (back_order hq) (back_order v.dh)
      (back_lt_neg.mpr v.pd) (neg_lt_back_add.mpr v.bp) (back_on mb) (back_plus plus) (back_on mq')
      (back_on mq') (Or.inr ⟨rfl,back_switch sw⟩) (back_on mh) low.back zero_lt_one v.high v.low
  have viewer := (v.clean.pan v.lower nz).resolve_left low
  have high := v.clean.one v.lower v.upper (v.low.trans v.high).ne nz
  rw [zero] at high
  have move := (high.resolve_left (fun m => low m.both.2)).both.2
  exact Pan.moving_gap v.dh hq qb v.bp v.pd mb mq' move md plus sw zero_lt_one v.low v.high viewer flat

theorem Remote.pin (v : Remote J K p t d h b x e y z)
    (both : b ∈ bothSet (signal J K p)) (flat : ∀ᶠ u in 𝓝 p, signal J K p u = 0)
    (absent : ¬ Minor.HasCertificate K) : b ∈ pins (signal J K p) t := by
  by_contra un
  obtain ⟨q,⟨hq,qb⟩,sq,A,U,mq,ne⟩ := v.partner un both
  apply absent
  rcases both_switch sq with pos | neg
  · exact v.unlisted_pos hq qb mq ne both.2.1 pos flat
  exact v.flip.unlisted_pos hq qb (flip_mark mq) ne (by simpa [opposite_signal] using both.2.2)
    (by rw [opposite_signal]; exact switch_flip neg) (by simpa [opposite_signal] using flat)

/-- The remote-point lemma, without a listing hypothesis. -/
theorem Remote.conclusion (v : Remote J K p t d h b x e y z)
    (both : b ∈ bothSet (signal J K p)) (flat : ∀ᶠ u in 𝓝 p, signal J K p u = 0)
    (bc : b < c) (cp : c ≤ p) (front : ∀ u ∈ Ioo b c, 0 < J.L (ray K p u))
    (absent : ¬ Minor.HasCertificate K) :
    Restricted (signal J K p) d h b c ∨ Restricted (-(signal J K p)) d h b c :=
  v.listed (v.pin both flat absent) both bc cp front absent

end
end Tame.Level
end

/-! ## Intrexagon.FlatAccess -/
section

/-!
# Matching an arbitrary nearby horizontal coordinate in a flat block

Freeness on small source neighborhoods suffices. The other endpoint of
the match need not vary continuously with its horizontal coordinate.
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t i j x z y : ℝ} {V W : Set ℝ}

theorem site_eq (m : AtPlane J K p i x z) : planeSites J K p i = (x,z) := by
  have e := (eq_inv_of_mul_eq_one_left m.denom).symm
  simp only [planeSites,e,m.horiz]

theorem site_pos (m : AtPlane J K p i x z) : ∀ᶠ u in 𝓝 i, 0 < J.L (ray K p u) :=
  ((J.L.continuous.comp (K.continuous.sub (continuous_const (y := K.curve p)))).tendsto
      i).eventually (lt_mem_nhds (positive m))

theorem Free.cover (f : Free J K p i x z) (m : AtPlane J K p i x z)
    (flat : ∀ᶠ u in 𝓝 i, signal J K p u = 0)
    (hh : V ∈ 𝓝 i) (hw : W ∈ 𝓝 z) :
    ∀ᶠ v in 𝓝 x, ∃ u ∈ V, ∃ y ∈ W, AtPlane J K p u v y := by
  have alt : ∀ᶠ u in 𝓝 i, (planeSites J K p u).2 ∈ W := ((continuous_snd.tendsto (x,z)).comp (lim_planeSites m)) hw
  have win : ∀ᶠ u in 𝓝 i, u ∈ V ∧ signal J K p u = 0 ∧
      0 < J.L (ray K p u) ∧ (planeSites J K p u).2 ∈ W :=
    (eventually_mem_set.mpr hh).and (flat.and ((site_pos m).and alt))
  obtain ⟨a,b,hi,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp win
  have mv := f _ (isOpen_Ioo.mem_nhds hi)
  obtain ⟨w,⟨u,hu,on⟩,lt⟩ := mv.1.exists
  obtain ⟨r,⟨v,hv,en⟩,gt⟩ := mv.2.exists
  let X i := (planeSites J K p i).1
  have cr : Continuous (ray K p) := K.continuous.sub continuous_const
  have c : ContinuousOn X (Ioo a b) := by
    exact ((J.L.continuous.comp cr).continuousOn.inv₀
      (fun i k => (sub k).2.2.1.ne')).mul (J.X.continuous.comp cr).continuousOn
  have lo : X u < x := by unfold X; rw [site_eq on]; exact lt
  have high : x < X v := by unfold X; rw [site_eq en]; exact gt
  filter_upwards [Icc_mem_nhds lo high] with s hs
  obtain ⟨q,hq,eq⟩ := isPreconnected_Ioo.intermediate_value hu hv c hs
  obtain ⟨qv,qz,qp,qw⟩ := sub hq
  exact ⟨q,qv,_,qw,eq ▸ site qz qp⟩

theorem Free.unframe (f : Free (reframe J 1 x) K p i (change x 1 x) z) :
    Free J K p i x z := by
  intro W w
  let g : Pt → Pt := fun u => (u.1+x,u.2)
  have cg : Continuous g := (continuous_fst.add continuous_const).prodMk continuous_snd
  have eq : g (change x 1 x,z) = (x,z) := by simp [change,g]
  have mono (v : Pt) (on : v ∈ sites (reframe J 1 x) K p W) : g v ∈ sites J K p W := by
    obtain ⟨u,h,m⟩ := on
    refine ⟨u,h,m.height,m.denom,?_,m.level⟩
    have de : v.2 * J.L (ray K p u) = 1 := m.denom
    have hz := m.horiz
    simp [reframe,mul_sub] at hz
    rw [mul_left_comm v.2 x,de,mul_one] at hz
    change v.2 * J.X (ray K p u) = v.1 + x
    linarith
  have near : Tendsto g (𝓝 (change x 1 x,z)) (𝓝 (x,z)) := eq ▸ cg.tendsto _
  constructor
  · apply near.frequently
    apply (f W w).1.mono
    exact fun v h => ⟨mono v h.1,by simpa [g,change] using h.2⟩
  apply near.frequently
  apply (f W w).2.mono
  exact fun v h => ⟨mono v h.1,by simpa [g,change] using h.2⟩

theorem NoTies.free_here (r : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y) (pin : i ∈ pins (signal J K p) t) :
    Free J K p j x y := (r.free m n ne pin one_ne_zero).unframe

theorem NoTies.one_here (r : NoTies J K p t) (m : AtPlane J K p i x z)
    (n : AtPlane J K p j x y) (ne : z ≠ y) : Free J K p i x z ∨ Free J K p j x y :=
  (r.one m n ne one_ne_zero).imp Free.unframe Free.unframe

end
end Tame.Level
end

/-! ## Intrexagon.FullGuard -/
section

/-!
# A full backward pair with excursions of both signs

All oppositely ordered pairs interleaved with it on this plane are
flat at both ends. This is a consequence of the basic crossing tests.
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

def Flat (g : ℝ → ℝ) (u : ℝ) := ∀ᶠ v in 𝓝 u, g v = 0

theorem flat_iff {g : ℝ → ℝ} {u : ℝ} : Flat g u ↔ ¬Plus g u ∧ ¬Minus g u := by
  simp only [Flat,Plus,Minus,not_frequently,not_lt]
  constructor
  · intro f
    exact ⟨f.mono (fun _ eq => eq.le),f.mono (fun _ eq => eq.ge)⟩
  rintro ⟨l,r⟩
  exact (l.and r).mono (fun _ h => h.1.antisymm h.2)

theorem Flat.neg {g : ℝ → ℝ} {u : ℝ} (h : Flat g u) : Flat (-g) u := by
  simpa [Flat] using h

theorem Flat.not_both {g : ℝ → ℝ} {u : ℝ} (h : Flat g u) (b : u ∈ bothSet g) :
    False := (flat_iff.mp h).1 b.2.1

structure Guard (J : Camera) (K : Knot) (p b d x z w : ℝ) : Prop where
  rule : Rules J K p
  absent : ¬ Minor.HasCertificate K
  bd : b < d
  dp : d < p
  first : AtPlane J K p b x z
  last : AtPlane J K p d x w
  ht : w < z
  full : Full (signal J K p) d b
  both : Brackets (signal J K p) (Ioo b d)

variable {J : Camera} {K : Knot} {p a b h d x X e z y w : ℝ}

theorem Guard.flat (v : Guard J K p b d x z w) (ab : a < b) (bh : b < h) (hd : h < d)
    (pa : p < a+1) (ma : AtPlane J K p a X e) (mh : AtPlane J K p h X y) (ey : e < y) :
    Flat (signal J K p) a ∧ Flat (signal J K p) h := by
  have lk : Linked J K a b h d p := ⟨⟨ab,bh,hd,v.dp,pa⟩,X,x,e,z,y,w,
    ma,v.first,mh,v.last,ey,v.ht⟩
  obtain ⟨⟨u,⟨bu,ud⟩,nu⟩,⟨i,⟨bi,id⟩,pi⟩⟩ := v.both
  have no : ¬ Far (signal J K p) a h := fun f =>
    v.absent (v.rule _ _ _ _ lk (Or.inl (Support.after mh.level f v.full bi id pi)))
  have yes : ¬ Far (-(signal J K p)) a h := fun f =>
    v.absent (v.rule _ _ _ _ lk (Or.inr (Support.after (by simp [mh.level])
      f v.full.neg bu ud (by simpa using nu))))
  simp only [Far,not_or,plus_neg,minus_neg] at no yes
  exact ⟨flat_iff.mpr ⟨no.1,yes.1⟩,flat_iff.mpr ⟨yes.2,no.2⟩⟩

theorem Guard.incoming (v : Guard J K p b d x z w) (bh : b < h) (hd : h < d)
    (pb : p < b+1) (mh : AtPlane J K p h x y) (zy : z < y)
    (flat : Flat (signal J K p) h) (free : Free J K p h x y) :
    ∀ᶠ u in 𝓝 b, u < b → signal J K p u = 0 → Flat (signal J K p) u := by
  obtain ⟨a,za,ay⟩ := exists_between zy
  have cover := free.cover mh flat (Ioo_mem_nhds bh hd) (Ioi_mem_nhds ay)
  have near := lim_planeSites v.first
  have proj := ((continuous_fst.tendsto (x,z)).comp near).eventually cover
  have below := ((continuous_snd.tendsto (x,z)).comp near).eventually (gt_mem_nhds za)
  filter_upwards [site_pos v.first,proj,below,Ioi_mem_nhds (show p-1 < b by linarith)]
    with u pos hit low pu ub zero
  obtain ⟨i,⟨bi,id⟩,alt,hi,on⟩ := hit
  exact (v.flat ub bi id (sub_lt_iff_lt_add.mp pu) (site zero pos) on
    (lt_trans low (show a < alt from hi))).1

theorem Guard.outgoing (v : Guard J K p b d x z w) (ab : a < b)
    (pa : p < a+1) (ma : AtPlane J K p a x e) (ez : e < z)
    (flat : Flat (signal J K p) a) (free : Free J K p a x e) :
    ∀ᶠ u in 𝓝 b, b < u → signal J K p u = 0 → Flat (signal J K p) u := by
  obtain ⟨r,er,rz⟩ := exists_between ez
  have cover := free.cover ma flat (Ioo_mem_nhds (show p-1 < a by linarith) ab) (Iio_mem_nhds er)
  have near := lim_planeSites v.first
  have proj := ((continuous_fst.tendsto (x,z)).comp near).eventually cover
  have above := ((continuous_snd.tendsto (x,z)).comp near).eventually (lt_mem_nhds rz)
  filter_upwards [site_pos v.first,proj,above,Iio_mem_nhds v.bd]
    with u pos hit high ud bu zero
  obtain ⟨i,⟨pi,ib⟩,alt,hi,on⟩ := hit
  exact (v.flat ib bu ud (by linarith) on (site zero pos)
    (lt_trans (show alt < r from hi) high)).2

variable {g : ℝ → ℝ} {t : ℝ}

theorem Left.only (l : Left g b) (cg : Continuous g) (z : g b = 0)
    (hf : ∀ᶠ u in 𝓝 b, u < b → g u = 0 → Flat g u) :
    b ∈ pins g t ∧ ¬Left (-g) b := by
  obtain ⟨a,d,⟨ab,bd⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
  have pos (u) (m : u ∈ Ioo a b) : 0 < g u := by
    by_contra! no
    obtain ⟨i,⟨ui,ib⟩,pi⟩ := l u m.2
    obtain ⟨q,⟨uq,qi⟩,qz,_,plus⟩ := left_endpoint (t := t) cg ui no pi
    have qb := qi.trans ib
    have ff := sub (show q ∈ Ioo a d from ⟨m.1.trans_le uq,qb.trans bd⟩)
    exact (flat_iff.mp (ff qb qz)).1 plus
  refine ⟨pin_left z ab (fun u h => (pos u h).ne'),?_⟩
  intro n
  obtain ⟨i,m,neg⟩ := n _ ab
  exact (pos i m).asymm (by simpa using neg)

theorem Right.only (r : Right g b) (cg : Continuous g) (z : g b = 0)
    (hf : ∀ᶠ u in 𝓝 b, b < u → g u = 0 → Flat g u) :
    b ∈ pins g t ∧ ¬Right (-g) b := by
  obtain ⟨a,d,⟨ab,bd⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
  have pos (u) (m : u ∈ Ioo b d) : 0 < g u := by
    by_contra! no
    obtain ⟨i,⟨bi,iu⟩,pi⟩ := r u m.1
    obtain ⟨q,⟨iq,qu⟩,qz,_,plus⟩ := right_endpoint (t := t) cg iu pi no
    have bq := bi.trans iq
    have ff := sub (show q ∈ Ioo a d from ⟨ab.trans bq,qu.trans_lt m.2⟩)
    exact (flat_iff.mp (ff bq qz)).1 plus
  refine ⟨pin_right z bd (fun u h => (pos u h).ne'),?_⟩
  intro n
  obtain ⟨i,m,neg⟩ := n _ bd
  exact (pos i m).asymm (by simpa using neg)

end
end Tame.Level
end

/-! ## Intrexagon.HingeExclusion -/
section

/-!
# The hinge exclusion

The full backward pair forces both ends of an interleaving forward pair
to be flat. Variation at just one of those ends isolates the hinge on
one side. The now listed hinge forces variation at every other mark on
the same sight line.
-/
namespace Tame.Level
open Support Filter Topology Set Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t a b h d x e z y w : ℝ}

theorem Guard.pin (v : Guard J K p b d x z w) (r : NoTies J K p t)
    (ab : a < b) (bh : b < h) (hd : h < d) (pa : p < a+1)
    (ma : AtPlane J K p a x e) (mh : AtPlane J K p h x y) (ez : e < z) (zy : z < y)
    (l : Left (signal J K p) b) (n : Right (-(signal J K p)) b) :
    b ∈ pins (signal J K p) t ∧ ¬Left (-(signal J K p)) b := by
  have flat := v.flat ab bh hd pa ma mh (ez.trans zy)
  have hit (f : Free J K p h x y) := l.only (t := t) (continuous_signal J K p) v.first.level
    (v.incoming bh hd (by linarith) mh zy flat.2 f)
  rcases r.one_here ma mh (ez.trans zy).ne with lo|hi
  · have near := v.outgoing ab pa ma ez flat.1 lo
    have pin : b ∈ pins (-(signal J K p)) t := by
      refine (n.only (continuous_signal J K p).neg (by simp [v.first.level]) ?_).1
      filter_upwards [near] with i k bi eq
      exact (k bi (by simpa using eq)).neg
    rw [pins_neg] at pin
    exact hit (r.free_here v.first mh zy.ne pin)
  exact hit hi

theorem NoTies.hinge (r : NoTies J K p t) (f : Faithful J) (rules : Rules J K p)
    (absent : ¬ Minor.HasCertificate K)
    (ab : a < b) (bh : b < h) (hd : h < d) (dp : d < p) (pa : p < a+1)
    (ma : AtPlane J K p a x e) (mb : AtPlane J K p b x z) (mh : AtPlane J K p h x y)
    (md : AtPlane J K p d x w) (ez : e < z) (zy : z < y) (wz : w < z)
    (l : Left (signal J K p) b) (n : Right (-(signal J K p)) b)
    (occ : ∃ i ∈ Ioo b d, 0 < signal J K p i)
    (front : ∀ u ∈ Ioo b h, 0 < J.L (ray K p u)) :
    ¬Left (-(signal J K p)) b ∧ ∀ i ∈ Ioo b h, signal J K p i ≤ 0 := by
  have bd := bh.trans hd
  have full : Full (signal J K p) d b :=
    ⟨Or.inr ((plus_neg _ _).mp n.plus),Or.inr ((minus_neg _ _).mpr l.plus)⟩
  have guard : Guard J K p b d x z w :=
    ⟨rules,absent,bd,dp,mb,md,wz,full,by simpa [Brackets] using And.intro (n d bd) occ⟩
  obtain ⟨pin,no⟩ := guard.pin r ab bh hd pa ma mh ez zy l n
  refine ⟨no,?_⟩
  rintro i ⟨bi,ih⟩
  by_contra! pi
  obtain ⟨q,⟨iq,qh⟩,zero,pq,plus⟩ :=
    edge_right (t := t) (continuous_signal J K p) ih pi mh.level
  have lt := qh.lt_of_ne fun eq => r.distinct mb mh zy.ne pin (eq ▸ pq)
  have bq := bi.trans iq
  obtain ⟨X,u,mq⟩ : ∃ X u, AtPlane J K p q X u :=
    ⟨_,_,site zero (front q ⟨bq,lt⟩)⟩
  have ne := r.away f mb mq pin pq bq (by linarith)
  obtain ⟨B,Q,_,_,th,td⟩ := r.unit_frame mb mq mh md pin ne zy.ne wz.ne'
  have sw : Switch (signal J K p) b 1 := switch_pos.mpr (Or.inr ⟨l,n⟩)
  exact absent (Hinge.inscribed bq lt hd dp (by linarith) B sw
    Q plus th.both.1 td.both.2 zy wz)

end
end Tame.Level
end

/-! ## Intrexagon.SingleSigns -/
section

/-!
# From the two nonoscillating signs to separation by an actual plane

The strict excursions in both halves are part of the conclusion.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t x z : ℝ} {g : ℝ → ℝ} {L : View.Form}

theorem separate_of_sides (l : Left (-g) t) (r : Right g t) (no : ¬ Oscillates g t)
    (eq : g = View.height K t L) : View.Separates K t L := by
  have nl : ¬ Left g t := fun h => no (left_osc h l)
  have nr : ¬ Right (-g) t := fun h => no (right_osc r h)
  unfold Left at nl
  unfold Right at nr
  push Not at nl nr
  obtain ⟨a,at',hl⟩ := nl
  obtain ⟨b,tb,hr⟩ := nr
  constructor
  · refine ⟨min (t-a) (b-t),lt_min (sub_pos.mpr at') (sub_pos.mpr tb),?_,?_⟩
    · rintro i ⟨h,k⟩
      rw [← eq]
      exact hl i ⟨by linarith only [h,min_le_left (t-a) (b-t)],k⟩
    rintro i ⟨h,k⟩
    rw [← eq]
    simpa using hr i ⟨h,by linarith only [k,min_le_right (t-a) (b-t)]⟩
  · rw [← eq]
    simpa using ((nhdsLT_basis t).frequently_iff (q := fun i => 0 < (-g) i)).mpr l
  · rw [← eq]
    exact (nhdsGT_basis t).frequently_iff.mpr r

theorem signal_eq (m : AtPlane J K p t x z) : signal J K p = View.height K t J.Y := by
  funext u
  change J.Y (ray K p u) = J.Y (ray K t u)
  rw [Horizontal.change_origin K p t,map_sub,show J.Y (ray K p t) = 0 from m.level,sub_zero]

theorem separate (m : AtPlane J K p t x z) (both : t ∈ bothSet (signal J K p))
    (no : ¬ Oscillates (signal J K p) t) :
    ∃ L : View.Form, View.Separates K t L := by
  rcases both_cases both with ⟨l,n⟩|⟨r,n⟩|⟨l,n⟩|⟨l,r⟩
  · exact (no (left_osc l n)).elim
  · exact (no (right_osc r n)).elim
  · have no' : ¬ Oscillates (-(signal J K p)) t :=
      fun h => no (by simpa using osc_neg h)
    exact ⟨-J.Y,separate_of_sides (by simpa only [neg_neg] using l) n no'
      (by rw [signal_eq m]; rfl)⟩
  exact ⟨J.Y,separate_of_sides l r no (signal_eq m)⟩

theorem Remote.no_osc {d h b e y : ℝ} (v : Remote J K p t d h b x e y z)
    (pin : b ∈ pins (signal J K p) t)
    (absent : ¬ Minor.HasCertificate K) : ¬ Oscillates (signal J K p) b := by
  rintro (l|r)
  · have a : Left (signal J K p) b := fun _ k => (l _ k).2
    have n : Left (-(signal J K p)) b := fun _ k => by simpa using (l _ k).1
    exact absent (v.left pin a n)
  have near := site_pos v.mid
  obtain ⟨a,c,⟨ab,bc⟩,sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem near (Iio_mem_nhds v.bp))
  obtain ⟨i,⟨bi,ic⟩,pos⟩ := (r c bc).2
  have n : Right (-(signal J K p)) b := fun _ k => by simpa using (r _ k).1
  exact absent (v.after pin (Or.inl (Or.inr r)) n bi (sub ⟨ab.trans bi,ic⟩).2
    (fun u hu => (sub ⟨ab.trans hu.1,hu.2.trans ic⟩).1) pos)

end
end Tame.Level
end

/-! ## Intrexagon.RayHeight -/
section

/-!
# A height comparison is a return on the actual line of sight

Positive scalar multiples point towards the viewer. A lower mate is
on the opposite ray from the viewer, with no dependence on the camera.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def Lower (J : Camera) (K : Knot) (p x z i : ℝ) :=
  ∃ y < z, AtPlane J K p i x y

def Higher (J : Camera) (K : Knot) (p x z i : ℝ) :=
  ∃ y > z, AtPlane J K p i x y

variable {J : Camera} {K : Knot} {p t x z i y r : ℝ}

theorem aligned (f : Faithful J) (m : AtPlane J K p t x z) (n : AtPlane J K p i x y) :
    y • ray K p i = z • ray K p t := by
  apply sub_eq_zero.mp
  apply f
  · rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,n.denom,m.denom,sub_self]
  · rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,n.horiz,m.horiz,sub_self]
  · rw [map_sub,map_smul,map_smul,show J.Y (ray K p i) = 0 from n.level,
      show J.Y (ray K p t) = 0 from m.level,smul_zero,smul_zero,sub_self]

theorem ray_ratio (f : Faithful J) (m : AtPlane J K p t x z) (n : AtPlane J K p i x y) :
    View.ray K t i = ((y-z)/y) • View.ray K t p := by
  have eq := aligned f m n
  have hi : View.ray K t i = ray K p i - ray K p t := Horizontal.change_origin K p t i
  have hp : View.ray K t p = -ray K p t := by simp [View.ray,ray]
  apply (smul_right_inj n.height.ne').mp
  rw [hi,hp,smul_sub,eq,smul_smul,mul_div_cancel₀ _ n.height.ne',sub_smul,smul_neg,smul_neg]
  abel

theorem Lower.below (a : Lower J K p x z i) (f : Faithful J) (m : AtPlane J K p t x z) :
    View.Below K t p i := by
  obtain ⟨y,lt,n⟩ := a
  exact ⟨_,div_neg_of_neg_of_pos (sub_neg.mpr lt) n.height,ray_ratio f m n⟩

theorem Higher.above (a : Higher J K p x z i) (f : Faithful J) (m : AtPlane J K p t x z) :
    View.Above K t p i := by
  obtain ⟨y,lt,n⟩ := a
  exact ⟨_,div_pos (sub_pos.mpr lt) n.height,ray_ratio f m n⟩

theorem mark_of_ray (m : AtPlane J K p t x z) (pos : 0 < J.L (ray K p i))
    (eq : View.ray K t i = r • View.ray K t p) :
    0 < 1-r ∧ AtPlane J K p i x (z/(1-r)) := by
  have e : ray K p i = (1-r) • ray K p t := by
    rw [sub_smul,one_smul]
    have a : ray K p i = View.ray K t i + ray K p t := by
      unfold View.ray ray
      abel
    rw [a,eq,show View.ray K t p = -ray K p t by simp [View.ray,ray],smul_neg,sub_eq_add_neg,
      add_comm]
  rw [e,map_smul,smul_eq_mul] at pos
  have live := pos_of_mul_pos_left pos (positive m).le
  refine ⟨live,div_pos m.height live,?_,?_,?_⟩
  · rw [e,map_smul,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ live.ne',m.denom]
  · rw [e,map_smul,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ live.ne',m.horiz]
  change J.Y (ray K p i) = 0
  rw [e,map_smul,show J.Y (ray K p t) = 0 from m.level,smul_zero]

theorem lower_iff (f : Faithful J) (m : AtPlane J K p t x z) (pos : 0 < J.L (ray K p i)) :
    Lower J K p x z i ↔ View.Below K t p i := by
  refine ⟨fun a => a.below f m,?_⟩
  rintro ⟨r,neg,eq⟩
  obtain ⟨live,n⟩ := mark_of_ray m pos eq
  refine ⟨_,(div_lt_iff₀ live).mpr ?_,n⟩
  linarith only [mul_neg_of_pos_of_neg m.height neg]

theorem higher_iff (f : Faithful J) (m : AtPlane J K p t x z) (pos : 0 < J.L (ray K p i)) :
    Higher J K p x z i ↔ View.Above K t p i := by
  refine ⟨fun a => a.above f m,?_⟩
  rintro ⟨r,h,eq⟩
  obtain ⟨live,n⟩ := mark_of_ray m pos eq
  refine ⟨_,(lt_div_iff₀ live).mpr ?_,n⟩
  linarith only [mul_pos m.height h]

def MateReturns (J : Camera) (K : Knot) (p t x z : ℝ) :=
  ((∃ᶠ i in 𝓝[<] t, Lower J K p x z i) ∧ (∃ᶠ i in 𝓝[>] t, Lower J K p x z i)) ∨
  ((∃ᶠ i in 𝓝[<] t, Lower J K p x z i) ∧ (∃ᶠ i in 𝓝[<] t, Higher J K p x z i)) ∨
  ((∃ᶠ i in 𝓝[>] t, Lower J K p x z i) ∧ (∃ᶠ i in 𝓝[>] t, Higher J K p x z i))

theorem returns_iff (f : Faithful J) (m : AtPlane J K p t x z) :
    MateReturns J K p t x z ↔ View.Returns K t p := by
  have l (s : Set ℝ) : (∃ᶠ i in 𝓝[s] t, Lower J K p x z i) ↔
      ∃ᶠ i in 𝓝[s] t, View.Below K t p i :=
    ⟨fun h => h.mono (fun _ a => a.below f m),
      fun h => (h.and_eventually (site_pos m |>.filter_mono nhdsWithin_le_nhds)).mono
        (fun _ q => (lower_iff f m q.2).mpr q.1)⟩
  have h (s : Set ℝ) : (∃ᶠ i in 𝓝[s] t, Higher J K p x z i) ↔
      ∃ᶠ i in 𝓝[s] t, View.Above K t p i :=
    ⟨fun h => h.mono (fun _ a => a.above f m),
      fun h => (h.and_eventually (site_pos m |>.filter_mono nhdsWithin_le_nhds)).mono
        (fun _ q => (higher_iff f m q.2).mpr q.1)⟩
  simp only [MateReturns,View.Returns,l,h]

end
end Tame.Level
end

/-! ## Intrexagon.MateSeparation -/
section

/-!
# Separation in the last three cases of the central return argument

The two same-side cases use the remote-point rule. For opposite sides
we choose the second mate late enough to be above the first. This is
where one must allow for an entire flat germ on the other side.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t x z : ℝ}

theorem mixed_left (r : NoTies J K p t) (f : Faithful J) (m : AtPlane J K p t x z)
    (tp : t < p) (pt : p < t+1) (absent : ¬ Minor.HasCertificate K)
    (low : ∃ᶠ i in 𝓝[<] t, Lower J K p x z i)
    (high : ∃ᶠ i in 𝓝[<] t, Higher J K p x z i) :
    ¬ Oscillates (signal J K p) t := by
  obtain ⟨a,at',sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (site_pos m)
      (Ioi_mem_nhds (show p-1 < t by linarith))))
  obtain ⟨d,⟨ad,dt⟩,e,ez,md⟩ := frequently_iff.mp low (Ioo_mem_nhdsLT at')
  obtain ⟨h,⟨dh,ht⟩,y,zy,mh⟩ := frequently_iff.mp high (Ioo_mem_nhdsLT dt)
  have pd : p < d+1 := sub_lt_iff_lt_add.mp (sub (show d ∈ Ioo a t from ⟨ad,dt⟩)).2
  have v : Remote J K p t d h t x e y z :=
    ⟨r,f,dh,ht,tp,pd,md,mh,m,ez,zy,fun u hu => (sub ⟨ad.trans hu.1,hu.2⟩).1⟩
  exact v.no_osc (center _ _) absent

theorem low_both (r : NoTies J K p t) (f : Faithful J) (m : AtPlane J K p t x z)
    (tp : t < p) (pt : p < t+1) (absent : ¬ Minor.HasCertificate K)
    (low : ∃ᶠ i in 𝓝[<] t, Lower J K p x z i)
    (other : ∃ᶠ i in 𝓝[>] t, Lower J K p x z i)
    (pos : Right (signal J K p) t) : ¬ Oscillates (signal J K p) t := by
  obtain ⟨d,⟨pd,dt⟩,e,ez,md⟩ := frequently_iff.mp low
    (Ioo_mem_nhdsLT (show p-1 < t by linarith))
  have hi := ((continuous_snd.tendsto (x,z)).comp (lim_planeSites m)).eventually (lt_mem_nhds ez)
  obtain ⟨b,tb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem (site_pos m) (inter_mem hi (Iio_mem_nhds tp))))
  obtain ⟨h,⟨th,hb⟩,y,yz,mh⟩ := frequently_iff.mp other (Ioo_mem_nhdsGT tb)
  obtain ⟨i,im,pi⟩ := pos h th
  obtain ⟨_,ey,hp⟩ := sub (show h ∈ Ioo t b from ⟨th,hb⟩)
  change e < (planeSites J K p h).2 at ey
  rw [site_eq mh] at ey
  exact r.peak f dt hp (sub_lt_iff_lt_add.mp pd) m mh md (center _ _) ⟨i,im,pi.ne'⟩
    (fun u hu => (sub ⟨hu.1,hu.2.trans hb⟩).1) ey yz absent

theorem back_nhds (t : ℝ) : Tendsto backwards (𝓝[>] t) (𝓝[<] (backwards t)) ∧
    Tendsto backwards (𝓝[<] t) (𝓝[>] (backwards t)) := by
  exact ⟨back_cont.continuousWithinAt.tendsto_nhdsWithin back_order.mapsTo_Ioi,
    back_cont.continuousWithinAt.tendsto_nhdsWithin back_order.mapsTo_Iio⟩

theorem Lower.back {i} (a : Lower J K p x z i) :
    Lower J K.back (-p) x z (backwards i) := by
  obtain ⟨y,l,m⟩ := a
  exact ⟨y,l,back_on m⟩

theorem Higher.back {i} (a : Higher J K p x z i) :
    Higher J K.back (-p) x z (backwards i) := by
  obtain ⟨y,l,m⟩ := a
  exact ⟨y,l,back_on m⟩

theorem MateReturns.no_osc (a : MateReturns J K p t x z)
    (r : NoTies J K p t) (rev : NoTies J K.back (-p) (backwards t))
    (f : Faithful J) (m : AtPlane J K p t x z) (tp : t < p) (pt : p < t+1)
    (absent : ¬ Minor.HasCertificate K) : ¬ Oscillates (signal J K p) t := by
  have bp := back_lt_neg.mpr pt
  have pb := neg_lt_back_add.mpr tp
  have ab : ¬ Minor.HasCertificate K.back := fun k => absent k.back
  have ll := (back_nhds t).1.frequently (p := Lower J K.back (-p) x z)
  have rr := (back_nhds t).2.frequently (p := Lower J K.back (-p) x z)
  rcases a with ⟨l,r'⟩|⟨l,h⟩|⟨l,h⟩
  · rintro (left|right)
    · have pos : Left (signal J K p) t := fun _ lt => (left _ lt).2
      exact low_both rev f (back_on m) bp pb ab (ll (r'.mono fun _ u => u.back))
        (rr (l.mono fun _ u => u.back)) (back_left pos) (back_osc (Or.inl left))
    exact low_both r f m tp pt absent l r' (fun _ k => (right _ k).2) (Or.inr right)
  · exact mixed_left r f m tp pt absent l h
  · intro osc
    exact mixed_left rev f (back_on m) bp pb ab (ll (l.mono fun _ u => u.back))
      ((back_nhds t).1.frequently (h.mono fun _ u => u.back)) (back_osc osc)

theorem MateReturns.finish (a : MateReturns J K p t x z)
    (r : NoTies J K p t) (rev : NoTies J K.back (-p) (backwards t))
    (f : Faithful J) (m : AtPlane J K p t x z) (tp : t < p) (pt : p < t+1)
    (absent : ¬ Minor.HasCertificate K) (both : t ∈ bothSet (signal J K p)) :
    (∃ L : View.Form, View.Separates K t L) ∧ View.Returns K t p :=
  ⟨separate m both (a.no_osc r rev f m tp pt absent),(returns_iff f m).mp a⟩

end
end Tame.Level
end

/-! ## Intrexagon.ViewFamily -/
section

/-!
# A common generic choice for both kinds of planar viewing arc

A line of viewers need not avoid all spatial lines. What is required for
the common-support test is avoidance of the nonvertical lines in the
fixed denominator/horizontal chart. The two directions of traversal
are handled on the same compact parameter set.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

structure Family (J : Camera) (K : Knot) (t : ℝ) (C : Set ℝ) : Prop where
  faithful : Faithful J
  cp : IsCompact C
  time : C ⊆ Ioo t (t+1)
  level : ∀ p ∈ C, Flat (signal J K t) p
  good : ∃ p ∈ C, 0 < J.L (ray K p t)
  misses : ∀ w, Dense {p : C | value (J.X ∘ K.curve) (J.L ∘ K.curve) w p ≠ 0}

variable {J : Camera} {K : Knot} {p t : ℝ} {C : Set ℝ}

theorem Family.plane (a : Family J K t C) (pc : p ∈ C) :
    signal J K p = signal J K t := by
  have ep : signal J K t p = 0 := (a.level p pc).self_of_nhds
  funext i
  simp only [signal,Function.comp_apply,Horizontal.change_origin K t p i,map_sub,
    show J.Y (ray K t p) = 0 from ep,sub_zero]

theorem Family.clean (a : Family J K t C) :
    ∀ᶠ q : C in residual C, NoTies J K q t := by
  filter_upwards [clean_generic (J.X.continuous.comp K.continuous)
    (J.L.continuous.comp K.continuous) (catalog_countable (signal J K t) t) a.misses] with q hq
  unfold NoTies
  rw [a.plane q.property]
  exact hq

theorem Family.near (a : Family J K t C) (pc : p ∈ C) (x : ℝ) :
    ∃ᶠ u in 𝓝 p, signed J K p x u ≠ 0 := by
  apply frequently_iff.mpr
  intro W hW
  obtain ⟨G,sub,op,mem⟩ := mem_nhds_iff.mp hW
  obtain ⟨q,qg,ne⟩ := (a.misses (through J K p x)).inter_open_nonempty
    ((Subtype.val : C → ℝ) ⁻¹' G) (op.preimage continuous_subtype_val) ⟨⟨p,pc⟩,mem⟩
  exact ⟨q,sub qg,by rwa [← through_apply]⟩

theorem back_point (K : Knot) (t : ℝ) : K.back.curve (backwards t) = K.curve t := by
  simp [Knot.back,backwards,K.periodic t]

theorem Family.back (a : Family J K t C) : Family J K.back (backwards t) (revSet C) := by
  refine ⟨a.faithful,a.cp.image (Homeomorph.neg ℝ).continuous,?_,?_,?_,?_⟩
  · rintro _ ⟨p,pc,rfl⟩
    obtain ⟨tp,pt⟩ := a.time pc
    change -p ∈ Ioo (backwards t) (backwards t + 1)
    exact ⟨back_lt_neg.mpr pt,by rwa [back_add_one,neg_lt_neg_iff]⟩
  · rintro _ ⟨p,pc,rfl⟩
    change ∀ᶠ v in 𝓝 (-p), signal J K.back (backwards t) v = 0
    have e : Tendsto Neg.neg (𝓝 (-p)) (𝓝 p) := by simpa using continuous_neg.tendsto (-p)
    filter_upwards [e.eventually (a.level p pc)] with v hv
    simpa only [signal,Function.comp_apply,ray,back_point,
      show K.back.curve v = K.curve (-v) from rfl] using hv
  · obtain ⟨p,pc,g⟩ := a.good
    exact ⟨-p,mem_image_of_mem (Homeomorph.neg ℝ) pc,by rwa [back_ray]⟩
  intro w
  let e := (Homeomorph.neg ℝ).image C
  apply Dense.mono _ (e.surjective.denseRange.dense_image e.continuous (a.misses w))
  rintro _ ⟨p,hp,rfl⟩
  change value (J.X ∘ K.back.curve) (J.L ∘ K.back.curve) w (-(p:ℝ)) ≠ 0
  simpa [value,Knot.back] using hp

theorem Family.reverse_clean (a : Family J K t C) :
    ∀ᶠ q : C in residual C, NoTies J K.back (-q.val) (backwards t) := by
  let e := (Homeomorph.neg ℝ).image C
  exact (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually a.back.clean

end
end Tame.Level
end

/-! ## Intrexagon.PlaneCodes -/
section

/-!
# Planes of subarcs, coded by three rational parameters

Use L and Y as coordinates on a plane transverse to the X direction.
The same three marks determine the plane in both directions of traversal.
Only countably many of these planes contain a subarc spanning a plane.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def area (L Y : ℝ → ℝ) (a b c : ℝ) :=
  (L a - L c) * (Y b - Y c) - (L b - L c) * (Y a - Y c)

abbrev PlaneCode := ℚ × ℚ × ℚ

def traceLine (X L Y : ℝ → ℝ) (t : ℝ) (e : PlaneCode) : Line :=
  let a := (e.1:ℝ)
  let b := (e.2.1:ℝ)
  let c := (e.2.2:ℝ)
  let Δ := area L Y a b c
  let x := area X Y a b c / Δ
  let k := area L X a b c / Δ
  (x,X a - x * L a - k * (Y a - Y t))

def Avoid (J : Camera) (K : Knot) (p t : ℝ) :=
  ∀ e, value (J.X ∘ K.curve) (J.L ∘ K.curve)
    (traceLine (J.X ∘ K.curve) (J.L ∘ K.curve) (J.Y ∘ K.curve) t e) p ≠ 0

variable {X L Y : ℝ → ℝ} {J : Camera} {K : Knot} {p t a b c : ℝ} {C : Set ℝ}

theorem avoid_generic
    (miss : ∀ x m w : ℝ, Dense {p : C | J.X (K.curve p) - x * J.L (K.curve p) -
        m * J.Y (K.curve p) ≠ w}) :
    ∀ᶠ q : C in residual C, Avoid J K q q := by
  unfold Avoid
  refine eventually_countable_forall.mpr fun e => ?_
  let X := J.X ∘ K.curve
  let L := J.L ∘ K.curve
  let Y := J.Y ∘ K.curve
  let i := (e.1 : ℝ)
  let j := (e.2.1 : ℝ)
  let k := (e.2.2 : ℝ)
  let x := area X Y i j k / area L Y i j k
  let m := area L X i j k / area L Y i j k
  have h := K.continuous
  filter_upwards [residual_of_dense_open (isOpen_ne_fun (by fun_prop) continuous_const)
    (miss x m (X i - x * L i - m * Y i))] with q ne
  intro eq
  apply ne
  change X q - x * L q - m * Y q = X i - x * L i - m * Y i
  change X q - x * L q - (X i - x * L i - m * (Y i - Y q)) = 0 at eq
  linear_combination eq

theorem Family.avoid (a : Family J K t C) :
    ∀ᶠ q : C in residual C, Avoid J K q t := by
  unfold Avoid
  refine eventually_countable_forall.mpr fun e => ?_
  have h := K.continuous
  exact residual_of_dense_open (isOpen_ne_fun (by unfold value; fun_prop) continuous_const)
    (a.misses _)

theorem Avoid.back (h : Avoid J K p t) : Avoid J K.back (-p) (backwards t) := by
  rintro ⟨i,j,k⟩
  simpa [traceLine,area,Function.comp_apply,Knot.back,backwards,K.periodic t,value] using h (-i,-j,-k)

def TraceOf (E : ℝ → Prop) (a : ℝ) := ∃ᶠ u in 𝓝 a, ∀ᶠ w in 𝓝 u, E w

variable {E F : ℝ → Prop}

theorem trace_here (h : ∀ᶠ u in 𝓝 a, E u) : TraceOf E a :=
  h.eventually_nhds.frequently

theorem trace_Ioo (lt : a < b) (h : ∀ i ∈ Ioo a b, E i) {i : ℝ} (hi : i ∈ Icc a b) :
    TraceOf E i := by
  have r : i ∈ closure (Ioo a b) := by rwa [closure_Ioo lt.ne]
  apply (mem_closure_iff_frequently.mp r).mono
  exact fun _ u => (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds u)).mono h

theorem trace_between (ab : a < b) (bc : b < c) :
    TraceOf (fun i => i ∈ Ioo a c) a ∧ TraceOf (fun i => i ∈ Ioo a c) b ∧
    TraceOf (fun i => i ∈ Ioo a c) c :=
  let u (i : ℝ) := trace_Ioo (i := i) (ab.trans bc) (E := fun i => i ∈ Ioo a c) fun _ m => m
  ⟨u a ⟨le_rfl,(ab.trans bc).le⟩,u b ⟨ab.le,bc.le⟩,u c ⟨(ab.trans bc).le,le_rfl⟩⟩

theorem TraceOf.mono (h : TraceOf E a) (q : ∀ u, E u → F u) : TraceOf F a :=
  Frequently.mono h fun _ v => v.mono q

theorem TraceOf.rational (h : TraceOf E a) (f : ∀ᶠ u in 𝓝 a, F u) :
    ∃ i : ℚ, E i ∧ F i := by
  obtain ⟨_,v,u⟩ := (Frequently.and_eventually h f.eventually_nhds).exists
  obtain ⟨l,r,⟨lx,xr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (v.and u)
  obtain ⟨i,li,ir⟩ := exists_rat_btwn (lx.trans xr)
  exact ⟨i,sub ⟨li,ir⟩⟩

theorem trace_area (cl : Continuous L) (cy : Continuous Y) (nz : area L Y a b c ≠ 0)
    (a' : TraceOf E a) (b' : TraceOf E b) (c' : TraceOf E c) :
    ∃ i j k : ℚ, E i ∧ E j ∧ E k ∧ area L Y i j k ≠ 0 := by
  have ca : Continuous (fun x => area L Y x b c) := by unfold area; fun_prop
  obtain ⟨i,hi,ni⟩ := a'.rational ((ca.tendsto _).eventually (eventually_ne_nhds nz))
  have cb : Continuous (fun x => area L Y i x c) := by unfold area; fun_prop
  obtain ⟨j,hj,nj⟩ := b'.rational ((cb.tendsto _).eventually (eventually_ne_nhds ni))
  have cc : Continuous (fun x => area L Y i j x) := by unfold area; fun_prop
  obtain ⟨k,hk,nk⟩ := c'.rational ((cc.tendsto _).eventually (eventually_ne_nhds nj))
  exact ⟨i,j,k,hi,hj,hk,nk⟩

theorem Avoid.trace (av : Avoid J K p p)
    (nz : area (J.L ∘ K.curve) (J.Y ∘ K.curve) a b c ≠ 0)
    (a' : TraceOf E a) (b' : TraceOf E b) (c' : TraceOf E c)
    {x m : ℝ} (eq : ∀ u, E u → J.X (ray K p u) = x * J.L (ray K p u) + m * J.Y (ray K p u)) :
    False := by
  let X := J.X ∘ K.curve
  let L := J.L ∘ K.curve
  let Y := J.Y ∘ K.curve
  obtain ⟨i,j,k,hi,hj,hk,d⟩ := trace_area (J.L.continuous.comp K.continuous)
    (J.Y.continuous.comp K.continuous) nz a' b' c'
  let w := X p - x * L p - m * Y p
  have g (u : ℝ) (hu : E u) : X u = x * L u + m * Y u + w := by
    have e := eq _ hu
    simp only [X,L,Y,w,Function.comp_apply,ray,map_sub] at e ⊢
    linear_combination e
  have sx : area X Y i j k / area L Y i j k = x := by
    rw [div_eq_iff d]
    unfold area
    rw [g _ hi,g _ hj,g _ hk]
    ring
  have sm : area L X i j k / area L Y i j k = m := by
    rw [div_eq_iff d]
    unfold area
    rw [g _ hi,g _ hj,g _ hk]
    ring
  apply av (i,j,k)
  change X p - (area X Y i j k / area L Y i j k) * L p -
    (X i - (area X Y i j k / area L Y i j k) * L i -
    (area L X i j k / area L Y i j k) * (Y i - Y p)) = 0
  rw [sx,sm]
  have g' := g _ hi
  unfold w at g'
  linear_combination -g'

end
end Tame.Level
end

/-! ## Intrexagon.BlockModel -/
section

/-!
# A flat block with oscillation outside one endpoint

We move the third original mark from horizontal coordinate 1 to 1+u,
split the first mark into two and displace the last mark. The ordering
of the two displacements at the first mark is essential.
-/
namespace Tame.Block
open Placed Minor Matrix Filter Topology Set
noncomputable section

def model (a b c d u A B D : ℝ) : Rows :=
  ![mark 1 a A,mark 1 a B,mark 0 b 0,mark (1+u) c 0,mark 0 d D,eye]

def gap (a c d u : ℝ) := c-a + u*(d-a)
def width (b d u : ℝ) := (1+u)*(b-d)

set_option maxHeartbeats 1000000 in
theorem expansion (a b c d u A B D : ℝ) :
    minors (model a b c d u A B D) =
    (B + (B-D)*u, D*u-A*(1+u), (B-A)*gap a c d u, D*(1+u),
      B*(1+u), D, (B-D)*width b d u-D*gap a c d u+D*(b-d), A*(1+u), B-A) := by
  simp [minors,base,model,four,eye_areas,four_marks,gap,width]
  repeat' apply And.intro
  all_goals ring

variable {a b c d u : ℝ}

theorem test (pos : 0 < u) (db : d < b) (pg : 0 < gap a c d u) :
    ∃ A B D : ℝ, 0 < D ∧ Test (model a b c d u A B D) := by
  let D := 2+u
  have db₀ := sub_pos.mpr db
  have pw : 0 < width b d u := mul_pos (by positivity) db₀
  have pd : 0 < D := by unfold D; positivity
  let B := D + D*gap a c d u/width b d u
  have bd : 0 < B-D := by
    rw [show B-D = D*gap a c d u/width b d u from add_sub_cancel_left _ _]
    exact div_pos (mul_pos pd pg) pw
  have h := sub_pos.mp bd
  have pb := pd.trans h
  have du := sub_pos.mpr ((lt_add_of_pos_left u zero_lt_two).trans h)
  have r : (B-D)*width b d u = D*gap a c d u := by
    rw [show B-D = D*gap a c d u/width b d u from add_sub_cancel_left _ _,
      div_mul_cancel₀ _ pw.ne']
  have eq : D*u-u*(1+u) = u := by unfold D; ring
  have e := expansion a b c d u u B D
  rw [r,sub_self,zero_add,eq] at e
  refine ⟨u,B,D,pd,?_⟩
  apply test_expansion 1 e <;> rw [one_mul] <;> positivity

theorem inscribed {J : Camera} {K : Knot} {p i j k l : ℝ}
    (ij : i < j) (jk : j < k) (kl : k < l) (lp : l < p) (pi : p < i+1)
    (ha : AtPlane J K p i 1 a) (hb : AtPlane J K p j 0 b)
    (hc : AtPlane J K p k (1+u) c) (hd : AtPlane J K p l 0 d)
    (pos : 0 < u) (db : d < b) (pg : 0 < gap a c d u)
    (osc : Oscillates (signal J K p) i) (pl : Plus (signal J K p) l) :
    Minor.HasCertificate K := by
  obtain ⟨A,B,D,pd,t⟩ := test pos db pg
  obtain ⟨v,hv,pair⟩ := ha.pair (osc.twice (continuous_signal J K p)
    (a⁻¹*A) (a⁻¹*B))
  exact pair.inscribed ij jk kl lp pi ((hb.reach (Can.zero _ _)).reindex hv)
    ((hc.reach (Can.zero _ _)).reindex hv) ((hd.reach (pl.can pd)).reindex hv)
    (fun i => J.view (v i)) t

end
end Tame.Block
end

/-! ## Intrexagon.FullBlock -/
section

/-!
# Excluding a strict interleaving of two full pairs

All four marks lie on a common plane through the viewing set. No
finiteness of their visits to a ray or of the planar intervals is used.
-/
namespace Tame.Support
open Placed Horizontal Set Filter Topology
noncomputable section

variable {p i j k l a b c d x y : ℝ} {J : Camera} {K : Knot}

theorem block_step (o : Ordered i j k l p) (h : AtPlane J K p i 1 a)
    (m : AtPlane J K p j 0 b) (n : AtPlane J K p l 0 d)
    (ac : a < c) (db : d < b)
    (osc : Oscillates (signal J K p) i) (pl : Plus (signal J K p) l)
    (move : Movable (sites J K p (keep (signal J K p) k ∩ Ioo j l)) (1,c)) :
    Minor.HasCertificate K := by
  have small : ∀ᶠ t : Pt in 𝓝 (1,c), 0 < Block.gap a t.2 d (t.1-1) := by
    have cont : Continuous (fun t : Pt => Block.gap a t.2 d (t.1-1)) := by
      unfold Block.gap
      fun_prop
    exact (cont.tendsto (1,c)).eventually (lt_mem_nhds (by simp [Block.gap,ac]))
  obtain ⟨t,⟨⟨u,⟨_,ju,ul⟩,q⟩,gt⟩,pg⟩ := (move.2.and_eventually small).exists
  have eq : 1+(t.1-1) = t.1 := by ring
  exact Block.inscribed o.ij ju ul o.lp o.pi h m (by rw [eq]; exact q) n
    (sub_pos.mpr gt) db pg osc pl

theorem Clean.block
    (clean : Clean (J.X ∘ K.curve) (J.L ∘ K.curve) (extended (signal J K p)) p)
    (f : Faithful J) (z : Linked J K i j k l p)
    (h : Full (signal J K p) i k) (g : Full (signal J K p) l j)
    (flat : ∀ u ∈ Icc i l, signal J K p u = 0) : Minor.HasCertificate K := by
  obtain ⟨e,e'⟩ := ends z.toOrdered h g flat
  obtain ⟨x,y,a,b,c,d,m₁,m₂,m₃,m₄,ac,db⟩ := z.two
  have il := z.ij.trans (z.jk.trans z.kl)
  have A := pinned m₁ e.list
  have D := pinned m₄ e'.list
  have diff : x ≠ y := by
    rintro rfl
    have ne := f.distinct m₁ m₄ il (z.lp.trans z.pi)
    exact (clean.movable A D ne one_ne_zero 0).elim (pinned_fixed m₁ _ _) (pinned_fixed m₄ _ _)
  let s := (x-y)⁻¹
  have ns : s ≠ 0 := inv_ne_zero (sub_ne_zero.mpr diff)
  have hx : change x s y = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr diff)
  have hy : change y s y = 0 := by simp [change]
  have E := localized m₃ (Ioo_mem_nhds z.jk z.kl)
  have move := (clean.movable A E ac.ne ns y).resolve_left (pinned_fixed m₁ _ _)
  have ra := reframed m₁ s y
  have rb := reframed m₂ s y
  have rd := reframed m₄ s y
  rw [hx] at move ra
  rw [hy] at rb rd
  exact block_step z.toOrdered ra rb rd ac db (left_oscillation il flat e.1 e.2.1) e'.1 move

def FullRule (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ i j k l, Linked J K i j k l p → Full (signal J K p) i k →
    Full (signal J K p) l j → Minor.HasCertificate K

end
end Tame.Support
end

/-! ## Intrexagon.ChosenView -/
section

/-!
# One actual viewer for both source orders and both signs
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

structure Chosen (J : Camera) (K : Knot) (p t : ℝ) : Prop where
  faithful : Faithful J
  tp : t < p
  pt : p < t+1
  front : 0 < J.L (ray K p t)
  zero : signal J K p t = 0
  flat : Flat (signal J K p) p
  near : ∀ x, ∃ᶠ u in 𝓝 p, signed J K p x u ≠ 0
  clean : NoTies J K p t
  rev : NoTies J K.back (-p) (backwards t)

variable {J : Camera} {K : Knot} {p t : ℝ} {C : Set ℝ}

theorem Family.selected (a : Family J K t C) :
    ∀ᶠ q : C in residual C, 0 < J.L (ray K q t) → Chosen J K q t := by
  filter_upwards [a.clean,a.reverse_clean] with q f b h
  obtain ⟨tq,qt⟩ := a.time q.property
  refine ⟨a.faithful,tq,qt,h,?_,?_,a.near q.property,f,b⟩
  · rw [a.plane q.property]
    simp [signal,ray]
  rw [a.plane q.property]
  exact a.level q q.property

theorem Chosen.mark (a : Chosen J K p t) :
    AtPlane J K p t (planeSites J K p t).1 (planeSites J K p t).2 :=
  site a.zero a.front

theorem Chosen.flip (a : Chosen J K p t) : Chosen (opposite J) K p t :=
  ⟨a.faithful.opposite,a.tp,a.pt,a.front,by simp [opposite_signal,a.zero],
    by rw [opposite_signal]; exact a.flat.neg,a.near,a.clean.flip,a.rev.flip⟩

theorem back_twice (K : Knot) : K.back.back = K := by
  cases K
  simp [Knot.back]

theorem Chosen.back (a : Chosen J K p t) : Chosen J K.back (-p) (backwards t) := by
  refine ⟨a.faithful,?_,?_,by rw [back_ray]; exact a.front,by rw [back_signal]; exact a.zero,
    ?_,?_,a.rev,?_⟩
  · exact back_lt_neg.mpr a.pt
  · rw [back_add_one]; exact neg_lt_neg a.tp
  · have e : Tendsto Neg.neg (𝓝 (-p)) (𝓝 p) := by simpa using continuous_neg.tendsto (-p)
    filter_upwards [e.eventually a.flat] with u hu
    simpa [signal,ray,Knot.back] using hu
  · intro x
    apply (continuous_neg.tendsto p).frequently
    simpa [signed,ray,Knot.back] using a.near x
  · rw [back_twice,neg_neg,back_back]
    exact a.clean

theorem NoTies.sub {F : Set (Set ℝ)} (a : NoTies J K p t)
    (inc : F ⊆ catalog (signal J K p) t) :
    Clean (J.X ∘ K.curve) (J.L ∘ K.curve) F p :=
  fun S s T u => a S (inc s) T (inc u)

theorem Chosen.tests (a : Chosen J K p t) : Tests J K p := by
  have h : Ready J K {u | signal J K p u = 0} p :=
    ⟨a.faithful,a.flat,a.near,fun _ u => u,a.clean.sub subset_union_left⟩
  rintro i j k l x z pos (⟨jx,xk,av⟩|⟨ix,xj,av⟩)
  · exact h.first z jx xk pos av
  exact h.second z ix xj pos av

theorem Chosen.rules (a : Chosen J K p t) : Rules J K p := by
  rintro i j k l z (w|w)
  · exact success_test a.tests a.back.tests z w
  exact success_test a.flip.tests a.flip.back.tests z.opposite (by rwa [opposite_signal])

theorem Chosen.full (a : Chosen J K p t) : FullRule J K p := by
  have sub : extended (signal J K p) ⊆ catalog (signal J K p) t :=
    union_subset_union_right _ (image_mono (fun _ h => Or.inr (Or.inr h)))
  intro i j k l z h g
  by_contra no
  exact no ((a.clean.sub sub).block a.faithful z h g (a.rules.flat z h g no))

end
end Tame.Level
end

/-! ## Intrexagon.TwoVariableIVT -/
section

/-!
# A two-variable intermediate-value argument

We vary the viewer in an interval. The other parameter is required to
satisfy P, with no connectedness assumption on its admissible set.
It is enough to straddle zero in the viewer variable, or to straddle in
the closure of P and have arbitrarily near viewers off zero.
-/
namespace Tame.Chord
open Filter Topology Set Placed
noncomputable section

def Approaches (P : ℝ → Prop) (i : ℝ) := ∃ᶠ u in 𝓝 i, P u

def Changes (f : ℝ → ℝ) (P : ℝ → Prop) (i : ℝ) :=
  (∃ᶠ u in 𝓝 i, P u ∧ f u < 0) ∧ (∃ᶠ u in 𝓝 i, P u ∧ 0 < f u)

variable {F : ℝ → ℝ → ℝ} {i p : ℝ} {P : ℝ → Prop}

theorem strict_approach (q : Continuous (fun u => F u p))
    (m : ∃ᶠ u in 𝓝 i, Approaches P u ∧ F u p < 0) : ∃ᶠ u in 𝓝 i, P u ∧ F u p < 0 := by
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨V,sub,op,im⟩ := mem_nhds_iff.mp hu
  obtain ⟨v,mv,d,h⟩ := frequently_iff.mp m (op.mem_nhds im)
  obtain ⟨u,⟨uv,k⟩,e⟩ := frequently_iff.mp d (inter_mem (op.mem_nhds mv)
    ((q.tendsto v) (Iio_mem_nhds h)))
  exact ⟨u,sub uv,e,k⟩

theorem Changes.actual {f : ℝ → ℝ} (q : Continuous f) (m : Changes f (Approaches P) i) :
    Changes f P i := by
  constructor
  · exact strict_approach (F := fun u _ => f u) (p := 0) q m.1
  have h : ∃ᶠ u in 𝓝 i, Approaches P u ∧ -f u < 0 := by simpa using m.2
  simpa using strict_approach (F := fun u _ => -f u) (p := 0) q.neg h

theorem solve_near (first : ∀ v, Continuous (fun u => F u v)) (second : ∀ u, Continuous (F u))
    (allowed : Approaches P i) (off : ∃ᶠ v in 𝓝 p, F i v ≠ 0)
    (split : (Minus (F i) p ∧ Plus (F i) p) ∨ Changes (fun u => F u p) (Approaches P) i) :
    ∃ᶠ w : ℝ × ℝ in 𝓝 (i,p), P w.1 ∧ F w.1 w.2 = 0 := by
  apply frequently_iff.mpr
  intro S m
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨a,b,hp,within⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  have win := isOpen_Ioo.mem_nhds hp
  have ready : ∃ u ∈ U, P u ∧ ∃ v ∈ Ioo a b, ∃ w ∈ Ioo a b, F u v < 0 ∧ 0 < F u w := by
    rcases split with ⟨low,high⟩|two
    · obtain ⟨v,q,l⟩ := frequently_iff.mp low win
      obtain ⟨w,r,h⟩ := frequently_iff.mp high win
      obtain ⟨u,⟨um,ln,hn⟩,pu⟩ := frequently_iff.mp allowed (inter_mem hu (inter_mem
        (((first v).tendsto i) (Iio_mem_nhds l)) (((first w).tendsto i) (Ioi_mem_nhds h))))
      exact ⟨u,um,pu,v,q,w,r,ln,hn⟩
    obtain ⟨v,q,ne⟩ := frequently_iff.mp off win
    have r := two.actual (first p)
    rcases ne.lt_or_gt with n|z
    · obtain ⟨u,⟨um,ln⟩,pu,up⟩ := frequently_iff.mp r.2
        (inter_mem hu (((first v).tendsto i) (Iio_mem_nhds n)))
      exact ⟨u,um,pu,v,q,p,hp,ln,up⟩
    obtain ⟨u,⟨um,hn⟩,pu,un⟩ := frequently_iff.mp r.1
      (inter_mem hu (((first v).tendsto i) (Ioi_mem_nhds z)))
    exact ⟨u,um,pu,p,hp,v,q,un,hn⟩
  obtain ⟨u,um,pu,v,vm,w,wm,n,z⟩ := ready
  obtain ⟨r,rm,eq⟩ := isPreconnected_Ioo.intermediate_value vm wm (second u).continuousOn
    (show (0:ℝ) ∈ Icc (F u v) (F u w) from ⟨n.le,z.le⟩)
  exact ⟨(u,r),sub ⟨um,within rm⟩,pu,eq⟩

end
end Tame.Chord
end

/-! ## Intrexagon.ChordLimit -/
section

/-!
# The first limit at a projected crossing

Allow every projected coordinate and every altitude to vary. This
includes varying the viewer while realizing the last direction.
-/
namespace Tame.Chord
open Minor Placed Matrix Filter Topology
noncomputable section

variable {ι : Type} {l : Filter ι} {B X C D U V : Pt} {a b x c d : ℝ}
  {B' X' C' D' U' V' : ι → Pt} {a' b' x' c' d' ε : ι → ℝ}

theorem det_lim (u : Tendsto U' l (𝓝 U)) (v : Tendsto V' l (𝓝 V)) :
    Tendsto (fun n => det (U' n) (V' n)) l (𝓝 (det U V)) :=
  (u.fst_nhds.mul v.snd_nhds).sub (u.snd_nhds.mul v.fst_nhds)

theorem Cross.eventual (h : Cross B X C D b x c d) (ac : a < c) (dir : Inside X C D U)
    (cb : Tendsto B' l (𝓝 B)) (cx : Tendsto X' l (𝓝 X))
    (cc : Tendsto C' l (𝓝 C)) (cd : Tendsto D' l (𝓝 D)) (cu : Tendsto U' l (𝓝 U))
    (ha : Tendsto a' l (𝓝 a)) (hb : Tendsto b' l (𝓝 b)) (hx : Tendsto x' l (𝓝 x))
    (hc : Tendsto c' l (𝓝 c)) (hd : Tendsto d' l (𝓝 d)) (ce : Tendsto ε l (𝓝 0))
    (pos : ∀ᶠ i in l, 0 < ε i) :
    ∀ᶠ i in l, Test (model (B' i) (X' i) (C' i) (D' i) (U' i)
      (a' i) (b' i) (x' i) (c' i) (d' i) (ε i)) := by
  obtain ⟨α,β,pα,pβ,eq⟩ := dir
  have ⟨s₁,s₉⟩ := det_mix eq
  rw [det_turn (D-C)] at s₁ s₉
  have nz := left_ne_zero_of_mul h.first.ne'
  have sq := mul_self_pos.mpr nz
  have first : 0 < f B C D * (-det U (D-C)) := by
    rw [s₁,mul_left_comm]; exact mul_pos pα h.first
  have last : 0 < f B C D * det U (X-C) := by
    rw [s₉,mul_left_comm]; exact mul_pos pβ h.first
  have df := det_lim (cb.sub cc) (cd.sub cc)
  have ds := (det_lim (cx.sub cc) (cd.sub cc)).neg
  have dt := det_lim (cb.sub cc) (cx.sub cc)
  have dq := (df.add ds).sub dt
  have dr := (((hx.mul df).add (hb.mul ds)).sub (hd.mul dt)).sub (hc.mul dq)
  have dl := (det_lim cu (cd.sub cc)).neg
  have dm := (det_lim cu (cb.sub cc)).neg
  have dn := det_lim cu (cx.sub cc)
  have j := ((hc.sub ha).mul df).add (ce.mul (((hd.sub hc).mul dm).sub ((hb.sub hc).mul dl)))
  have k := dt.sub (ce.mul (dn.add dm))
  simp only [zero_mul,add_zero,sub_zero] at j k
  have above : 0 < f B C D * ((c-a)*f B C D) := by
    rw [mul_left_comm]; exact mul_pos (sub_pos.mpr ac) sq
  have keep {z : ℝ} {u : ι → ℝ} (ct : Tendsto u l (𝓝 z)) (p : 0 < f B C D * z) :=
    (ct.const_mul (f B C D)).eventually_const_lt p
  filter_upwards [pos,keep df sq,keep dl first,keep j above,
    keep ds h.first,keep dt h.second,keep dq h.third,keep dr h.above,keep dn last,keep k h.second]
    with i p F L J S T Q R N K
  have scale {z : ℝ} (a : 0 < f B C D * z) : 0 < f B C D * (ε i * z) := by
    rw [mul_left_comm]; exact mul_pos p a
  exact test_expansion (f B C D) (expansion _ _ _ _ _ _ _ _ _ _ _)
    F (scale L) J S T Q R (scale N) K

end
end Tame.Chord
end

/-! ## Intrexagon.OpenCrossing -/
section

/-!
# Opening a crossing at the other end of the chord

B and D initially project together with B higher. At the first scale
move D relative to B, into the cone generated by X-B and B-C. The
strict crossing then survives at every sufficiently late index.
-/
namespace Tame.Chord
open Filter Topology
noncomputable section

def Opens (B X C V : Pt) :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ V = α • (X-B) + β • (B-C)

variable {B X C D V : Pt} {b x c d δ : ℝ}

theorem f_factor (e : D = B + δ • V) : f B C D = δ * det (B-C) V := by
  rw [f,e,add_sub_right_comm,det_right_form,map_add,map_smul,smul_eq_mul,
    ← det_right_form,← det_right_form,det_self,zero_add]

theorem q_factor (e : D = B + δ • V) : q B X C D = δ * det (B-X) V := by
  rw [q_area]
  exact f_factor e

theorem s_initial (B X C : Pt) : s X C B = t B X C := (det_turn _ _).symm

theorem r_initial (B X C : Pt) (b x c d : ℝ) :
    r B X C B b x c d = (b-d)*t B X C := by
  rw [r,q_area,det_self,f,det_self,s_initial,mul_zero,mul_zero,zero_add,sub_zero,sub_mul]

theorem Opens.products (o : Opens B X C V) (ne : t B X C ≠ 0) :
    0 < det (B-C) V * t B X C ∧ 0 < det (B-C) V * det (B-X) V := by
  obtain ⟨α,β,a,h,rfl⟩ := o
  have ⟨eq₁,eq₂⟩ := det_mix (U := α • (X-B) + β • (B-C)) rfl
  have ar : det (B-C) (X-B) = t B X C := by rw [det_sub_target X B C,det_self,sub_zero]; rfl
  rw [ar,← det_turn] at eq₁
  rw [ar] at eq₂
  have rev (W : Pt) : det (B-X) W = det W (X-B) := by
    rw [det_turn W,det_form,det_form,map_sub,map_sub,neg_sub]
  rw [eq₁,rev,eq₂,mul_assoc,mul_mul_mul_comm]
  have sq := mul_self_pos.mpr ne
  exact ⟨mul_pos a sq,mul_pos (mul_pos a h) sq⟩

variable {ι : Type} {l : Filter ι} {B' X' C' D' V' : ι → Pt}
  {b' x' c' d' ε : ι → ℝ}

theorem Opens.eventual (o : Opens B X C V) (ne : t B X C ≠ 0) (db : d < b)
    (cb : Tendsto B' l (𝓝 B)) (cx : Tendsto X' l (𝓝 X))
    (cc : Tendsto C' l (𝓝 C)) (cd : Tendsto D' l (𝓝 B)) (cv : Tendsto V' l (𝓝 V))
    (hb : Tendsto b' l (𝓝 b)) (hx : Tendsto x' l (𝓝 x))
    (hc : Tendsto c' l (𝓝 c)) (hd : Tendsto d' l (𝓝 d))
    (step : ∀ᶠ i in l, 0 < ε i ∧ D' i = B' i + ε i • V' i) :
    ∀ᶠ i in l, Cross (B' i) (X' i) (C' i) (D' i) (b' i) (x' i) (c' i) (d' i) := by
  have df := det_lim (cb.sub cc) (cd.sub cc)
  have ds := (det_lim (cx.sub cc) (cd.sub cc)).neg
  have dt := det_lim (cb.sub cc) (cx.sub cc)
  have dq := (df.add ds).sub dt
  have dr := (((hx.mul df).add (hb.mul ds)).sub (hd.mul dt)).sub (hc.mul dq)
  have cf := det_lim (cb.sub cc) cv
  have cq := det_lim (cb.sub cx) cv
  obtain ⟨p,pq⟩ := o.products ne
  have ps : 0 < det (B-C) V * s X C B := by rw [s_initial]; exact p
  have pr : 0 < det (B-C) V * r B X C B b x c d := by
    rw [r_initial,mul_left_comm]
    exact mul_pos (sub_pos.mpr db) p
  filter_upwards [step,(cf.mul dr).eventually (lt_mem_nhds pr),
    (cf.mul ds).eventually (lt_mem_nhds ps),(cf.mul dt).eventually (lt_mem_nhds p),
    (cf.mul cq).eventually (lt_mem_nhds pq)] with i e ar sf tf qf
  constructor
  · rw [f_factor e.2,mul_assoc]; exact mul_pos e.1 ar
  · rw [f_factor e.2,mul_assoc]; exact mul_pos e.1 sf
  · rw [f_factor e.2,mul_assoc]; exact mul_pos e.1 tf
  · rw [f_factor e.2,q_factor e.2,mul_mul_mul_comm]; exact mul_pos (mul_pos e.1 e.1) qf

end
end Tame.Chord
end

/-! ## Intrexagon.ChordCamera -/
section

/-!
# Ordinary perspective and actual points of the curve

There is no general-position hypothesis on the rest of the curve.
We require positive depth only at the five finite marks.
-/
namespace Tame.Chord
open Filter Topology Placed Matrix Minor Sight
noncomputable section

def front (J : Camera) (K : Knot) (p i : ℝ) := 0 < J.L (ray K p i)
def alt (J : Camera) (K : Knot) (p i : ℝ) := (J.L (ray K p i))⁻¹
def proj (J : Camera) (K : Knot) (p i : ℝ) : Pt :=
  (alt J K p i * J.X (ray K p i),alt J K p i * J.Y (ray K p i))

variable {J : Camera} {K : Knot} {p i a b x c d : ℝ}

theorem front.pos (h : front J K p i) : 0 < alt J K p i := inv_pos.mpr h

theorem front.near (h : front J K p i) {ι : Type} {l : Filter ι} {v u : ι → ℝ}
    (cv : Tendsto v l (𝓝 p)) (cu : Tendsto u l (𝓝 i)) :
    (∀ᶠ n in l, front J K (v n) (u n)) ∧
    Tendsto (fun n => alt J K (v n) (u n)) l (𝓝 (alt J K p i)) ∧
    Tendsto (fun n => proj J K (v n) (u n)) l (𝓝 (proj J K p i)) := by
  have cr : Tendsto (fun n => ray K (v n) (u n)) l (𝓝 (ray K p i)) :=
    ((K.continuous.tendsto i).comp cu).sub ((K.continuous.tendsto p).comp cv)
  have cl := (J.L.continuous.tendsto _).comp cr
  have cz := cl.inv₀ (show J.L (ray K p i) ≠ 0 from ne_of_gt h)
  exact ⟨cl.eventually (lt_mem_nhds h),cz,
    (cz.mul ((J.X.continuous.tendsto _).comp cr)).prodMk_nhds
    (cz.mul ((J.Y.continuous.tendsto _).comp cr))⟩

theorem front.view (h : front J K p i) : J.stretch 0 (alt J K p i,
    alt J K p i • ray K p i) = row (proj J K p i) (alt J K p i) := by
  have ne : J.L (ray K p i) ≠ 0 := ne_of_gt h
  simp [J.stretch_apply,scale,row,proj,mark,alt,ne]

theorem projective_six (ab : a < b) (bx : b < x) (xc : x < c)
    (cd : c < d) (dp : d < p) (pa : p < a+1)
    (ha : front J K p a) (hb : front J K p b) (hx : front J K p x)
    (hc : front J K p c) (hd : front J K p d) {U : Pt} {ε : ℝ}
    (eq : proj J K p a = proj J K p c + ε • U)
    (test : Test (model (proj J K p b) (proj J K p x) (proj J K p c)
      (proj J K p d) U (alt J K p a) (alt J K p b) (alt J K p x)
      (alt J K p c) (alt J K p d) ε)) : Six K a b x c d p := by
  let w := ![alt J K p a,alt J K p b,alt J K p x,alt J K p c,alt J K p d,1]
  refine ⟨ab,bx,xc,cd,dp,pa,test.projective (K.curve p) (J.stretch 0) w ?_ ?_⟩
  · intro j
    fin_cases j
    · exact ha.pos
    · exact hb.pos
    · exact hx.pos
    · exact hc.pos
    · exact hd.pos
    exact one_pos
  intro j
  fin_cases j
  · unfold model
    rw [← eq]
    exact ha.view.symm
  · exact hb.view.symm
  · exact hx.view.symm
  · exact hc.view.symm
  · exact hd.view.symm
  simp [w,model,J.view]

end
end Tame.Chord
end

/-! ## Intrexagon.OneChord -/
section

/-!
# One projected chord gives an inscribed trefoil

The ordered pair a,c can be perturbed along an asymptotic direction
from C into the open cone on the second chord endpoint and D. The
viewer can move at this step. The result is on the original knot.
-/
namespace Tame.Chord
open Filter Topology Placed Matrix Minor Sight
noncomputable section

def Aim (J : Camera) (K : Knot) (p a c : ℝ) (U : Pt) :=
  ∃ v u w ε : ℕ → ℝ, ∃ G : ℕ → Pt,
    Tendsto v atTop (𝓝 p) ∧ Tendsto u atTop (𝓝 a) ∧ Tendsto w atTop (𝓝 c) ∧
    Tendsto ε atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 U) ∧
    ∀ᶠ n in atTop, 0 < ε n ∧
      proj J K (v n) (u n) = proj J K (v n) (w n) + ε n • G n

def Fixed (J : Camera) (K : Knot) (p a c : ℝ) (U : Pt) :=
  ∃ u w ε : ℕ → ℝ, ∃ G : ℕ → Pt,
    Tendsto u atTop (𝓝 a) ∧ Tendsto w atTop (𝓝 c) ∧
    Tendsto ε atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 U) ∧
    ∀ᶠ n in atTop, 0 < ε n ∧ proj J K p (u n) = proj J K p (w n) + ε n • G n

def Over (J : Camera) (K : Knot) (p b x c d : ℝ) :=
  Cross (proj J K p b) (proj J K p x) (proj J K p c) (proj J K p d)
    (alt J K p b) (alt J K p x) (alt J K p c) (alt J K p d)

def CanAim (J : Camera) (K : Knot) (p a x c d : ℝ) :=
  ∃ U, Inside (proj J K p x) (proj J K p c) (proj J K p d) U ∧ Aim J K p a c U

variable {J : Camera} {K : Knot} {p a b x c d : ℝ} {U : Pt}

theorem Fixed.aim (h : Fixed J K p a c U) : Aim J K p a c U := by
  obtain ⟨u,w,ε,G,cu,cw,ce,cg,ok⟩ := h
  exact ⟨fun _ => p,u,w,ε,G,tendsto_const_nhds,cu,cw,ce,cg,ok⟩

theorem Over.swap (h : Over J K p b x c d) : Over J K p x b c d := Cross.swap h

theorem one_chord (ab : a < b) (bx : b < x) (xc : x < c)
    (cd : c < d) (dp : d < p) (pa : p < a+1)
    (ha : front J K p a) (hb : front J K p b) (hx : front J K p x)
    (hc : front J K p c) (hd : front J K p d)
    (ac : alt J K p a < alt J K p c) (cross : Over J K p b x c d)
    (access : CanAim J K p a x c d) : Minor.HasCertificate K := by
  obtain ⟨U,dir,v,u,w,ε,G,cv,cu,cw,ce,cg,step⟩ := access
  obtain ⟨la,za,_⟩ := ha.near cv cu
  obtain ⟨lb,zb,fb⟩ := hb.near cv tendsto_const_nhds
  obtain ⟨lx,zx,fx⟩ := hx.near cv tendsto_const_nhds
  obtain ⟨lc,zc,fc⟩ := hc.near cv cw
  obtain ⟨ld,zd,fd⟩ := hd.near cv tendsto_const_nhds
  have test := Cross.eventual cross ac dir fb fx fc fd cg za zb zx zc zd ce
    (step.mono fun _ r => r.1)
  have ok : ∀ᶠ n in atTop, Six K (u n) b x (w n) d (v n) := by
    filter_upwards [cu.eventually (gt_mem_nhds ab),cw.eventually (lt_mem_nhds xc),
      cw.eventually (gt_mem_nhds cd),cv.eventually (lt_mem_nhds dp),
      cv.eventually_lt (cu.add_const 1) pa,la,lb,lx,lc,ld,step,test] with n o j k l m A B X C D q r
    exact projective_six o bx j k l m A B X C D q.2 r
  obtain ⟨n,hex⟩ := ok.exists
  exact hex.inscribed

end
end Tame.Chord
end

/-! ## Intrexagon.TwoDirections -/
section

/-!
# Distinct projected locations: combining the two perturbations

First open the crossing at B,D with fixed viewer. Pick one successful
index. Only now move the viewer, using the first pair A,C. An open
neighborhood of allowable directions at one boundary ray of the cone
suffices. The extra mark X can precede B in the source order.
-/
namespace Tame.Chord
open Filter Topology Set Placed
noncomputable section

def Room (J : Camera) (K : Knot) (p a c : ℝ) (W : Pt) :=
  ∀ᶠ U in 𝓝 W, Aim J K p a c U

def OrdinaryFull (J : Camera) (K : Knot) (p a c : ℝ) :=
  ∀ U : Pt, Fixed J K p a c U

variable {J : Camera} {K : Knot} {p a b x c d : ℝ} {V W : Pt}

theorem OrdinaryFull.room (h : OrdinaryFull J K p a c) (W : Pt) : Room J K p a c W :=
  Eventually.of_forall fun U => (h U).aim

theorem combine {P : Pt → Prop} {A B : Pt}
    (r : (∀ᶠ U in 𝓝 A, P U) ∨ (∀ᶠ U in 𝓝 B, P U)) :
    ∃ U, (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ U = α • A + β • B) ∧ P U := by
  rcases r with l|h
  · have cv : Tendsto (fun n => A + scale n • B) atTop (𝓝 A) := by
      simpa only [zero_smul,add_zero] using (scale_small.smul_const B).const_add A
    obtain ⟨n,pn⟩ := (cv.eventually l).exists
    exact ⟨_,⟨1,scale n,one_pos,scale_pos _,by rw [one_smul]⟩,pn⟩
  have cv : Tendsto (fun n => scale n • A + B) atTop (𝓝 B) := by
    simpa only [zero_smul,zero_add] using (scale_small.smul_const A).add_const B
  obtain ⟨n,pn⟩ := (cv.eventually h).exists
  exact ⟨_,⟨scale n,1,scale_pos _,one_pos,by rw [one_smul]⟩,pn⟩

theorem can_aim (h : Room J K p a c (proj J K p x - proj J K p c) ∨
      Room J K p a c (proj J K p d - proj J K p c)) :
    CanAim J K p a x c d := combine h

theorem interleave (ab : a < b) (bc : b < c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (ax : a < x) (xc : x < c)
    (ha : front J K p a) (hb : front J K p b) (hx : front J K p x)
    (hc : front J K p c) (hd : front J K p d)
    (ac : alt J K p a < alt J K p c) (db : alt J K p d < alt J K p b)
    (same : proj J K p d = proj J K p b)
    (off : t (proj J K p b) (proj J K p x) (proj J K p c) ≠ 0)
    (open_dir : Opens (proj J K p b) (proj J K p x) (proj J K p c) V)
    (move : Fixed J K p d b V)
    (last : Room J K p a c (proj J K p b - proj J K p c) ∨
      (b < x ∧ Room J K p a c (proj J K p x - proj J K p c))) :
    Minor.HasCertificate K := by
  obtain ⟨u,w,ε,G,cu,cw,_,cg,step⟩ := move
  have cp := tendsto_const_nhds (x := p) (f := (atTop : Filter ℕ))
  obtain ⟨lu,zu,fu⟩ := hd.near cp cu
  obtain ⟨lw,zw,fw⟩ := hb.near cp cw
  rw [same] at fu
  have cross := open_dir.eventual off db fw tendsto_const_nhds tendsto_const_nhds fu cg
    zw (tendsto_const_nhds (x := alt J K p x)) (tendsto_const_nhds (x := alt J K p c)) zu step
  have final : ∀ᶠ n in atTop, Room J K p a c (proj J K p (u n) - proj J K p c) ∨
      (w n < x ∧ Room J K p a c (proj J K p x - proj J K p c)) := by
    rcases last with h|⟨bx,h⟩
    · exact ((fu.sub_const (proj J K p c)).eventually h.eventually_nhds).mono
        fun _ k => Or.inl k
    exact (cw.eventually (gt_mem_nhds bx)).mono fun _ k => Or.inr ⟨k,h⟩
  have bx : b ≠ x := by
    rintro rfl
    exact off (by simp [t,det]; ring)
  have away := cw.eventually (eventually_ne_nhds bx)
  obtain ⟨n,cr,ln,mn,aw,wc,cu',up,f,ne⟩ := (cross.and (lu.and (lw.and
    ((cw.eventually (lt_mem_nhds ab)).and ((cw.eventually (gt_mem_nhds bc)).and
    ((cu.eventually (lt_mem_nhds cd)).and ((cu.eventually (gt_mem_nhds dp)).and
    (final.and away)))))))).exists
  rcases ne.lt_or_gt with wx|xw
  · exact one_chord aw wx xc cu' up pa ha mn hx hc ln ac cr
      (can_aim (f.elim Or.inr (fun q => Or.inl q.2)))
  · exact one_chord ax xw wc cu' up pa ha hx mn hc ln ac (Cross.swap cr)
      (can_aim (Or.inr (f.resolve_right fun r => r.1.asymm xw)))

end
end Tame.Chord
end

/-! ## Intrexagon.SlopeEquation -/
section

/-!
# The equation for an arbitrary prescribed slope

We work before division by depth. The viewer stays in the level of
the fixed mark. The equation is continuous in the two source variables.
-/
namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

def equation (J : Camera) (K : Knot) (p c x k u v : ℝ) :=
  (signed J K p x u - k * signal J K p u) *
    (J.L (ray K p c) - J.L (ray K p v)) +
    signed J K p x v * (J.L (ray K p u) - J.L (ray K p c))

variable {J : Camera} {K : Knot} {p a c x y z u v t : ℝ}

theorem continuous_equation (J : Camera) (K : Knot) (p c x k : ℝ) :
    (∀ v, Continuous (fun u => equation J K p c x k u v)) ∧
    (∀ u, Continuous (equation J K p c x k u)) := by
  have d : Continuous (ray K p) := K.continuous.sub continuous_const
  have g : Continuous (signal J K p) := continuous_signal J K p
  constructor <;> intro i <;> unfold equation signed <;> fun_prop

theorem at_mark (m : AtPlane J K p a x y) (c k v : ℝ) :
    equation J K p c x k a v = signed J K p x v * (J.L (ray K p a)-J.L (ray K p c)) := by
  simp [equation,on_line m,m.level]

theorem at_view (m : signal J K p u = 0) (c x k : ℝ) :
    equation J K p c x k u p = signed J K p x u * J.L (ray K p c) := by
  simp [equation,m,signed,ray]

theorem across_level (gv : signal J K p v = 0) (i) :
    signal J K v i = signal J K p i := by
  change J.Y (ray K v i) = _
  rw [Horizontal.change_origin K p,map_sub,show J.Y (ray K p v) = 0 from gv,sub_zero]
  rfl

theorem equation_sound {k : ℝ} (m : AtPlane J K p c x z)
    (gv : signal J K p v = 0) (hu : front J K v u) (hc : front J K v c)
    (eq : equation J K p c x k u v = 0) :
    (proj J K v u).1 - k*(proj J K v u).2 = (proj J K v c).1 ∧
      (proj J K v c).2 = 0 := by
  have yc : J.Y (ray K v c) = 0 := (across_level gv c).trans m.level
  have yu : J.Y (ray K v u) = signal J K p u := across_level gv u
  have xc : J.X (ray K p c) = x * J.L (ray K p c) := sub_eq_zero.mp (on_line m)
  constructor
  · have nu : J.L (ray K v u) ≠ 0 := ne_of_gt hu
    have nc : J.L (ray K v c) ≠ 0 := ne_of_gt hc
    change (J.L (ray K v u))⁻¹ * J.X (ray K v u) - k*((J.L (ray K v u))⁻¹ *
      J.Y (ray K v u)) = (J.L (ray K v c))⁻¹ * J.X (ray K v c)
    rw [yu,mul_left_comm k,← mul_sub,← div_eq_inv_mul,← div_eq_inv_mul,div_eq_div_iff nu nc]
    rw [Horizontal.change_origin K p v u,Horizontal.change_origin K p v c,
      map_sub,map_sub,map_sub,map_sub,xc]
    unfold equation signed at eq
    linear_combination eq
  simp [proj,yc]

theorem separated_depth (m : AtPlane J K p a x y) (n : AtPlane J K p c x z)
    (ne : y ≠ z) : J.L (ray K p a) - J.L (ray K p c) ≠ 0 := by
  intro eq
  apply ne
  apply mul_right_cancel₀ (positive n).ne'
  rw [← sub_eq_zero.mp eq,m.denom,sub_eq_zero.mp eq,n.denom]

theorem slope_near (h : Chosen J K p t) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    {P : ℝ → Prop} (preserve : ∀ u ∈ keep (signal J K p) a, Approaches P u)
    (k : ℝ) :
    ∃ᶠ w : ℝ × ℝ in 𝓝 (a,p), P w.1 ∧ equation J K p c x k w.1 w.2 = 0 := by
  have md (u) : keep (signal J K p) u ∈ catalog (signal J K p) t :=
    Or.inl (mem_range_self _)
  have ma : a ∈ keep (signal J K p) a := ⟨m.level,id,id⟩
  have pp : p ∈ keep (signal J K p) p := ⟨h.flat.self_of_nhds,id,id⟩
  have sep : (J.L ∘ K.curve) a ≠ (J.L ∘ K.curve) p := by
    intro eq
    have live := positive m
    simp only [ray,map_sub,show J.L (K.curve a) = J.L (K.curve p) from eq,
      sub_self,lt_self_iff_false] at live
  have po : value (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) p = 0 := by
    simp [through_apply,signed,ray]
  have eq := (through_apply J K p x a).trans (on_line m)
  have nz := separated_depth m n ne
  obtain ⟨first,second⟩ := continuous_equation J K p c x k
  refine solve_near first second (preserve a ma) ?_ ?_
  · apply (h.near x).mono
    intro v off
    rw [at_mark m]
    exact mul_ne_zero off nz
  have var := Clean.one h.clean (md a) (md p) po sep ma pp eq po
  simp only [Varies,through_apply] at var
  rcases var with mark|viewer
  · right
    constructor
    · apply mark.1.mono
      rintro u ⟨hu,lo⟩
      refine ⟨preserve u hu,?_⟩
      simp only [at_view hu.1]
      exact mul_neg_of_neg_of_pos lo (positive n)
    apply mark.2.mono
    rintro u ⟨hu,hi⟩
    refine ⟨preserve u hu,?_⟩
    simp only [at_view hu.1]
    exact mul_pos hi (positive n)
  left
  rcases nz.lt_or_gt with lo|hi
  · constructor
    · exact viewer.2.mono fun u r => by
        rw [at_mark m]
        exact mul_neg_of_pos_of_neg r.2 lo
    exact viewer.1.mono fun u r => by
      rw [at_mark m]
      exact mul_pos_of_neg_of_neg r.2 lo
  constructor
  · exact viewer.1.mono fun u r => by
      rw [at_mark m]
      exact mul_neg_of_neg_of_pos r.2 hi
  exact viewer.2.mono fun u r => by
    rw [at_mark m]
    exact mul_pos r.2 hi

end
end Tame.Chord
end

/-! ## Intrexagon.SignedDirection -/
section

/-!
# Every strict direction of an available sign

The scale is the signed displacement divided by the prescribed vertical
component, multiplied by the positive reciprocal depth. It tends to zero
with the departing parameter. No smoothness is used anywhere.
-/
namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p a c x y z t : ℝ} {U : Pt}

theorem on_front (m : AtPlane J K p a x y) : front J K p a := positive m

theorem on_alt (m : AtPlane J K p a x y) : alt J K p a = y :=
  (eq_inv_of_mul_eq_one_left m.denom).symm

theorem on_proj (m : AtPlane J K p a x y) : proj J K p a = (x,0) := by
  simp only [proj,on_alt m,m.horiz,show J.Y (ray K p a) = 0 from m.level,mul_zero]

structure Scope (J : Camera) (K : Knot) (p : ℝ) : Prop where
  flat : Flat (signal J K p) p
  solve : ∀ {a c x y z : ℝ}, AtPlane J K p a x y → AtPlane J K p c x z → y ≠ z →
    ∀ {P : ℝ → Prop}, (∀ u ∈ keep (signal J K p) a, Approaches P u) →
    ∀ k, ∃ᶠ w : ℝ × ℝ in 𝓝 (a,p), P w.1 ∧ equation J K p c x k w.1 w.2 = 0

theorem scope (h : Chosen J K p t) : Scope J K p :=
  ⟨h.flat,fun {_ _ _ _ _} m n ne {_} preserve k => slope_near h m n ne preserve k⟩

theorem Scope.signed_aim (h : Scope J K p) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z) (nz : U.2 ≠ 0)
    (permit : Can (signal J K p) a U.2) :
    Aim J K p a c U := by
  let P u := 0 < signal J K p u / U.2
  have retain : ∀ u ∈ keep (signal J K p) a, Approaches P u := by
    rintro u ⟨_,pu,nu⟩
    rcases nz.lt_or_gt with neg|pos
    · exact (nu (permit.2 neg)).mono fun _ r => div_pos_of_neg_of_neg r neg
    exact (pu (permit.1 pos)).mono fun _ r => div_pos r pos
  obtain ⟨s,cs,ok⟩ := exists_seq_forall_of_frequently (h.solve m n ne retain (U.1/U.2))
  let v i := (s i).2
  let u i := (s i).1
  have cv : Tendsto v atTop (𝓝 p) := cs.snd_nhds
  have cu : Tendsto u atTop (𝓝 a) := cs.fst_nhds
  obtain ⟨live,cz,_⟩ := (on_front m).near cv cu
  have nc := ((on_front n).near cv tendsto_const_nhds).1
  let ε i := alt J K (v i) (u i) * (signal J K p (u i) / U.2)
  have cy : Tendsto (fun i => signal J K p (u i)) atTop (𝓝 0) := by
    rw [← m.level]
    exact ((continuous_signal J K p).tendsto a).comp cu
  have ce : Tendsto ε atTop (𝓝 0) := by
    have cε := cz.mul (cy.div_const U.2)
    rw [zero_div,mul_zero] at cε
    exact cε
  refine ⟨v,u,fun _ => c,ε,fun _ => U,cv,cu,tendsto_const_nhds,ce,tendsto_const_nhds,?_⟩
  filter_upwards [live,nc,cv.eventually h.flat] with i lu lc flat
  obtain ⟨pos,e⟩ := ok i
  obtain ⟨slope,zero⟩ := equation_sound n flat lu lc e
  have eq : (proj J K (v i) (u i)).2 = ε i * U.2 := by
    change alt J K (v i) (u i) * signal J K (v i) (u i) = _
    rw [across_level flat]
    unfold ε
    rw [mul_assoc,div_mul_cancel₀ _ nz]
  refine ⟨mul_pos lu.pos pos,Prod.ext ?_ ?_⟩
  · change (proj J K (v i) (u i)).1 = (proj J K (v i) c).1 + ε i * U.1
    rw [sub_eq_iff_eq_add.mp slope,eq]
    congr 1
    field_simp
  · change (proj J K (v i) (u i)).2 = (proj J K (v i) c).2 + ε i * U.2
    rw [zero,zero_add,eq]

theorem Aim.swap (h : Aim J K p c a (-U)) : Aim J K p a c U := by
  obtain ⟨v,w,u,ε,G,cv,cw,cu,ce,cg,step⟩ := h
  refine ⟨v,u,w,ε,fun i => -G i,cv,cu,cw,ce,by simpa using cg.neg,?_⟩
  filter_upwards [step] with i e
  exact ⟨e.1,by rw [e.2,smul_neg,add_neg_cancel_right]⟩

def Allowed (g : ℝ → ℝ) (a c s : ℝ) :=
  (0 < s ∧ Far g a c) ∨ (s < 0 ∧ Far (-g) a c)

theorem Scope.available (h : Scope J K p) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    (sign : Allowed (signal J K p) a c U.2) : Aim J K p a c U := by
  rcases sign with ⟨pos,pl|mn⟩|⟨neg,pl|mn⟩
  · exact h.signed_aim m n ne pos.ne' (pl.can pos)
  · apply Aim.swap
    have lo : (-U).2 < 0 := neg_neg_of_pos pos
    exact h.signed_aim n m ne.symm lo.ne (mn.can lo)
  · exact h.signed_aim m n ne neg.ne (((plus_neg _ _).mp pl).can neg)
  apply Aim.swap
  have hi : 0 < (-U).2 := neg_pos.mpr neg
  exact h.signed_aim n m ne.symm hi.ne' (((minus_neg _ _).mp mn).can hi)

theorem available (h : Chosen J K p t) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    (sign : Allowed (signal J K p) a c U.2) : Aim J K p a c U :=
  (scope h).available m n ne sign

theorem signed_room (h : Chosen J K p t) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    (sign : Allowed (signal J K p) a c U.2) : Room J K p a c U := by
  rcases sign with ⟨pos,f⟩|⟨neg,f⟩
  · filter_upwards [(continuous_snd.tendsto U).eventually (lt_mem_nhds pos)] with V hv
    exact available h m n ne (Or.inl ⟨hv,f⟩)
  filter_upwards [(continuous_snd.tendsto U).eventually (gt_mem_nhds neg)] with V hv
  exact available h m n ne (Or.inr ⟨hv,f⟩)

theorem full_room (h : Chosen J K p t) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    (full : Full (signal J K p) a c) (nz : U.2 ≠ 0) : Room J K p a c U := by
  apply signed_room h m n ne
  exact nz.lt_or_gt.elim (fun l => Or.inr ⟨l,full.2⟩) (fun r => Or.inl ⟨r,full.1⟩)

end
end Tame.Chord
end

/-! ## Intrexagon.OutsideLine -/
section

/-!
# An extra mark outside the projected joining line

Separated depths and one off-level point give a plane-spanning triple
in denominator and normal coordinates. If the entire projected path
lay on the joining line, the viewer would lie on a forbidden trace.
-/
namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p a b c x y z u t : ℝ}

theorem linear_on (hu : front J K p u) (nz : (proj J K p b).2 ≠ 0)
    (eq : Chord.t (proj J K p b) (proj J K p u) (x,0) = 0) :
    J.X (ray K p u) = x * J.L (ray K p u) +
      ((proj J K p b).1 - x) / (proj J K p b).2 * J.Y (ray K p u) := by
  have hl : alt J K p u * J.L (ray K p u) = 1 := inv_mul_cancel₀ (ne_of_gt hu)
  simp only [Chord.t,det,Prod.fst_sub,Prod.snd_sub,sub_zero] at eq
  apply mul_left_cancel₀ hu.pos.ne'
  rw [mul_add,mul_left_comm _ x,hl,mul_one,mul_left_comm (alt J K p u) (_ / _),
    div_mul_eq_mul_div,add_comm x,← sub_eq_iff_eq_add,eq_div_iff nz]
  change ((proj J K p u).1 - x) * (proj J K p b).2 =
    ((proj J K p b).1 - x) * (proj J K p u).2
  exact (mul_comm _ _).trans (sub_eq_zero.mp eq).symm

theorem plane_area (m : AtPlane J K p a x y) (n : AtPlane J K p c x z)
    (ne : y ≠ z) (nz : (proj J K p b).2 ≠ 0) :
    area (J.L ∘ K.curve) (J.Y ∘ K.curve) a b c ≠ 0 := by
  have l := separated_depth m n ne
  have g := m.level
  have h := n.level
  have off : J.Y (ray K p b) ≠ 0 := right_ne_zero_of_mul nz
  simp only [ray,signal,Function.comp_apply,map_sub] at l g h off
  rw [sub_sub_sub_cancel_right] at l
  simp only [area,Function.comp_apply,sub_eq_zero.mp g,sub_eq_zero.mp h,sub_self,
    mul_zero,sub_zero]
  exact mul_ne_zero l off

theorem outside_through {v : ℝ} (av : Avoid J K p p)
    (m : AtPlane J K p a x y) (n : AtPlane J K p c x z) (ne : y ≠ z)
    (ab : a < b) (bc : b < c) (nz : (proj J K p b).2 ≠ 0)
    (other : (proj J K p v).2 ≠ 0) (live : ∀ u ∈ Ioo a c, front J K p u) :
    ∃ u ∈ Ioo a c, Chord.t (proj J K p v) (proj J K p u) (proj J K p c) ≠ 0 := by
  by_contra! eq
  rw [on_proj n] at eq
  obtain ⟨a',b',c'⟩ := trace_between ab bc
  exact av.trace (plane_area m n ne nz) a' b' c' fun i u => linear_on (live _ u) other (eq i u)

end
end Tame.Chord
end

/-! ## Intrexagon.CloseBall -/
section

/-!
# A regular ball from a division in a product chart

A closed comparison between each pair of successive pieces suffices.
Overlaps of the closed pieces at the two cuts are allowed.
-/
namespace Tame.Stack
open Set Turn Metric Ray
noncomputable section
variable {K : Knot} {G : Space ≃ₜ Strip} {L a b R : ℝ} {P Q : Set ℝ}

theorem Window.cube_passages (w : Window (trace G K) L a b R)
    (cover : P ∪ Q = Icc L a ∪ Icc b R)
    (chart : ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ Encloses (Chunk (trace G K) P)
      (Chunk (trace G K) (Icc a b)) (Chunk (trace G K) Q) H) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ (∀ y, ‖H (G y)‖ ≤ 1 → ‖G y‖ ≤ 1) ∧
      ∀ i ∈ Ico a (a+1),
        (‖H (G (K.curve i))‖ < 1 ↔ a < i ∧ i < b) ∧
        (‖H (G (K.curve i))‖ ≤ 1 ↔ i ≤ b) := by
  let k := trace G K
  have inj := trace_inj G K w.len
  have out {i : ℝ} (hi : i ∈ Icc L a ∪ Icc b R)
      (bi : ‖k i‖ ≤ 1) : k i ∈ Chunk k P ∪ Chunk k Q := by
    rw [← cover] at hi
    rcases hi with hi | hi
    · exact Or.inl (Chunk.mem.mpr ⟨mem_image_of_mem k hi,bi⟩)
    exact Or.inr (Chunk.mem.mpr ⟨mem_image_of_mem k hi,bi⟩)
  have inner {i : ℝ} (hi : i ∈ Ioo a b) : k i ∉ Chunk k P ∪ Chunk k Q := by
    intro bad
    have mem : k i ∈ k '' (P ∪ Q) := by
      rw [image_union]
      exact bad.imp (fun hx => hx.1) (fun hy => hy.1)
    rw [cover] at mem
    obtain ⟨j,hj,e⟩ := mem
    have eq := inj (w.ends_inside hj) (w.inside (Ioo_subset_Icc_self hi)) e
    rw [eq] at hj
    exact hj.elim (fun h => hi.1.not_ge h.2) (fun h => hi.2.not_ge h.1)
  obtain ⟨F,ap,inside,closed,op,ext,bd⟩ := chart
  refine ⟨F,ap,fun y => inside (G y),?_⟩
  intro i hi
  change (‖F (k i)‖ < 1 ↔ _) ∧ (‖F (k i)‖ ≤ 1 ↔ _)
  have f (j : ℝ) (hj : j ∈ Icc a b) : k j ∈ Chunk k (Icc a b) :=
    Chunk.mem.mpr ⟨mem_image_of_mem k hj,(w.inner j hj).le⟩
  have upper (ib : i ≤ b) : ‖F (k i)‖ ≤ 1 := closed _ (f _ ⟨hi.1,ib⟩)
  have lower (bi : b < i) : 1 < ‖F (k i)‖ := by
    by_contra! e
    have bi' := inside _ e
    have exterior : k i ∈ Chunk k P ∪ Chunk k Q := by
      rcases le_or_gt i R with ir|ri
      · exact out (Or.inr ⟨bi.le,ir⟩) bi'
      rcases le_or_gt i (L+1) with il|li
      · exact False.elim ((w.remote _ ⟨ri.le,il⟩).not_ge bi')
      have per : k (i-1) = k i := congrArg G (K.periodic.sub_eq i)
      rw [← per] at bi' ⊢
      exact out (Or.inl ⟨by linarith,by linarith [hi.2]⟩) bi'
    have notmid : k i ∉ Chunk k (Icc a b) := by
      rintro ⟨⟨j,hj,eq⟩,_⟩
      exact knot_distinct K (hj.2.trans_lt bi) (by linarith [hi.2,hj.1]) (G.injective eq)
    exact (ext _ exterior notmid).not_ge e
  refine ⟨⟨fun h => ?_,fun cin => op _ (f _ (Ioo_subset_Icc_self cin)) (inner cin)⟩,
    ⟨fun h => le_of_not_gt (fun bi => (lower bi).not_ge h),upper⟩⟩
  have ib := le_of_not_gt (fun bi => (lower bi).not_ge h.le)
  have bi' := inside _ h.le
  refine ⟨hi.1.lt_of_ne ?_,ib.lt_of_ne ?_⟩
  · intro e
    exact h.not_ge (bd _ (out (Or.inl ⟨w.la.le.trans_eq e,e.ge⟩) bi'))
  · intro e
    exact h.not_ge (bd _ (out (Or.inr ⟨e.ge,e.le.trans w.br.le⟩) bi'))

theorem Division.cube_passages (d : Division (trace G K) L a b R P Q)
    (w : Window (trace G K) L a b R) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ (∀ y, ‖H (G y)‖ ≤ 1 → ‖G y‖ ≤ 1) ∧
      ∀ i ∈ Ico a (a+1),
        (‖H (G (K.curve i))‖ < 1 ↔ a < i ∧ i < b) ∧
        (‖H (G (K.curve i))‖ ≤ 1 ↔ i ≤ b) :=
  w.cube_passages d.cover
    (d.layers w (G.continuous.comp K.continuous) (trace_inj G K w.len)).cube

end
end Tame.Stack
end

/-! ## Intrexagon.ChartCriterion -/
section

/-!
# The enclosure hypothesis in the revised proof

The model is the closed unit cube in the product norm. Charts in the
reduction carry a two-sided compact approximation by PL homeomorphisms.
The extra construction rules retain exact local passage data when chart sequences converge.
-/
namespace Tame.View
open Set Turn Metric Stack
noncomputable section

def BoxAt (K : Knot) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (G : Space ≃ₜ Strip) (a b : ℝ), PL.Made G ∧
    a < t ∧ t < b ∧ b < a+1 ∧
    (∀ y, ‖G y‖ ≤ 1 → dist y (K.curve t) < ε) ∧
    (∀ u ∈ Ico a (a+1),
      (‖G (K.curve u)‖ < 1 ↔ a < u ∧ u < b) ∧
      (‖G (K.curve u)‖ ≤ 1 ↔ u ≤ b))

variable {K : Knot} {t : ℝ}

theorem BoxAt.regular (h : BoxAt K t) : RegularAt K t := by
  intro ε pos
  obtain ⟨G,a,b,_,at',tb,ba,near,f⟩ := h ε pos
  obtain ⟨B,g⟩ := round_box
  exact ⟨G.trans B,a,b,at',tb,ba,fun y e => near y ((g _).2.mp e),
    fun i hi => ⟨(g _).1.trans (f i hi).1,(g _).2.trans (f i hi).2⟩⟩

/-- Topological input. The charts have an extra approximation requirement. -/
def ChartCriterion : Prop :=
  ∀ K : Knot, ¬ HasTrefoilHexagon K → (∀ t, BoxAt K t) → IsTame K

/-- Input from the angular trace construction at a point lacking the charts. -/
def BoxTrace : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ HasTrefoilHexagon K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → ∃ J ⊆ I, Window K t J ∧ Planar K t J

def LineReturns : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ HasTrefoilHexagon K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → StraightViewer K t I →
      (∃ L : Form, Separates K t L) ∧ ∃ p ∈ I, Returns K t p

def PlaneReturns : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ HasTrefoilHexagon K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → Planar K t I →
    ∀ C : Set ℝ, ViewSet K I C →
      (∃ L : Form, Separates K t L) ∧ ∃ p ∈ C, Returns K t p

theorem boxes_of_views (angle : BoxTrace) (line : LineReturns) (plane : PlaneReturns)
    (absent : ¬ HasTrefoilHexagon K) (t : ℝ) : BoxAt K t := by
  by_contra fail
  refine two_planes K t ?_
  intro I w
  obtain ⟨J,s,v,g⟩ := angle K t absent fail I w
  rcases v.viewers with h|⟨C,c⟩
  · obtain ⟨sep,p,m,r⟩ := line K t absent fail J v h
    exact ⟨sep,p,s m,r⟩
  obtain ⟨sep,p,m,r⟩ := plane K t absent fail J v g C c
  exact ⟨sep,p,s (c.inside m),r⟩

/-- Input from the angular trace construction at a point lacking the charts. -/
def SignedBoxTrace : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ Minor.HasCertificate K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → ∃ J ⊆ I, Window K t J ∧ Planar K t J

def SignedLineReturns : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ Minor.HasCertificate K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → StraightViewer K t I →
      (∃ L : Form, Separates K t L) ∧ ∃ p ∈ I, Returns K t p

def SignedPlaneReturns : Prop :=
  ∀ (K : Knot) (t : ℝ), ¬ Minor.HasCertificate K → ¬ BoxAt K t →
    ∀ I : Set ℝ, Window K t I → Planar K t I →
    ∀ C : Set ℝ, ViewSet K I C →
      (∃ L : Form, Separates K t L) ∧ ∃ p ∈ C, Returns K t p

theorem signed_boxes (angle : SignedBoxTrace) (line : SignedLineReturns) (plane : SignedPlaneReturns)
    (absent : ¬ Minor.HasCertificate K) (t : ℝ) : BoxAt K t := by
  by_contra fail
  refine two_planes K t ?_
  intro I w
  obtain ⟨J,s,v,g⟩ := angle K t absent fail I w
  rcases v.viewers with h|⟨C,c⟩
  · obtain ⟨sep,p,m,r⟩ := line K t absent fail J v h
    exact ⟨sep,p,s m,r⟩
  obtain ⟨sep,p,m,r⟩ := plane K t absent fail J v g C c
  exact ⟨sep,p,s (c.inside m),r⟩

end
end Tame.View
end

/-! ## Intrexagon.PlanarViews -/
section

/-!
# The nonlinear planar family and the interior of a line segment

Both constructions produce the same Family. For a straight segment
the X coordinate is injective, while L and Y are constant there.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

variable {K : Knot} {t : ℝ} {I C : Set ℝ}

theorem planar_family (w : View.Window K t I) (pl : View.Planar K t I) (v : View.ViewSet K I C) :
    ∃ J, Family J K t C := by
  obtain ⟨Y,ny,all⟩ := pl
  obtain ⟨p,pc⟩ := v.filled
  obtain ⟨q,⟨_,qc⟩,nq⟩ := v.off univ isOpen_univ ⟨p,mem_univ _,pc⟩
    (K.curve p) (ray K p t)
  have off : ray K p q ∉ Submodule.span ℝ {ray K p t} := nq
  have ne : ray K p q ≠ 0 := by rintro e; exact off (e ▸ Submodule.zero_mem _)
  have ind : ray K p t ∉ Submodule.span ℝ {ray K p q} := by
    intro hit
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp hit
    have nz := (View.ray_ne (w.sub (v.inside pc)) K).symm
    have na : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at eq
      exact nz (by simp [View.ray,← sub_eq_zero.mp
        (show K.curve t - K.curve p = 0 from eq.symm)])
    exact off (Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [← eq,inv_smul_smul₀ na]⟩)
  have plane (i) (u : i ∈ I) : Y (K.curve i) = Y (K.curve t) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact all _ u)
  have yv : Y (ray K p t) = 0 := by simp [ray,plane p (v.inside pc)]
  have yn : Y (ray K p q) = 0 := by simp [ray,plane p (v.inside pc),plane q (v.inside qc)]
  obtain ⟨J,h,one,_,_,f⟩ := choose_camera ne ind yv yn ny
  refine ⟨J,f,v.cp,v.inside.trans w.sub,?_,⟨p,pc,one.symm ▸ one_pos⟩,?_⟩
  · intro i ic
    filter_upwards [w.opened.mem_nhds (v.inside ic)] with j hj
    rw [signal,Function.comp_apply,h]
    exact all _ hj
  exact f.miss (p := t) v (fun i ic => by rw [h,plane i (v.inside ic)])

theorem interval_off {a b : ℝ} (ab : a < b) (f : ℝ → ℝ) (inj : InjOn f (Icc a b)) :
    Dense {p : Icc a b | f p ≠ 0} := by
  letI : Nontrivial (Icc a b) :=
    ⟨⟨⟨a,left_mem_Icc.mpr ab.le⟩,⟨b,right_mem_Icc.mpr ab.le⟩,fun e => ab.ne (congrArg Subtype.val e)⟩⟩
  intro x
  by_cases h : f x = 0
  · refine closure_mono ?_ (dense_compl_singleton x x)
    intro y hy e
    exact hy (Subtype.ext (inj y.property x.property (e.trans h.symm)))
  exact subset_closure h

def Parallel (J : Camera) (K : Knot) (C : Set ℝ) :=
  ∀ p ∈ C, ∀ᶠ u in 𝓝 p, J.L (ray K p u) = 0

theorem interval_family (w : View.Window K t I) (l : View.StraightViewer K t I) :
    ∃ J C, C ⊆ I ∧ Family J K t C ∧ Parallel J K C ∧
      ∃ a b : ℝ, a < b ∧ C = Icc a b := by
  obtain ⟨a,b,A,n,ab,sub,off,line⟩ := l
  obtain ⟨c,ac,cb⟩ := exists_between ab
  obtain ⟨d,cd,db⟩ := exists_between cb
  have inc : Icc c d ⊆ Ioo a b := Icc_subset_Ioo ac db
  have ct : c ∈ Ioo a b := ⟨ac,cb⟩
  have dt : d ∈ Ioo a b := ⟨ac.trans cd,db⟩
  have ne : n ≠ 0 := by
    rintro rfl
    have eq (u) (m : u ∈ Ioo a b) : K.curve u = A := by
      simpa [Ray.axisLine,sub_eq_zero] using line u m
    exact cd.ne (View.self_inj K t (w.sub (sub ct)) (w.sub (sub dt)) ((eq _ ct).trans (eq _ dt).symm))
  obtain ⟨Y,yv,yn,ny⟩ := normal_two (K.curve t-A) n
  obtain ⟨J,h,one,ln,_,f⟩ := choose_camera ne
    (show K.curve t-A ∉ Submodule.span ℝ {n} from off) yv yn ny
  have on (u) (m : u ∈ Ioo a b) :
      J.L (K.curve u) = J.L A ∧ J.Y (K.curve u) = J.Y A := by
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (line u m)
    rw [h,← sub_eq_zero,← map_sub,← hs,map_smul,ln,smul_zero]
    simp [← sub_eq_zero,← map_sub,← hs,yn]
  have yt : J.Y (K.curve t) = J.Y A := by rw [h,← sub_eq_zero,← map_sub,yv]
  have good (u) (m : u ∈ Ioo a b) : J.L (ray K u t) = 1 := by
    rw [ray,map_sub,(on u m).1,← map_sub,one]
  refine ⟨J,Icc c d,inc.trans sub,⟨f,isCompact_Icc,inc.trans (sub.trans w.sub),?_,
    ⟨c,⟨le_rfl,cd.le⟩,by rw [good c ct]; exact one_pos⟩,?_⟩,?_,c,d,cd,rfl⟩
  · intro p pc
    filter_upwards [isOpen_Ioo.mem_nhds (inc pc)] with u hu
    simp [signal,ray,(on u hu).2,yt]
  · intro m
    apply interval_off cd (value (J.X ∘ K.curve) (J.L ∘ K.curve) m)
    intro u hu v hv eq
    obtain ⟨lu,yu⟩ := on u (inc hu)
    obtain ⟨lv,yv'⟩ := on v (inc hv)
    simp only [value,Function.comp_apply,lu,lv,sub_left_inj] at eq
    apply View.self_inj K t (w.sub (sub (inc hu))) (w.sub (sub (inc hv)))
    exact sub_eq_zero.mp (f _ (by rw [map_sub,lu,lv,sub_self]) (by rw [map_sub,eq,sub_self])
      (by rw [map_sub,yu,yv',sub_self]))
  intro p pc
  filter_upwards [isOpen_Ioo.mem_nhds (inc pc)] with u hu
  rw [ray,map_sub,(on u hu).1,(on p (inc pc)).1,sub_self]

end
end Tame.Level
end

/-! ## Intrexagon.CentralReturn -/
section

/-!
# The shared remaining assertion for the two planar settings

A camera family is of one of the two kinds in Section 4. The local
question in Section 9 is whether, in the absence of boxes, both signs
are forced and the central sight line has the indicated mates.
The separation conclusion is proved, not part of this question.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def Configured (J : Camera) (K : Knot) (p t : ℝ) :=
  t ∈ bothSet (signal J K p) ∧
    MateReturns J K p t (planeSites J K p t).1 (planeSites J K p t).2

variable {J : Camera} {K : Knot} {p t : ℝ} {C : Set ℝ}

theorem Family.obtain_generic (a : Family J K t C) {P : ℝ → Prop}
    (g : ∀ᶠ q : C in residual C, Chosen J K q t → P q) :
    ∃ p ∈ C, Chosen J K p t ∧ P p := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp a.cp
  have op : IsOpen {q : C | 0 < J.L (ray K q t)} := isOpen_lt continuous_const
    (J.L.continuous.comp (continuous_const.sub (K.continuous.comp continuous_subtype_val)))
  obtain ⟨p,pc,h⟩ := a.good
  obtain ⟨q,f,b,c⟩ := (dense_of_mem_residual (a.selected.and g)).inter_open_nonempty _ op
    ⟨⟨p,pc⟩,h⟩
  exact ⟨q,q.property,b f,c (b f)⟩

theorem Configured.finish (a : Configured J K p t) (v : Chosen J K p t)
    (absent : ¬ Minor.HasCertificate K) :
    (∃ L : View.Form, View.Separates K t L) ∧ View.Returns K t p :=
  a.2.finish v.clean v.rev v.faithful v.mark v.tp v.pt absent a.1

end
end Tame.Level
end

/-! ## Intrexagon.FullMates -/
section

/-!
# Lower mates with both signs available

A lower mate is relevant to the obstruction precisely when its pair
with the center is full. With only one sign at the center, all such
lower mates admit that sign. If the center has both signs every lower
mate qualifies.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def FullLower (J : Camera) (K : Knot) (p t x z i : ℝ) :=
  Lower J K p x z i ∧ Full (signal J K p) i t

variable {J : Camera} {K : Knot} {p t x z i : ℝ} {g : ℝ → ℝ}

theorem full_of_both (b : t ∈ bothSet g) : Full g i t :=
  ⟨Or.inr b.2.2,Or.inr ((minus_neg g t).mpr b.2.1)⟩

theorem full_of_plus (p : Plus g i) (q : Plus g t) : Full g i t :=
  ⟨Or.inl p,Or.inr ((minus_neg g t).mpr q)⟩

theorem FullLower.flip (h : FullLower J K p t x z i) :
    FullLower (opposite J) K p t x z i := by
  obtain ⟨⟨y,k,m⟩,full⟩ := h
  exact ⟨⟨y,k,flip_mark m⟩,by rw [opposite_signal]; exact full.neg⟩

theorem FullLower.back (h : FullLower J K p t x z i) :
    FullLower J K.back (-p) (backwards t) x z (backwards i) := by
  refine ⟨h.1.back,h.2.1.imp back_plus back_minus,?_⟩
  have e := h.2.2
  simp only [Far,plus_neg,minus_neg] at e ⊢
  exact e.imp back_minus back_plus

theorem Higher.flip (h : Higher J K p x z i) : Higher (opposite J) K p x z i := by
  obtain ⟨y,k,m⟩ := h
  exact ⟨y,k,flip_mark m⟩

theorem FullLower.plus (h : FullLower J K p t x z i)
    (n : ¬ Minus (signal J K p) t) : Plus (signal J K p) i :=
  h.2.1.resolve_right n

theorem full_left_pos (low : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (n : ¬ Minus (signal J K p) t) : Left (signal J K p) t := by
  intro a at'
  obtain ⟨i,⟨ai,it⟩,l⟩ := frequently_iff.mp low (Ioo_mem_nhdsLT at')
  exact frequently_iff.mp (l.plus n) (Ioo_mem_nhds ai it)

theorem Chosen.mixed_positive (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (n : ¬ Minus (signal J K p) t)
    (low : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (high : ∃ᶠ i in 𝓝[<] t, Higher J K p x z i) : Minor.HasCertificate K := by
  have left := full_left_pos low n
  have ev : ∀ᶠ i in 𝓝 t, 0 ≤ signal J K p i :=
    (not_frequently.mp n).mono fun _ h => le_of_not_gt h
  obtain ⟨u,ut,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem ev
      (Ioi_mem_nhds (show p-1 < t by linarith only [a.pt]))))
  obtain ⟨i,⟨ui,it⟩,l⟩ := frequently_iff.mp low (Ioo_mem_nhdsLT ut)
  obtain ⟨b,⟨ib,bt⟩,y,zy,mb⟩ := frequently_iff.mp high (Ioo_mem_nhdsLT it)
  obtain ⟨c,⟨bc,ct⟩,w,zw,mc⟩ := frequently_iff.mp high (Ioo_mem_nhdsLT bt)
  obtain ⟨e,ez,mi⟩ := l.1
  have pi : p < i+1 := sub_lt_iff_lt_add.mp (sub (show i ∈ Ioo u t from ⟨ui,it⟩)).2
  have rel : Linked J K i b c t p := ⟨⟨ib,bc,ct,a.tp,pi⟩,x,x,e,y,w,z,
    mi,mb,mc,m,ez.trans zw,zy⟩
  have init : Initial (signal J K p) b t := by
    obtain ⟨j,mj,pj⟩ := left b bt
    refine ⟨⟨j,mj,pj.ne'⟩,?_⟩
    rintro r ⟨_,rt⟩ ⟨v,⟨bv,vr⟩,ne⟩
    have ge : 0 ≤ signal J K p v := (sub ⟨ui.trans (ib.trans bv),vr.trans_le rt⟩).1
    exact ⟨v,⟨bv,vr⟩,ge.lt_of_ne ne.symm⟩
  exact a.rules.guard rel init (Or.inl left.plus) (Or.inl (l.plus n))

theorem Chosen.opposed_positive (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (n : ¬ Minus (signal J K p) t)
    (left : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (right : ∃ᶠ i in 𝓝[>] t, FullLower J K p t x z i) : Minor.HasCertificate K := by
  obtain ⟨i,⟨pi,it⟩,li⟩ := frequently_iff.mp left
    (Ioo_mem_nhdsLT (show p-1 < t by linarith only [a.pt]))
  obtain ⟨d,⟨td,dp⟩,ld⟩ := frequently_iff.mp right (Ioo_mem_nhdsGT a.tp)
  obtain ⟨e,ez,mi⟩ := li.1
  obtain ⟨w,wz,md⟩ := ld.1
  have cy := (continuous_snd.tendsto (x,z)).comp (lim_planeSites m)
  have late : ∀ᶠ u in 𝓝 t, w < (planeSites J K p u).2 := cy.eventually (lt_mem_nhds wz)
  have early : ∀ᶠ u in 𝓝 t, e < (planeSites J K p u).2 := cy.eventually (lt_mem_nhds ez)
  obtain ⟨j,lj,⟨ij,jt⟩,wj⟩ := (left.and_eventually ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT it)).and (late.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨k,lk,⟨tk,kd⟩,ek⟩ := (right.and_eventually ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT td)).and (early.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨v,_,mj⟩ := lj.1
  obtain ⟨u,_,mk⟩ := lk.1
  rw [site_eq mj] at wj
  rw [site_eq mk] at ek
  have rel : Linked J K i j k d p :=
    ⟨⟨ij,jt.trans tk,kd,dp,sub_lt_iff_lt_add.mp pi⟩,x,x,e,v,u,w,mi,mj,mk,md,ek,wj⟩
  exact a.full _ _ _ _ rel (full_of_plus (li.plus n) (lk.plus n))
    (full_of_plus (ld.plus n) (lj.plus n))

theorem Chosen.mixed_left (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (absent : ¬ Minor.HasCertificate K)
    (low : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (high : ∃ᶠ i in 𝓝[<] t, Higher J K p x z i) : t ∈ bothSet (signal J K p) := by
  refine ⟨m.level,Classical.byContradiction ?_,Classical.byContradiction ?_⟩
  · intro n
    exact absent (a.flip.mixed_positive (flip_mark m) (by simpa [opposite_signal] using n)
      (low.mono fun _ u => u.flip) (high.mono fun _ u => u.flip))
  exact fun n => absent (a.mixed_positive m n low high)

theorem Chosen.mixed_right (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (absent : ¬ Minor.HasCertificate K)
    (low : ∃ᶠ i in 𝓝[>] t, FullLower J K p t x z i)
    (high : ∃ᶠ i in 𝓝[>] t, Higher J K p x z i) : t ∈ bothSet (signal J K p) := by
  have both := a.back.mixed_left (back_on m) (fun h => absent h.back)
    ((back_nhds t).1.frequently (low.mono fun _ h => h.back))
    ((back_nhds t).1.frequently (high.mono fun _ h => h.back))
  have h := And.intro (back_plus both.2.1) (back_minus both.2.2)
  rw [back_twice,neg_neg,back_back] at h
  exact ⟨m.level,h⟩

theorem Chosen.opposed (a : Chosen J K p t) (m : AtPlane J K p t x z)
    (absent : ¬ Minor.HasCertificate K)
    (left : ∃ᶠ i in 𝓝[<] t, FullLower J K p t x z i)
    (right : ∃ᶠ i in 𝓝[>] t, FullLower J K p t x z i) : t ∈ bothSet (signal J K p) := by
  refine ⟨m.level,Classical.byContradiction ?_,Classical.byContradiction ?_⟩
  · intro n
    exact absent (a.flip.opposed_positive (flip_mark m) (by simpa [opposite_signal] using n)
      (left.mono fun _ u => u.flip) (right.mono fun _ u => u.flip))
  exact fun n => absent (a.opposed_positive m n left right)

end
end Tame.Level
end

/-! ## Intrexagon.CutAlternatives -/
section

/-!
# Which local cut constructions still have to be made?

Write F and B for arbitrarily short active straddlers in the forward
and backward orders. The logical argument treats one and two signs
uniformly by testing fullness of a lower mate with the center.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def UpperFrom (J : Camera) (K : Knot) (p t : ℝ) (l : Filter ℝ) : Prop :=
  ∃ᶠ i in l, Higher J K p (planeSites J K p t).1 (planeSites J K p t).2 i

def LowerFrom (J : Camera) (K : Knot) (p t : ℝ) (l : Filter ℝ) : Prop :=
  ∃ᶠ i in l, FullLower J K p t (planeSites J K p t).1 (planeSites J K p t).2 i

variable {J : Camera} {K : Knot} {p t : ℝ} {F B : Prop}

inductive CutAlternative (J : Camera) (K : Knot) (p t : ℝ) (F B : Prop) : Prop where
  | ordered (no : ¬B) (left : ¬UpperFrom J K p t (𝓝[<] t))
      (right : ¬LowerFrom J K p t (𝓝[>] t))
  | reversed (no : ¬F) (right : ¬UpperFrom J K p t (𝓝[>] t))
      (left : ¬LowerFrom J K p t (𝓝[<] t))
  | high (l : ¬LowerFrom J K p t (𝓝[<] t)) (r : ¬LowerFrom J K p t (𝓝[>] t))
      (all : ¬ F ∧ ¬ B ∧ UpperFrom J K p t (𝓝[<] t) ∧ UpperFrom J K p t (𝓝[>] t))
  | forward (l : ¬LowerFrom J K p t (𝓝[<] t)) (r : ¬LowerFrom J K p t (𝓝[>] t))
      (f : F) (hi : UpperFrom J K p t (𝓝[<] t))
  | backward (l : ¬LowerFrom J K p t (𝓝[<] t)) (r : ¬LowerFrom J K p t (𝓝[>] t))
      (b : B) (hi : UpperFrom J K p t (𝓝[>] t))
  | remaining (l : ¬LowerFrom J K p t (𝓝[<] t)) (r : ¬LowerFrom J K p t (𝓝[>] t))
      (both : F ∧ B) (left : ¬UpperFrom J K p t (𝓝[<] t))
      (right : ¬UpperFrom J K p t (𝓝[>] t))

theorem Chosen.alternatives (a : Chosen J K p t) (absent : ¬ Minor.HasCertificate K)
    (left : LowerFrom J K p t (𝓝[<] t) → ¬B)
    (right : LowerFrom J K p t (𝓝[>] t) → ¬F) :
    Configured J K p t ∨ CutAlternative J K p t F B := by
  classical
  by_cases l : LowerFrom J K p t (𝓝[<] t)
  · by_cases r : LowerFrom J K p t (𝓝[>] t)
    · exact Or.inl ⟨a.opposed a.mark absent l r,
        Or.inl ⟨l.mono fun _ h => h.1,r.mono fun _ h => h.1⟩⟩
    by_cases u : UpperFrom J K p t (𝓝[<] t)
    · exact Or.inl ⟨a.mixed_left a.mark absent l u,
        Or.inr (Or.inl ⟨l.mono fun _ h => h.1,u⟩)⟩
    exact Or.inr (.ordered (left l) u r)
  by_cases r : LowerFrom J K p t (𝓝[>] t)
  · by_cases u : UpperFrom J K p t (𝓝[>] t)
    · exact Or.inl ⟨a.mixed_right a.mark absent r u,
        Or.inr (Or.inr ⟨r.mono fun _ h => h.1,u⟩)⟩
    exact Or.inr (.reversed (right r) u l)
  right
  by_cases f : F <;> by_cases b : B
  · by_cases u : UpperFrom J K p t (𝓝[<] t)
    · exact .forward l r f u
    by_cases v : UpperFrom J K p t (𝓝[>] t)
    · exact .backward l r b v
    exact .remaining l r ⟨f,b⟩ u v
  · by_cases u : UpperFrom J K p t (𝓝[<] t)
    · exact .forward l r f u
    exact .ordered b u r
  · by_cases v : UpperFrom J K p t (𝓝[>] t)
    · exact .backward l r b v
    exact .reversed f v l
  by_cases u : UpperFrom J K p t (𝓝[<] t)
  · by_cases v : UpperFrom J K p t (𝓝[>] t)
    · exact .high l r ⟨f,b,u,v⟩
    exact .reversed f v l
  exact .ordered b u r

end
end Tame.Level
end

/-! ## Intrexagon.ActiveLevel -/
section

/-!
# Active straddlers on the central level

Within one plane an active backward pair always admits one of its
initial signs. A full pair on different blocks has this property because
one of the two signs occurs on every nonflat initial interval.
-/
namespace Tame.Level
open Support Filter Topology Set Placed
noncomputable section

def NonflatGap (g : ℝ → ℝ) (i j : ℝ) := ∃ u ∈ Ioo i j, g u ≠ 0

def Active (g : ℝ → ℝ) (i j : ℝ) :=
  (Initial g i j ∧ Far g j i) ∨ (Initial (-g) i j ∧ Far (-g) j i)

def Backward (J : Camera) (K : Knot) (p i j : ℝ) :=
  ∃ x z y, AtPlane J K p i x z ∧ AtPlane J K p j x y ∧ y < z ∧ Active (signal J K p) i j

def Across (t : ℝ) (R : ℝ → ℝ → Prop) :=
  ∀ a < t, ∀ b > t, ∃ i ∈ Ioo a t, ∃ j ∈ Ioo t b, R i j

variable {J : Camera} {K : Knot} {p t z i j k l : ℝ} {g : ℝ → ℝ} {R S : ℝ → ℝ → Prop}

theorem initial_choice (h : NonflatGap g i j) : Initial g i j ∨ Initial (-g) i j := by
  by_cases a : Initial g i j
  · exact Or.inl a
  right
  have gap : NonflatGap (-g) i j := by simpa [NonflatGap] using h
  have ex : ∃ u ∈ Ioc i j, NonflatGap g i u ∧ ∀ v ∈ Ioo i u, g v ≤ 0 := by
    by_contra! no
    exact a ⟨h,fun u m r => no u m r⟩
  obtain ⟨u,⟨iu,_⟩,⟨v,⟨iv,vu⟩,gv⟩,le⟩ := ex
  refine ⟨gap,?_⟩
  rintro w _ ⟨q,⟨iq,qw⟩,nz⟩
  rcases le_total u w with few|many
  · exact ⟨v,⟨iv,vu.trans_le few⟩,by simpa using (le v ⟨iv,vu⟩).lt_of_ne gv⟩
  have n : g q ≠ 0 := by simpa using nz
  exact ⟨q,⟨iq,qw⟩,by simpa using (le q ⟨iq,qw.trans_le many⟩).lt_of_ne n⟩

theorem active_of_full (f : Full g j i) (h : NonflatGap g i j) : Active g i j :=
  (initial_choice h).imp (fun a => ⟨a,f.1⟩) (fun a => ⟨a,f.2⟩)

theorem Chosen.guard (a : Chosen J K p t) (z : Linked J K i j k l p)
    (act : Active (signal J K p) j l) (f : Full (signal J K p) i k) :
    Minor.HasCertificate K := by
  rcases act with ⟨r,h⟩|⟨r,h⟩
  · exact a.rules.guard z r h f.1
  exact a.flip.rules.guard z.opposite (by rwa [opposite_signal]) (by rwa [opposite_signal])
    (by rw [opposite_signal]; exact f.2)

theorem Across.split (a : Across t (fun i j => R i j ∨ S i j)) :
    Across t R ∨ Across t S := by
  by_contra! no
  unfold Across at no
  push Not at no
  obtain ⟨⟨u,ut,v,tv,p⟩,⟨w,wt,r,tr,q⟩⟩ := no
  obtain ⟨i,⟨ii,it⟩,j,⟨tj,jj⟩,s⟩ := a _ (max_lt ut wt) _ (lt_min tv tr)
  exact s.elim (p i ⟨(le_max_left _ _).trans_lt ii,it⟩ j ⟨tj,jj.trans_le (min_le_left _ _)⟩)
    (q i ⟨(le_max_right _ _).trans_lt ii,it⟩ j ⟨tj,jj.trans_le (min_le_right _ _)⟩)

theorem Chosen.no_backward (a : Chosen J K p t) (absent : ¬ Minor.HasCertificate K)
    (low : LowerFrom J K p t (𝓝[<] t)) : ¬ Across t (Backward J K p) := by
  intro hit
  obtain ⟨i,⟨pi,it⟩,⟨e,ez,on⟩,f⟩ := frequently_iff.mp low
    (Ioo_mem_nhdsLT (show p-1 < t by linarith only [a.pt]))
  obtain ⟨j,⟨ij,jt⟩,l,⟨tl,lp⟩,w,v,u,m,n,k,act⟩ := hit i it p a.tp
  exact absent (a.guard ⟨⟨ij,jt,tl,lp,sub_lt_iff_lt_add.mp pi⟩,_,w,e,v,_,u,
    on,m,a.mark,n,ez,k⟩ act f)

end
end Tame.Level
end

/-! ## Intrexagon.OffGuard -/
section

/-!
# Interleaving a central pair with an ordinary full pair

The off-level pair supplies a fixed-viewer perturbation. The central
pair needs only the sign towards the off-level pair. When that pair is
full there is no further sign condition.
-/
namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

structure OffPair (J : Camera) (K : Knot) (p b d : ℝ) : Prop where
  first : Chord.front J K p b
  last : Chord.front J K p d
  same : proj J K p d = proj J K p b
  height : alt J K p d < alt J K p b
  off : (proj J K p b).2 ≠ 0

def OrdinaryB (J : Camera) (K : Knot) (p b d : ℝ) :=
  OffPair J K p b d ∧ OrdinaryFull J K p d b

variable {J : Camera} {K : Knot} {p a b t : ℝ}

theorem Across.reverse {R : ℝ → ℝ → Prop}
    (h : Across t (fun i j => R (backwards j) (backwards i))) :
    Across (backwards t) R := by
  intro a at' b tb
  obtain ⟨i,⟨bi,it⟩,j,⟨tj,ja⟩,r⟩ := h (backwards b) (sub_lt_comm.mp tb)
    (backwards a) (lt_sub_comm.mp at')
  exact ⟨backwards j,⟨lt_sub_comm.mp ja,back_order tj⟩,
    backwards i,⟨back_order it,sub_lt_comm.mp bi⟩,r⟩

theorem LowerFrom.back (h : LowerFrom J K p t (𝓝[>] t)) (v : Chosen J K p t) :
    LowerFrom J K.back (-p) (backwards t) (𝓝[<] (backwards t)) := by
  unfold LowerFrom
  rw [site_eq (back_on v.mark)]
  exact (back_nhds t).1.frequently (h.mono fun _ u => u.back)

end
end Tame.Level
end

/-! ## Intrexagon.FreezeViewer -/
section

/-!
# Recovering directions at a fixed generic viewer

Encode a finite perturbation by two parameters, its scale and the
rescaled projection difference. An open set in this data space is
attainable on an open set of viewers. It follows that limits gained
by moving the viewer can also be obtained at fixed viewer, generically
in an open viewing arc.
-/
namespace Tame.Chord
open Filter Topology Set Placed
noncomputable section

abbrev Data := ℝ × ℝ × ℝ × Pt

def finite (J : Camera) (K : Knot) (p : ℝ) (w : Data) :=
  front J K p w.1 ∧ front J K p w.2.1 ∧ 0 < w.2.2.1 ∧
    proj J K p w.1 = proj J K p w.2.1 + w.2.2.1 • w.2.2.2

def Frozen (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ a c U, front J K p a → front J K p c → Aim J K p a c U → Fixed J K p a c U

variable {J : Camera} {K : Knot} {p a c : ℝ} {U : Pt}

theorem finite_open (J : Camera) (K : Knot) (W : Set Data) (op : IsOpen W) :
    IsOpen {p | ∃ w ∈ W, finite J K p w} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨⟨a,c,ε,U⟩,mem,h,k,pos,eq⟩
  change front J K p a at h
  change front J K p c at k
  change 0 < ε at pos
  change proj J K p a = proj J K p c + ε • U at eq
  obtain ⟨l,_,f⟩ := h.near tendsto_id tendsto_const_nhds
  obtain ⟨r,_,g⟩ := k.near tendsto_id tendsto_const_nhds
  let G q := ε⁻¹ • (proj J K q a - proj J K q c)
  have cg : Tendsto G (𝓝 p) (𝓝 U) := by
    have e := (f.sub g).const_smul ε⁻¹
    rw [eq,add_sub_cancel_left,inv_smul_smul₀ pos.ne'] at e
    exact e
  have cv : Tendsto (fun q => (a,c,ε,G q)) (𝓝 p) (𝓝 (a,c,ε,U)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds cg))
  filter_upwards [l,r,cv.eventually (op.mem_nhds mem)] with q h' k' w
  refine ⟨(a,c,ε,G q),w,h',k',pos,?_⟩
  change proj J K q a = proj J K q c + ε • G q
  rw [show G q = ε⁻¹ • _ from rfl,smul_inv_smul₀ pos.ne',add_sub_cancel]

theorem frozen (J : Camera) (K : Knot) : ∀ᶠ p in residual ℝ, Frozen J K p := by
  filter_upwards [Generic.approximate (R := finite J K) (finite_open J K)]
    with p h a c U ha hc e
  obtain ⟨v,u,w,ε,G,cv,cu,cw,ce,cg,hit⟩ := e
  have lim : Tendsto (fun n => (u n,w n,ε n,G n)) atTop (𝓝 (a,c,0,U)) :=
    cu.prodMk_nhds (cw.prodMk_nhds (ce.prodMk_nhds cg))
  have all := h.sequence cv lim (show ∀ᶠ n in atTop, finite J K (v n) (u n,w n,ε n,G n) from
    (ha.near cv cu).1.and ((hc.near cv cw).1.and hit))
  obtain ⟨s,cs,ok⟩ := exists_seq_forall_of_frequently all
  exact ⟨_,_,_,_,cs.fst_nhds,cs.snd_nhds.fst_nhds,cs.snd_nhds.snd_nhds.fst_nhds,
    cs.snd_nhds.snd_nhds.snd_nhds,Eventually.of_forall fun i => (ok i).2.2⟩

end
end Tame.Chord
end

/-! ## Intrexagon.StraightScope -/
section

/-!
# All levels in a straight viewing arc

The horizontal coordinate of the viewer is locally injective. Thus
for distinct heights the slope equation changes sign in that variable.
This works on every translated level, without enumerating extrema.
-/
namespace Tame.Level
open Filter Topology Set

theorem straddle_of_nhds {S : Set ℝ} {x : ℝ} (m : S ∈ 𝓝 x) :
    (∃ a < x, a ∈ S) ∧ ∃ b > x, b ∈ S := by
  obtain ⟨a,b,e,h,o⟩ := exists_Icc_mem_subset_of_mem_nhds m
  obtain ⟨l,r⟩ := Icc_mem_nhds_iff.mp h
  exact ⟨⟨a,l,o (left_mem_Icc.mpr (e.1.trans e.2))⟩,b,r,o (right_mem_Icc.mpr (e.1.trans e.2))⟩

theorem interval_cover {L R b : ℝ} {g : ℝ → ℝ} (cg : ContinuousOn g (Icc L R))
    (inj : InjOn g (Icc L R)) (m : b ∈ Ioo L R) : g '' Icc L R ∈ 𝓝 (g b) := by
  have x := m.1.trans m.2
  have l := left_mem_Icc.mpr x.le
  have r := right_mem_Icc.mpr x.le
  have k := Ioo_subset_Icc_self m
  rcases le_total (g L) (g R) with u|u
  · have s := cg.strictMonoOn_of_injOn_Icc x.le u inj
    exact mem_of_superset (Icc_mem_nhds (s l k m.1) (s k r m.2)) (intermediate_value_Icc x.le cg)
  have s := cg.strictAntiOn_of_injOn_Icc x.le u inj
  exact mem_of_superset (Icc_mem_nhds (s k r m.2) (s l k m.1)) (intermediate_value_Icc' x.le cg)

end Tame.Level

namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

structure Lateral (J : Camera) (K : Knot) (p : ℝ) : Prop where
  side : ∀ᶠ q in 𝓝 p, J.L (ray K p q) = 0
  flat : Flat (signal J K p) p
  turns : Minus (fun q => J.X (ray K p q)) p ∧ Plus (fun q => J.X (ray K p q)) p

variable {J : Camera} {K : Knot} {p t a b : ℝ}

theorem two_sides {g : ℝ → ℝ} (c : Continuous g) (z : g p = 0)
    (near : ∃ W ∈ 𝓝 p, InjOn g W) : Minus g p ∧ Plus g p := by
  obtain ⟨W,hw,inj⟩ := near
  have both : ∀ U ∈ 𝓝 p, (∃ q ∈ U, g q < 0) ∧ ∃ q ∈ U, 0 < g q := by
    intro U hu
    obtain ⟨a,b,_,m,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hu hw)
    have t := interval_cover c.continuousOn (inj.mono (sub.trans inter_subset_right))
      (Icc_mem_nhds_iff.mp m)
    rw [z] at t
    obtain ⟨⟨_,l,x,mx,rfl⟩,_,r,y,my,rfl⟩ := straddle_of_nhds t
    exact ⟨⟨x,(sub mx).1,l⟩,y,(sub my).1,r⟩
  exact ⟨frequently_iff.mpr fun h => (both _ h).1,frequently_iff.mpr fun h => (both _ h).2⟩

theorem lateral (h : Chosen J K p t)
    (s : ∀ᶠ q in 𝓝 p, J.L (ray K p q) = 0) : Lateral J K p := by
  refine ⟨s,h.flat,two_sides (J.X.continuous.comp
    (show Continuous (ray K p) from K.continuous.sub continuous_const))
    (by simp [ray]) ?_⟩
  have win : p ∈ Ioo t (t+1) := ⟨h.tp,h.pt⟩
  refine ⟨_,inter_mem (isOpen_Ioo.mem_nhds win) (inter_mem s h.flat),?_⟩
  rintro i ⟨mi,li,yi⟩ j ⟨mj,lj,yj⟩ eq
  apply View.self_inj K t mi mj
  have e := h.faithful (ray K p i - ray K p j)
    (by rw [map_sub,li,lj,sub_self]) (by rw [map_sub,sub_eq_zero]; exact eq)
    (by rw [map_sub,sub_eq_zero]; exact Eq.trans yi (Eq.symm yj))
  simpa [ray] using sub_eq_zero.mp e

theorem Lateral.scope (h : Lateral J K p) : Scope J K p := by
  refine ⟨h.flat,?_⟩
  intro i j x y z m n ne P retain k
  have nz := separated_depth m n ne
  have split : Minus (equation J K p j x k i) p ∧ Plus (equation J K p j x k i) p := by
    have ev : ∀ᶠ q in 𝓝 p, equation J K p j x k i q =
        J.X (ray K p q) * (J.L (ray K p i) - J.L (ray K p j)) := by
      filter_upwards [h.side] with q eq
      simp [at_mark m,signed,eq]
    obtain ⟨s,r⟩ := h.turns
    rcases nz.lt_or_gt with l|g
    · exact ⟨(r.and_eventually ev).mono fun q a => by rw [a.2]; exact mul_neg_of_pos_of_neg a.1 l,
        (s.and_eventually ev).mono fun q a => by rw [a.2]; exact mul_pos_of_neg_of_neg a.1 l⟩
    exact ⟨(s.and_eventually ev).mono fun q a => by rw [a.2]; exact mul_neg_of_neg_of_pos a.1 g,
      (r.and_eventually ev).mono fun q a => by rw [a.2]; exact mul_pos a.1 g⟩
  obtain ⟨f,g⟩ := continuous_equation J K p j x k
  exact solve_near f g (retain i ⟨m.level,id,id⟩) (split.1.mono fun _ l => l.ne) (Or.inl split)

end
end Tame.Chord
end

/-! ## Intrexagon.ShiftLevel -/
section

/-!
# Translate a horizontal level to zero

Changing the normal covector from Y to Y - kL leaves the depth and
all projection differences unchanged, even for moving viewers.
-/
namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

def layer (J : Camera) (k : ℝ) : Camera := ⟨J.L,J.X,J.Y - k • J.L⟩
def level (J : Camera) (K : Knot) (p k : ℝ) := signal (layer J k) K p

variable {J : Camera} {K : Knot} {p i a c k : ℝ} {U : Pt}

theorem level_apply (J : Camera) (K : Knot) (p k i : ℝ) :
    level J K p k i = J.Y (ray K p i) - k * J.L (ray K p i) := by
  simp [level,signal,layer]

theorem front.vertical (h : front J K p i) (k : ℝ) :
    alt J K p i * level J K p k i = (proj J K p i).2 - k := by
  rw [level_apply,mul_sub,mul_left_comm _ k]
  have e : alt J K p i * J.L (ray K p i) = 1 := inv_mul_cancel₀ (ne_of_gt h)
  rw [e,mul_one]
  rfl

theorem front.level_iff (h : front J K p i) : level J K p k i = 0 ↔ (proj J K p i).2 = k :=
  by
    conv_rhs => rw [← sub_eq_zero,← h.vertical,mul_eq_zero,or_iff_right h.pos.ne']

theorem front.layer_proj (h : front J K p i) (k : ℝ) :
    proj (layer J k) K p i = proj J K p i - (0,k) :=
  Prod.ext (sub_zero _).symm (h.vertical k)

theorem front.mark (h : front J K p i) (e : (proj J K p i).2 = k) :
    AtPlane (layer J k) K p i (proj J K p i).1 (alt J K p i) :=
  ⟨h.pos,inv_mul_cancel₀ (ne_of_gt h),rfl,h.level_iff.mpr e⟩

theorem Lateral.layer (h : Lateral J K p) (k : ℝ) : Lateral (Chord.layer J k) K p := by
  refine ⟨h.side,?_,h.turns⟩
  filter_upwards [h.side,h.flat] with u e f
  change level J K p k u = 0
  rw [level_apply,e,show J.Y (ray K p u) = 0 from f,mul_zero,sub_zero]

theorem Aim.lower (h : Aim (layer J k) K p a c U) (ha : front J K p a)
    (hc : front J K p c) : Aim J K p a c U := by
  obtain ⟨v,u,w,ε,G,cv,cu,cw,ce,cg,step⟩ := h
  refine ⟨v,u,w,ε,G,cv,cu,cw,ce,cg,?_⟩
  filter_upwards [step,(ha.near cv cu).1,(hc.near cv cw).1] with n s a' c'
  obtain ⟨pos,eq⟩ := s
  rw [a'.layer_proj,c'.layer_proj] at eq
  refine ⟨pos,?_⟩
  rw [sub_add_eq_add_sub,sub_left_inj] at eq
  exact eq

theorem Lateral.fixed (h : Lateral J K p) (f : Frozen J K p)
    (ha : front J K p a) (hc : front J K p c)
    (same : proj J K p a = proj J K p c) (ne : alt J K p a ≠ alt J K p c)
    (height : (proj J K p c).2 = k)
    (sign : Allowed (level J K p k) a c U.2) : Fixed J K p a c U := by
  have m := ha.mark (same ▸ height : (proj J K p a).2 = k)
  rw [same] at m
  exact f _ _ _ ha hc (((h.layer k).scope.available m (hc.mark height) ne sign).lower ha hc)

end
end Tame.Chord
end

/-! ## Intrexagon.DirectionClosure -/
section

/-!
# Closedness of the direction test

The common perturbation space gives closedness in both marks and
direction simultaneously. In particular all strict signs suffice to
obtain even horizontal directions at an ordinary full pair.
-/
namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

def differences (J : Camera) (K : Knot) (p : ℝ) : Set Data :=
  {w | 0 < w.2.2.1 ∧ proj J K p w.1 = proj J K p w.2.1 + w.2.2.1 • w.2.2.2}

variable {J : Camera} {K : Knot} {p a c k : ℝ} {U : Pt}

theorem fixed_iff : Fixed J K p a c U ↔ (a,c,0,U) ∈ closure (differences J K p) := by
  constructor
  · rintro ⟨u,w,ε,G,cu,cw,ce,cg,hit⟩
    have lim : Tendsto (fun n => (u n,w n,ε n,G n)) atTop (𝓝 (a,c,0,U)) :=
      cu.prodMk_nhds (cw.prodMk_nhds (ce.prodMk_nhds cg))
    exact mem_closure_of_tendsto lim hit
  intro h
  have often : ∃ᶠ w in 𝓝 (a,c,(0:ℝ),U), w ∈ differences J K p := by
    rw [frequently_iff]
    exact fun s => mem_closure_iff_nhds.mp h _ s
  obtain ⟨s,cs,ok⟩ := exists_seq_forall_of_frequently often
  exact ⟨_,_,_,_,cs.fst_nhds,cs.snd_nhds.fst_nhds,cs.snd_nhds.snd_nhds.fst_nhds,
    cs.snd_nhds.snd_nhds.snd_nhds,Eventually.of_forall ok⟩

theorem fixed_limit {ι : Type} {l : Filter ι} [l.NeBot] {u w : ι → ℝ} {G : ι → Pt}
    (cu : Tendsto u l (𝓝 a)) (cw : Tendsto w l (𝓝 c)) (cg : Tendsto G l (𝓝 U))
    (e : ∀ᶠ n in l, Fixed J K p (u n) (w n) (G n)) : Fixed J K p a c U := by
  have lim : Tendsto (fun n => (u n,w n,(0:ℝ),G n)) l (𝓝 (a,c,0,U)) :=
    cu.prodMk_nhds (cw.prodMk_nhds (tendsto_const_nhds.prodMk_nhds cg))
  exact fixed_iff.mpr (isClosed_closure.mem_of_tendsto lim
    (e.mono fun _ h => fixed_iff.mp h))

theorem all_of_strict (e : ∀ U : Pt, U.2 ≠ 0 → Fixed J K p a c U) :
    OrdinaryFull J K p a c := by
  intro U
  by_cases z : U.2 = 0
  · have lim : Tendsto (fun n => (U.1,scale n)) atTop (𝓝 U) := by
      have e : U = (U.1,0) := Prod.ext rfl z
      exact e.symm ▸ (show Tendsto (fun n => (U.1,scale n)) atTop (𝓝 (U.1,0)) from
        tendsto_const_nhds.prodMk_nhds scale_small)
    exact fixed_limit tendsto_const_nhds tendsto_const_nhds lim
      (Eventually.of_forall fun n => e _ (scale_pos n).ne')
  exact e U z

theorem Lateral.full (h : Lateral J K p) (f : Frozen J K p)
    (ha : front J K p a) (hc : front J K p c)
    (same : proj J K p a = proj J K p c) (ne : alt J K p a ≠ alt J K p c)
    (height : (proj J K p c).2 = k)
    (both : Full (level J K p k) a c) : OrdinaryFull J K p a c := by
  apply all_of_strict
  intro U nz
  apply h.fixed f ha hc same ne height
  exact nz.lt_or_gt.elim (fun l => Or.inr ⟨l,both.2⟩) (fun r => Or.inl ⟨r,both.1⟩)

theorem ordinary_limit {ι : Type} {l : Filter ι} [l.NeBot] {u w : ι → ℝ}
    (cu : Tendsto u l (𝓝 a)) (cw : Tendsto w l (𝓝 c))
    (e : ∀ᶠ n in l, OrdinaryFull J K p (u n) (w n)) : OrdinaryFull J K p a c :=
  fun U => fixed_limit cu cw tendsto_const_nhds (e.mono fun _ h => h U)

end
end Tame.Chord
end

/-! ## Intrexagon.ExtremeLevels -/
section

/-!
# Countably many extreme levels of an arbitrary real signal

Use a countable family of small intervals. Each can certify just
one attained maximum, and just one attained minimum, independently
of regularity of the signal.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

def highs (g : ℝ → ℝ) : Set ℝ := {v | ∃ i, g i = v ∧ ∀ᶠ j in 𝓝 i, g j ≤ v}
def lows (g : ℝ → ℝ) : Set ℝ := {v | ∃ i, g i = v ∧ ∀ᶠ j in 𝓝 i, v ≤ g j}
def extrema (g : ℝ → ℝ) := highs g ∪ lows g

theorem highs_countable (g : ℝ → ℝ) : (highs g).Countable := by
  let S (w : ℚ × ℚ) := {v : ℝ | ∃ i ∈ Ioo (w.1:ℝ) (w.2:ℝ), g i = v ∧
    ∀ j ∈ Ioo (w.1:ℝ) (w.2:ℝ), g j ≤ v}
  have one (w : ℚ × ℚ) : (S w).Subsingleton := by
    rintro v ⟨i,hi,rfl,h⟩ u ⟨j,hj,rfl,k⟩
    exact (k _ hi).antisymm (h _ hj)
  apply (countable_iUnion fun w => (one w).countable).mono
  rintro v ⟨i,rfl,ev⟩
  obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨l,al,li⟩ := exists_rat_btwn ai
  obtain ⟨r,ir,rb⟩ := exists_rat_btwn ib
  exact mem_iUnion.mpr ⟨(l,r),i,⟨li,ir⟩,rfl,fun j m => sub ⟨al.trans m.1,m.2.trans rb⟩⟩

theorem lows_countable (g : ℝ → ℝ) : (lows g).Countable := by
  apply ((highs_countable (-g)).image Neg.neg).mono
  rintro v ⟨i,rfl,e⟩
  exact ⟨-g i,⟨i,rfl,e.mono fun j h => neg_le_neg h⟩,neg_neg _⟩

theorem extrema_countable (g : ℝ → ℝ) : (extrema g).Countable :=
  (highs_countable g).union (lows_countable g)

def ordinate (J : Camera) (K : Knot) (p i : ℝ) := (proj J K p i).2

variable {J : Camera} {K : Knot} {p i j k : ℝ}

theorem near_ordinate (h : Chord.front J K p i) :
    ∀ᶠ u in 𝓝 i, (0 < level J K p k u ↔ k < ordinate J K p u) ∧
      (level J K p k u < 0 ↔ ordinate J K p u < k) := by
  filter_upwards [(h.near tendsto_const_nhds tendsto_id).1] with u hu
  change Chord.front J K p u at hu
  have e := hu.vertical k
  change alt J K p u * level J K p k u = ordinate J K p u - k at e
  constructor
  · conv_rhs => rw [← sub_pos,← e,mul_pos_iff_of_pos_left hu.pos]
  conv_rhs => rw [← sub_neg,← e]
  simpa using (mul_lt_mul_iff_right₀ hu.pos (b := level J K p k u) (c := 0)).symm

theorem near_plus (h : Chord.front J K p i) :
    Plus (level J K p k) i ↔ ∃ᶠ u in 𝓝 i, k < ordinate J K p u :=
  frequently_congr ((near_ordinate h).mono fun _ h => h.1)

theorem near_minus (h : Chord.front J K p i) :
    Minus (level J K p k) i ↔ ∃ᶠ u in 𝓝 i, ordinate J K p u < k :=
  frequently_congr ((near_ordinate h).mono fun _ h => h.2)

theorem nonextreme (h : Chord.front J K p i) (on : ordinate J K p i = k)
    (regular : k ∉ extrema (ordinate J K p)) :
    i ∈ bothSet (level J K p k) := by
  refine ⟨h.level_iff.mpr on,(near_plus h).mpr ?_,(near_minus h).mpr ?_⟩
  · by_contra bad
    exact regular (Or.inl ⟨i,on,(not_frequently.mp bad).mono fun _ x => le_of_not_gt x⟩)
  by_contra bad
  exact regular (Or.inr ⟨i,on,(not_frequently.mp bad).mono fun _ x => le_of_not_gt x⟩)

theorem weak_extreme (l : Lateral J K p) (f : Frozen J K p)
    (hi : Chord.front J K p i) (hj : Chord.front J K p j)
    (same : proj J K p i = proj J K p j) (ne : alt J K p i ≠ alt J K p j)
    (weak : ¬ OrdinaryFull J K p i j) : ordinate J K p j ∈ extrema (ordinate J K p) := by
  by_contra h
  exact weak (l.full f hi hj same ne rfl (full_of_both (nonextreme hj rfl h)))

end
end Tame.Level
end

/-! ## Intrexagon.MissingSide -/
section

/-!
# A missing sign pins all nearby coincidences to its level

The obstruction uses weak inequalities on the whole germ of each
mark. It also prevents an asymptotic displacement of that sign at a
fixed viewer. In a straight viewing arc the converse now follows.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

variable {J : Camera} {K : Knot} {p i j k : ℝ} {U : Pt}

theorem miss_up (hi : front J K p i) (hj : front J K p j) :
    ¬ Far (level J K p k) i j ↔
      (∀ᶠ a in 𝓝 i, ordinate J K p a ≤ k) ∧ (∀ᶠ c in 𝓝 j, k ≤ ordinate J K p c) := by
  simp only [Far,not_or,near_plus hi,near_minus hj,not_frequently,not_lt]

theorem miss_down (hi : front J K p i) (hj : front J K p j) :
    ¬ Far (-level J K p k) i j ↔
      (∀ᶠ a in 𝓝 i, k ≤ ordinate J K p a) ∧ (∀ᶠ c in 𝓝 j, ordinate J K p c ≤ k) := by
  simp only [Far,not_or,plus_neg,minus_neg,near_minus hi,near_plus hj,not_frequently,not_lt]

theorem fixed_up (hi : front J K p i) (hj : front J K p j)
    (fx : Fixed J K p i j U) (sign : 0 < U.2) : Far (level J K p k) i j := by
  by_contra miss
  obtain ⟨a,c,ε,G,ca,cc,_,cg,e⟩ := fx
  obtain ⟨l,r⟩ := (miss_up hi hj).mp miss
  obtain ⟨n,⟨pos,eq⟩,ll,rr,up⟩ := (e.and ((ca.eventually l).and
    ((cc.eventually r).and (cg.snd_nhds.eventually (lt_mem_nhds sign))))).exists
  have y : ordinate J K p (a n) = ordinate J K p (c n) + ε n * (G n).2 :=
    congrArg Prod.snd eq
  exact (lt_add_of_pos_right _ (mul_pos pos up)).not_ge (y ▸ ll.trans rr)

theorem fixed_down (hi : front J K p i) (hj : front J K p j)
    (fx : Fixed J K p i j U) (sign : U.2 < 0) : Far (-level J K p k) i j := by
  by_contra miss
  obtain ⟨a,c,ε,G,ca,cc,_,cg,e⟩ := fx
  obtain ⟨l,r⟩ := (miss_down hi hj).mp miss
  obtain ⟨n,⟨pos,eq⟩,ll,rr,down⟩ := (e.and ((ca.eventually l).and
    ((cc.eventually r).and (cg.snd_nhds.eventually (gt_mem_nhds sign))))).exists
  have y : ordinate J K p (a n) = ordinate J K p (c n) + ε n * (G n).2 :=
    congrArg Prod.snd eq
  exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg pos down)).not_ge (y ▸ rr.trans ll)

theorem pin_up (hi : front J K p i) (hj : front J K p j)
    (miss : ¬ Far (level J K p k) i j) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), proj J K p w.1 = proj J K p w.2 →
      ordinate J K p w.2 = k ∧ ¬ Far (level J K p k) w.1 w.2 := by
  obtain ⟨l,r⟩ := (miss_up hi hj).mp miss
  have si : ∀ᶠ a in 𝓝 i, front J K p a := (hi.near tendsto_const_nhds tendsto_id).1
  have sj : ∀ᶠ c in 𝓝 j, front J K p c := (hj.near tendsto_const_nhds tendsto_id).1
  filter_upwards [(si.and l.eventually_nhds).prod_nhds (sj.and r.eventually_nhds)]
    with w h e
  obtain ⟨⟨f,g⟩,u,v⟩ := h
  exact ⟨(le_trans (le_of_eq (congrArg Prod.snd e.symm)) g.self_of_nhds).antisymm v.self_of_nhds,
    (miss_up f u).mpr ⟨g,v⟩⟩

theorem pin_down (hi : front J K p i) (hj : front J K p j)
    (miss : ¬ Far (-level J K p k) i j) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), proj J K p w.1 = proj J K p w.2 →
      ordinate J K p w.2 = k ∧ ¬ Far (-level J K p k) w.1 w.2 := by
  obtain ⟨l,r⟩ := (miss_down hi hj).mp miss
  have si : ∀ᶠ a in 𝓝 i, front J K p a := (hi.near tendsto_const_nhds tendsto_id).1
  have sj : ∀ᶠ c in 𝓝 j, front J K p c := (hj.near tendsto_const_nhds tendsto_id).1
  filter_upwards [(si.and l.eventually_nhds).prod_nhds (sj.and r.eventually_nhds)]
    with w h e
  obtain ⟨⟨f,g⟩,u,v⟩ := h
  exact ⟨v.self_of_nhds.antisymm (g.self_of_nhds.trans_eq (congrArg Prod.snd e)),
    (miss_down f u).mpr ⟨g,v⟩⟩

end
end Tame.Level
end

/-! ## Intrexagon.ActiveLimit -/
section

/-!
# Closedness of activity away from a common block

An initial sign can be lost at a limit only when it is admitted at
the limiting initial mark. In that case the opposite is available.
If the original sign is available as well, use fullness.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

variable {g : ℝ → ℝ} {i j : ℝ}

theorem far_closed (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Far g w.2 w.1) : Far g j i := by
  by_contra fail
  obtain ⟨np,nm⟩ := not_or.mp fail
  have miss1 : ∀ᶠ x in 𝓝 i, ¬ Minus g x :=
    (not_frequently.mp nm).eventually_nhds.mono fun _ e => not_frequently.mpr e
  have miss2 : ∀ᶠ y in 𝓝 j, ¬ Plus g y :=
    (not_frequently.mp np).eventually_nhds.mono fun _ e => not_frequently.mpr e
  obtain ⟨_,a,b,c⟩ := (h.and_eventually (miss1.prod_nhds miss2)).exists
  exact a.elim c b

theorem initial_limit (gap : NonflatGap g i j) (no : ¬ Plus g i)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Initial g w.1 w.2) : Initial g i j := by
  refine ⟨gap,?_⟩
  rintro r ⟨_,rj⟩ ⟨u,⟨iu,ur⟩,nz⟩
  obtain ⟨l,b,⟨li,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (not_frequently.mp no)
  obtain ⟨m,um,mr⟩ := exists_between ur
  obtain ⟨⟨x,y⟩,init,⟨lx,xu⟩,my⟩ := (h.and_eventually
    ((eventually_mem_set.mpr (Ioo_mem_nhds li iu)).prod_nhds
    (eventually_mem_set.mpr (Ioi_mem_nhds (mr.trans_le rj))))).exists
  obtain ⟨v,⟨xv,vm⟩,pos⟩ := init.2 m ⟨xu.trans um,le_of_lt my⟩ ⟨u,⟨xu,um⟩,nz⟩
  have iv : i < v := by
    by_contra! vi
    exact sub ⟨lx.trans xv,vi.trans_lt ib⟩ pos
  exact ⟨v,⟨iv,vm.trans mr⟩,pos⟩

theorem active_limit_up (gap : NonflatGap g i j)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Initial g w.1 w.2 ∧ Far g w.2 w.1) :
    Active g i j := by
  have f := far_closed (h.mono fun _ r => r.2)
  by_cases plus : Plus g i
  · exact active_of_full ⟨f,Or.inr ((minus_neg _ _).mpr plus)⟩ gap
  exact Or.inl ⟨initial_limit gap plus (h.mono fun _ r => r.1),f⟩

theorem active_limit (gap : NonflatGap g i j)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Active g w.1 w.2) : Active g i j := by
  simp only [Active,frequently_or_distrib] at h
  rcases h with pos|neg
  · exact active_limit_up gap pos
  have p := active_limit_up (g := -g) (by simpa [NonflatGap] using gap) neg
  simpa only [Active,neg_neg,or_comm] using p

end
end Tame.Level
end

/-! ## Intrexagon.HalfDirections -/
section

/-!
# A single open half-plane suffices for accumulating interleavings

At a fixed off-level pair B,D take X sufficiently near the center C.
The two boundary rays X-B and B-C have opposite strict vertical signs.
Whichever half is supplied, a direction in the open cone is available.
-/
namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

def Half (J : Camera) (K : Knot) (p a c : ℝ) :=
  (∀ U : Pt, 0 < U.2 → Fixed J K p a c U) ∨
  (∀ U : Pt, U.2 < 0 → Fixed J K p a c U)

def HalfB (J : Camera) (K : Knot) (p b d : ℝ) := OffPair J K p b d ∧ Half J K p d b

variable {J : Camera} {K : Knot} {p a b c d t : ℝ} {B X C : Pt}

theorem ordinary_half (o : OrdinaryB J K p b d) : HalfB J K p b d :=
  ⟨o.1,Or.inl fun U _ => o.2 U⟩

theorem OffPair.half (o : OffPair J K p b d) (h : Lateral J K p) (f : Frozen J K p)
    {k : ℝ} (eq : (proj J K p b).2 = k)
    (active : Active (level J K p k) b d) : HalfB J K p b d := by
  refine ⟨o,?_⟩
  rcases active with a|a
  · exact Or.inl fun U pos => h.fixed f o.last o.first o.same o.height.ne eq (Or.inl ⟨pos,a.2⟩)
  exact Or.inr fun U neg => h.fixed f o.last o.first o.same o.height.ne eq (Or.inr ⟨neg,a.2⟩)

theorem Half.opens (h : Half J K p a c)
    (sign : (X-B).2 < 0 ∧ 0 < (B-C).2 ∨ 0 < (X-B).2 ∧ (B-C).2 < 0) :
    ∃ U, Opens B X C U ∧ Fixed J K p a c U := by
  have pos (W : Pt) (s : 0 < W.2) (u : ∀ U : Pt, 0 < U.2 → Fixed J K p a c U) :
      ∀ᶠ V in 𝓝 W, Fixed J K p a c V :=
    ((continuous_snd.tendsto W).eventually (lt_mem_nhds s)).mono u
  have neg (W : Pt) (s : W.2 < 0) (u : ∀ U : Pt, U.2 < 0 → Fixed J K p a c U) :
      ∀ᶠ V in 𝓝 W, Fixed J K p a c V :=
    ((continuous_snd.tendsto W).eventually (gt_mem_nhds s)).mono u
  apply combine (P := Fixed J K p a c) (A := X-B) (B := B-C)
  rcases sign with z|z <;> rcases h with up|down
  · exact Or.inr (pos _ z.2 up)
  · exact Or.inl (neg _ z.1 down)
  · exact Or.inl (pos _ z.1 up)
  exact Or.inr (neg _ z.2 down)

theorem HalfB.near (h : HalfB J K p b d) (v : Chosen J K p t) :
    ∀ᶠ u in 𝓝 t, ∃ U, Opens (proj J K p b) (proj J K p u) (proj J K p t) U ∧
      Fixed J K p d b U := by
  have lim := ((on_front v.mark).near tendsto_const_nhds tendsto_id).2.2.snd_nhds
  have z : (proj J K p t).2 = 0 := by rw [on_proj v.mark]
  rcases h.1.off.lt_or_gt with lo|hi
  · filter_upwards [lim.eventually (lt_mem_nhds (lo.trans_eq z.symm))] with u w
    exact h.2.opens (Or.inr ⟨sub_pos.mpr w,sub_neg.mpr (lo.trans_eq z.symm)⟩)
  filter_upwards [lim.eventually (gt_mem_nhds (z.trans_lt hi))] with u w
  exact h.2.opens (Or.inl ⟨sub_neg.mpr w,sub_pos.mpr (z.trans_lt hi)⟩)

end
end Tame.Level
end

/-! ## Intrexagon.HalfAccumulation -/
section

/-!
# Avoiding the extra straight-piece case for accumulating guards

If off-level backward pairs and full lower mates both recur, there are
off-line marks arbitrarily close to the center on the left. To see this
take another lower mate and, after it, an off-level mark. The rational
plane test applies to this shorter interval and the original fixed line.
-/
namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

variable {J : Camera} {K : Knot} {p b t : ℝ}

theorem Chosen.often_outside (v : Chosen J K p t) (av : Avoid J K p p)
    (low : LowerFrom J K p t (𝓝[<] t))
    (hit : Across t (HalfB J K p)) (ob : (proj J K p b).2 ≠ 0) :
    ∃ᶠ u in 𝓝[<] t, Chord.front J K p u ∧
      Chord.t (proj J K p b) (proj J K p u) (proj J K p t) ≠ 0 := by
  have live : ∀ᶠ u in 𝓝 t, Chord.front J K p u :=
    ((on_front v.mark).near tendsto_const_nhds tendsto_id).1
  apply frequently_iff.mpr
  intro W w
  obtain ⟨s,st,sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem w (mem_nhdsWithin_of_mem_nhds live))
  obtain ⟨i,⟨si,it⟩,⟨e,ez,on⟩,_⟩ := frequently_iff.mp low (Ioo_mem_nhdsLT st)
  obtain ⟨j,⟨ij,jt⟩,_,_,o,_⟩ := hit i it p v.tp
  obtain ⟨u,⟨iu,ut⟩,off⟩ := outside_through av on v.mark ez.ne ij jt o.off ob
    (fun _ h => (sub ⟨si.trans h.1,h.2⟩).2)
  have a := sub (show u ∈ Ioo s t from ⟨si.trans iu,ut⟩)
  exact ⟨u,a.1,a.2,off⟩

theorem Chosen.no_half_backward (v : Chosen J K p t) (av : Avoid J K p p)
    (absent : ¬ Minor.HasCertificate K) (low : LowerFrom J K p t (𝓝[<] t)) :
    ¬ Across t (HalfB J K p) := by
  intro hit
  obtain ⟨a,⟨pa,at'⟩,⟨e,ez,on⟩,f⟩ := frequently_iff.mp low
    (Ioo_mem_nhdsLT (show p-1 < t by linarith only [v.pt]))
  obtain ⟨b,⟨ab,bt⟩,d,⟨td,dp⟩,o⟩ := hit a at' p v.tp
  obtain ⟨u,⟨⟨bu,ut⟩,U,open',fix⟩,live,off⟩ := frequently_iff.mp
    (v.often_outside av low hit o.1.off) (inter_mem (Ioo_mem_nhdsLT bt)
      (mem_nhdsWithin_of_mem_nhds (o.near v)))
  apply absent
  refine interleave ab bt td dp (sub_lt_iff_lt_add.mp pa) (ab.trans bu) ut
    (on_front on) o.1.first live (on_front v.mark) o.1.last
    (by rwa [on_alt on,on_alt v.mark]) o.1.height o.1.same off open' fix
    (Or.inl (full_room v on v.mark ez.ne f ?_))
  rw [Prod.snd_sub,on_proj v.mark,sub_zero]
  exact o.1.off

end
end Tame.Level
end

/-! ## Intrexagon.ViewingMode -/
section

/-!
# The two planar modes and their generic assumptions

Only a straight arc calls for a fixed-viewer direction test on all
horizontal levels. There the compact set can be taken to be an entire
nondegenerate interval. On a nonlinear planar viewing set the other
levels use ordinary fullness directly.
-/
namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

inductive Mode where
  | straight
  | plane

def Setting (J : Camera) (K : Knot) (t : ℝ) (C : Set ℝ) (m : Mode) : Prop :=
  Family J K t C ∧ match m with
    | .straight => Parallel J K C ∧ ∃ a b : ℝ, a < b ∧ C = Icc a b
    | .plane => View.ViewSet K (Ioo t (t+1)) C

def UseLevel (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  m = .straight → Lateral J K p ∧ Frozen J K p

structure Regular (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  v : Chosen J K p t
  avoid : Avoid J K p t
  rev : Avoid J K.back (-p) (backwards t)
  multi : UseLevel J K p m
  other : UseLevel J K.back (-p) m

variable {J : Camera} {K : Knot} {p t a b : ℝ} {C : Set ℝ} {m : Mode}

theorem Regular.avoid_self (r : Regular J K p t m) : Avoid J K p p := by
  have same : J.Y (K.curve t) = J.Y (K.curve p) := by
    simpa [signal,ray,sub_eq_zero] using r.v.zero
  simpa only [Avoid,traceLine,Function.comp_apply,same] using r.avoid

theorem residual_interval (ab : a < b) :
    Tendsto (Subtype.val : Icc a b → ℝ) (residual (Icc a b)) (residual ℝ) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro S ⟨op,dense⟩
  apply residual_of_dense_open (op.preimage continuous_subtype_val)
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨u,um⟩
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
  have cu : u.val ∈ closure (Ioo a b) := by rw [closure_Ioo ab.ne]; exact u.property
  have hit := mem_closure_iff.mp cu V hv um
  obtain ⟨x,⟨xv,xm⟩,xs⟩ := dense.inter_open_nonempty _ (hv.inter isOpen_Ioo) hit
  exact ⟨⟨x,Ioo_subset_Icc_self xm⟩,xv,xs⟩

theorem Setting.select (s : Setting J K t C m) :
    ∀ᶠ q : C in residual C, Chosen J K q t → Regular J K q t m := by
  have ready : ∀ᶠ q : C in residual C, m = .straight →
      Frozen J K q ∧ Frozen J K.back (-q.val) := by
    cases m with
    | plane => exact Eventually.of_forall fun _ e => by contradiction
    | straight =>
      obtain ⟨a,b,ab,rfl⟩ := s.2.2
      let e := Homeomorph.neg ℝ
      have other : ∀ᶠ p in residual ℝ, Frozen J K.back (-p) :=
        (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually (frozen J K.back)
      exact ((residual_interval ab).eventually ((frozen J K).and other)).mono fun _ h _ => h
  filter_upwards [ready,s.1.avoid] with q r d v
  refine ⟨v,d,d.back,?_,?_⟩
  · intro eq
    subst m
    exact ⟨lateral v (s.2.1 q q.property),(r rfl).1⟩
  intro eq
  subst m
  refine ⟨lateral v.back ?_,(r rfl).2⟩
  have e : Tendsto Neg.neg (𝓝 (-q.val)) (𝓝 q.val) := by
    simpa using continuous_neg.tendsto (-q.val)
  filter_upwards [e.eventually (s.2.1 q q.property)] with i hi
  simpa [ray,Knot.back] using hi

theorem Regular.back (r : Regular J K p t m) :
    Regular J K.back (-p) (backwards t) m := by
  refine ⟨r.v.back,r.rev,?_,r.other,?_⟩
  · rw [back_twice,neg_neg,back_back]
    exact r.avoid
  rw [back_twice,neg_neg]
  exact r.multi

end
end Tame.Level
end

/-! ## Intrexagon.Straddlers -/
section

/-!
# The actual straddlers in each planar viewing mode

On an open straight viewing arc every off-level pair uses the signs of
its own level. In the other case off-level activity means ordinary
fullness. At the central level the same activity rule applies in both.
-/
namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section

def AwayB (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d : ℝ) :=
  OffPair J K p b d ∧ match m with
    | .straight => Active (level J K p (proj J K p b).2) b d
    | .plane => OrdinaryFull J K p d b

def StraddleB (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d : ℝ) :=
  Backward J K p b d ∨ AwayB J K p m b d

def StraddleF (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d : ℝ) :=
  StraddleB J K.back (-p) m (backwards d) (backwards b)

def Forms (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) :=
  CutAlternative J K p t (Across t (StraddleF J K p m)) (Across t (StraddleB J K p m))

variable {J : Camera} {K : Knot} {p a b t : ℝ} {C : Set ℝ} {m : Mode}

theorem Across.mono {R S : ℝ → ℝ → Prop} (h : Across t R) (e : ∀ i j, R i j → S i j) :
    Across t S := by
  intro a k b l
  obtain ⟨i,mi,j,mj,r⟩ := h a k b l
  exact ⟨i,mi,j,mj,e i j r⟩

theorem AwayB.half (o : AwayB J K p m a b) (u : UseLevel J K p m) : HalfB J K p a b := by
  cases m with
  | straight =>
    obtain ⟨l,f⟩ := u rfl
    exact o.1.half l f rfl o.2
  | plane => exact ordinary_half o

theorem Regular.no_B (r : Regular J K p t m) (absent : ¬ Minor.HasCertificate K)
    (low : LowerFrom J K p t (𝓝[<] t)) : ¬ Across t (StraddleB J K p m) := by
  intro hit
  rcases Across.split hit with middle|other
  · exact r.v.no_backward absent low middle
  exact r.v.no_half_backward r.avoid_self absent low (other.mono fun _ _ h => h.half r.multi)

theorem Regular.no_F (r : Regular J K p t m) (absent : ¬ Minor.HasCertificate K)
    (low : LowerFrom J K p t (𝓝[>] t)) : ¬ Across t (StraddleF J K p m) :=
  fun hit => r.back.no_B (fun h => absent h.back) (low.back r.v) hit.reverse

theorem Regular.alternatives (r : Regular J K p t m) (absent : ¬ Minor.HasCertificate K) :
    Configured J K p t ∨ Forms J K p t m :=
  r.v.alternatives absent (r.no_B absent) (r.no_F absent)

/-- The cut constructions still to be supplied. The signs and mate
alternatives have been removed from the desired conclusion. -/
def CutCases : Prop :=
  ∀ (J : Camera) (K : Knot) (t : ℝ) (C : Set ℝ) (m : Mode),
    Setting J K t C m → ¬ Minor.HasCertificate K →
    ∀ᶠ q : C in residual C, Regular J K q t m → Forms J K q t m → View.BoxAt K t

theorem CutCases.derive (u : CutCases) (s : Setting J K t C m)
    (absent : ¬ Minor.HasCertificate K) (no : ¬ View.BoxAt K t) :
    (∃ L : View.Form, View.Separates K t L) ∧ ∃ p ∈ C, View.Returns K t p := by
  have all : ∀ᶠ q : C in residual C, Chosen J K q t → Configured J K q t := by
    filter_upwards [s.select,u _ _ _ _ _ s absent] with q sel force v
    exact ((sel v).alternatives absent).resolve_right (fun f => no (force (sel v) f))
  obtain ⟨q,qc,v,h⟩ := s.1.obtain_generic (P := fun p => Configured J K p t) all
  obtain ⟨sep,ret⟩ := h.finish v absent
  exact ⟨sep,q,qc,ret⟩

theorem CutCases.signed_line (u : CutCases) : View.SignedLineReturns := by
  intro K t absent fail I w l
  obtain ⟨J,C,inc,v,h⟩ := interval_family w l
  obtain ⟨s,p,pc,g⟩ := u.derive (J := J) (C := C) (m := .straight) ⟨v,h⟩ absent fail
  exact ⟨s,p,inc pc,g⟩

theorem CutCases.signed_plane (u : CutCases) : View.SignedPlaneReturns := by
  intro K t absent fail I w pl C views
  obtain ⟨J,v⟩ := planar_family w pl views
  have vs : View.ViewSet K (Ioo t (t+1)) C :=
    ⟨views.cp,views.filled,v.time,views.off⟩
  exact u.derive (J := J) (m := .plane) ⟨v,vs⟩ absent fail

theorem CutCases.line (u : CutCases) : View.LineReturns :=
  fun K t no => u.signed_line K t (fun h => no h.inscribed)

theorem CutCases.plane (u : CutCases) : View.PlaneReturns :=
  fun K t no => u.signed_plane K t (fun h => no h.inscribed)

end
end Tame.Level
end

/-! ## Intrexagon.PairActivity -/
section

/-!
# A common representation of the pairs in the two planar modes

Bond i j means i is strictly below j at the same projection. Neither
the definition nor the sign convention presupposes a time order.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

structure Bond (J : Camera) (K : Knot) (p i j : ℝ) : Prop where
  low : front J K p i
  high : front J K p j
  same : proj J K p i = proj J K p j
  lt : alt J K p i < alt J K p j

def Signed (m : Mode) (k : ℝ) := k = 0 ∨ m = .straight

variable {J : Camera} {K : Knot} {p i j k t : ℝ} {m : Mode}

theorem layer_zero (J : Camera) : layer J 0 = J := by simp [layer]
theorem level_zero (J : Camera) (K : Knot) (p : ℝ) :
    level J K p 0 = signal J K p := by rw [level,layer_zero]

theorem Bond.on (h : Bond J K p i j) : ordinate J K p i = ordinate J K p j :=
  congrArg Prod.snd h.same

theorem Bond.back (h : Bond J K p i j) :
    Bond J K.back (-p) (backwards i) (backwards j) := by
  obtain ⟨l,k,u,v⟩ := h
  constructor <;> simp only [front,proj,alt,back_ray] <;> assumption

theorem StraddleB.bond (a : StraddleB J K p m i j) : Bond J K p j i := by
  rcases a with ⟨x,z,y,h,g,l,_⟩|⟨o,_⟩
  · exact ⟨on_front g,on_front h,(on_proj g).trans (on_proj h).symm,by rwa [on_alt h,on_alt g]⟩
  exact ⟨o.last,o.first,o.same,o.height⟩

theorem StraddleF.bond (a : StraddleF J K p m i j) : Bond J K p i j := by
  simpa only [back_twice,neg_neg,back_back] using (StraddleB.bond a).back

theorem StraddleB.act (a : StraddleB J K p m i j) (e : ordinate J K p i = k)
    (s : Signed m k) : Active (level J K p k) i j := by
  subst k
  rcases a with ⟨x,z,y,h,_,_,act⟩|⟨o,act⟩
  · rwa [ordinate,on_proj h,level_zero]
  rcases s with zero|rfl
  · exact (o.off zero).elim
  exact act

theorem StraddleB.ordinary (a : StraddleB J K p .plane i j) (e : ordinate J K p i ≠ 0) :
    OrdinaryFull J K p j i := by
  rcases a with ⟨x,z,y,h,_,_,_⟩|⟨_,act⟩
  · exact (e (by rw [ordinate,on_proj h])).elim
  exact act

theorem Bond.act (b : Bond J K p j i) (e : ordinate J K p i = k) (s : Signed m k)
    (a : Active (level J K p k) i j) : StraddleB J K p m i j := by
  by_cases z : k = 0
  · rw [z] at a e
    rw [level_zero] at a
    have hi := b.high.mark e
    have hj := b.low.mark (b.on.trans e)
    rw [layer_zero] at hi hj
    rw [b.same] at hj
    exact Or.inl ⟨_,_,_,hi,hj,b.lt,a⟩
  obtain rfl := s.resolve_left z
  subst k
  exact Or.inr ⟨⟨b.high,b.low,b.same,b.lt,z⟩,a⟩

theorem Bond.ordinary (b : Bond J K p j i) (e : ordinate J K p i ≠ 0)
    (a : OrdinaryFull J K p j i) : StraddleB J K p .plane i j :=
  Or.inr ⟨⟨b.high,b.low,b.same,b.lt,e⟩,a⟩

end
end Tame.Level
end

/-! ## Intrexagon.DoubleModel -/
section

/-!
# A box with two parts attached along a square

Use sections perpendicular to the height coordinate. Their half width
at height z is min 1 (r + |z|), with 0 < r < 1. This gives the exact
interior and boundary tests, including the edge of the common square.
-/
namespace Tame.Stack
open Set Turn Metric PL
noncomputable section

def notch (r : ℝ) (u : Z) : ℝ := max 0 (‖u‖ - r)

theorem notch_cont (r : ℝ) : Continuous (notch r) :=
  continuous_const.max (continuous_id.norm.sub continuous_const)

theorem notch_bounds {r : ℝ} (pr : 0 < r) {u : Z} (hu : u ∈ disk) :
    0 ≤ notch r u ∧ notch r u < 1 ∧ (notch r u = 0 ↔ ‖u‖ ≤ r) := by
  have n := disk_mem.mp hu
  refine ⟨le_max_left _ _,max_lt zero_lt_one (by linarith),?_⟩
  unfold notch
  rw [max_eq_left_iff,sub_nonpos]

theorem double_model {r : ℝ} (pr : 0 < r) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧ ∀ p,
      (‖G p‖ < 1 ↔ ‖p.2‖ < 1 ∧ -1 < p.1 ∧ p.1 < 1 ∧
        (‖p.2‖ < r ∨ p.1 < -notch r p.2 ∨ notch r p.2 < p.1)) ∧
      (‖G p‖ ≤ 1 ↔ p.2 ∈ disk ∧ -1 ≤ p.1 ∧ p.1 ≤ 1 ∧
        (p.1 ≤ -notch r p.2 ∨ notch r p.2 ≤ p.1)) := by
  let w (t : ℝ) := min 1 (r+|t|)
  have cw : Continuous w := continuous_const.min (continuous_const.add continuous_id.abs)
  have pw (t) : 0 < w t := lt_min zero_lt_one (add_pos_of_pos_of_nonneg pr (abs_nonneg _))
  obtain ⟨G,g,e⟩ := sections (fun t => (w t)⁻¹) (fun _ => 0)
    (cw.inv₀ (fun t => (pw t).ne')) continuous_const (fun t => inv_pos.mpr (pw t))
  refine ⟨G,g,fun p => ?_⟩
  rw [e,add_zero,box_open,box_closed,disk_mem]
  dsimp only
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pw _)).le,inv_mul_lt_iff₀ (pw _),
    inv_mul_le_iff₀ (pw _),mul_one,abs_le,abs_lt,disk_mem]
  have lo : ‖p.2‖ ≤ r + |p.1| ↔ p.1 ≤ -notch r p.2 ∨ notch r p.2 ≤ p.1 := by
    have e : notch r p.2 ≤ |p.1| ↔ ‖p.2‖ ≤ r + |p.1| := by
      unfold notch
      rw [max_le_iff,and_iff_right (abs_nonneg _),sub_le_iff_le_add,add_comm r]
    rw [← e,le_abs,or_comm,le_neg]
  have hi : ‖p.2‖ < r + |p.1| ↔
      ‖p.2‖ < r ∨ p.1 < -notch r p.2 ∨ notch r p.2 < p.1 := by
    rcases lt_or_ge ‖p.2‖ r with h|h
    · exact iff_of_true (by linarith [abs_nonneg p.1]) (Or.inl h)
    rw [add_comm,← sub_lt_iff_lt_add,lt_abs]
    unfold notch
    rw [max_eq_right (sub_nonneg.mpr h),or_iff_right h.not_gt,or_comm]
    simp only [lt_neg]
  dsimp only [w]
  rw [lt_min_iff,le_min_iff,hi,lo]
  constructor <;> constructor
  all_goals
    first
    | rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨c,a,b,d⟩
    | rintro ⟨c,a,b,d⟩; exact ⟨⟨a,b⟩,c,d⟩

end
end Tame.Stack
end

/-! ## Intrexagon.OrderedHeights -/
section

/-!
# Exact compact prescriptions with approximable charts

The balance formula constructs a global change of one coordinate.
Its strict monotonicity provides PL approximation in both directions.
-/
namespace Tame.Vertical.Data
open Set Function Topology Filter
noncomputable section
variable {T V : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : T → V} {z h : T → ℝ}

def Matches (f : T → V) (z h : T → ℝ) (p : ℝ × V) (b : ℝ) : Prop :=
  Real.exp (b-p.1) * cost f z h p.2 p.1 b = cost f h z p.2 b p.1

private theorem match_points (d : Data f z h) :
    ∃ F : ℝ × V → ℝ, Continuous F ∧ ∀ p b, Matches f z h p b ↔ b = F p := by
  obtain ⟨r,c,e⟩ := (d.prices Prod.snd (ContinuousLinearMap.fst ℝ ℝ V) continuous_snd).solve
  refine ⟨fun p => p.1 + r p,continuous_fst.add c,fun p b => ?_⟩
  have u : Matches f z h p b ↔ b - p.1 = r p := by
    simpa only [Matches,Balance,show (ContinuousLinearMap.fst ℝ ℝ V) p = p.1 from rfl,
      show p.1 + (b-p.1) = b by ring]
      using e p (b-p.1)
  rw [u,sub_eq_iff_eq_add,add_comm]

omit [NormedSpace ℝ V] [TopologicalSpace T] [CompactSpace T] [Nonempty T] in
private theorem flipped {p : ℝ × V} {b : ℝ} (w : Matches f z h p b) :
    Matches f h z (b,p.2) p.1 := by
  change Real.exp (p.1-b) * cost f h z p.2 b p.1 = cost f z h p.2 p.1 b
  rw [← neg_sub b,Real.exp_neg,← show _ = cost f h z p.2 b p.1 from w]
  exact inv_mul_cancel_left₀ (Real.exp_pos _).ne' _

omit [NormedSpace ℝ V] in
private theorem ordered (d : Data f z h) {u : V} {a b x y : ℝ}
    (A : Matches f z h (a,u) x) (B : Matches f z h (b,u) y) (lt : a < b) :
    x ≤ y := by
  by_contra! bad
  change Real.exp (x-a) * cost f z h u a x = cost f h z u x a at A
  change Real.exp (y-b) * cost f z h u b y = cost f h z u y b at B
  have left : cost f z h u b y ≤ cost f z h u a x :=
    (d.increasing u b bad.le).trans (d.decreasing u x lt.le)
  have right : cost f h z u x a ≤ cost f h z u y b :=
    (d.swap.increasing u x lt.le).trans (d.swap.decreasing u b bad.le)
  have zero : cost f z h u a x = 0 := by
    by_contra nz
    have pos := lt_of_le_of_ne (d.nonneg u a x) (Ne.symm nz)
    have small := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
      (show y-b < x-a by linarith)) pos
    rw [← A,← B] at right
    exact small.not_ge (right.trans (mul_le_mul_of_nonneg_left left (Real.exp_pos _).le))
  rw [zero,mul_zero] at A
  have nz := le_antisymm (left.trans_eq zero) (d.nonneg u b y)
  rw [nz,mul_zero] at B
  obtain ⟨i,iu,ia,xi⟩ := d.cost_zero.mp zero
  obtain ⟨j,ju,jy,bj⟩ := d.swap.cost_zero.mp B.symm
  have e := (d.order i j (iu.trans ju.symm)).mp (ia.trans (lt.le.trans bj))
  exact bad.not_ge (xi.trans (e.trans jy))

theorem rising (d : Data f z h) :
    ∃ H : (ℝ × V) ≃ₜ (ℝ × V), PL.Rising H ∧ ∀ i, H (z i,f i) = (h i,f i) := by
  obtain ⟨F,cF,w⟩ := d.match_points
  obtain ⟨G,cG,v⟩ := d.swap.match_points
  let R (p : ℝ × V) := (F p,p.2)
  let S (p : ℝ × V) := (G p,p.2)
  have left : LeftInverse S R := fun x =>
    Prod.ext ((v _ _).mp (flipped ((w x _).mpr rfl))).symm rfl
  have right : RightInverse S R := fun x =>
    Prod.ext ((w _ _).mp (flipped ((v x _).mpr rfl))).symm rfl
  let H : (ℝ × V) ≃ₜ (ℝ × V) :=
    ⟨⟨R,S,left,right⟩,cF.prodMk continuous_snd,cG.prodMk continuous_snd⟩
  refine ⟨H,⟨fun _ => rfl,?_⟩,?_⟩
  · rintro ⟨a,u⟩ ⟨b,v'⟩ (eq : u = v') (lt : a < b)
    subst v'
    have le := d.ordered ((w (a,u) _).mpr rfl) ((w (b,u) _).mpr rfl) lt
    exact le.lt_of_ne fun e => lt.ne (congrArg Prod.fst (H.injective
      (show H (a,u) = H (b,u) from Prod.ext e rfl)))
  intro i
  refine Prod.ext ((w _ _).mp ?_).symm rfl
  change Real.exp (h i-z i) * cost f z h (f i) (z i) (h i) = cost f h z (f i) (h i) (z i)
  rw [d.cost_zero.mpr ⟨i,rfl,le_rfl,le_rfl⟩,
    d.swap.cost_zero.mpr ⟨i,rfl,le_rfl,le_rfl⟩,mul_zero]

theorem approximate [ProperSpace V] (d : Data f z h) :
    ∃ H : (ℝ × V) ≃ₜ (ℝ × V), PL.Made H ∧ PL.Rising H ∧
      ∀ i, H (z i,f i) = (h i,f i) := by
  obtain ⟨H,u,v⟩ := d.rising
  exact ⟨H,u.made,u,v⟩

end
end Tame.Vertical.Data
end

/-! ## Intrexagon.FourHeights -/
section

/-!
# Four marked heights with a common interval of collapse

The two middle heights may be identical. No positive gap near the edge
of the attaching square is required.
-/
namespace Tame.Stack
open Set Turn Metric PL
noncomputable section

structure Bands (r : ℝ) (a b c d : Z → ℝ) : Prop where
  pos : 0 < r
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  cd : Continuous d
  low : ∀ u ∈ disk, a u < b u
  mid : ∀ u ∈ disk, b u ≤ c u
  high : ∀ u ∈ disk, c u < d u
  same : ∀ u ∈ disk, b u = c u ↔ ‖u‖ ≤ r

variable {r : ℝ} {a b c d : Z → ℝ}

private theorem match_order {a b c d w : ℝ}
    (ab : a < b) (bc : b ≤ c) (cd : c < d)
    (pos : 0 ≤ w) (small : w < 1) (zero : w = 0 ↔ b = c)
    (i j : Fin 4) :
    ![a,b,c,d] i ≤ ![a,b,c,d] j ↔ ![-1,-w,w,1] i ≤ ![-1,-w,w,1] j := by
  have edge := neg_lt_neg small
  rcases bc.eq_or_lt with eq|lt
  · -- The middle levels coincide on both sides. Collapse them to one index.
    let π : Fin 4 → Fin 3 := ![0,1,1,2]
    have collapse {x y z : ℝ} (xy : x < y) (yz : y < z) :
        ![x,y,y,z] i ≤ ![x,y,y,z] j ↔ π i ≤ π j := by
      have inc : StrictMono ![x,y,z] := by
        rw [Fin.strictMono_iff_lt_succ]
        simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
        exact ⟨xy,yz⟩
      have e : ![x,y,y,z] = ![x,y,z] ∘ π := by
        apply funext
        simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
        exact ⟨rfl,rfl,rfl,rfl⟩
      rw [e]
      exact inc.le_iff_le
    rw [eq,zero.mpr eq,neg_zero]
    exact (collapse (ab.trans_eq eq) cd).trans (collapse neg_one_lt_zero zero_lt_one).symm
  have forward {x y z t : ℝ} (xy : x < y) (yz : y < z) (zt : z < t) :
      StrictMono ![x,y,z,t] := by
    rw [Fin.strictMono_iff_lt_succ]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨xy,yz,zt⟩
  have hw := pos.lt_of_ne (Ne.symm (mt zero.mp lt.ne))
  exact (forward ab lt cd).le_iff_le.trans
    (forward edge ((neg_neg_of_pos hw).trans hw) small).le_iff_le.symm

theorem Bands.match_heights (e : Bands r a b c d) :
    ∃ H : Strip ≃ₜ Strip, Rising H ∧ ∀ u ∈ disk,
      (H (a u,u)).1 = -1 ∧ (H (b u,u)).1 = -notch r u ∧
      (H (c u,u)).1 = notch r u ∧ (H (d u,u)).1 = 1 := by
  let I := Fin 4 × ↥disk
  have : CompactSpace ↥disk := isCompact_iff_compactSpace.mp disk_compact
  have : Nonempty ↥disk := ⟨⟨0,center⟩⟩
  let base (i : I) := i.2.val
  let z (i : I) := ![a (base i),b (base i),c (base i),d (base i)] i.1
  let w (i : I) := ![-1,-notch r (base i),notch r (base i),1] i.1
  have cz : Continuous z := by
    rw [continuous_prod_of_discrete_left]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨e.ca.comp continuous_subtype_val,e.cb.comp continuous_subtype_val,
      e.cc.comp continuous_subtype_val,e.cd.comp continuous_subtype_val⟩
  have cw : Continuous w := by
    have cn := (notch_cont r).comp (continuous_subtype_val (p := fun u => u ∈ disk))
    rw [continuous_prod_of_discrete_left]
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨continuous_const,cn.neg,cn,continuous_const⟩
  have order (i j : I) (eq : base i = base j) : z i ≤ z j ↔ w i ≤ w j := by
    have hx : base j ∈ disk := j.2.property
    obtain ⟨p,s,n⟩ := notch_bounds e.pos hx
    unfold z w
    rw [eq]
    exact match_order (e.low _ hx) (e.mid _ hx) (e.high _ hx) p s
      (n.trans (e.same _ hx).symm) _ _
  have data : Vertical.Data base z w :=
    ⟨continuous_subtype_val.comp continuous_snd,cz,cw,order⟩
  obtain ⟨H,h,f⟩ := data.rising
  refine ⟨H,h,fun u hu => ?_⟩
  exact ⟨congrArg Prod.fst (f (0,⟨u,hu⟩)),congrArg Prod.fst (f (1,⟨u,hu⟩)),
    congrArg Prod.fst (f (2,⟨u,hu⟩)),congrArg Prod.fst (f (3,⟨u,hu⟩))⟩

end
end Tame.Stack
end

/-! ## Intrexagon.JoinedBox -/
section

/-!
# Exact interior of two layers joined along a square

Points of the relative interior of the attaching square become interior
points. Points on its rim remain on the boundary.
-/
namespace Tame.Stack
open Set Turn Metric PL
noncomputable section
variable {r : ℝ} {a b c d : Z → ℝ}

theorem Bands.cube (e : Bands r a b c d) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ p,
      (‖F p‖ < 1 ↔ ‖p.2‖ < 1 ∧ a p.2 < p.1 ∧ p.1 < d p.2 ∧
        (‖p.2‖ < r ∨ p.1 < b p.2 ∨ c p.2 < p.1)) ∧
      (‖F p‖ ≤ 1 ↔ p.2 ∈ disk ∧ a p.2 ≤ p.1 ∧ p.1 ≤ d p.2 ∧
        (p.1 ≤ b p.2 ∨ c p.2 ≤ p.1)) := by
  obtain ⟨H,h,f⟩ := e.match_heights
  obtain ⟨G,g,m⟩ := double_model e.pos
  refine ⟨H.trans G,h.made.trans g,fun p => ?_⟩
  rw [Homeomorph.trans_apply,(m _).1,(m _).2,h.base]
  by_cases w : p.2 ∈ disk
  · obtain ⟨ha,hb,hc,hd⟩ := f _ w
    have lt (x : ℝ) := h.iff_lt (x,p.2) p rfl
    have gt (x : ℝ) := h.iff_lt p (x,p.2) rfl
    have le (x : ℝ) : (H (x,p.2)).1 ≤ (H p).1 ↔ x ≤ p.1 :=
      not_lt.symm.trans ((not_congr (gt x)).trans not_lt)
    have ge (x : ℝ) : (H p).1 ≤ (H (x,p.2)).1 ↔ p.1 ≤ x :=
      not_lt.symm.trans ((not_congr (lt x)).trans not_lt)
    rw [← ha,← hb,← hc,← hd,lt,gt,gt,lt,le,ge,ge,le]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have n : ¬ ‖p.2‖ < 1 := fun z => w (disk_mem.mpr z.le)
  simp only [w,n,false_and,iff_self,and_self]

end
end Tame.Stack
end

/-! ## Intrexagon.HalfOrder -/
section

/-!
# A compact half of the two-interval enclosure

The middle trace M runs to the central plane at the origin. Its outer
trace O can be either above or below M on their common vertical lines.
Put the whole attaching square in the middle family before separating.
-/
namespace Tame.Stack
open Set Turn Metric
noncomputable section

structure HalfOrder (M O : Set Strip) : Prop where
  cm : IsCompact M
  co : IsCompact O
  origin : (0:Strip) ∈ M
  mid : ∀ p ∈ M, ‖p‖ < 1
  nonpos : ∀ p ∈ M, p.1 ≤ 0
  zero : ∀ p ∈ M, p.1 = 0 → p.2 = 0
  outside : ∀ p ∈ O, -1 < p.1 ∧ p.1 < 0
  order : Under M O ∨ Under O M

def joinFace (r : ℝ) : Set Strip := {p | p.1 = 0 ∧ ‖p.2‖ ≤ r}

variable {M O : Set Strip} {r : ℝ}

/-- A choice of which side of M contains the other trace. -/
structure HalfSplit (M O A C : Set Strip) (r : ℝ) : Prop where
  ca : IsCompact A
  cc : IsCompact C
  bottom : cap (-1) ⊆ A
  top : cap 0 ⊆ C
  outer : O ⊆ A ∪ C
  rim : C ⊆ cap 0 ∪ O
  low : A ⊆ cap (-1) ∪ O
  ord : Ordered A (M ∪ joinFace r) C

theorem joinFace_compact (r : ℝ) : IsCompact (joinFace r) := by
  have eq : joinFace r = (fun u => ((0:ℝ),u)) '' closedBall (0:Z) r := by
    ext ⟨s,y⟩
    simp [joinFace,mem_closedBall,eq_comm]
    exact and_comm
  rw [eq]
  exact (isCompact_closedBall _ _).image (continuous_const.prodMk continuous_id)

theorem HalfOrder.clearance (h : HalfOrder M O) (lo : Under M O) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ O, d < ‖p.2‖ := by
  by_cases e : O.Nonempty
  · obtain ⟨x,hx,j⟩ := h.co.exists_isMinOn e continuous_snd.norm.continuousOn
    have nz : x.2 ≠ 0 := fun z =>
      (h.outside x hx).2.not_ge (lo _ h.origin _ hx z.symm)
    exact ⟨‖x.2‖/2,half_pos (norm_pos_iff.mpr nz),fun p hp =>
      (half_lt_self (norm_pos_iff.mpr nz)).trans_le (j hp)⟩
  exact ⟨1,zero_lt_one,fun p hp => False.elim (e ⟨p,hp⟩)⟩

theorem HalfOrder.split (h : HalfOrder M O) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ≤ d, ∃ A C, HalfSplit M O A C r := by
  have bot : Under (cap (-1)) M := by
    intro p hp q hq _
    exact (cap_mem.mp hp).1.le.trans (abs_lt.mp (box_open.mp (h.mid q hq)).1).1.le
  have top : Under M (cap 0) := fun p hp q hq _ => (h.nonpos p hp).trans (cap_mem.mp hq).1.ge
  rcases h.order with lo|hi
  · obtain ⟨d,pd,far⟩ := h.clearance lo
    refine ⟨d,pd,fun r rd => ⟨cap (-1),cap 0 ∪ O,cap_compact _,
      (cap_compact _).union h.co,Subset.rfl,subset_union_left,?_,Subset.rfl,
      subset_union_left,⟨?_,?_,?_,?_⟩⟩⟩
    · exact subset_union_right.trans subset_union_right
    · rintro p hp q (hq|hq) e
      · exact bot _ hp _ hq e
      rw [(cap_mem.mp hp).1,hq.1]
      norm_num
    · rintro p (hp|hp) q (hq|hq) e
      · exact top _ hp _ hq e
      · exact lo _ hp _ hq e
      · rw [hp.1,(cap_mem.mp hq).1]
      exact False.elim ((far q hq).not_ge ((e ▸ hp.2 : ‖q.2‖ ≤ r).trans rd))
    · rintro p hp q (hq|hq) _
      · rw [(cap_mem.mp hp).1,(cap_mem.mp hq).1]
        norm_num
      exact (cap_mem.mp hp).1.le.trans (h.outside q hq).1.le
    · apply disjoint_left.mpr
      rintro p hp (hq|hq)
      · linarith [(cap_mem.mp hp).1,(cap_mem.mp hq).1]
      exact (h.outside p hq).1.ne (cap_mem.mp hp).1.symm
  refine ⟨1,zero_lt_one,fun r _ => ⟨cap (-1) ∪ O,cap 0,(cap_compact _).union h.co,
    cap_compact _,subset_union_left,Subset.rfl,?_,subset_union_left,Subset.rfl,⟨?_,?_,?_,?_⟩⟩⟩
  · exact subset_union_right.trans subset_union_left
  · rintro p (hp|hp) q (hq|hq) e
    · exact bot _ hp _ hq e
    · rw [(cap_mem.mp hp).1,hq.1]
      norm_num
    · exact hi _ hp _ hq e
    rw [hq.1]
    exact (h.outside p hp).2.le
  · rintro p (hp|hp) q hq e
    · exact top _ hp _ hq e
    rw [hp.1,(cap_mem.mp hq).1]
  · rintro p (hp|hp) q hq _
    · rw [(cap_mem.mp hp).1,(cap_mem.mp hq).1]
      norm_num
    exact (h.outside p hp).2.le.trans (cap_mem.mp hq).1.ge
  · apply disjoint_left.mpr
    rintro p (hp|hp) hq
    · linarith [(cap_mem.mp hp).1,(cap_mem.mp hq).1]
    exact (h.outside p hp).2.ne (cap_mem.mp hq).1

end
end Tame.Stack
end

/-! ## Intrexagon.HalfRoof -/
section

/-!
# Separating one side with a whole square prescribed at the seam
-/
namespace Tame.Stack
open Turn Set
noncomputable section

structure HalfRoof (M O : Set Strip) (r : ℝ) (a b : Z → ℝ) : Prop where
  ca : Continuous a
  cb : Continuous b
  bot : ∀ u ∈ disk, -1 ≤ a u
  above : ∀ u ∈ disk, a u < b u
  top : ∀ u ∈ disk, b u ≤ 0
  eq : ∀ u ∈ disk, b u = 0 ↔ ‖u‖ ≤ r
  inside : ∀ p ∈ M, a p.2 ≤ p.1 ∧ p.1 ≤ b p.2
  strict : ∀ p ∈ M, p ∉ O → a p.2 < p.1 ∧ (p.1 < b p.2 ∨ ‖p.2‖ < r)
  outside : ∀ p ∈ O, p ∉ M → p.1 < a p.2 ∨ b p.2 < p.1
  rim : ∀ p ∈ O, p.1 ≤ a p.2 ∨ b p.2 ≤ p.1

variable {M O A C : Set Strip} {r : ℝ}

theorem HalfSplit.roofs (s : HalfSplit M O A C r) (h : HalfOrder M O) (pos : 0 < r) :
    ∃ a b, HalfRoof M O r a b := by
  obtain ⟨a,b,ca,cb,l,u,w⟩ := s.ord.roofs s.ca (h.cm.union (joinFace_compact _)) s.cc
    ((cap_exists _).mono s.bottom) ((cap_exists _).mono s.top) disk_compact
  have high (v : Z) (m : v ∈ disk) : ((0:ℝ),v) ∈ C := s.top (cap_mem.mpr ⟨rfl,m⟩)
  refine ⟨a,b,ca,cb,?_,w,?_,?_,?_,?_,?_,?_⟩
  · exact fun v m => (l.1 (-1,v) (s.bottom (cap_mem.mpr ⟨rfl,m⟩))).1
  · exact fun v m => (u.2 _ (high v m)).1
  · intro v m
    constructor
    · intro eq
      rcases (u.2 _ (high v m)).2 eq with left | (inner | face)
      · exact False.elim (disjoint_left.mp s.ord.gap left (high _ m))
      · have z : v = 0 := h.zero _ inner rfl
        rw [z,norm_zero]
        exact pos.le
      exact face.2
    intro hv
    exact u.touch (Or.inr (Or.inr ⟨rfl,hv⟩)) (high v m)
  · exact fun p hp => ⟨(l.2 _ (Or.inl (Or.inl hp))).1,(u.1 _ (Or.inr (Or.inl hp))).1⟩
  · intro p hp no
    have absent : p ∉ A := by
      intro e
      rcases s.low e with f|f
      · exact (abs_lt.mp (box_open.mp (h.mid _ hp)).1).1.ne (cap_mem.mp f).1.symm
      exact no f
    refine ⟨l.lt_right (Or.inl (Or.inl hp)) absent,?_⟩
    by_cases eq : p ∈ C
    · have hit : p ∈ cap 0 := (s.rim eq).resolve_right no
      right
      rw [h.zero p hp (cap_mem.mp hit).1,norm_zero]
      exact pos
    exact Or.inl (u.lt_left (Or.inr (Or.inl hp)) eq)
  · intro p hp no
    have off : p ∉ M ∪ joinFace r := by
      rintro (inn|inn)
      · exact no inn
      exact (h.outside p hp).2.ne inn.1
    rcases s.outer hp with x|x
    · exact Or.inl (l.lt_left x (by
        rintro (m|m)
        · exact off m
        exact disjoint_left.mp s.ord.gap x m))
    exact Or.inr (u.lt_right x (by
      rintro (m|m)
      · exact disjoint_left.mp s.ord.gap m x
      exact off m))
  intro p hp
  rcases s.outer hp with x|x
  · exact Or.inl (l.1 _ x).1
  exact Or.inr (u.2 _ x).1

theorem HalfOrder.roofs (h : HalfOrder M O) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r ≤ d → ∃ a b, HalfRoof M O r a b := by
  obtain ⟨d,dp,s⟩ := h.split
  refine ⟨d,dp,fun r p m => ?_⟩
  obtain ⟨A,C,w⟩ := s r m
  exact w.roofs h p

end
end Tame.Stack
end

/-! ## Intrexagon.DoubleRoof -/
section

/-!
# Two independent orders give one enclosing chart

Each half may have its inner piece above or below its own outer
piece. No finite bound on the number of hits at the center is used.
-/
namespace Tame.Stack
open Set Turn PL
noncomputable section

def reflect (p : Strip) : Strip := (-p.1,p.2)

theorem mem_reflected {p : Strip} {S : Set Strip} :
    reflect p ∈ reflect '' S ↔ p ∈ S := by
  have inv : Function.Involutive reflect := by
    intro t
    simp [reflect]
  exact inv.injective.mem_set_image

theorem reflect_norm (p : Strip) : ‖reflect p‖ = ‖p‖ := by
  change max ‖-p.1‖ ‖p.2‖ = max ‖p.1‖ ‖p.2‖
  rw [norm_neg]

variable {M O N P : Set Strip}

theorem joined (lo : HalfOrder M O) (hi : HalfOrder (reflect '' N) (reflect '' P)) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ Encloses O (M ∪ N) P H := by
  obtain ⟨x,px,f⟩ := lo.roofs
  obtain ⟨y,py,g⟩ := hi.roofs
  let r := min x y
  have pr : 0 < r := lt_min px py
  obtain ⟨a,b,l⟩ := f r pr (min_le_left _ _)
  obtain ⟨d,c,h⟩ := g r pr (min_le_right _ _)
  have e : Bands r a b (fun u => -c u) (fun u => -d u) := by
    refine ⟨pr,l.ca,l.cb,h.cb.neg,h.ca.neg,l.above,?_,?_,?_⟩
    · exact fun u hu => (l.top _ hu).trans (neg_nonneg.mpr (h.top _ hu))
    · exact fun u hu => neg_lt_neg (h.above _ hu)
    intro u hu
    constructor
    · intro eq
      have k : b u = 0 := le_antisymm (l.top _ hu) (eq.ge.trans' (neg_nonneg.mpr (h.top _ hu)))
      exact (l.eq _ hu).mp k
    intro m
    rw [(l.eq _ hu).mpr m,(h.eq _ hu).mpr m,neg_zero]
  obtain ⟨H,ap,t⟩ := e.cube
  have bot (u) (hu : u ∈ disk) : a u < 0 := (l.above _ hu).trans_le (l.top _ hu)
  have top (u) (hu : u ∈ disk) : 0 < -d u :=
    neg_pos.mpr ((h.above _ hu).trans_le (h.top _ hu))
  have n (p) (hp : p ∈ N) : 0 ≤ p.1 := neg_nonpos.mp (hi.nonpos _ (mem_reflected.mpr hp))
  have m (p) (hp : p ∈ N) : ‖p.2‖ < 1 :=
    (box_open.mp (hi.mid _ (mem_reflected.mpr hp))).2
  refine ⟨H,ap,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,j,k,_⟩ := (t p).2.mp hp
    exact box_closed.mpr ⟨abs_le.mpr ⟨(l.bot _ u).trans j,by linarith [h.bot _ u]⟩,u⟩
  · rintro p (hp|hp)
    · have u := disk_mem.mpr (box_open.mp (lo.mid _ hp)).2.le
      obtain ⟨j,k⟩ := l.inside _ hp
      exact (t _).2.mpr ⟨u,j,(lo.nonpos _ hp).trans (top _ u).le,Or.inl k⟩
    have u := disk_mem.mpr (m _ hp).le
    obtain ⟨j,k⟩ := h.inside _ (mem_reflected.mpr hp)
    exact (t _).2.mpr ⟨u,(bot _ u).le.trans (n _ hp),le_neg.mpr j,Or.inr (neg_le.mp k)⟩
  · rintro p (hp|hp) out
    · have u := (box_open.mp (lo.mid _ hp)).2
      obtain ⟨j,k⟩ := l.strict _ hp (fun a => out (Or.inl a))
      refine (t _).1.mpr ⟨u,j,(lo.nonpos _ hp).trans_lt (top _ (disk_mem.mpr u.le)),?_⟩
      exact k.elim (fun a => Or.inr (Or.inl a)) Or.inl
    have u := m _ hp
    obtain ⟨j,k⟩ := h.strict _ (mem_reflected.mpr hp) (fun a => out (Or.inr (mem_reflected.mp a)))
    refine (t _).1.mpr ⟨u,(bot _ (disk_mem.mpr u.le)).trans_le (n _ hp),lt_neg.mpr j,?_⟩
    exact k.elim (fun a => Or.inr (Or.inr (neg_lt.mp a))) Or.inl
  · intro p hp out
    apply lt_of_not_ge
    intro bad
    obtain ⟨u,j,k,s⟩ := (t _).2.mp bad
    rcases hp with hp|hp
    · have neg := (lo.outside _ hp).2
      have bnd := s.resolve_right (fun ge => neg.not_ge ((neg_nonneg.mpr (h.top _ u)).trans ge))
      exact (l.outside _ hp (fun a => out (Or.inl a))).elim j.not_gt bnd.not_gt
    have pos : 0 < p.1 := neg_lt_zero.mp (hi.outside _ (mem_reflected.mpr hp)).2
    have bnd := s.resolve_left (fun le => pos.not_ge (le.trans (l.top _ u)))
    have o := h.outside _ (mem_reflected.mpr hp) (fun a => out (Or.inr (mem_reflected.mp a)))
    exact o.elim (le_neg.mp k).not_gt (neg_le.mp bnd).not_gt
  · intro p hp
    apply le_of_not_gt
    intro bad
    obtain ⟨u,j,k,s⟩ := (t _).1.mp bad
    have w := disk_mem.mpr u.le
    rcases hp with hp|hp
    · have neg := (lo.outside _ hp).2
      have bnd : p.1 < b p.2 := by
        rcases s with v|v|v
        · rwa [(l.eq _ w).mpr v.le]
        · exact v
        exact False.elim (neg.not_ge ((neg_nonneg.mpr (h.top _ w)).trans v.le))
      exact (l.rim _ hp).elim j.not_ge bnd.not_ge
    have neg : -p.1 < 0 := (hi.outside _ (mem_reflected.mpr hp)).2
    have bnd : -p.1 < c p.2 := by
      rcases s with v|v|v
      · rwa [(h.eq _ w).mpr v.le]
      · exact False.elim ((neg_lt_zero.mp neg).not_ge (v.le.trans (l.top _ w)))
      exact neg_lt.mp v
    exact (h.rim _ (mem_reflected.mpr hp)).elim (lt_neg.mp k).not_ge bnd.not_ge

end
end Tame.Stack
end

/-! ## Intrexagon.FourPieces -/
section

/-!
# Four consecutive parameter pieces

Use a chart in which the common end of the two inner pieces is at the
origin. Overlaps at the two other cuts are allowed. In either half the
two compact pieces can be in either order, including their endpoints.
-/
namespace Tame.Stack
open Set Turn Metric
noncomputable section

def Compared (k : ℝ → Strip) (I J : Set ℝ) := Before k I J ∨ Before k J I

structure Four (k : ℝ → Strip) (L a t b R : ℝ) : Prop where
  at' : a < t
  tb : t < b
  zero : k t = 0
  left : ∀ i ∈ Ico L t, ‖k i‖ ≤ 1 → (k i).1 < 0
  right : ∀ i ∈ Ioc t R, ‖k i‖ ≤ 1 → 0 < (k i).1
  lc : Compared k (Icc L a) (Icc a t)
  rc : Compared k (Icc t b) (Icc b R)

variable {k : ℝ → Strip} {I J : Set ℝ} {L a t b R : ℝ}

theorem Compared.under (v : Compared k I J) :
    Under (Chunk k I) (Chunk k J) ∨ Under (Chunk k J) (Chunk k I) :=
  v.imp Before.under Before.under

theorem Under.reflect {S T : Set Strip} (v : Under S T) :
    Under (Stack.reflect '' T) (Stack.reflect '' S) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ e
  exact neg_le_neg (v _ hq _ hp e.symm)

theorem Four.left_order (v : Four k L a t b R) (w : Window k L a b R)
    (c : Continuous k) : HalfOrder (Chunk k (Icc a t)) (Chunk k (Icc L a)) := by
  have neg (p : Strip) (hp : p ∈ Chunk k (Icc a t)) : p.1 < 0 ∨ p = 0 := by
    obtain ⟨⟨i,hi,rfl⟩,sm⟩ := Chunk.mem.mp hp
    rcases hi.2.eq_or_lt with e|e
    · exact Or.inr (e ▸ v.zero)
    exact Or.inl (v.left i ⟨w.la.le.trans hi.1,e⟩ sm)
  refine ⟨Chunk.compact c isCompact_Icc,Chunk.compact c isCompact_Icc,?_,?_,?_,?_,?_,
    v.lc.under.symm⟩
  · exact Chunk.mem.mpr ⟨⟨t,⟨v.at'.le,le_rfl⟩,v.zero⟩,by simp⟩
  · rintro _ ⟨⟨i,hi,rfl⟩,_⟩
    exact w.inner _ ⟨hi.1,hi.2.trans v.tb.le⟩
  · intro p hp
    rcases neg p hp with e|e
    · exact e.le
    rw [e]
    exact le_rfl
  · intro p hp hz
    rw [(neg p hp).resolve_left (fun e => e.ne hz)]
    rfl
  intro p hp
  refine ⟨(abs_lt.mp (w.bound (subset_union_left.trans w.ends_inside) _ hp)).1,?_⟩
  obtain ⟨⟨i,hi,rfl⟩,sm⟩ := Chunk.mem.mp hp
  exact v.left _ ⟨hi.1,hi.2.trans_lt v.at'⟩ sm

theorem Four.right_order (v : Four k L a t b R) (w : Window k L a b R)
    (c : Continuous k) :
    HalfOrder (reflect '' Chunk k (Icc t b)) (reflect '' Chunk k (Icc b R)) := by
  have cr : Continuous reflect := continuous_fst.neg.prodMk continuous_snd
  have pos (p : Strip) (hp : p ∈ Chunk k (Icc t b)) : 0 < p.1 ∨ p = 0 := by
    obtain ⟨⟨i,hi,rfl⟩,sm⟩ := Chunk.mem.mp hp
    rcases hi.1.eq_or_lt with e|e
    · exact Or.inr (e ▸ v.zero)
    exact Or.inl (v.right i ⟨e,hi.2.trans w.br.le⟩ sm)
  refine ⟨(Chunk.compact c isCompact_Icc).image cr,(Chunk.compact c isCompact_Icc).image cr,
    ?_,?_,?_,?_,?_,(v.rc.under.imp Under.reflect Under.reflect).symm⟩
  · exact ⟨0,Chunk.mem.mpr ⟨⟨t,⟨le_rfl,v.tb.le⟩,v.zero⟩,by simp⟩,by simp [reflect]⟩
  · rintro _ ⟨_,⟨⟨i,hi,rfl⟩,_⟩,rfl⟩
    rw [reflect_norm]
    exact w.inner _ ⟨v.at'.le.trans hi.1,hi.2⟩
  · rintro _ ⟨p,hp,rfl⟩
    apply neg_nonpos.mpr
    rcases pos p hp with e|e
    · exact e.le
    rw [e]
    exact le_rfl
  · rintro _ ⟨p,hp,rfl⟩ hz
    have z : p.1 = 0 := neg_eq_zero.mp hz
    rw [(pos p hp).resolve_left (fun e => e.ne z.symm)]
    rfl
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨neg_lt_neg (abs_lt.mp (w.bound (subset_union_right.trans w.ends_inside) _ hp)).2,?_⟩
  obtain ⟨⟨i,hi,rfl⟩,sm⟩ := Chunk.mem.mp hp
  exact neg_lt_zero.mpr (v.right _ ⟨v.tb.trans_le hi.1,hi.2⟩ sm)

theorem Four.enclosure (v : Four k L a t b R) (w : Window k L a b R)
    (c : Continuous k) : ∃ H : Strip ≃ₜ Strip, PL.Made H ∧
      Encloses (Chunk k (Icc L a)) (Chunk k (Icc a b)) (Chunk k (Icc b R)) H := by
  have e : Chunk k (Icc a t) ∪ Chunk k (Icc t b) = Chunk k (Icc a b) := by
    unfold Chunk
    rw [← union_inter_distrib_right,← image_union,Icc_union_Icc_eq_Icc v.at'.le v.tb.le]
  rw [← e]
  exact joined (v.left_order w c) (v.right_order w c)

end
end Tame.Stack
end

/-! ## Intrexagon.CenterRoof -/
section

/-!
# Separating the two halves without enlarging a prescribed cylinder

After the open comparisons and the endpoint repairs the whole left
half is below the right half on shared fibers. Normalize the intervening
graph inside the chosen window and keep its end faces fixed.
-/
namespace Tame.Stack
open Set Metric Turn PL
noncomputable section

structure Capped (H : Strip ≃ₜ Strip) (r : Z → ℝ) : Prop extends Rising H where
  bot : ∀ u ∈ disk, (H (-1,u)).1 = -1
  seam : ∀ u ∈ disk, (H (r u,u)).1 = 0
  top : ∀ u ∈ disk, (H (1,u)).1 = 1

variable {H : Strip ≃ₜ Strip} {r : Z → ℝ} {k : ℝ → Strip} {L l t u R : ℝ}

theorem capped (cr : Continuous r) (b : ∀ v ∈ disk, -1 < r v)
    (d : ∀ v ∈ disk, r v < 1) : ∃ H, Capped H r := by
  have four : Bands 1 (fun _ => -1) r r (fun _ => 1) :=
    ⟨zero_lt_one,continuous_const,cr,cr,continuous_const,b,fun _ _ => le_rfl,d,
      fun _ hv => iff_of_true rfl (disk_mem.mp hv)⟩
  obtain ⟨G,g,levels⟩ := four.match_heights
  refine ⟨G,g,fun _ h => (levels _ h).1,?_,fun _ h => (levels _ h).2.2.2⟩
  intro v hv
  exact (levels v hv).2.2.1.trans ((notch_bounds zero_lt_one hv).2.2.mpr (disk_mem.mp hv))

namespace Capped
variable (h : Capped H r)
include h

theorem height {x : Strip} (hx : x.2 ∈ disk) : |(H x).1| < 1 ↔ |x.1| < 1 := by
  have lo := h.iff_lt (-1,x.2) x rfl
  have hi := h.iff_lt x (1,x.2) rfl
  rw [h.bot _ hx] at lo
  rw [h.top _ hx] at hi
  rw [abs_lt,abs_lt,lo,hi]

theorem closed (x : Strip) : ‖H x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [box_closed,box_closed,h.base]
  by_cases d : x.2 ∈ disk
  · have lo := h.iff_lt x (-1,x.2) rfl
    have hi := h.iff_lt (1,x.2) x rfl
    rw [h.bot _ d] at lo
    rw [h.top _ d] at hi
    rw [abs_le,abs_le]
    simp only [← not_lt,lo,hi]
  simp only [d,and_false]

theorem inside (x : Strip) : ‖H x‖ < 1 ↔ ‖x‖ < 1 := by
  rw [box_open,box_open,h.base]
  exact and_congr_left fun small => h.height (disk_mem.mpr small.le)

theorem window (w : Window k L l u R) : Window (H ∘ k) L l u R := by
  refine ⟨w.la,w.ab,w.br,w.len,?_,?_,?_⟩
  · exact fun i hi => (h.inside _).mpr (w.inner i hi)
  · intro i hi small
    have b := (h.closed _).mp small
    exact (h.height (box_closed.mp b).2).mpr (w.ends i hi b)
  · intro i hi
    exact lt_of_not_ge fun a => (w.remote i hi).not_ge ((h.closed _).mp a)

theorem before {P Q : Set ℝ} (b : Before k P Q) : Before (H ∘ k) P Q := by
  intro i hi j hj ni nj eq
  change (H (k i)).2 = (H (k j)).2 at eq
  rw [h.base,h.base] at eq
  exact le_of_not_gt fun bad => (b _ hi _ hj ((h.closed _).mp ni)
    ((h.closed _).mp nj) eq).not_gt ((h.iff_lt _ _ eq.symm).mp bad)

theorem negative {x : Strip} (hx : x.2 ∈ disk) (low : x.1 < r x.2) :
    (H x).1 < 0 := (h.lt x (r x.2,x.2) rfl low).trans_eq (h.seam _ hx)

theorem positive {x : Strip} (hx : x.2 ∈ disk) (high : r x.2 < x.1) :
    0 < (H x).1 := (h.seam _ hx).symm.trans_lt (h.lt (r x.2,x.2) x rfl high)

end Capped

/-- Closed comparisons alone suffice for a two-by-two division.
The original middle point is the chosen center, with no restriction
on other visits to the same base point. -/
structure Paired (k : ℝ → Strip) (L l t u R : ℝ) : Prop where
  lt : l < t
  tu : t < u
  zero : k t = 0
  halves : Before k (Icc L t) (Icc t R)
  lc : Compared k (Icc L l) (Icc l t)
  rc : Compared k (Icc t u) (Icc u R)

namespace Paired

theorem level (q : Paired k L l t u R) (w : Window k L l u R)
    (c : Continuous k) (inj : InjOn k (Icc L R)) :
    ∃ H : Strip ≃ₜ Strip, ∃ r, Capped H r ∧ Four (H ∘ k) L l t u R := by
  let A := Chunk k (Icc L t)
  let B := Chunk k (Icc t R)
  have tl := w.la.trans q.lt
  have tr := q.tu.trans w.br
  have a := Icc_subset_Icc (le_refl L) tr.le
  have b := Icc_subset_Icc tl.le (le_refl R)
  have va := w.bound a
  have vb := w.bound b
  have low : Under (A ∪ cap (-1)) (B ∪ cap 1) := by
    rintro p (ha|hp) y (hb|hy) e
    · exact q.halves.under p ha y hb e
    · exact (abs_lt.mp (va _ ha)).2.le.trans (cap_mem.mp hy).1.ge
    · exact (cap_mem.mp hp).1.le.trans (abs_lt.mp (vb _ hb)).1.le
    · rw [(cap_mem.mp hp).1,(cap_mem.mp hy).1]
      norm_num
  obtain ⟨r,cr,s⟩ := pair ((Chunk.compact c isCompact_Icc).union (cap_compact _))
    ((Chunk.compact c isCompact_Icc).union (cap_compact _))
    ((cap_exists _).mono subset_union_right) ((cap_exists _).mono subset_union_right) low
  have bot (v : Z) (hv : v ∈ disk) : -1 < r v := by
    apply s.lt_left (p := (-1,v)) (Or.inr (cap_mem.mpr ⟨rfl,hv⟩))
    rintro (e|e)
    · exact (lt_irrefl _ (abs_lt.mp (vb _ e)).1)
    exact (by norm_num : (-1:ℝ) ≠ 1) (cap_mem.mp e).1
  have top (v : Z) (hv : v ∈ disk) : r v < 1 := by
    apply s.lt_right (p := (1,v)) (Or.inr (cap_mem.mpr ⟨rfl,hv⟩))
    rintro (e|e)
    · exact (lt_irrefl _ (abs_lt.mp (va _ e)).2)
    exact (by norm_num : (1:ℝ) ≠ -1) (cap_mem.mp e).1
  obtain ⟨F,f⟩ := capped cr bot top
  refine ⟨F,r,f,q.lt,q.tu,?_,?_,?_,q.lc.imp f.before f.before,q.rc.imp f.before f.before⟩
  · have z : ‖k t‖ ≤ 1 := (w.inner _ ⟨q.lt.le,q.tu.le⟩).le
    have e := s.touch (p := k t)
      (Or.inl (Chunk.mem.mpr ⟨⟨t,⟨tl.le,le_rfl⟩,rfl⟩,z⟩))
      (Or.inl (Chunk.mem.mpr ⟨⟨t,⟨le_rfl,tr.le⟩,rfl⟩,z⟩))
    have hz := f.seam _ (box_closed.mp z).2
    rw [e] at hz
    exact Prod.ext hz ((f.base _).trans (congrArg Prod.snd q.zero))
  · intro i h sm
    have d := (f.closed _).mp sm
    have ai : k i ∈ A := Chunk.mem.mpr ⟨mem_image_of_mem _ (Ico_subset_Icc_self h),d⟩
    apply f.negative (box_closed.mp d).2
    apply s.lt_left (Or.inl ai)
    rintro (bi|bi)
    · obtain ⟨⟨j,hj,eq⟩,_⟩ := Chunk.mem.mp bi
      have e := inj (b hj) (a (Ico_subset_Icc_self h)) eq
      exact h.2.not_ge (e ▸ hj.1)
    exact (abs_lt.mp (va _ ai)).2.ne (cap_mem.mp bi).1
  · intro i h sm
    have d := (f.closed _).mp sm
    have bi : k i ∈ B := Chunk.mem.mpr ⟨mem_image_of_mem _ (Ioc_subset_Icc_self h),d⟩
    apply f.positive (box_closed.mp d).2
    apply s.lt_right (Or.inl bi)
    rintro (ai|ai)
    · obtain ⟨⟨j,hj,eq⟩,_⟩ := Chunk.mem.mp ai
      have e := inj (a hj) (b (Ioc_subset_Icc_self h)) eq
      exact h.1.not_ge (e ▸ hj.2)
    exact (abs_lt.mp (vb _ bi)).1.ne' (cap_mem.mp ai).1

end Paired

end
end Tame.Stack
end

/-! ## Intrexagon.OrderedArc -/
section

/-!
# The two enclosure criteria on an unscaled arc

An approximable local position and comparisons achievable by small motions
suffice. No data about a unit window have to be specified by the user of the
criteria, and the two orders within the halves may vary with the scale.
-/
namespace Tame.Stack
open Set Metric Turn PL
noncomputable section

def EitherOrder (k : ℝ → Strip) (P Q : Set ℝ) : Prop :=
  WholeBefore k P Q ∨ WholeBefore k Q P

def ThreeOrder (k : ℝ → Strip) (L l u R : ℝ) : Prop :=
  ∃ P Q : Set ℝ, IsCompact P ∧ IsCompact Q ∧ P ∪ Q = Icc L l ∪ Icc u R ∧ Disjoint P Q ∧
    WholeBefore k P (Icc l u) ∧ WholeBefore k (Icc l u) Q ∧ WholeBefore k P Q

structure FourOrder (k : ℝ → Strip) (L l t u R : ℝ) : Prop where
  halves : WholeBefore k (Icc L t) (Icc t R)
  left : EitherOrder k (Icc L l) (Icc l t)
  right : EitherOrder k (Icc t u) (Icc u R)

def CutOrder (k : ℝ → Strip) (L l t u R : ℝ) : Prop :=
  ThreeOrder k L l u R ∨ FourOrder k L l t u R

/-- In particular it suffices to compare the middle interval
against the union of both exteriors, on the whole fiber. -/
theorem EitherOrder.three {k : ℝ → Strip} {L l u R : ℝ}
    (h : EitherOrder k (Icc l u) (Icc L l ∪ Icc u R)) : ThreeOrder k L l u R := by
  have c : IsCompact (Icc L l ∪ Icc u R) := isCompact_Icc.union isCompact_Icc
  rcases h with h|h
  · exact ⟨∅,_,isCompact_empty,c,empty_union _,by simp,
      fun _ a => a.elim,h,fun _ a => a.elim⟩
  exact ⟨_,∅,c,isCompact_empty,union_empty _,by simp,
    h,fun _ _ _ a => a.elim,fun _ _ _ a => a.elim⟩

def CanOrder (k : ℝ → Strip) (L t R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ l ∈ Ioo (t-δ) t, ∃ u ∈ Ioo t (t+δ),
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧ CutOrder (M ∘ k) L l t u R

variable {G : Space ≃ₜ Strip} {K : Knot} {L l t u R : ℝ}
  {k : ℝ → Strip} {s r : ℝ} {F : Strip ≃ₜ Strip}

theorem ThreeOrder.scale (h : ThreeOrder k L l u R)
    (box : ScaleBox F (k t) s r) :
    ∃ P Q, Division (F ∘ k) L l u R P Q := by
  obtain ⟨P,Q,cp,cq,cover,gap,x,y,z⟩ := h
  exact ⟨P,Q,cp,cq,cover,gap,box.before x,box.before y,box.before z⟩

theorem FourOrder.scale (h : FourOrder k L l t u R)
    (box : ScaleBox F (k t) s r) (lt : l < t) (tu : t < u) :
    Paired (F ∘ k) L l t u R :=
  ⟨lt,tu,box.zero,box.before h.halves,h.left.imp box.before box.before,
    h.right.imp box.before box.before⟩

theorem Paired.enclosure (q : Paired k L l t u R) (w : Window k L l u R)
    (c : Continuous k) (inj : InjOn k (Icc L R)) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧
      Encloses (Chunk k (Icc L l)) (Chunk k (Icc l u)) (Chunk k (Icc u R)) H := by
  obtain ⟨H,r,h,four⟩ := q.level w c inj
  obtain ⟨J,j,e⟩ := four.enclosure (h.window w) (H.continuous.comp c)
  have mem (p : Strip) (P : Set ℝ) : H p ∈ Chunk (H ∘ k) P ↔ p ∈ Chunk k P := by
    rw [Chunk.mem,Chunk.mem,h.closed]
    simp only [mem_image,Function.comp_apply,H.injective.eq_iff]
  refine ⟨H.trans J,h.toRising.made.trans j,?_,?_,?_,?_,?_⟩
  · exact fun p v => (h.closed _).mp (e.size _ v)
  · exact fun p v => e.closed _ ((mem p _).mpr v)
  · intro p hp miss
    apply e.open_mid _ ((mem p _).mpr hp)
    rw [mem_union,mem,mem]
    exact miss
  · intro p hp miss
    apply e.outside
    · exact Or.imp (mem p _).mpr (mem p _).mpr hp
    exact mt (mem p _).mp miss
  · intro p hp
    apply e.boundary
    exact Or.imp (mem p _).mpr (mem p _).mpr hp

theorem LocalArc.box (a : LocalArc G K L t R)
    (ordered : CanOrder (trace G K) L t R) : View.BoxAt K t := by
  intro ε p
  obtain ⟨s,r,δ,pos,ok⟩ := a.cylinder p
  obtain ⟨l,hl,u,hu,M,m,sm,cuts⟩ := ordered δ pos
  obtain ⟨F,box,near,w⟩ := ok l hl u hu M sm
  let J := (G.trans M).trans F
  have appr : Made J := (a.chart.trans m).trans box.appr
  have win : Window (trace J K) L l u R := w
  have enc : ∃ H : Strip ≃ₜ Strip, Made H ∧
      (∀ y, ‖H (J y)‖ ≤ 1 → ‖J y‖ ≤ 1) ∧
      ∀ i ∈ Ico l (l+1),
        (‖H (J (K.curve i))‖ < 1 ↔ l < i ∧ i < u) ∧
        (‖H (J (K.curve i))‖ ≤ 1 ↔ i ≤ u) := by
    rcases cuts with d|d
    · obtain ⟨P,Q,v⟩ := d.scale (t := t) box
      have div : Division (trace J K) L l u R P Q := v
      exact div.cube_passages win
    have f : Paired (trace J K) L l t u R := d.scale box hl.2 hu.1
    exact win.cube_passages rfl (f.enclosure win (trace_cont J K) (trace_inj J K win.len))
  obtain ⟨H,h,size,hit⟩ := enc
  exact ⟨J.trans H,l,u,appr.trans h,hl.2,hu.1,by linarith [win.la,win.len,win.br],
    fun y hy => near y (size y hy),hit⟩

end
end Tame.Stack
end

/-! ## Intrexagon.StraightBox -/
section

/-!
# Small boxes at an arc straightened in approximable coordinates

The complementary period is handled explicitly. The support of the
straightening is unrestricted, and the arc can have any parametrization.
-/
namespace Tame.View
open Set Turn Metric Filter Topology Ray
noncomputable section
variable {K : Knot} {t : ℝ} {G : Space ≃ₜ Strip}

private theorem radius_exclusion (zero : G (K.curve t) = 0)
    {d : ℝ} (pos : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ ∀ u ∈ Icc (t+d) (t+1-d), s < ‖G (K.curve u)‖ := by
  let f := fun u => ‖G (K.curve u)‖
  have cf : Continuous f := (G.continuous.comp K.continuous).norm
  by_cases ne : (Icc (t+d) (t+1-d)).Nonempty
  · obtain ⟨x,hx,w⟩ := isCompact_Icc.exists_isMinOn ne cf.continuousOn
    have e : 0 < f x := by
      apply norm_pos_iff.mpr
      intro z
      exact knot_distinct K (show t < x by linarith [hx.1]) (by linarith [hx.2])
        (G.injective (zero.trans z.symm))
    exact ⟨f x/2,half_pos e,fun y hy => (half_lt_self e).trans_le (w hy)⟩
  exact ⟨1,zero_lt_one,fun u h => False.elim (ne ⟨u,h⟩)⟩

private theorem small_norm (zero : G (K.curve t) = 0) {ε : ℝ} (pos : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ y, ‖G y‖ < s → dist y (K.curve t) < ε := by
  obtain ⟨s,ps,f⟩ := Metric.continuousAt_iff.mp (G.symm.continuous.continuousAt (x := 0)) ε pos
  refine ⟨s,ps,fun y h => ?_⟩
  have e : G.symm 0 = K.curve t := G.symm_apply_eq.mpr zero.symm
  simpa only [e,G.symm_apply_apply] using f (show dist (G y) 0 < s by rwa [dist_zero_right])

private theorem scale_chart (G : Space ≃ₜ Strip) (h : PL.Made G) {r : ℝ} (p : 0 < r) :
    ∃ H : Space ≃ₜ Strip, PL.Made H ∧ ∀ y,
      (‖H y‖ < 1 ↔ ‖G y‖ < r) ∧ (‖H y‖ ≤ 1 ↔ ‖G y‖ ≤ r) := by
  let A := (LinearEquiv.smulOfNeZero ℝ Strip r⁻¹ (inv_ne_zero p.ne')).toContinuousLinearEquiv
  refine ⟨G.trans A.toHomeomorph,h.trans (PL.linear A).made,fun y => ?_⟩
  change (‖r⁻¹ • G y‖ < 1 ↔ _) ∧ (‖r⁻¹ • G y‖ ≤ 1 ↔ _)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_lt_iff₀ p,
    inv_mul_le_iff₀ p,mul_one]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem box_of_straight (g : PL.Made G)
    (straight : ∀ᶠ u in 𝓝 t, G (K.curve u) = (u-t,0)) : BoxAt K t := by
  intro ε pos
  have zero : G (K.curve t) = 0 := by rw [straight.self_of_nhds,sub_self]; rfl
  obtain ⟨d,pd,j⟩ := Metric.eventually_nhds_iff_ball.mp straight
  obtain ⟨s,ps,far⟩ := radius_exclusion zero pd
  obtain ⟨v,pv,near⟩ := small_norm zero pos
  obtain ⟨r,pr,small⟩ := exists_between (show 0 < min (min d s) (min v (1/2)) from
    lt_min (lt_min pd ps) (lt_min pv (by norm_num)))
  obtain ⟨⟨rd,rs⟩,rv,rh⟩ := (show (r < d ∧ r < s) ∧ r < v ∧ r < 1/2 from by
    simpa only [lt_min_iff] using small)
  have exact_height (u : ℝ) (hu : |u-t| < d) : ‖G (K.curve u)‖ = |u-t| := by
    rw [j u (by rwa [mem_ball,Real.dist_eq])]
    change max ‖u-t‖ ‖(0:Z)‖ = _
    rw [norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
  obtain ⟨H,h,w⟩ := scale_chart G g pr
  refine ⟨H,t-r,t+r,h,sub_lt_self _ pr,lt_add_of_pos_right _ pr,by linarith,
    fun y m => near y (((w y).2.mp m).trans_lt rv),?_⟩
  rintro u ⟨lo,hi⟩
  rw [(w _).1,(w _).2]
  by_cases e : u < t+d
  · rw [exact_height u (abs_lt.mpr ⟨by linarith,by linarith⟩),abs_lt,abs_le]
    constructor
    · constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    constructor
    · rintro ⟨a,b⟩
      linarith
    intro a
    constructor <;> linarith
  have outside : r < ‖G (K.curve u)‖ := by
    rcases le_or_gt u (t+1-d) with a|a
    · exact rs.trans (far _ ⟨not_lt.mp e,a⟩)
    rw [← K.periodic.sub_eq u,exact_height _ (abs_lt.mpr ⟨by linarith,by linarith⟩)]
    exact lt_abs.mpr (Or.inr (by linarith))
  have high : t+r < u := by linarith
  simp [outside.not_ge,outside.not_gt,high.not_gt,high.not_ge]

end
end Tame.View
end

/-! ## Intrexagon.Plane -/
section

/-! Directed chords near a split mark. -/

namespace Tame.PlaneSplit
open Filter Topology Set Sight
noncomputable section

/-- Arbitrarily close directed chords, with both parameters close to o. -/
def Directed (K : Knot) (o : ℝ) (n : Space) : Prop :=
  ∃ᶠ z : ℝ × ℝ in 𝓝 (o,o), z.1 < z.2 ∧
    ∃ δ : ℝ, 0 < δ ∧ K.curve z.2 - K.curve z.1 = δ • n

end
end Tame.PlaneSplit
end

/-! ## Intrexagon.ArcBox -/
section

/-!
# An ordered projection on one closed arc suffices

Use the actual parameter as new height, then undo the horizontal
trace by a translation depending on that height. No local smoothness of
the parametrization is used.
-/
namespace Tame.View
open Turn Set Filter Topology PL PlaneSplit Ray
noncomputable section
variable {K : Knot} {t : ℝ} {G : Space ≃ₜ Strip} {n : Space}

theorem box_of_ordered (g : Made G) {V : Set ℝ} (near : V ∈ 𝓝 t)
    (ordered : ∀ x ∈ V, ∀ y ∈ V, x < y → (G (K.curve x)).2 = (G (K.curve y)).2 →
      (G (K.curve x)).1 < (G (K.curve y)).1) : BoxAt K t := by
  obtain ⟨a,b,_,ne,sub⟩ := exists_Icc_mem_subset_of_mem_nhds near
  let J := Icc a b
  let k (i : J) := G (K.curve i)
  let f (i : J) := (k i).2
  let z (i : J) := (k i).1
  let h (i : J) := i.val-t
  have ck : Continuous k := G.continuous.comp (K.continuous.comp continuous_subtype_val)
  have ord (x y : J) (e : f x = f y) : z x ≤ z y ↔ h x ≤ h y := by
    unfold h
    rw [sub_le_sub_iff_right]
    rcases lt_trichotomy x.val y.val with lt|eq|gt
    · exact iff_of_true (ordered x (sub x.property) y (sub y.property) lt e).le lt.le
    · obtain rfl := Subtype.ext eq
      simp
    exact iff_of_false (ordered y (sub y.property) x (sub x.property) gt e.symm).not_ge gt.not_ge
  have : Nonempty J := ⟨⟨t,mem_of_mem_nhds ne⟩⟩
  have d : Vertical.Data f z h :=
    ⟨ck.snd,ck.fst,continuous_subtype_val.sub continuous_const,ord⟩
  obtain ⟨F,u,_,e⟩ := d.approximate
  let v := fun s : ℝ => -(G (K.curve (s+t))).2
  have cv : Continuous v :=
    (G.continuous.comp (K.continuous.comp (continuous_id.add continuous_const))).snd.neg
  obtain ⟨R,r,rule⟩ := Stack.translate v cv
  refine box_of_straight ((g.trans u).trans r) ?_
  filter_upwards [ne] with s hs
  let i : J := ⟨s,hs⟩
  change R (F (z i,f i)) = _
  rw [e,rule]
  simp [v,f,k,h,i]

theorem box_of_omitted (nz : n ≠ 0) (miss : ¬ Directed K t n) : BoxAt K t := by
  obtain ⟨A,up,_⟩ := align (neg_ne_zero.mpr nz)
  have empty : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), ¬ (z.1 < z.2 ∧
      ∃ δ : ℝ, 0 < δ ∧ K.curve z.2-K.curve z.1 = δ • n) := not_frequently.mp miss
  obtain ⟨U,hU,W,hW,absent⟩ := mem_nhds_prod_iff.mp empty
  let V := (U ∩ W) ∩ Icc (t-1/4) (t+1/4)
  have nv : V ∈ 𝓝 t := inter_mem (inter_mem hU hW) (Icc_mem_nhds (by linarith) (by linarith))
  refine box_of_ordered (PL.linear A.symm).made nv ?_
  rintro a ⟨⟨au,_⟩,al,_⟩ b ⟨⟨_,bw⟩,_,br⟩ lt eq
  let x := A.symm (K.curve a)
  let y := A.symm (K.curve b)
  change x.2 = y.2 at eq
  change x.1 < y.1
  by_contra! le
  have diff : K.curve b-K.curve a = (x.1-y.1) • n := by
    have same : x - y = (x.1-y.1) • north := by
      apply Prod.ext
      · change x.1-y.1 = (x.1-y.1) * 1
        rw [mul_one]
      change x.2-y.2 = (x.1-y.1) • (0:Z)
      rw [eq,sub_self,smul_zero]
    have p := congrArg A same
    simp only [map_sub,map_smul,x,y,up,A.apply_symm_apply,smul_neg] at p
    exact neg_injective (by rw [neg_sub,p])
  rcases le.eq_or_lt with e|e
  · rw [e,sub_self,zero_smul] at diff
    exact knot_distinct K lt (by linarith) (sub_eq_zero.mp diff).symm
  exact absent (a := (a,b)) ⟨au,bw⟩ ⟨lt,_,sub_pos.mpr e,diff⟩

theorem directed_of_no_box (bad : ¬ BoxAt K t) (nz : n ≠ 0) : Directed K t n :=
  by_contra fun miss => bad (box_of_omitted nz miss)

theorem box_of_planar {L : Form} (nz : L ≠ 0) (h : ∀ᶠ u in 𝓝 t, height K t L u = 0) :
    BoxAt K t := by
  obtain ⟨n,hn⟩ : ∃ n, L n ≠ 0 := by
    by_contra! all
    exact nz (ContinuousLinearMap.ext all)
  by_contra bad
  have dir := directed_of_no_box bad (show n ≠ 0 by rintro rfl; exact hn (map_zero _))
  have q : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), height K t L z.1 = 0 ∧ height K t L z.2 = 0 :=
    h.prod_nhds h
  obtain ⟨⟨x,y⟩,⟨_,d,p,e⟩,a,b⟩ := (dir.and_eventually q).exists
  have e' := congrArg L e
  simp only [height,ray,map_sub,map_smul,smul_eq_mul] at a b e'
  exact (mul_ne_zero p.ne' hn) (by linarith)

end
end Tame.View
end

/-! ## Intrexagon.ViewChart -/
section

/-!
# Realizing ordinary perspective on a compact target by a global chart

Start in the frame (-L,X,Y). On the chosen compact target replace
-L by 1/L using ordered interpolation. Next multiply both remaining
coordinates by this positive new height, clamping the factor to a
positive lower bound outside the target.
-/
namespace Tame.Chord
open Filter Topology Set Placed Support Level Turn Stack
noncomputable section

def image (J : Camera) (K : Knot) (p u : ℝ) : Strip := (alt J K p u,proj J K p u)

variable {J : Camera} {K : Knot} {p a c : ℝ}

theorem frame_equiv (h : Faithful J) :
    ∃ A : Space ≃L[ℝ] Strip, ∀ v, A v = (-J.L v,J.X v,J.Y v) := by
  let M : Space →ₗ[ℝ] Strip :=
    (-J.L.toLinearMap).prod (J.X.toLinearMap.prod J.Y.toLinearMap)
  have inj : Function.Injective M := by
    intro x y e
    change (-J.L x,J.X x,J.Y x) = (-J.L y,J.X y,J.Y y) at e
    simp only [Prod.mk.injEq,neg_inj] at e
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,e.1,sub_self])
      (by rw [map_sub,e.2.1,sub_self]) (by rw [map_sub,e.2.2,sub_self]))
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp inj
  exact ⟨(LinearEquiv.ofBijective M ⟨inj,onto⟩).toContinuousLinearEquiv,fun _ => rfl⟩

theorem raw_frame (h : Faithful J) (K : Knot) (p : ℝ) :
    ∃ H : Space ≃ₜ Strip, PL.Made H ∧
      ∀ u, H (K.curve u) = (-J.L (ray K p u),J.X (ray K p u),J.Y (ray K p u)) := by
  obtain ⟨A,e⟩ := frame_equiv h
  obtain ⟨F,f⟩ := scale_box (A (K.curve p)) one_pos one_pos
  refine ⟨A.toHomeomorph.trans F,(PL.linear A).made.trans f.appr,fun u => ?_⟩
  change F (A (K.curve u)) = _
  rw [f.form,div_one,inv_one,one_smul]
  change A (K.curve u) - A (K.curve p) = _
  rw [← map_sub,e]
  rfl

theorem chart (h : Faithful J) (ac : a ≤ c)
    (live : ∀ u ∈ Icc a c, front J K p u) :
    ∃ H : Space ≃ₜ Strip, PL.Made H ∧ ∀ u ∈ Icc a c, H (K.curve u) = image J K p u := by
  obtain ⟨A,ha,form⟩ := raw_frame h K p
  let I := Icc a c
  let f (u : I) : Z := (J.X (ray K p u),J.Y (ray K p u))
  let l (u : I) := J.L (ray K p u)
  let z (u : I) := alt J K p u
  have cr : Continuous (fun u : I => ray K p u) :=
    (K.continuous.comp continuous_subtype_val).sub continuous_const
  have cf : Continuous f := (J.X.continuous.comp cr).prodMk (J.Y.continuous.comp cr)
  have cl : Continuous l := J.L.continuous.comp cr
  have pos (u : I) : 0 < l u := live u u.property
  have cz : Continuous z := cl.inv₀ (fun u => (pos u).ne')
  have : Nonempty I := ⟨⟨a,le_rfl,ac⟩⟩
  have d : Vertical.Data f (-l) z := by
    refine ⟨cf,cl.neg,cz,?_⟩
    intro i j _
    exact neg_le_neg_iff.trans (inv_le_inv₀ (pos i) (pos j)).symm
  obtain ⟨H,hh,_,on⟩ := d.approximate
  obtain ⟨i,_,low⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := I)) cz.continuousOn
  obtain ⟨F,hf,e⟩ := sections (fun v => max (z i) v) (fun _ => 0)
    (continuous_const.max continuous_id) continuous_const
    (fun v => lt_of_lt_of_le (inv_pos.mpr (pos i)) (le_max_left _ _))
  refine ⟨(A.trans H).trans F,(ha.trans hh).trans hf,?_⟩
  intro u hu
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,form]
  let s : I := ⟨u,hu⟩
  change F (H ((-l) s,f s)) = _
  rw [on,e]
  change (z s,max (z i) (z s) • f s + 0) = _
  rw [max_eq_right (low (mem_univ s)),add_zero]
  rfl

end
end Tame.Chord
end

/-! ## Intrexagon.ThinViewing -/
section

/-!
# No projected subarc is a point at a generic viewer

On a short target it suffices to separate rational marks. If their
denominators differ a projected equality forces the forbidden line
through both of them. If those denominators agree, faithfulness and
injectivity already exclude the equality.
-/
namespace Tame.Chord
open Filter Topology Set Placed Support Level Turn Stack
noncomputable section

def Split (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ a b : ℚ, (a:ℝ) < b → (b:ℝ) < (a:ℝ)+1 → front J K p a → front J K p b →
    proj J K p a ≠ proj J K p b

variable {J : Camera} {K : Knot} {p t a b L R : ℝ} {C : Set ℝ}

theorem front.horiz (h : front J K p a) :
    J.X (ray K p a) = (proj J K p a).1 * J.L (ray K p a) := by
  change _ = ((J.L (ray K p a))⁻¹ * J.X (ray K p a)) * J.L (ray K p a)
  rw [mul_comm _ (J.L _),mul_inv_cancel_left₀ (ne_of_gt h)]

theorem marks_differ (h : Faithful J) (ab : a < b) (ba : b < a+1)
    (ha : front J K p a) (hb : front J K p b) (eq : proj J K p a = proj J K p b) :
    (J.L ∘ K.curve) a ≠ (J.L ∘ K.curve) b := by
  intro e
  have dl : J.L (ray K p a) = J.L (ray K p b) := by
    rw [ray,ray,map_sub,map_sub,show J.L (K.curve a) = J.L (K.curve b) from e]
  have dx : J.X (ray K p a) = J.X (ray K p b) := by rw [ha.horiz,hb.horiz,eq,dl]
  have dy : J.Y (ray K p a) = J.Y (ray K p b) := by
    apply mul_left_cancel₀ ha.pos.ne'
    conv_rhs => rw [show alt J K p a = alt J K p b by unfold alt; rw [dl]]
    exact congrArg Prod.snd eq
  have same := h (ray K p a - ray K p b)
    (by rw [map_sub,dl,sub_self]) (by rw [map_sub,dx,sub_self]) (by rw [map_sub,dy,sub_self])
  exact Ray.knot_distinct K ab ba (by simpa [ray] using sub_eq_zero.mp same)

theorem split_generic (h : Family J K t C) : ∀ᶠ p : C in residual C, Split J K p := by
  let T : Set (Set ℝ) := Set.range (fun r : ℚ => {(r:ℝ)})
  have g := clean_generic (J.X.continuous.comp K.continuous)
    (J.L.continuous.comp K.continuous) (show T.Countable from countable_range _) h.misses
  filter_upwards [g] with p clean a b ab ba ha hb same
  let w := through J K p (proj J K p a).1
  have on1 : value (J.X ∘ K.curve) (J.L ∘ K.curve) w a = 0 := by
    rw [through_apply]
    exact sub_eq_zero.mpr ha.horiz
  have on2 : value (J.X ∘ K.curve) (J.L ∘ K.curve) w b = 0 := by
    rw [through_apply,same]
    exact sub_eq_zero.mpr hb.horiz
  have onp : value (J.X ∘ K.curve) (J.L ∘ K.curve) w p = 0 := sub_self _
  have no (i : ℝ) (z : value (J.X ∘ K.curve) (J.L ∘ K.curve) w i = 0) :
      ¬ Varies (J.X ∘ K.curve) (J.L ∘ K.curve) w {i} i := by
    intro vary
    obtain ⟨j,m,lt⟩ := vary.1.exists
    exact lt.ne (mem_singleton_iff.mp m ▸ z)
  exact (Clean.one clean (mem_range_self a) (mem_range_self b) onp
    (marks_differ h.faithful ab ba ha hb same) (mem_singleton _) (mem_singleton _)
    on1 on2).elim (no _ on1) (no _ on2)

theorem Split.thin (s : Split J K p) (short : R < L+1)
    (live : ∀ i ∈ Icc L R, front J K p i) (v : Z) :
    Thin (image J K p) (Icc L R) v := by
  intro i hi j hj ij _ _
  obtain ⟨u,iu,uj⟩ := exists_rat_btwn ij
  obtain ⟨w,uw,wj⟩ := exists_rat_btwn uj
  have ne := s u w uw (by linarith only [hi.1,hj.2,short,iu,wj])
    (live _ ⟨hi.1.trans iu.le,uj.le.trans hj.2⟩)
    (live _ ⟨hi.1.trans (iu.trans uw).le,wj.le.trans hj.2⟩)
  by_contra! all
  exact ne ((all u ⟨iu,uj⟩).trans (all w ⟨iu.trans uw,wj⟩).symm)

end
end Tame.Chord
end

/-! ## Intrexagon.OrderOnArc -/
section

/-!
# Cut orders depend only on the given arc

Transfer small motions and closed comparisons from the projective
formula to a genuine chart agreeing with that formula on the target.
-/
namespace Tame.Stack
open Filter Topology Set Turn
noncomputable section

variable {k g : ℝ → Strip} {P Q I : Set ℝ} {L l t u R : ℝ}

theorem WholeBefore.transfer (h : WholeBefore k P Q) (e : EqOn k g I)
    (p : P ⊆ I) (q : Q ⊆ I) : WholeBefore g P Q := by
  intro i hi j hj
  rw [← e (p hi),← e (q hj)]
  exact h i hi j hj

theorem EitherOrder.transfer (h : EitherOrder k P Q) (e : EqOn k g I)
    (p : P ⊆ I) (q : Q ⊆ I) : EitherOrder g P Q :=
  h.imp (fun z => z.transfer e p q) (fun z => z.transfer e q p)

theorem CutOrder.transfer (h : CutOrder k L l t u R) (e : EqOn k g (Icc L R))
    (ll : L < l) (lt : l < t) (tu : t < u) (ur : u < R) : CutOrder g L l t u R := by
  have left : Icc L l ⊆ Icc L R := Icc_subset_Icc le_rfl (lt.trans (tu.trans ur)).le
  have right : Icc u R ⊆ Icc L R := Icc_subset_Icc (ll.trans (lt.trans tu)).le le_rfl
  rcases h with ⟨P,Q,a,b,d,z,x,y,m⟩ | f
  · have outer : P ∪ Q ⊆ Icc L R := d ▸ union_subset left right
    have p : P ⊆ Icc L R := subset_union_left.trans outer
    have q : Q ⊆ Icc L R := subset_union_right.trans outer
    have c : Icc l u ⊆ Icc L R := Icc_subset_Icc ll.le ur.le
    exact Or.inl ⟨P,Q,a,b,d,z,x.transfer e p c,y.transfer e c q,m.transfer e p q⟩
  exact Or.inr ⟨f.halves.transfer e (Icc_subset_Icc le_rfl (tu.trans ur).le)
      (Icc_subset_Icc (ll.trans lt).le le_rfl),
    f.left.transfer e left (Icc_subset_Icc ll.le (tu.trans ur).le),
    f.right.transfer e (Icc_subset_Icc (ll.trans lt).le ur.le) right⟩

theorem CanOrder.transfer (h : CanOrder k L t R) (e : EqOn k g (Icc L R))
    (lt : L < t) (tr : t < R) : CanOrder g L t R := by
  intro δ pos
  let ε := min δ (min (t-L) (R-t))
  have ep : 0 < ε := lt_min pos (lt_min (sub_pos.mpr lt) (sub_pos.mpr tr))
  have small : ε ≤ δ := min_le_left _ _
  obtain ⟨l,⟨x,y⟩,u,⟨w,z⟩,M,pl,m,q⟩ := h ε ep
  have left : ε ≤ t-L := (min_le_right _ _).trans (min_le_left _ _)
  have right : ε ≤ R-t := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨l,⟨by linarith,y⟩,u,⟨w,by linarith⟩,M,pl,fun i => (m i).trans_le small,
    q.transfer (fun _ hi => congrArg M (e hi)) (by linarith) y w (by linarith)⟩

end
end Tame.Stack

namespace Tame.Chord
open Filter Topology Set Turn Stack Placed Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ}

theorem Split.box (s : Split J K p) (h : Faithful J) (lt : L < t) (tr : t < R)
    (short : R < L+1) (live : ∀ i ∈ Icc L R, front J K p i)
    (cuts : CanOrder (image J K p) L t R) : View.BoxAt K t := by
  obtain ⟨H,hH,e⟩ := chart h (lt.trans tr).le live
  have eq : EqOn (trace H K) (image J K p) (Icc L R) := fun _ hi => e _ hi
  have localArc : LocalArc H K L t R := by
    refine ⟨hH,lt,tr,short,?_⟩
    intro i hi j hj ij a b
    rw [eq hi] at a
    rw [eq hj] at b
    obtain ⟨w,hw,n⟩ := s.thin short live _ i hi j hj ij a b
    refine ⟨w,hw,?_⟩
    rwa [eq ⟨hi.1.trans hw.1.le,hw.2.le.trans hj.2⟩]
  exact localArc.box (cuts.transfer eq.symm lt tr)

end
end Tame.Chord
end

/-! ## Intrexagon.StraddleLimit -/
section

/-!
# Limits of straddlers over arbitrary varying projection levels

For a missing sign, the level is eventually fixed. At full limits
the only extra requirement for activity is a nonflat gap. In mode P
off the central level, closedness of the ordinary test applies.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

variable {J : Camera} {K : Knot} {p i j k t : ℝ} {m : Mode}

theorem bond_limit (h : Faithful J) (hi : front J K p i) (hj : front J K p j)
    (ij : i < j) (ji : j < i+1)
    (a : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Bond J K p w.2 w.1) : Bond J K p j i := by
  obtain ⟨u,cu,b⟩ := exists_seq_forall_of_frequently a
  obtain ⟨_,zi,fi⟩ := hi.near tendsto_const_nhds cu.fst_nhds
  obtain ⟨_,zj,fj⟩ := hj.near tendsto_const_nhds cu.snd_nhds
  have same := tendsto_nhds_unique (fj.congr (fun n => (b n).same)) fi
  have le := le_of_tendsto_of_tendsto zj zi (Eventually.of_forall fun n => (b n).lt.le)
  refine ⟨hj,hi,same,le.lt_of_ne ?_⟩
  intro eq
  apply marks_differ h ij ji hi hj same.symm
  simp only [alt,ray,Function.comp_apply,map_sub,inv_inj,sub_left_inj] at eq ⊢
  exact eq.symm

theorem pin_level (hi : front J K p i) (hj : front J K p j)
    (miss : ¬ Full (level J K p k) j i) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), Bond J K p w.2 w.1 → ordinate J K p w.1 = k := by
  have sw : Tendsto Prod.swap (𝓝 (i,j)) (𝓝 (j,i)) := continuous_swap.tendsto _
  rcases not_and_or.mp miss with a|a
  · filter_upwards [sw.eventually (pin_up hj hi a)] with w d b
    exact (d b.same).1
  filter_upwards [sw.eventually (pin_down hj hi a)] with w d b
  exact (d b.same).1

theorem signed_limit (b : Bond J K p j i) (s : Signed m k) (e : ordinate J K p i = k)
    (gap : NonflatGap (level J K p k) i j)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p m w.1 w.2) :
    StraddleB J K p m i j := by
  apply b.act e s
  by_cases full : Full (level J K p k) j i
  · exact active_of_full full gap
  apply active_limit gap
  exact (h.and_eventually (pin_level b.high b.low full)).mono fun _ a =>
    a.1.act (a.2 a.1.bond) s

theorem ordinary_B_limit (b : Bond J K p j i) (e : ordinate J K p i ≠ 0)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p .plane w.1 w.2) :
    StraddleB J K p .plane i j := by
  obtain ⟨u,cu,q⟩ := exists_seq_forall_of_frequently h
  have cy : Tendsto (fun n => ordinate J K p (u n).1) atTop (𝓝 (ordinate J K p i)) :=
    (b.high.near tendsto_const_nhds cu.fst_nhds).2.2.snd_nhds
  apply b.ordinary e
  exact ordinary_limit cu.snd_nhds cu.fst_nhds
    ((cy.eventually (eventually_ne_nhds e)).mono fun n ne => (q n).ordinary ne)

theorem straddle_limit (f : Faithful J) (hi : front J K p i) (hj : front J K p j)
    (ij : i < j) (ji : j < i+1)
    (gap : Signed m (ordinate J K p i) → NonflatGap (level J K p (ordinate J K p i)) i j)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p m w.1 w.2) :
    StraddleB J K p m i j := by
  have b := bond_limit f hi hj ij ji (h.mono fun _ z => z.bond)
  by_cases s : Signed m (ordinate J K p i)
  · exact signed_limit b s rfl (gap s) h
  have ne : ordinate J K p i ≠ 0 := fun z => s (Or.inl z)
  cases m with
  | straight => exact (s (Or.inr rfl)).elim
  | plane => exact ordinary_B_limit b ne h

theorem Chosen.not_flat (h : Chosen J K p t) (fail : ¬ View.BoxAt K t) :
    ¬ Flat (signal J K p) t := by
  obtain ⟨A,e⟩ := frame_equiv h.faithful
  obtain ⟨x,hx⟩ := A.surjective (0,0,1)
  have nz : J.Y ≠ 0 := by
    intro n
    simp [e,n] at hx
  rw [signal_eq h.mark]
  exact fun v => fail (View.box_of_planar nz v)

theorem Chosen.cross_gap (h : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (it : i < t) (tj : t < j) (k : ℝ) : NonflatGap (level J K p k) i j := by
  by_cases z : k = 0
  · subst k
    rw [level_zero]
    by_contra none
    apply h.not_flat fail
    filter_upwards [Ioo_mem_nhds it tj] with u hu
    exact by_contra fun nz => none ⟨u,hu,nz⟩
  refine ⟨t,⟨it,tj⟩,?_⟩
  intro zero
  apply z
  have e := (on_front h.mark).level_iff.mp zero
  rw [on_proj h.mark] at e
  exact e.symm

theorem Chosen.limit_B (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (hi : Chord.front J K p i) (hj : Chord.front J K p j)
    (it : i < t) (tj : t < j) (ji : j < i+1)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), StraddleB J K p m w.1 w.2) :
    StraddleB J K p m i j :=
  straddle_limit v.faithful hi hj (it.trans tj) ji (fun _ => v.cross_gap fail it tj _) h

end
end Tame.Level
end

/-! ## Intrexagon.BackBoxes -/
section

/-!
# Reversal preserves the local box condition

The parameter reversal is -1-u on the target and -p at the viewer.
At the half-open seam the exterior point uses the next period.
-/
namespace Tame.View
open Filter Topology Set Placed Support Level
noncomputable section

variable {K : Knot} {t : ℝ}

theorem reverse_curve (K : Knot) (u : ℝ) : K.back.curve u = K.curve (backwards u) := by
  rw [← K.periodic (backwards u),back_add_one]
  rfl

theorem BoxAt.back (b : BoxAt K t) : BoxAt K.back (backwards t) := by
  intro ε pos
  obtain ⟨H,a,c,ap,l,r,k,size,hit⟩ := b ε pos
  refine ⟨H,backwards c,backwards a,ap,back_order r,back_order l,back_span.mpr k,?_,?_⟩
  · rw [back_point]; exact size
  rintro u ⟨cu,uc⟩
  rw [reverse_curve]
  have y : backwards u ≤ c := sub_le_comm.mp cu
  have e : backwards c < u ↔ backwards u < c := sub_lt_comm
  have d : u < backwards a ↔ a < backwards u := lt_sub_comm
  have q : u ≤ backwards a ↔ a ≤ backwards u := le_sub_comm
  rw [e,d,q]
  by_cases au : a ≤ backwards u
  · obtain ⟨o,s⟩ := hit _ ⟨au,y.trans_lt k⟩
    rw [o,s]
    exact ⟨and_comm,iff_of_true y au⟩
  have z : c < backwards u+1 := by rwa [back_add_one,← neg_lt_neg_iff,neg_neg,← back_add_one]
  obtain ⟨o,s⟩ := hit _ ⟨(l.trans r).le.trans z.le,add_lt_add_left (lt_of_not_ge au) 1⟩
  rw [← K.periodic (backwards u),o,s]
  simp [z.not_ge,z.asymm,au,not_lt.mpr (le_of_not_ge au)]

theorem box_back_iff : BoxAt K.back (backwards t) ↔ BoxAt K t := by
  refine ⟨fun h => ?_,BoxAt.back⟩
  simpa only [back_twice,back_back] using h.back

end
end Tame.View

namespace Tame.Level
open Filter Topology Set Placed Support Chord
noncomputable section
variable {J : Camera} {K : Knot} {p i j t : ℝ} {m : Mode}

def reversePair (w : ℝ × ℝ) := (backwards w.2,backwards w.1)

theorem reverse_continuous : Continuous reversePair :=
  (continuous_const.sub continuous_snd).prodMk (continuous_const.sub continuous_fst)

theorem reverse_near : Tendsto reversePair (𝓝 (i,j)) (𝓝 (backwards j,backwards i)) :=
  reverse_continuous.tendsto _

end
end Tame.Level
end

/-! ## Intrexagon.EndActivity -/
section

/-!
# What if a limiting straddler closes up at the center?

The other endpoint must be a lower full mate. No distinct-block
assumption is imposed on the limit. In a one-sided limit each initial
sign of the approximating straddlers is admitted at the center,
because it is not flat and lies strictly between their endpoints.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord
noncomputable section

variable {J : Camera} {K : Knot} {p i j t : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem gap_at (nf : ¬ Flat g t) (it : i < t) (tj : t < j) : NonflatGap g i j := by
  by_contra none
  apply nf
  filter_upwards [Ioo_mem_nhds it tj] with u hu
  exact by_contra fun nz => none ⟨u,hu,nz⟩

theorem initial_at (nf : ¬ Flat g t)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,j), w.1 < t ∧ t < w.2 ∧ Initial g w.1 w.2) :
    Plus g t := by
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨l,r,⟨lt,tr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨⟨a,b⟩,⟨at',tb,init⟩,la⟩ := (h.and_eventually
    ((continuous_fst.tendsto (t,j)).eventually (lt_mem_nhds lt))).exists
  have d := lt_min tr tb
  obtain ⟨u,⟨au,um⟩,pos⟩ := init.2 (min r b) ⟨at'.trans d,min_le_right _ _⟩ (gap_at nf at' d)
  exact ⟨u,sub ⟨la.trans au,um.trans_le (min_le_left _ _)⟩,pos⟩

theorem active_at (nf : ¬ Flat g t)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,j), w.1 < t ∧ t < w.2 ∧ Active g w.1 w.2) :
    Full g j t := by
  simp only [Active,and_or_left,frequently_or_distrib] at h
  rcases h with a|a
  · have pos := initial_at nf (a.mono fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩)
    exact ⟨far_closed (a.mono fun _ z => z.2.2.2),Or.inr ((minus_neg _ _).mpr pos)⟩
  have neg := initial_at (g := -g) (fun e => nf (by simpa using e.neg))
    (a.mono fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩)
  exact ⟨Or.inr ((plus_neg _ _).mp neg),far_closed (a.mono fun _ z => z.2.2.2)⟩

theorem Chosen.end_B (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (hj : Chord.front J K p j) (tj : t < j) (jt : j < t+1)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (t,j), w.1 < t ∧ t < w.2 ∧ StraddleB J K p m w.1 w.2) :
    FullLower J K p t (planeSites J K p t).1 (planeSites J K p t).2 j := by
  have b := bond_limit v.faithful (on_front v.mark) hj tj jt (h.mono fun _ z => z.2.2.bond)
  have e : (proj J K p j).2 = 0 := by rw [b.same,on_proj v.mark]
  have y := hj.mark e
  rw [layer_zero,b.same,on_proj v.mark] at y
  refine ⟨⟨alt J K p j,by rw [← on_alt v.mark]; exact b.lt,y⟩,?_⟩
  by_contra bad
  have miss : ¬ Full (level J K p 0) j t := by rwa [level_zero]
  apply bad
  apply active_at (v.not_flat fail)
  apply (h.and_eventually (pin_level b.high b.low miss)).mono
  rintro w ⟨⟨a,c,u⟩,l⟩
  exact ⟨a,c,by rw [← level_zero]; exact u.act (l u.bond) (Or.inl rfl)⟩

def Hard (J : Camera) (K : Knot) (p t i : ℝ) :=
  FullLower J K p t (planeSites J K p t).1 (planeSites J K p t).2 i

theorem Hard.back (a : Hard J K p t i) (v : Chosen J K p t) :
    Hard J K.back (-p) (backwards t) (backwards i) := by
  unfold Hard
  rw [site_eq (back_on v.mark)]
  exact FullLower.back a

end
end Tame.Level
end

end
