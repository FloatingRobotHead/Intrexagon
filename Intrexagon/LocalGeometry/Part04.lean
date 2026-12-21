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
public import Intrexagon.LocalGeometry.Part03

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.RecurrentCuts -/
section

/-!
# Terminal pairs arbitrarily close on a lower half

The right endpoint of an expanded pair remains late by the block
order. Only a backward terminal pair needs a bound on its first
endpoint. For this the absence of higher mates suffices.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Recurrent (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (t : ℝ) :=
  ∀ u < t, ∃ i ∈ Ioo u t, ∃ j ∈ Ioo i t, BPair J K p m i j ∨ FPair J K p m i j

def OpenUpper (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ᶠ l in 𝓝[<] t, l ∈ Ioo L t ∧ ∃ d ∈ Ioo l t, TerminalB J K p m (Ico L t) l d

def DepthChoice (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  LevelChoices J K p m ∧ LevelChoices J K.back (-p) m

variable {J : Camera} {K : Knot} {p L t R i j a : ℝ} {m : Mode}

theorem DepthChoice.back (h : DepthChoice J K p m) : DepthChoice J K.back (-p) m :=
  ⟨h.2,by rw [back_twice,neg_neg]; exact h.1⟩

theorem PairsLeft.deep (h : PairsLeft (StraddleB J K p m) t) : Recurrent J K p m t := by
  intro u ut
  obtain ⟨i,mi,j,mj,b⟩ := h u ut
  exact ⟨i,mi,j,mj,Or.inl ⟨mj.1,b⟩⟩

theorem PairsRight.deep (h : PairsRight (StraddleB J K p m) t) :
    Recurrent J K.back (-p) m (backwards t) := by
  intro u ut
  have tu : t < backwards u := lt_sub_comm.mp ut
  obtain ⟨j,⟨tj,ju⟩,i,⟨ti,ij⟩,b⟩ := h _ tu
  have uj : u < backwards j := lt_sub_comm.mp ju
  have d : BPair J K p m i j := ⟨ij,b⟩
  exact ⟨_,⟨uj,sub_lt_sub_left tj _⟩,_,⟨sub_lt_sub_left ij _,sub_lt_sub_left ti _⟩,Or.inr d.reverse⟩

theorem Recurrent.expand (h : Recurrent J K p m t) (r : Target J K p L t R)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (reg : RegularLevels J K p (𝓝[<] t)) {u : ℝ} (ut : u < t) :
    ∃ i ∈ Ico L t, ∃ j ∈ Ioo (max L u) t,
      TerminalB J K p m (Ico L t) i j ∨ TerminalF J K p m (Ico L t) i j := by
  obtain ⟨b,⟨mb,bt⟩,late⟩ := reg.shorten (max_lt r.lt ut) m
  obtain ⟨x,⟨bx,xt⟩,y,⟨xy,yt⟩,w⟩ := h _ bt
  have lx := (le_max_left L u).trans (mb.trans bx).le
  obtain ⟨i,mi,j,mj,e,z⟩ := terminate (fun s => s.impossible r v.faithful dc.1 dc.2 no)
    (show Ico L t ⊆ Icc L R from Ico_subset_Icc_self.trans (Icc_subset_Icc_right r.tr.le))
    ⟨lx,xt⟩ ⟨lx.trans xy.le,yt⟩ w
  exact ⟨i,mi,j,⟨late _ ⟨bx.trans xy,yt⟩ _ e.2,mj.2⟩,z⟩

theorem Recurrent.cuts (h : Recurrent J K p m t) (r : Target J K p L t R)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (reg : RegularLevels J K p (𝓝[<] t)) (low : NoHigher J K p L t) :
    OpenUpper J K p m L t ∨ LowerCuts J K p m L t := by
  unfold OpenUpper LowerCuts
  rw [← frequently_or_distrib]
  apply frequently_iff.mpr
  intro S hS
  obtain ⟨a,at',w⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hS
  have mt := max_lt r.lt (show a < t from at')
  obtain ⟨u,ut,avoid⟩ := low.exterior r v mt
  obtain ⟨i,mi,j,⟨mj,jt⟩,b|f⟩ := h.expand r v dc no reg (max_lt mt ut)
  · have uj := (le_max_right _ _).trans_lt mj
    have k := (max_lt_iff.mp uj).2
    have q : max L a < i := not_le.mp (fun e => avoid j ⟨k,jt.le⟩ i ⟨mi.1,e⟩ b.active.bond)
    obtain ⟨li,ai⟩ := max_lt_iff.mp q
    exact ⟨i,w ⟨ai,mi.2⟩,Or.inl ⟨⟨li,mi.2⟩,j,⟨b.lt,jt⟩,b⟩⟩
  have q := (max_lt_iff.mp (max_lt_iff.mp mj).2).1
  obtain ⟨lj,aj⟩ := max_lt_iff.mp q
  exact ⟨j,w ⟨aj,jt⟩,Or.inr ⟨⟨lj,jt⟩,i,⟨mi.1,f.pair.lt⟩,f.close low⟩⟩

end
end Tame.Level
end

/-! ## Intrexagon.UpperHalf -/
section

/-!
# Active upper cuts and the missing end comparison

A regular half cannot have a terminal block extending to the center.
This rules out the extra replacement for a guard ending there.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def EndFree (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∀ i ∈ Ico L t, ¬ StraddleF J K p m i t

def UpperCuts (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ᶠ l in 𝓝[<] t, l ∈ Ioo L t ∧ ∃ d ∈ Ioc l t, TerminalB J K p m (Icc L t) l d

def SharedLeft (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ioo L t, Shares (signal J K p) t i

variable {J : Camera} {K : Knot} {p L t R i j l d : ℝ} {m : Mode}

theorem OrderedSides.endFree_right (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) : EndFree J K.back (-p) m (backwards R) (backwards t) := by
  intro i m u
  have j := reverse_ico m
  unfold StraddleF at u
  rw [back_twice,neg_neg,back_back] at u
  exact (h.exclude_right v j.1).self_of_nhds ⟨le_rfl,h.tr.le⟩ _ ⟨le_rfl,j.2⟩ u

theorem OrderedSides.shared_right (h : OrderedSides J K p m L t R) :
    SharedLeft J K.back (-p) (backwards R) (backwards t) := by
  intro i m
  have j := reverse_ico (Ioo_subset_Ico_self m)
  simpa only [back_back] using (h.share _ ⟨h.lt.le.trans j.1.le,j.2⟩).back

theorem TerminalB.close (s : TerminalB J K p m (Ico L t) l d) (h : EndFree J K p m L t) :
    TerminalB J K p m (Icc L t) l d := by
  refine ⟨s.toBPair,?_⟩
  intro i mi j mj z
  have it := z.lt.trans_le mj.2
  rcases mj.2.eq_or_lt with rfl|jt
  · exact (h _ ⟨mi.1,it⟩ z.active).elim
  exact s.stop _ ⟨mi.1,it⟩ _ ⟨mj.1,jt⟩ z

theorem OpenUpper.close (h : OpenUpper J K p m L t) (e : EndFree J K p m L t) :
    UpperCuts J K p m L t := by
  unfold OpenUpper at h
  apply h.mono
  rintro l ⟨ml,d,md,s⟩
  exact ⟨ml,d,⟨md.1,md.2.le⟩,s.close e⟩

theorem RegularLevels.end_block (g : RegularLevels J K p (𝓝[<] t)) (it : i < t)
    (m : Mode) : ¬ Earlier J K p m t i := by
  intro e
  obtain ⟨x,h,n⟩ := variable_interval g it (ordinate J K p t)
  exact n ((BlockLE.const e it).2 _ (Ioo_subset_Icc_self h))

theorem EndFree.terminal (h : EndFree J K p m L t) (reg : RegularLevels J K p (𝓝[<] t))
    (b : BPair J K p m l t) : TerminalB J K p m (Icc L t) l t := by
  refine ⟨b,?_⟩
  intro i mi j mj f w
  rcases mj.2.eq_or_lt with rfl|jt
  · exact h i ⟨mi.1,f.lt⟩ f.active
  exact reg.end_block jt m w.more

theorem SharedLeft.upper (h : SharedLeft J K p L t) (v : Chosen J K p t)
    (reg : RegularLevels J K p (𝓝[<] t)) (ml : l ∈ Ioo L t)
    (y : Higher J K p (planeSites J K p t).1 (planeSites J K p t).2 l) (m : Mode) :
    BPair J K p m l t := by
  obtain ⟨z,k,w⟩ := y
  exact ⟨ml.2,Or.inl ⟨_,_,_,w,v.mark,k,
    share_active (fun _ u => h _ ⟨ml.1.trans u.1,u.2⟩) (reg.gap_left ml.2)⟩⟩

theorem EndFree.cuts (e : EndFree J K p m L t) (v : Chosen J K p t)
    (reg : RegularLevels J K p (𝓝[<] t)) (lt : L < t) (h : SharedLeft J K p L t)
    (y : UpperFrom J K p t (𝓝[<] t)) : UpperCuts J K p m L t := by
  unfold UpperFrom at y
  apply (y.and_eventually (show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo L t from Ioo_mem_nhdsLT lt)).mono
  rintro l ⟨u,ml⟩
  exact ⟨ml,t,⟨ml.2,le_rfl⟩,e.terminal reg (h.upper v reg ml u m)⟩

end
end Tame.Level
end

/-! ## Intrexagon.FreeSelection -/
section

/-!
# An ordinary cut can avoid all weak contact projections

This uses nonconstancy of the ordinate in the choice interval. It
needs no bound on the cardinality of the fiber of any point.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p L t R a b : ℝ}

def Skips (J : Camera) (K : Knot) (p i : ℝ) :=
  Graph.SparsePlane J K p → proj J K p i ∉ Graph.weak J K p (Graph.ordinary J K p)

theorem Target.skip (s : Target J K p L t R) (la : L ≤ a) (br : b ≤ R)
    (non : ∃ i ∈ Ioo a b, ordinate J K p i ∉ extrema (ordinate J K p)) :
    ∃ i ∈ Ioo a b, ordinate J K p i ≠ 0 ∧ Skips J K p i := by
  obtain ⟨i,m,n⟩ := varies non 0
  by_cases thin : Graph.SparsePlane J K p
  · by_contra! bad
    let B : Set Pt := {v | v.2 = 0}
    have c : IsClosed B := isClosed_eq continuous_snd continuous_const
    let Y := proj J K p '' Ioo a b
    have inc : Ioo a b ⊆ Icc L R := Ioo_subset_Icc_self.trans (Icc_subset_Icc la br)
    have conn : IsPreconnected Y := isPreconnected_Ioo.image _ (s.cont_proj.mono inc)
    have sub : Y ⊆ B ∪ Graph.weak J K p (Graph.ordinary J K p) := by
      rintro _ ⟨x,h,rfl⟩
      by_cases z : ordinate J K p x = 0
      · exact Or.inl z
      exact Or.inr (by_contra fun q => bad x h z (fun _ => q))
    have one := Graph.Thin.isolated thin c conn sub (mem_image_of_mem _ m) n
    obtain ⟨x,h,k⟩ := varies non (ordinate J K p i)
    exact k (congrArg Prod.snd (one (mem_image_of_mem _ h) (mem_image_of_mem _ m)))
  exact ⟨i,m,n,fun h => (thin h).elim⟩

end
end Tame.Level
end

/-! ## Intrexagon.PlaneFree -/
section

/-!
# Free ordinary cuts for a plane viewer

On an ordinary fiber the test is fullness. Compactness excludes
opposing pairs with the other end outside a fixed neighborhood.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

structure OrdinaryCut (J : Camera) (K : Knot) (p a b c : ℝ) : Prop where
  ab : a < b
  bc : b < c
  away : ordinate J K p b ≠ 0
  skips : Skips J K p b
  miss : ∀ i ∈ Icc a b, ∀ j ∈ Icc b c, ¬ StraddleB J K p .plane i j

variable {J : Camera} {K : Knot} {p L t R i j a : ℝ}

theorem OrdinaryCut.weak (h : OrdinaryCut J K p L a R)
    (mi : i ∈ Icc L a) (mj : j ∈ Icc a R) (b : Bond J K p j i)
    (z : ordinate J K p i ≠ 0) : ¬ OrdinaryFull J K p j i :=
  fun f => h.miss _ mi _ mj (b.ordinary z f)

theorem OrderedSides.ordinary_left (s : OrderedSides J K p .plane L t R)
    (v : Chosen J K p t) (reg : RegularLevels J K p (𝓝[<] t))
    (no : ¬ PairsLeft (StraddleB J K p .plane) t) :
    ∃ᶠ l in 𝓝[<] t, OrdinaryCut J K p L l t := by
  have freq : ∃ᶠ l in 𝓝[<] t, ordinate J K p l ≠ 0 ∧ Skips J K p l := by
    apply (nhdsLT_basis t).frequently_iff.mpr
    intro w wt
    obtain ⟨l,ml,h⟩ := s.skip (le_max_left _ _) s.tr.le
      ((nhdsLT_basis t).frequently_iff.mp reg (max L w) (max_lt s.lt wt))
    exact ⟨l,⟨(le_max_right _ _).trans_lt ml.1,ml.2⟩,h⟩
  exact (freq.and_eventually (s.clear_left v no)).mono fun _ h =>
    ⟨h.2.1.1,h.2.1.2,h.1.1,h.1.2,h.2.2⟩

theorem OrderedSides.ordinary_right (s : OrderedSides J K p .plane L t R)
    (v : Chosen J K p t) (reg : RegularLevels J K p (𝓝[>] t))
    (no : ¬ PairsRight (StraddleB J K p .plane) t) :
    ∃ᶠ l in 𝓝[>] t, OrdinaryCut J K p t l R := by
  have freq : ∃ᶠ l in 𝓝[>] t, ordinate J K p l ≠ 0 ∧ Skips J K p l := by
    apply (nhdsGT_basis t).frequently_iff.mpr
    intro w wt
    obtain ⟨l,ml,h⟩ := s.skip s.lt.le (min_le_left _ _)
      ((nhdsGT_basis t).frequently_iff.mp reg (min R w) (lt_min s.tr wt))
    exact ⟨l,⟨ml.1,ml.2.trans_le (min_le_right _ _)⟩,h⟩
  exact (freq.and_eventually (s.clear_right v no)).mono fun _ h =>
    ⟨h.2.1.1,h.2.1.2,h.1.1,h.1.2,h.2.2⟩

end
end Tame.Level
end

/-! ## Intrexagon.HalfTypes -/
section

/-!
# Choosing the neighborhoods before separation

Each remaining lower mate on a one-sign left half is flat. The
one-sign assertion holds on a neighborhood of every mark except
the center, including the outer endpoint. The other alternative
uses a fixed early partner and a forward cut.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def NoLower (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, ¬ Bond J K p i t

def FlatLower (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, Bond J K p i t → Flat (signal J K p) i

def OneSide (g : ℝ → ℝ) (L t : ℝ) :=
  (∀ i ∈ Ico L t, ¬ Minus g i) ∨ (∀ i ∈ Ico L t, ¬ Plus g i)

def LeftType (J : Camera) (K : Knot) (p L t : ℝ) :=
  NoLower J K p L t ∨
  (FlatLower J K p L t ∧ OneSide (signal J K p) L t) ∨
  LiveLower J K p t ∨
  (MixedLeft (signal J K p) t ∧ ∃ i ∈ Ioo L t, Bond J K p i t ∧ Flat (signal J K p) i)

def RightType (J : Camera) (K : Knot) (p t R : ℝ) :=
  UpperFrom J K p t (𝓝[>] t) ∨ NoHigher J K.back (-p) (backwards R) (backwards t)

variable {J : Camera} {K : Knot} {p L t R i j l r : ℝ} {m : Mode}

/-- Add the central value to the countable set of extrema. Continuity
on the whole closed half then forces every ordinate to be zero. -/
theorem Target.extreme_interval (s : Target J K p L t R) (v : Chosen J K p t)
    {S : Set ℝ} (sub : S ⊆ Icc L R) (atT : t ∈ S) (c : IsPreconnected S)
    (h : ∀ i ∈ S, i ≠ t → ordinate J K p i ∈ extrema (ordinate J K p)) :
    FlatRange J K p S := by
  have ct : ContinuousOn (ordinate J K p) S := s.cont_proj.snd.mono sub
  have inc : ordinate J K p '' S ⊆ insert (ordinate J K p t) (extrema (ordinate J K p)) := by
    rintro _ ⟨i,m,rfl⟩
    rcases eq_or_ne i t with rfl|ne
    · exact mem_insert _ _
    exact Or.inr (h i m ne)
  have one := ((extrema_countable _).insert _).isTotallyDisconnected _ inc (c.image _ ct)
  intro i m
  rw [← level_zero]
  apply (s.live i (sub m)).level_iff.mpr
  exact (one (mem_image_of_mem _ m) (mem_image_of_mem _ atT)).trans (congrArg Prod.snd (on_proj v.mark))

theorem left_shrink {P : ℝ → Prop} (lt : L < t) (e : ∀ᶠ i in 𝓝[<] t, P i) :
    ∃ l ∈ Ico L t, ∀ i ∈ Ico l t, P i := by
  obtain ⟨l,h,w⟩ := (nhdsLT_basis_Ico t).eventually_iff.mp
    (e.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT lt)))
  exact ⟨l,⟨(w (show l ∈ Ico l t from ⟨le_rfl,h⟩)).2.1.le,h⟩,fun _ m => (w m).1⟩

theorem right_shrink {P : ℝ → Prop} (tr : t < R) (e : ∀ᶠ i in 𝓝[>] t, P i) :
    ∃ r ∈ Ioc t R, ∀ i ∈ Ioc t r, P i := by
  obtain ⟨r,h,w⟩ := (nhdsGT_basis_Ioc t).eventually_iff.mp
    (e.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT tr)))
  exact ⟨r,⟨h,(w (show r ∈ Ioc t r from ⟨h,le_rfl⟩)).2.2.le⟩,fun _ m => (w m).1⟩

theorem left_missing {P : ℝ → Prop} (no : ¬ ∃ᶠ i in 𝓝[<] t, P i) :
    ∀ᶠ i in 𝓝[<] t, ¬ ∃ᶠ j in 𝓝 i, P j := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr (not_frequently.mp no),
    self_mem_nhdsWithin] with i hi mi
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds mi)] at hi
  exact not_frequently.mpr hi

theorem select_left (J : Camera) (K : Knot) (p : ℝ) (lt : L < t) :
    ∃ l ∈ Ico L t, LeftType J K p l t := by
  by_cases live : LiveLower J K p t
  · exact ⟨L,⟨le_rfl,lt⟩,Or.inr (Or.inr (Or.inl live))⟩
  have fl : ∀ᶠ i in 𝓝[<] t, Bond J K p i t → Flat (signal J K p) i :=
    (not_frequently.mp live).mono fun _ w h => by_contra fun e => w ⟨h,e⟩
  by_cases hit : ∃ᶠ i in 𝓝[<] t, Bond J K p i t
  · by_cases mix : MixedLeft (signal J K p) t
    · obtain ⟨i,b,u,w⟩ := (hit.and_eventually
        ((show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo L t from Ioo_mem_nhdsLT lt).and fl)).exists
      exact ⟨L,⟨le_rfl,lt⟩,Or.inr (Or.inr (Or.inr ⟨mix,i,u,b,w b⟩))⟩
    rcases not_and_or.mp mix with z|z
    · obtain ⟨l,ml,s⟩ := left_shrink lt (fl.and (left_missing z))
      exact ⟨l,ml,Or.inr (Or.inl ⟨fun _ m => (s _ m).1,Or.inr (fun _ m => (s _ m).2)⟩)⟩
    obtain ⟨l,ml,s⟩ := left_shrink lt (fl.and (left_missing z))
    exact ⟨l,ml,Or.inr (Or.inl ⟨fun _ m => (s _ m).1,Or.inl (fun _ m => (s _ m).2)⟩)⟩
  obtain ⟨l,m,w⟩ := left_shrink lt (not_frequently.mp hit)
  exact ⟨l,m,Or.inl w⟩

theorem Chosen.select_right (v : Chosen J K p t) (tr : t < R) :
    ∃ r ∈ Ioc t R, RightType J K p t r := by
  by_cases h : UpperFrom J K p t (𝓝[>] t)
  · exact ⟨R,⟨tr,le_rfl⟩,Or.inl h⟩
  obtain ⟨r,mr,s⟩ := right_shrink tr (not_frequently.mp h)
  refine ⟨r,mr,Or.inr ?_⟩
  intro i mi b
  have q := reverse_ico mi
  have d := b.back
  rw [back_twice,neg_neg,back_back] at d
  apply s _ q
  exact ⟨_,by rw [← on_alt v.mark]; exact d.lt,v.mate d.high d.same.symm⟩

theorem NoLower.free (h : NoLower J K p L t) (m : Mode) : EndFree J K p m L t :=
  fun _ mi e => h _ mi e.bond

end
end Tame.Level
end

/-! ## Intrexagon.HalfGuards -/
section

/-!
# The specific cuts needed on the separated halves

All parameters below are in the original traversal. For a backward
pair the cut is at its first mark, for a forward pair at its last.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

inductive LeftGuard (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t : ℝ) : Prop
  | lower {a} : a ∈ Ico L l → TerminalF J K p m (Icc L t) a l → LeftGuard J K p m L l t
  | upper {d} : NoLower J K p L t → d ∈ Ioc l t → TerminalB J K p m (Icc L t) l d →
      LeftGuard J K p m L l t
  | single {d} : FlatLower J K p L t → OneSide (signal J K p) L t →
      d ∈ Ioo l t → TerminalB J K p m (Ico L t) l d → LeftGuard J K p m L l t
  | ordinary : m = .plane → OrdinaryCut J K p L l t → LeftGuard J K p m L l t

inductive RightGuard (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (t r R : ℝ) : Prop
  | lower {d} : NoHigher J K.back (-p) (backwards R) (backwards t) →
      d ∈ Ioc r R → TerminalB J K p m (Icc t R) r d → RightGuard J K p m t r R
  | upper {a} : a ∈ Ico t r → TerminalF J K p m (Icc t R) a r → RightGuard J K p m t r R
  | ordinary : m = .plane → OrdinaryCut J K p t r R → RightGuard J K p m t r R

def LeftGuards (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ᶠ l in 𝓝[<] t, l ∈ Ioo L t ∧ LeftGuard J K p m L l t

def RightGuards (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (t R : ℝ) :=
  ∃ᶠ r in 𝓝[>] t, r ∈ Ioo t R ∧ RightGuard J K p m t r R

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode}

theorem LowerCuts.left (h : LowerCuts J K p m L t) : LeftGuards J K p m L t := by
  unfold LowerCuts at h
  apply h.mono
  rintro l ⟨ml,a,ma,f⟩
  exact ⟨ml,.lower ma f⟩

theorem UpperCuts.left (h : UpperCuts J K p m L t) (n : NoLower J K p L t) :
    LeftGuards J K p m L t := by
  unfold UpperCuts at h
  apply h.mono
  rintro l ⟨ml,d,md,b⟩
  exact ⟨ml,.upper n md b⟩

theorem OpenUpper.single (h : OpenUpper J K p m L t)
    (q : FlatLower J K p L t ∧ OneSide (signal J K p) L t) :
    LeftGuards J K p m L t := by
  unfold OpenUpper at h
  apply h.mono
  rintro l ⟨ml,d,md,b⟩
  exact ⟨ml,.single q.1 q.2 md b⟩

theorem lower_right (h : LowerCuts J K.back (-p) m (backwards R) (backwards t))
    (n : NoHigher J K.back (-p) (backwards R) (backwards t)) :
    RightGuards J K p m t R := by
  have z := (back_nhds (backwards t)).2
  rw [back_back] at z
  apply z.frequently
  unfold LowerCuts at h
  apply h.mono
  rintro l ⟨⟨rl,lt⟩,a,⟨ra,al⟩,f⟩
  have w := f.back
  rw [back_twice,neg_neg,Stack.back_icc] at w
  exact ⟨⟨lt_sub_comm.mp lt,sub_lt_comm.mp rl⟩,
    .lower n ⟨back_order al,sub_le_comm.mp ra⟩ w⟩

theorem upper_right (h : UpperCuts J K.back (-p) m (backwards R) (backwards t)) :
    RightGuards J K p m t R := by
  have z := (back_nhds (backwards t)).2
  rw [back_back] at z
  apply z.frequently
  unfold UpperCuts at h
  apply h.mono
  rintro l ⟨⟨rl,lt⟩,d,⟨ld,dt⟩,b⟩
  have w := b.back
  rw [back_twice,neg_neg,Stack.back_icc] at w
  exact ⟨⟨lt_sub_comm.mp lt,sub_lt_comm.mp rl⟩,
    .upper ⟨le_sub_comm.mp dt,back_order ld⟩ w⟩

theorem LeftType.guards (h : LeftType J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (reg : RegularLevels J K p (𝓝[<] t)) (low : NoHigher J K p L t)
    (recurs : Recurrent J K p m t) : LeftGuards J K p m L t := by
  rcases recurs.cuts r v dc no reg low with l|l
  · rcases h with n|f|a|⟨g,i,mi,b,w⟩
    · exact (l.close (n.free m)).left n
    · exact l.single f
    · exact (low.cut_live r v reg a m).left
    exact (low.cut_mixed r v reg mi b w g m).left
  exact l.left

theorem RightType.guards (h : RightType J K p t R) (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (reg : RegularLevels J K p (𝓝[>] t)) (recurs : Recurrent J K.back (-p) m (backwards t)) :
    RightGuards J K p m t R := by
  rcases h with up|low
  · exact upper_right ((s.endFree_right v).cuts v.back reg.back_right s.toTarget.back.lt
      s.shared_right (up.back v))
  rcases recurs.cuts s.toTarget.back v.back dc.back (fun x => no x.back) reg.back_right low with a|a
  · exact upper_right (a.close (s.endFree_right v))
  exact lower_right a low

end
end Tame.Level
end

/-! ## Intrexagon.FixedGuards -/
section

/-!
# Reducing each separated half to a motion at a specified cut

On a nonflat side, recurrent pairs give terminal guards. In their
absence one can move a free line cut or an ordinary plane cut.
All three cases give motions arbitrarily close to the center.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed Stack Turn Flow
noncomputable section

structure GuardMotions (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  left : ∀ {L R ε f l}, OrderedSides J K p m L t R → Parted J K p L t R ε f →
    RegularLevels J K p (𝓝[<] t) → l ∈ Ioo L t → LeftGuard J K p m L l t → MoveLeft f L l t
  right : ∀ {L R ε f r}, OrderedSides J K p m L t R → Parted J K p L t R ε f →
    RegularLevels J K p (𝓝[>] t) → r ∈ Ioo t R → RightGuard J K p m t r R → MoveRight f t r R

variable {J : Camera} {K : Knot} {p L t R ε : ℝ} {m : Mode} {f : ℝ → Strip}

theorem GuardMotions.cut_left (g : GuardMotions J K p t m)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (s : OrderedSides J K p m L t R) (d : Parted J K p L t R ε f)
    (c : FlatRange J K p (Icc L t) ∨ (RegularLevels J K p (𝓝[<] t) ∧ LeftType J K p L t)) :
    LeftCut f L t := by
  rcases c with flat|⟨r,u⟩
  · exact s.flat_left v d flat
  suffices h : ∃ᶠ l in 𝓝[<] t, MoveLeft f L l t by
    intro δ pos
    obtain ⟨l,ml,w⟩ := frequently_iff.mp h (Ioo_mem_nhdsLT (max_lt s.lt (sub_lt_self _ pos)))
    exact ⟨l,ml,w δ pos⟩
  by_cases hit : PairsLeft (StraddleB J K p m) t
  · exact Filter.Frequently.mono (u.guards s.toTarget v dc no r s.noHigher hit.deep)
      fun _ q => g.left s d r q.1 q.2
  cases m with
  | plane =>
    exact (s.ordinary_left v r hit).mono fun _ q =>
      g.left s d r ⟨q.ab,q.bc⟩ (.ordinary rfl q)
  | straight =>
    exact (Filter.Frequently.and_eventually r (s.clear_left v hit)).mono fun _ q =>
      s.use_left v d (FreeCut.of_absence q.2.1.1 q.2.1.2 (fun _ m =>
        s.live _ (Icc_subset_Icc_right s.tr.le m)) q.1 q.2.2)

theorem GuardMotions.cut_right (g : GuardMotions J K p t m)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (s : OrderedSides J K p m L t R) (d : Parted J K p L t R ε f)
    (c : FlatRange J K p (Icc t R) ∨ (RegularLevels J K p (𝓝[>] t) ∧ RightType J K p t R)) :
    RightCut f t R := by
  rcases c with flat|⟨r,u⟩
  · exact s.flat_right v d flat
  suffices h : ∃ᶠ l in 𝓝[>] t, MoveRight f t l R by
    intro δ pos
    obtain ⟨l,ml,w⟩ := frequently_iff.mp h (Ioo_mem_nhdsGT (lt_min s.tr (lt_add_of_pos_right _ pos)))
    exact ⟨l,ml,w δ pos⟩
  by_cases hit : PairsRight (StraddleB J K p m) t
  · exact Filter.Frequently.mono (u.guards s v dc no r hit.deep)
      fun _ q => g.right s d r q.1 q.2
  cases m with
  | plane =>
    exact (s.ordinary_right v r hit).mono fun _ q =>
      g.right s d r ⟨q.ab,q.bc⟩ (.ordinary rfl q)
  | straight =>
    exact (Filter.Frequently.and_eventually r (s.clear_right v hit)).mono fun _ q =>
      s.use_right v d (FreeCut.of_absence q.2.1.1 q.2.1.2 (fun _ m =>
        s.live _ (Icc_subset_Icc_left s.lt.le m)) q.1 q.2.2)

theorem GuardMotions.halves (g : GuardMotions J K p t m)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (s : OrderedSides J K p m L t R) :
    ∃ a b, OrderedSides J K p m a t b ∧ Independent J K p a t b := by
  have left : ∃ l ∈ Ico L t, FlatRange J K p (Icc l t) ∨
      (RegularLevels J K p (𝓝[<] t) ∧ LeftType J K p l t) := by
    by_cases r : RegularLevels J K p (𝓝[<] t)
    · obtain ⟨l,m,h⟩ := select_left J K p s.lt
      exact ⟨l,m,.inr ⟨r,h⟩⟩
    obtain ⟨l,m,h⟩ := left_shrink s.lt (not_frequently.mp r)
    exact ⟨l,m,.inl (s.extreme_interval v (Icc_subset_Icc m.1 s.tr.le) ⟨m.2.le,le_rfl⟩
      isPreconnected_Icc fun i n ne => not_not.mp (h i ⟨n.1,n.2.lt_of_ne ne⟩))⟩
  have right : ∃ r ∈ Ioc t R, FlatRange J K p (Icc t r) ∨
      (RegularLevels J K p (𝓝[>] t) ∧ RightType J K p t r) := by
    by_cases x : RegularLevels J K p (𝓝[>] t)
    · obtain ⟨r,m,h⟩ := v.select_right s.tr
      exact ⟨r,m,.inr ⟨x,h⟩⟩
    obtain ⟨r,m,h⟩ := right_shrink s.tr (not_frequently.mp x)
    exact ⟨r,m,.inl (s.extreme_interval v (Icc_subset_Icc s.lt.le m.2) ⟨le_rfl,m.1.le⟩
      isPreconnected_Icc fun i n ne => not_not.mp (h i ⟨n.1.lt_of_ne ne.symm,n.2⟩))⟩
  obtain ⟨l,ml,hl⟩ := left
  obtain ⟨r,mr,hr⟩ := right
  have y := s.shrink ml mr
  exact ⟨_,_,y,fun _ _ d => ⟨g.cut_left v dc no y d hl,g.cut_right v dc no y d hr⟩⟩

theorem GuardMotions.box (g : GuardMotions J K p t m)
    (v : Chosen J K p t) (dc : DepthChoice J K p m) (no : ¬ Minor.HasCertificate K)
    (sp : Split J K p) (d : Dust J K p m) (s : OrderedSides J K p m L t R) :
    View.BoxAt K t := by
  by_contra fail
  obtain ⟨a,b,y,f⟩ := g.halves v dc no s
  exact fail (y.prepared v (y.prepare_halves v fail sp d f))

end
end Tame.Level
end

/-! ## Intrexagon.ShiftedLine -/
section

/-!
# An outside mark for a pair on an arbitrary level

Subtracting a multiple of the denominator leaves the relevant area
unchanged. The same excluded planes apply at every level.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p L t a b c u k : ℝ}

theorem Bond.level_marks (f : Bond J K p a c) (y : ordinate J K p c = k) :
    AtPlane (layer J k) K p a (proj J K p c).1 (alt J K p a) ∧
    AtPlane (layer J k) K p c (proj J K p c).1 (alt J K p c) := by
  have x := f.low.mark (f.on.trans y)
  rw [f.same] at x
  exact ⟨x,f.high.mark y⟩

theorem Bond.area_ne (f : Bond J K p a c) (fb : front J K p b)
    (ne : ordinate J K p b ≠ ordinate J K p c) :
    area (J.L ∘ K.curve) (J.Y ∘ K.curve) a b c ≠ 0 := by
  let k := ordinate J K p c
  obtain ⟨x,y⟩ := f.level_marks (rfl : ordinate J K p c = k)
  have nz : (proj (layer J k) K p b).2 ≠ 0 := by
    rw [fb.layer_proj,Prod.snd_sub]
    exact sub_ne_zero.mpr ne
  have e := plane_area x y f.lt.ne nz
  convert e using 1
  simp only [layer,area,Function.comp_apply,sub_apply,
    smul_apply,smul_eq_mul]
  ring

theorem Bond.linear (f : Bond J K p a c) (fb : front J K p b)
    (ne : ordinate J K p b ≠ ordinate J K p c) (fu : front J K p u)
    (col : Chord.t (proj J K p b) (proj J K p u) (proj J K p c) = 0) :
    let k := ordinate J K p c
    let x := (proj J K p c).1
    let m := ((proj J K p b).1 - x) / (ordinate J K p b - k)
    J.X (Placed.ray K p u) = (x-m*k)*J.L (Placed.ray K p u) + m*J.Y (Placed.ray K p u) := by
  intro k x m
  have nz : (proj (layer J k) K p b).2 ≠ 0 := by
    rw [fb.layer_proj,Prod.snd_sub]
    exact sub_ne_zero.mpr ne
  have on : Chord.t (proj (layer J k) K p b) (proj (layer J k) K p u) (x,0) = 0 := by
    rw [← on_proj (f.level_marks (rfl : ordinate J K p c = k)).2,
      fb.layer_proj,fu.layer_proj,f.high.layer_proj]
    simpa only [Chord.t,k,sub_sub_sub_cancel_right] using col
  have w := linear_on (J := layer J k) (K := K) (p := p) (u := u) fu nz on
  rw [fb.layer_proj,Prod.snd_sub,Prod.fst_sub,sub_zero] at w
  change J.X (Placed.ray K p u) = x*J.L (Placed.ray K p u) + m*level J K p k u at w
  rw [level_apply] at w
  rw [w]
  ring

theorem Bond.no_three (f : Bond J K p a c) (av : Avoid J K p p) {E : ℝ → Prop}
    (ne : ordinate J K p b ≠ ordinate J K p c) (fb : front J K p b)
    (a' : TraceOf E a) (b' : TraceOf E b) (c' : TraceOf E c)
    (live : ∀ u, E u → front J K p u)
    (on : ∀ u, E u → Chord.t (proj J K p b) (proj J K p u) (proj J K p c) = 0) : False :=
  av.trace (f.area_ne fb ne) a' b' c' fun u h => f.linear fb ne (live u h) (on u h)

theorem Bond.outside (f : Bond J K p a c) (av : Avoid J K p p)
    (ab : a < b) (bc : b < c) (ne : ordinate J K p b ≠ ordinate J K p c)
    (live : ∀ i ∈ Ioo a c, front J K p i) :
    ∃ x ∈ Ioo a c, Chord.t (proj J K p b) (proj J K p x) (proj J K p c) ≠ 0 := by
  by_contra! all
  obtain ⟨a',b',c'⟩ := trace_between ab bc
  exact f.no_three av ne (live _ ⟨ab,bc⟩) a' b' c' live all

end
end Tame.Level
end

/-! ## Intrexagon.PermitAngle -/
section

/-!
# Access in the direction of the other pair

For an ordinary full pair all directions work. For a signed pair
only the transverse sign matters. A fixed viewer suffices in line
mode, while the last perturbation can vary the viewer in plane mode.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def Permits (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (a c y : ℝ) :=
  OrdinaryFull J K p a c ∨ (Signed m (ordinate J K p c) ∧
    Allowed (level J K p (ordinate J K p c)) a c y)

def CompletePair (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (a c : ℝ) :=
  OrdinaryFull J K p a c ∨ (Signed m (ordinate J K p c) ∧
    Full (level J K p (ordinate J K p c)) a c)

variable {J : Camera} {K : Knot} {p L t R a b c d z : ℝ} {m : Mode} {U : Pt}

theorem CompletePair.permit (f : CompletePair J K p m a c) (nz : z ≠ 0) :
    Permits J K p m a c z := by
  rcases f with o|⟨s,h⟩
  · exact Or.inl o
  exact Or.inr ⟨s,nz.lt_or_gt.elim (fun n => Or.inr ⟨n,h.2⟩) (fun n => Or.inl ⟨n,h.1⟩)⟩

theorem Permits.room (e : Permits J K p m a c U.2) (v : Regular J K p t m)
    (f : Bond J K p a c) : Room J K p a c U := by
  rcases e with o|⟨s,h⟩
  · exact o.room _
  rcases s with zero|rfl
  · obtain ⟨u,w⟩ := f.level_marks zero
    rw [layer_zero] at u w
    rw [zero,level_zero] at h
    exact signed_room v.v u w f.lt.ne h
  obtain ⟨l,q⟩ := v.multi rfl
  have near : ∀ᶠ V in 𝓝 U, Allowed (level J K p (ordinate J K p c)) a c V.2 := by
    rcases h with ⟨n,s⟩|⟨n,s⟩
    · filter_upwards [(continuous_snd.tendsto U).eventually (lt_mem_nhds n)] with V h
      exact Or.inl ⟨h,s⟩
    filter_upwards [(continuous_snd.tendsto U).eventually (gt_mem_nhds n)] with V h
    exact Or.inr ⟨h,s⟩
  exact near.mono fun V z => (l.fixed q f.low f.high f.same f.lt.ne rfl z).aim

theorem CompletePair.fixed (h : CompletePair J K p m a c)
    (s : UseLevel J K p m) (f : Bond J K p a c) (away : m = .plane → ordinate J K p c ≠ 0) :
    OrdinaryFull J K p a c := by
  rcases h with o|⟨a,h⟩
  · exact o
  cases m with
  | plane => exact (away rfl (a.resolve_right (by intro e; cases e))).elim
  | straight => exact (s rfl).1.full (s rfl).2 f.low f.high f.same f.lt.ne rfl h

theorem ordinary_back {i j : ℝ} (h : OrdinaryFull J K p i j) :
    OrdinaryFull J K.back (-p) (backwards i) (backwards j) := by
  intro U
  obtain ⟨u,v,ε,G,cu,cv,ce,cg,a⟩ := h U
  refine ⟨backwards ∘ u,backwards ∘ v,ε,G,(back_cont.tendsto _).comp cu,
    (back_cont.tendsto _).comp cv,ce,cg,?_⟩
  simpa only [Function.comp_apply,proj,alt,back_ray] using a

theorem CompletePair.reverse (h : CompletePair J K p m a c) :
    CompletePair J K.back (-p) m (backwards a) (backwards c) := by
  rcases h with o|⟨s,f⟩
  · exact .inl (ordinary_back o)
  right
  rw [back_ordinate]
  refine ⟨s,f.1.imp back_plus back_minus,?_⟩
  have g := f.2
  simp only [Far,plus_neg,minus_neg] at g ⊢
  exact g.imp back_minus back_plus

theorem Regular.full_first (v : Regular J K p t m)
    (o : Ordered a b c d p) (F : Bond J K p a c) (B : Bond J K p d b)
    (live : ∀ i ∈ Ioo a c, front J K p i) (all : OrdinaryFull J K p d b)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (f : Permits J K p m a c (ordinate J K p b - ordinate J K p c)) :
    Minor.HasCertificate K := by
  obtain ⟨u,⟨au,uc⟩,off⟩ := F.outside v.avoid_self o.ij o.jk ne live
  have w : Opens (proj J K p b) (proj J K p u) (proj J K p c)
      (proj J K p u - proj J K p c) :=
    ⟨1,1,one_pos,one_pos,by rw [one_smul,one_smul,sub_add_sub_cancel]⟩
  exact interleave o.ij o.jk o.kl o.lp o.pi au uc F.low B.high (live _ ⟨au,uc⟩) F.high B.low
    F.lt B.lt B.same off w (all _) (Or.inl (Permits.room f v F))

structure Interlace (J : Camera) (K : Knot) (p a b c d : ℝ) : Prop where
  order : Ordered a b c d p
  first : Bond J K p a c
  second : Bond J K p d b
  live : ∀ i ∈ Icc a d, front J K p i

theorem Interlace.reverse (w : Interlace J K p a b c d) :
    Interlace J K.back (-p) (backwards d) (backwards c) (backwards b) (backwards a) :=
  ⟨w.order.reversed,w.second.back,w.first.back,back_live w.live⟩

theorem Interlace.inside (w : Interlace J K p a b c d) :
    ∀ i ∈ Ioo a c, front J K p i :=
  fun _ q => w.live _ ⟨q.1.le,q.2.le.trans w.order.kl.le⟩

theorem Target.interlace (h : Target J K p L t R) (la : L ≤ a) (ab : a < b)
    (bc : b < c) (cd : c < d) (dr : d ≤ R) (F : Bond J K p a c) (B : Bond J K p d b) :
    Interlace J K p a b c d :=
  ⟨⟨ab,bc,cd,dr.trans_lt h.rp,h.pl.trans_le (by gcongr)⟩,F,B,
    fun _ u => h.live _ (Icc_subset_Icc la dr u)⟩

theorem Interlace.complete (w : Interlace J K p a b c d) (v : Regular J K p t m)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (full : CompletePair J K p m d b)
    (f : Permits J K p m a c (ordinate J K p b - ordinate J K p c)) :
    Minor.HasCertificate K := by
  by_cases h : m = .plane ∧ ordinate J K p b = 0
  · obtain ⟨rfl,bz⟩ := h
    have cz : ordinate J K p c ≠ 0 := fun e => ne (bz.trans e.symm)
    have first : OrdinaryFull J K p a c := f.resolve_right
      (fun e => e.1.elim cz (by intro p; cases p))
    have rev := w.reverse
    apply Minor.HasCertificate.back
    apply v.back.full_first rev.order rev.first rev.second rev.inside
    · have z : CompletePair J K p .plane a c := Or.inl first
      exact z.reverse.fixed v.back.multi rev.second (fun _ => by rwa [back_ordinate])
    · rwa [back_ordinate,back_ordinate,ne_comm]
    exact full.reverse.permit (by rw [back_ordinate,back_ordinate]; exact sub_ne_zero.mpr ne.symm)
  exact v.full_first w.order w.first w.second w.inside
    (full.fixed v.multi w.second (fun e z => h ⟨e,z⟩)) ne f

end
end Tame.Level
end

/-! ## Intrexagon.FirstExcursion -/
section

/-!
# The end of the initial flat block

If the initial sign is absent at the first mark, the block
extends to the right. The chosen sign occurs arbitrarily close
to its right end, which is a listed time.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {g : ℝ → ℝ} {b c d : ℝ} {s : Bool}

theorem gap_before (ct : Continuous g) (bc : b < c) (nz : g c ≠ 0) :
    NonflatGap g b c := by
  obtain ⟨u,m,e⟩ := ((show ∀ᶠ i in 𝓝[<] c, i ∈ Ioo b c from Ioo_mem_nhdsLT bc).and
    ((ct.continuousAt.eventually_ne nz).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,m,e⟩

theorem initial_end (ct : Continuous g) (bc : b < c) (cd : c < d) (zb : g b = 0)
    (nz : g c ≠ 0) (init : Initial g b d) (miss : ¬ Plus g b) :
    ∃ q ∈ Ioo b c, (∀ u ∈ Icc b q, g u = 0) ∧ q ∈ listed g ∧
      ∃ᶠ i in 𝓝 q, i ∈ Ioo b c ∧ 0 < g i := by
  let S := {i | i ∈ Ioo b c ∧ 0 < g i}
  have n : S.Nonempty := init.2 c ⟨bc,cd.le⟩ (gap_before ct bc nz)
  have bd : BddBelow S := ⟨b,fun _ e => e.1.1.le⟩
  let q := sInf S
  have pos : ∃ᶠ i in 𝓝 q, i ∈ Ioo b c ∧ 0 < g i :=
    mem_closure_iff_frequently.mp (csInf_mem_closure n bd)
  have bq : b < q := (le_csInf n (fun _ e => e.1.1.le)).lt_of_ne
    (fun e => miss (by rw [show b = q from e]; exact pos.mono fun _ u => u.2))
  obtain ⟨w,mw⟩ := n
  have qc : q < c := (csInf_le bd mw).trans_lt mw.1.2
  have zero (i) (m : i ∈ Ioo b q) : g i = 0 := by
    by_contra z
    obtain ⟨u,⟨bu,uq⟩,pu⟩ := init.2 q ⟨bq,(qc.trans cd).le⟩ ⟨i,m,z⟩
    exact uq.not_ge (csInf_le bd ⟨⟨bu,uq.trans qc⟩,pu⟩)
  have end0 : g q = 0 := tendsto_nhds_unique_of_eventuallyEq
    ((ct.tendsto q).mono_left (nhdsWithin_le_nhds (s := Iio q))) tendsto_const_nhds
    ((show ∀ᶠ i in 𝓝[<] q, i ∈ Ioo b q from Ioo_mem_nhdsLT bq).mono zero)
  have all (i) (m : i ∈ Icc b q) : g i = 0 := by
    rcases m.1.eq_or_lt with rfl|bi
    · exact zb
    rcases m.2.eq_or_lt with rfl|iq
    · exact end0
    exact zero _ ⟨bi,iq⟩
  exact ⟨q,⟨bq,qc⟩,all,⟨pos.mono (fun _ u => u.2.ne'),Or.inr ⟨b,bq,all⟩⟩,pos⟩

theorem initial_oriented (ct : Continuous g) (bc : b < c) (cd : c < d) (zb : g b = 0)
    (nz : g c ≠ 0) (init : Initial (orients s g) b d) (miss : ¬ Plus (orients s g) b) :
    ∃ q ∈ Ioo b c, (∀ u ∈ Icc b q, g u = 0) ∧ q ∈ listed g ∧
      ∃ᶠ i in 𝓝 q, i ∈ Ioo b c ∧ 0 < orients s g i := by
  have cv : Continuous (orients s g) := by cases s <;> simp [orients,ct,ct.neg]
  obtain ⟨q,m,y,l,w⟩ := initial_end cv bc cd ((orients_zero s g b).mpr zb)
    (fun e => nz ((orients_zero s g c).mp e)) init miss
  refine ⟨q,m,fun _ e => (orients_zero s g _).mp (y _ e),?_,w⟩
  simpa only [listed,ne_eq,orients_zero] using l

end
end Tame.Level
end

/-! ## Intrexagon.ShiftPartners -/
section

/-!
# Moving both contacts while preserving the available sign

At a listed end, its two distinct partners are horizontally free.
For the partner which itself carries the required sign we use the
catalogue restricted to marks retaining it.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed Horizontal
noncomputable section

variable {J : Camera} {K : Knot} {p t b d q x y z w : ℝ}
  {g : ℝ → ℝ} {s : Bool} {W : Set ℝ}

theorem NoTies.move_keep (v : NoTies J K p t)
    (pinned : AtPlane J K p q x w) (m : AtPlane J K p d x y) (ne : w ≠ y)
    (fix : q ∈ pins (signal J K p) t) (u : W ∈ 𝓝 d) :
    Horizontal.Movable (sites J K p (keep (signal J K p) d ∩ W)) (x,y) := by
  have h := (Clean.movable v (pinpoint pinned fix) (near_mark m u)
    ne one_ne_zero 0).resolve_left (pinned_fixed pinned _ _)
  simpa [change,reframe] using h

theorem NoTies.flat_partner (v : NoTies J K p t)
    (pinned : AtPlane J K p q x w) (m : AtPlane J K p b x z) (ne : w ≠ z)
    (fix : q ∈ pins (signal J K p) t) (bq : b < q)
    (all : ∀ i ∈ Icc b q, signal J K p i = 0) : Flat (signal J K p) b := by
  by_contra no
  apply v.distinct pinned m ne fix
  have nf : ∃ᶠ i in 𝓝 b, signal J K p i ≠ 0 :=
    (fun e => no (e.mono fun _ n => not_not.mp n))
  exact Or.inr (Or.inr ⟨nf,Or.inl ⟨q,bq,all⟩⟩)

theorem retain_oriented {i : ℝ} (h : i ∈ keep g d) (v : Plus (orients s g) d) :
    Plus (orients s g) i := by
  cases s with
  | true => exact h.2.1 v
  | false => exact (plus_neg _ _).mpr (h.2.2 ((plus_neg _ _).mp v))

theorem NoTies.rematch (v : NoTies J K p t)
    (pinned : AtPlane J K p q x w) (first : AtPlane J K p b x z) (last : AtPlane J K p d x y)
    (fb : w ≠ z) (fd : w ≠ y) (sep : y < z)
    (fix : q ∈ pins (signal J K p) t) (bq : b < q)
    (all : ∀ i ∈ Icc b q, signal J K p i = 0)
    (sign : Far (orients s (signal J K p)) d b)
    {V : Set ℝ} (vb : V ∈ 𝓝 b) (wd : W ∈ 𝓝 d) :
    ∃ i ∈ V, ∃ j ∈ W, ∃ r ≠ x, ∃ u v, v < u ∧ AtPlane J K p i r u ∧
      AtPlane J K p j r v ∧ Plus (orients s (signal J K p)) j := by
  have flat := v.flat_partner pinned first fb fix bq all
  have fm : Flat (orients s (signal J K p)) b := by
    cases s with
    | true => exact flat
    | false => exact flat.neg
  have dep := sign.resolve_right (flat_iff.mp fm).2
  obtain ⟨k,yk,kz⟩ := exists_between sep
  have c := (v.free_here pinned first fb fix).cover first flat vb (Ioi_mem_nhds kz)
  have e := v.move_keep pinned last fd fix wd
  obtain ⟨r,⟨⟨j,⟨hj,mj⟩,on⟩,xr⟩,⟨i,mi,u,ku,m⟩,ry⟩ :=
    (e.2.and_eventually (((continuous_fst.tendsto (x,y)).eventually c).and
      ((continuous_snd.tendsto (x,y)).eventually (gt_mem_nhds yk)))).exists
  exact ⟨i,mi,j,mj,r.1,xr.ne',u,r.2,lt_trans ry ku,m,on,retain_oriented hj dep⟩

end
end Tame.Level
end

/-! ## Intrexagon.OffsetWitness -/
section

/-!
# A departure away from the joining line

If all initial departures project onto the joining line, their
limiting listed end is a third hit. Keep the departure, moving the
other two contacts to a new common horizontal reading instead.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

structure OffsetWitness (J : Camera) (K : Knot) (p a c k i x j : ℝ) : Prop where
  order : Ordered a i c j p
  ix : i < x
  xc : x < c
  live : front J K p x
  bond : Bond J K p j i
  height : ordinate J K p i = k
  direction : Allowed (level J K p k) j i (ordinate J K p x - k)
  off : Chord.t (proj J K p i) (proj J K p x) (proj J K p c) ≠ 0

variable {J : Camera} {K : Knot} {p t a b c d i j u k x q : ℝ} {s : Bool}
  {W X Y : Pt}

theorem same_on_line (w : Chord.t W X Y = 0) (e : X.2 = W.2) (ne : W.2 ≠ Y.2) :
    X = W := by
  refine Prod.ext ?_ e
  simp only [Chord.t,det,Prod.fst_sub,Prod.snd_sub,e] at w
  rw [sub_eq_zero,mul_comm (W.1-Y.1)] at w
  exact sub_left_injective (mul_left_cancel₀ (sub_ne_zero.mpr ne) w.symm)

theorem off_after (w : Chord.t W X Y = 0) (ne : X.2 ≠ Y.2) (h : x ≠ W.1) :
    Chord.t (x,W.2) X Y ≠ 0 := by
  intro col
  have e : det ((x,W.2)-W) (X-Y) = 0 := by rw [det_sub_base _ _ Y]; exact sub_eq_zero.mpr (col.trans w.symm)
  exact mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr ne) (by simpa [det] using e)

theorem allowed_excursion (f : front J K p x) (pos : 0 < orients s (level J K p k) x)
    (v : Far (orients s (level J K p k)) j i) :
    Allowed (level J K p k) j i (ordinate J K p x - k) := by
  have w : alt J K p x * level J K p k x = ordinate J K p x - k := f.vertical k
  rw [← w]
  cases s with
  | true => exact Or.inl ⟨mul_pos f.pos pos,v⟩
  | false =>
    have n : level J K p k x < 0 := by simpa [orients] using pos
    exact Or.inr ⟨mul_neg_of_pos_of_neg f.pos n,v⟩

theorem mark_on {y z : ℝ} (m : AtPlane (layer J k) K p i y z) :
    front J K p i ∧ alt J K p i = z ∧ proj J K p i = (y,k) := by
  have f : front J K p i := on_front (J := layer J k) m
  have e := on_proj m
  rw [f.layer_proj] at e
  refine ⟨f,on_alt (J := layer J k) m,Prod.ext ?_ ((f.level_iff (k := k)).mp m.level)⟩
  simpa using congrArg Prod.fst e

theorem Interlace.rematch (w : Interlace J K p a b c d)
    (v : Chosen (layer J k) K p t) (y : ordinate J K p b = k)
    (mq : q ∈ Ioo b c) (e : proj J K p q = proj J K p b)
    (listed : q ∈ Support.listed (level J K p k))
    (all : ∀ i ∈ Icc b q, level J K p k i = 0)
    (sign : Far (orients s (level J K p k)) d b)
    (mx : x ∈ Ioo b c) (pos : 0 < orients s (level J K p k) x)
    (ne : ordinate J K p x ≠ ordinate J K p c)
    (col : Chord.t (proj J K p b) (proj J K p x) (proj J K p c) = 0) :
    ∃ i x j, OffsetWitness J K p a c k i x j := by
  obtain ⟨ab,bc,cd,dp,pa⟩ := w.order
  have fq := w.inside q ⟨ab.trans mq.1,mq.2⟩
  have eq := fq.mark ((congrArg Prod.snd e).trans y)
  rw [e] at eq
  obtain ⟨md,mb⟩ := w.second.level_marks y
  have qb := (v.faithful.distinct mb eq mq.1 (by linarith only [mq.2,cd,dp,pa,ab])).symm
  have qd := v.faithful.distinct eq md (mq.2.trans cd)
    (by linarith only [ab,mq.1,dp,pa])
  obtain ⟨i,⟨ai,ix⟩,j,⟨cj,jp⟩,u,nu,r,h,hr,A,B,plus⟩ :=
    v.clean.rematch eq mb md qb qd w.second.lt (Or.inr (Or.inr listed)) mq.1 all sign
      (Ioo_mem_nhds ab mx.1) (Ioo_mem_nhds cd dp)
  obtain ⟨fi,zi,pi⟩ := mark_on A
  obtain ⟨fj,zj,pj⟩ := mark_on B
  have fx := w.inside x ⟨ab.trans mx.1,mx.2⟩
  refine ⟨i,x,j,⟨ai,ix.trans mx.2,cj,jp,pa⟩,ix,mx.2,fx,⟨fj,fi,pj.trans pi.symm,?_⟩,
    by rw [ordinate,pi],allowed_excursion fx pos (Or.inl plus),?_⟩
  · rwa [zi,zj]
  rw [pi,← y]
  exact off_after col ne nu

end
end Tame.Level
end

/-! ## Intrexagon.InitialDirection -/
section

/-!
# Selecting the direction at a nonfull active pair

No spatial straight-piece hypothesis is needed. At a listed hit
the two partners can be rematched on the translated level.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j u k x q : ℝ}
  {s : Bool} {m : Mode} {g : ℝ → ℝ}

theorem active_side (h : Active g b d) (n : ¬ Full g d b) :
    ∃ s, Initial (orients s g) b d ∧ Far (orients s g) d b ∧ ¬ Plus (orients s g) b := by
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · exact ⟨true,e,f,fun z => n ⟨f,Or.inr ((minus_neg _ _).mpr z)⟩⟩
  exact ⟨false,e,f,fun z => n ⟨Or.inr ((plus_neg _ _).mp z),f⟩⟩

theorem line_continuous (U V : Pt) : Continuous (fun X => Chord.t U X V) := by
  unfold Chord.t det
  fun_prop

theorem Interlace.excursion (w : Interlace J K p a b c d)
    (v : Chosen (layer J k) K p t) (y : ordinate J K p b = k)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (act : Active (level J K p k) b d) (nf : ¬ Full (level J K p k) d b) :
    ∃ i x j, OffsetWitness J K p a c k i x j := by
  obtain ⟨s,init,sign,miss⟩ := active_side act nf
  have z := w.second.high.level_iff.mpr y
  have nz : level J K p k c ≠ 0 :=
    fun e => ne (y.trans (w.first.high.level_iff.mp e).symm)
  obtain ⟨q,mq,all,listed,near⟩ := initial_oriented (continuous_signal (layer J k) K p)
    w.order.jk w.order.kl z nz init miss
  have fq := w.inside q ⟨w.order.ij.trans mq.1,mq.2⟩
  have hq : ordinate J K p q = ordinate J K p b :=
    (fq.level_iff.mp (all q ⟨mq.1.le,le_rfl⟩)).trans y.symm
  have cp : Tendsto (proj J K p) (𝓝 q) (𝓝 (proj J K p q)) :=
    (fq.near tendsto_const_nhds tendsto_id).2.2
  by_cases col : Chord.t (proj J K p b) (proj J K p q) (proj J K p c) = 0
  · have same := same_on_line col hq ne
    obtain ⟨x,⟨mx,pos⟩,other⟩ :=
      (near.and_eventually (cp.snd_nhds.eventually (eventually_ne_nhds (hq.trans_ne ne)))).exists
    by_cases bad : Chord.t (proj J K p b) (proj J K p x) (proj J K p c) = 0
    · exact w.rematch v y mq same listed all sign mx pos other bad
    have fx := w.inside x ⟨w.order.ij.trans mx.1,mx.2⟩
    exact ⟨b,x,d,w.order,mx.1,mx.2,fx,w.second,y,allowed_excursion fx pos sign,bad⟩
  obtain ⟨x,⟨mx,pos⟩,off⟩ := (near.and_eventually
    (((line_continuous _ _).tendsto _).comp cp |>.eventually (eventually_ne_nhds col))).exists
  have fx := w.inside x ⟨w.order.ij.trans mx.1,mx.2⟩
  exact ⟨b,x,d,w.order,mx.1,mx.2,fx,w.second,y,allowed_excursion fx pos sign,off⟩

theorem Interlace.select (w : Interlace J K p a b c d) (dc : LevelChoices J K p m)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (bact : StraddleB J K p m b d) (nf : ¬ CompletePair J K p m d b) :
    ∃ i x j, OffsetWitness J K p a c (ordinate J K p b) i x j := by
  have sg : Signed m (ordinate J K p b) := by
    cases m with
    | straight => exact Or.inr rfl
    | plane => exact Or.inl (by_contra fun nz => nf (Or.inl (bact.ordinary nz)))
  have miss : ¬ Full (level J K p (ordinate J K p b)) d b :=
    fun z => nf (Or.inr ⟨sg,z⟩)
  have ext : ordinate J K p b ∈ extrema (ordinate J K p) :=
    by_contra fun e => miss (full_of_both (nonextreme w.second.high rfl e))
  have o := w.order
  obtain ⟨u,v⟩ := dc _ sg ext b ⟨(sub_lt_iff_lt_add.mpr o.pi).trans o.ij,
    o.jk.trans (o.kl.trans o.lp)⟩ w.second.high rfl
  exact w.excursion v rfl ne (bact.act rfl sg) miss

end
end Tame.Level
end

/-! ## Intrexagon.DifferentLevels -/
section

/-!
# The guard rule across different levels in both planar settings

In line mode the backward pair supplies a fixed-viewer direction.
In plane mode a nonfull backward pair is on zero. Reverse the roles,
using the ordinary full pair first and the extra mark for the last
perturbation.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j u k x : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem allowed_near {X : Pt} (v : Allowed g a c X.2) :
    ∀ᶠ U in 𝓝 X, Allowed g a c U.2 := by
  rcases v with ⟨n,s⟩|⟨n,s⟩
  · filter_upwards [(continuous_snd.tendsto X).eventually (lt_mem_nhds n)] with U h
    exact Or.inl ⟨h,s⟩
  filter_upwards [(continuous_snd.tendsto X).eventually (gt_mem_nhds n)] with U h
  exact Or.inr ⟨h,s⟩

theorem OffsetWitness.cone (w : OffsetWitness J K p a c k i x j)
    (v : UseLevel J K p .straight) :
    ∃ U, Opens (proj J K p i) (proj J K p x) (proj J K p c) U ∧ Fixed J K p j i U := by
  have z : Allowed (level J K p k) j i (proj J K p x - proj J K p i).2 := by
    change Allowed _ _ _ (ordinate J K p x - ordinate J K p i)
    rw [w.height]
    exact w.direction
  apply combine (P := Fixed J K p j i) (A := proj J K p x - proj J K p i)
    (B := proj J K p i - proj J K p c)
  exact Or.inl ((allowed_near z).mono fun U r =>
    (v rfl).1.fixed (v rfl).2 w.bond.low w.bond.high w.bond.same w.bond.lt.ne w.height r)

theorem OffsetWitness.straight (w : OffsetWitness J K p a c k i x j)
    (v : Regular J K p t .straight) (F : Bond J K p a c)
    (f : Permits J K p .straight a c (k - ordinate J K p c)) : Minor.HasCertificate K := by
  obtain ⟨U,o,z⟩ := w.cone v.multi
  have room : Room J K p a c (proj J K p i - proj J K p c) := by
    apply Permits.room _ v F
    change Permits _ _ _ _ _ _ (ordinate J K p i - ordinate J K p c)
    rwa [w.height]
  obtain ⟨ai,ic,cj,jp,pa⟩ := w.order
  exact interleave ai ic cj jp pa (ai.trans w.ix) w.xc F.low w.bond.high w.live F.high
    w.bond.low F.lt w.bond.lt w.bond.same w.off o z (Or.inl room)

theorem reverse_allowed (h : Allowed (level J K p k) j i u) :
    Allowed (level J K.back (-p) k) (backwards j) (backwards i) u := by
  rcases h with ⟨n,s⟩|⟨n,s⟩
  · exact Or.inl ⟨n,s.imp back_plus back_minus⟩
  right
  refine ⟨n,?_⟩
  simp only [Far,plus_neg,minus_neg] at s ⊢
  exact s.imp back_minus back_plus

theorem turned_area (X B C : Pt) : Chord.t C X B = -Chord.t B X C := by
  rw [Chord.t,Chord.t,det_cycle C B X,det_turn (X-C)]

theorem OffsetWitness.plane (w : OffsetWitness J K p a c k i x j)
    (v : Regular J K p t .plane) (F : Bond J K p a c) (zero : k = 0)
    (nz : ordinate J K p c ≠ 0) (f : Permits J K p .plane a c (k - ordinate J K p c)) :
    Minor.HasCertificate K := by
  have full : OrdinaryFull J K p a c := f.resolve_right
    (fun e => e.1.elim nz (by intro u; cases u))
  have u : CompletePair J K p .plane a c := Or.inl full
  have all := u.reverse.fixed v.back.multi F.back (fun _ => by rwa [back_ordinate])
  have room : Room J K.back (-p) (backwards j) (backwards i)
      (proj J K.back (-p) (backwards x) - proj J K.back (-p) (backwards i)) := by
    apply Permits.room _ v.back w.bond.back
    right
    rw [Prod.snd_sub]
    change Signed _ (ordinate _ _ _ _) ∧ Allowed _ _ _
      (ordinate _ _ _ _ - ordinate _ _ _ _)
    rw [back_ordinate,back_ordinate,w.height]
    exact ⟨Or.inl zero,reverse_allowed w.direction⟩
  have fx : front J K.back (-p) (backwards x) := by rw [front,back_ray]; exact w.live
  have off : Chord.t (proj J K.back (-p) (backwards c)) (proj J K.back (-p) (backwards x))
      (proj J K.back (-p) (backwards i)) ≠ 0 := by
    rw [turned_area,neg_ne_zero]
    simpa only [proj,alt,back_ray] using w.off
  obtain ⟨jc,ci,ia,ap,pj⟩ := Ordered.reversed w.order
  have cx : backwards c < backwards x := sub_lt_sub_left w.xc _
  have xi : backwards x < backwards i := sub_lt_sub_left w.ix _
  apply Minor.HasCertificate.back
  exact interleave jc ci ia ap pj (jc.trans cx) xi w.bond.back.low F.back.high fx w.bond.back.high
    F.back.low w.bond.back.lt F.back.lt F.back.same off
    (V := proj J K.back (-p) (backwards x) - proj J K.back (-p) (backwards i))
    ⟨1,1,one_pos,one_pos,by rw [one_smul,one_smul,sub_add_sub_cancel]⟩ (all _)
    (Or.inr ⟨cx,room⟩)

theorem Interlace.different (w : Interlace J K p a b c d)
    (v : Regular J K p t m) (choice : LevelChoices J K p m)
    (ne : ordinate J K p b ≠ ordinate J K p c)
    (bact : StraddleB J K p m b d)
    (f : Permits J K p m a c (ordinate J K p b - ordinate J K p c)) :
    Minor.HasCertificate K := by
  by_cases full : CompletePair J K p m d b
  · exact w.complete v ne full f
  obtain ⟨i,x,j,g⟩ := w.select choice ne bact full
  cases m with
  | straight => exact g.straight v w.first f
  | plane =>
    have z : ordinate J K p b = 0 := by_contra fun h => full (Or.inl (bact.ordinary h))
    exact g.plane v w.first z (fun e => ne (z.trans e.symm)) f

end
end Tame.Level
end

/-! ## Intrexagon.FullSigns -/
section

/-!
# From fixed access to both transverse signs

At a forward-facing mark, a one-sided bound on the transverse signal
bounds the ordinate on a whole neighborhood. Test just two vertical
directions to see that ordinary fullness implies signed fullness.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p a b c d t k : ℝ} {m : Mode}

theorem Bond.full_signs (f : Bond J K p a c) (h : OrdinaryFull J K p a c)
    : Full (level J K p k) a c := by
  constructor
  · by_contra n
    obtain ⟨u,w,ε,G,cu,cw,_,cg,r⟩ := h (0,1)
    have s := cu.eventually (not_frequently.mp (mt (near_plus f.low).mpr (not_or.mp n).1))
    have l := cw.eventually (not_frequently.mp (mt (near_minus f.high).mpr (not_or.mp n).2))
    have pos : ∀ᶠ i in atTop, 0 < (G i).2 := (continuous_snd.continuousAt.tendsto.comp cg).eventually (lt_mem_nhds one_pos)
    obtain ⟨i,⟨⟨⟨y,z⟩,g⟩,q,v⟩⟩ := (((s.and l).and pos).and r).exists
    have eq := congrArg Prod.snd v
    change (proj J K p (u i)).2 = (proj J K p (w i)).2 + ε i * (G i).2 at eq
    exact y ((le_of_not_gt z).trans_lt (show ordinate J K p (w i) < ordinate J K p (u i) by
      unfold ordinate; rw [eq]; exact lt_add_of_pos_right _ (mul_pos q g)))
  · simp only [Far,plus_neg,minus_neg]
    by_contra n
    obtain ⟨u,w,ε,G,cu,cw,_,cg,r⟩ := h (0,-1)
    have s := cu.eventually (not_frequently.mp (mt (near_minus f.low).mpr (not_or.mp n).1))
    have l := cw.eventually (not_frequently.mp (mt (near_plus f.high).mpr (not_or.mp n).2))
    have neg : ∀ᶠ i in atTop, (G i).2 < 0 := (continuous_snd.continuousAt.tendsto.comp cg).eventually (gt_mem_nhds (by norm_num : (-1:ℝ)<0))
    obtain ⟨i,⟨⟨⟨y,z⟩,g⟩,q,v⟩⟩ := (((s.and l).and neg).and r).exists
    have eq := congrArg Prod.snd v
    change (proj J K p (u i)).2 = (proj J K p (w i)).2 + ε i * (G i).2 at eq
    exact y ((show ordinate J K p (u i) < ordinate J K p (w i) by
      unfold ordinate; rw [eq]; exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg q g)).trans_le
        (le_of_not_gt z))

theorem CompletePair.signs (h : CompletePair J K p m a c) (f : Bond J K p a c)
    (e : ordinate J K p c = k) : Full (level J K p k) a c := by
  subst k
  exact h.elim (fun r => f.full_signs r) And.right

def Distinguished (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (k : ℝ) : Prop :=
  Signed m k ∧ (k = 0 ∨ k ∈ extrema (ordinate J K p))

theorem Distinguished.chosen (h : Distinguished J K p m k)
    (v : Regular J K p t m) (q : LevelChoices J K p m) (mi : b ∈ Ioo (p-1) p)
    (fb : front J K p b) (e : ordinate J K p b = k) : ∃ w, Chosen (layer J k) K p w := by
  rcases h.2 with rfl|x
  · rw [layer_zero]; exact ⟨t,v.v⟩
  exact q k h.1 x b mi fb e

theorem Bond.off_list (f : Bond J K p a c) (s : UseLevel J K p m)
    (nd : ¬ Distinguished J K p m (ordinate J K p c))
    (ord : m = .plane → OrdinaryFull J K p a c) : OrdinaryFull J K p a c := by
  cases m with
  | plane => exact ord rfl
  | straight =>
    by_contra n
    exact nd ⟨Or.inr rfl,Or.inr (weak_extreme (s rfl).1 (s rfl).2
      f.low f.high f.same f.lt.ne n)⟩

theorem nondist_zero (h : ¬ Distinguished J K p m k) : k ≠ 0 :=
  fun z => h ⟨Or.inl z,Or.inl z⟩

theorem StraddleB.off_list (bact : StraddleB J K p m b d) (s : UseLevel J K p m)
    (nd : ¬ Distinguished J K p m (ordinate J K p b)) : OrdinaryFull J K p d b := by
  apply bact.bond.off_list s nd
  rintro rfl
  exact bact.ordinary (nondist_zero nd)

end
end Tame.Level
end

/-! ## Intrexagon.SameGuard -/
section

/-!
# The guard rule on a distinguished level

These tests work with any two interleaved bonds on the level.
Only the test against a full forward pair needs backward activity.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p a b c d t k x : ℝ} {m : Mode} {s : Bool}

theorem Chosen.initial_guard (v : Chosen J K p t) (l : Linked J K a b c d p)
    (h : Initial (orients s (signal J K p)) b d)
    (n : Far (orients s (signal J K p)) d b)
    (f : Far (orients s (signal J K p)) a c) : Minor.HasCertificate K := by
  cases s with
  | true => exact v.rules.guard l h n f
  | false =>
    apply v.flip.rules.guard l.opposite <;> rw [opposite_signal] <;> assumption

theorem Chosen.full_guard (v : Chosen J K p t) (l : Linked J K a b c d p)
    (h : Full (signal J K p) d b) (f : Far (orients s (signal J K p)) a c)
    (m : x ∈ Ioo b d) (pos : 0 < orients s (signal J K p) x) :
    Minor.HasCertificate K := by
  obtain ⟨_,_,_,_,_,_,_,_,c0,_⟩ := l.two
  apply v.rules _ _ _ _ l
  cases s with
  | true => exact Or.inl (Support.after c0.level f h m.1 m.2 pos)
  | false => exact Or.inr (Support.after (by simp [c0.level]) f h.neg m.1 m.2 pos)

structure Shared (J : Camera) (K : Knot) (p a b c d k : ℝ) (m : Mode) : Prop
    extends Interlace J K p a b c d where
  signed : Signed m k
  onB : ordinate J K p b = k
  onF : ordinate J K p c = k
  anchor : ∃ t, Chosen (layer J k) K p t

theorem Interlace.shared (w : Interlace J K p a b c d)
    (v : Regular J K p t m) (q : LevelChoices J K p m)
    (eq : ordinate J K p b = ordinate J K p c)
    (h : Distinguished J K p m (ordinate J K p b)) :
    Shared J K p a b c d (ordinate J K p b) m := by
  refine ⟨w,h.1,rfl,eq.symm,h.chosen v q ?_ w.second.high rfl⟩
  obtain ⟨ab,bc,cd,dp,pa⟩ := w.order
  exact ⟨(sub_lt_iff_lt_add.mpr pa).trans ab,bc.trans (cd.trans dp)⟩

theorem Shared.link (w : Shared J K p a b c d k m) :
    Linked (layer J k) K a b c d p := w.second.link w.first w.order w.onB w.onF

theorem Shared.initial (w : Shared J K p a b c d k m)
    (h : Initial (orients s (level J K p k)) b d)
    (n : Far (orients s (level J K p k)) d b)
    (f : Far (orients s (level J K p k)) a c) : Minor.HasCertificate K := by
  obtain ⟨_,z⟩ := w.anchor
  exact z.initial_guard w.link h n f

theorem Shared.occurs (w : Shared J K p a b c d k m)
    (B : CompletePair J K p m d b) (f : Far (orients s (level J K p k)) a c)
    (mx : x ∈ Ioo b d) (pos : 0 < orients s (level J K p k) x) : Minor.HasCertificate K := by
  obtain ⟨_,z⟩ := w.anchor
  exact z.full_guard w.link (B.signs w.second w.onB) f mx pos

theorem Shared.active (w : Shared J K p a b c d k m)
    (B : StraddleB J K p m b d) (F : CompletePair J K p m a c) : Minor.HasCertificate K := by
  have h := F.signs w.first w.onF
  rcases B.act w.onB w.signed with ⟨i,n⟩|⟨i,n⟩
  · exact w.initial (s := true) i n h.1
  exact w.initial (s := false) i n h.2

end
end Tame.Level
end

/-! ## Intrexagon.ListedLines -/
section

/-!
# Rational tests for lines of projection

At a limit of open intervals on a line we can find rational marks on
that line as close as we like. The intervals themselves need not have
rational endpoints.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {E F : ℝ → Prop} {a b p t k : ℝ} {C : Set ℝ} {J : Camera} {K : Knot}
  {X L : ℝ → ℝ} {m : Mode}

def RationalFree (X L : ℝ → ℝ) (p : ℝ) :=
  ∀ i j : ℚ, L i ≠ L j → ∀ w, value X L w p = 0 → value X L w i = 0 → value X L w j ≠ 0

theorem rational_generic (cx : Continuous X) (cl : Continuous L)
    (miss : ∀ w, Dense {p : C | value X L w p ≠ 0}) :
    ∀ᶠ p : C in residual C, RationalFree X L p := by
  let S : Set (Set ℝ) := range (fun i : ℚ => {(i:ℝ)})
  have no {w : Line} {x : ℝ} (e : value X L w x = 0) : ¬ Varies X L w {x} x := by
    rintro ⟨h,_⟩
    obtain ⟨y,hy,q⟩ := h.exists
    exact q.ne ((show y = x from hy).symm ▸ e)
  filter_upwards [clean_generic cx cl (show S.Countable from countable_range _) miss] with q h
  intro i j d w p a b
  exact (h.one (mem_range_self i) (mem_range_self j) p d rfl rfl a b).elim (no a) (no b)

theorem RationalFree.trace (h : RationalFree X L p) (cl : Continuous L) {w : Line}
    (p0 : value X L w p = 0)
    (u : TraceOf (fun i => value X L w i = 0) a)
    (v : TraceOf (fun i => value X L w i = 0) b) : L a = L b := by
  by_contra ne
  obtain ⟨i,e,n⟩ := u.rational ((cl.tendsto _).eventually (eventually_ne_nhds ne))
  obtain ⟨j,f,d⟩ := v.rational ((cl.tendsto _).eventually (eventually_ne_nhds (Ne.symm n)))
  exact h i j d.symm w p0 e f

structure Listed (J : Camera) (K : Knot) (p : ℝ) (m : Mode) : Prop where
  horizontal : RationalFree (J.X ∘ K.curve) (J.L ∘ K.curve) p
  depth : m = .plane → RationalFree (J.L ∘ K.curve) (J.Y ∘ K.curve) p

theorem Setting.listed (h : Setting J K t C m) : ∀ᶠ p : C in residual C, Listed J K p m := by
  have l := J.L.continuous.comp K.continuous
  have s := rational_generic (J.X.continuous.comp K.continuous) l h.1.misses
  cases m with
  | straight =>
    exact s.mono fun _ e => ⟨e,by intro j; cases j⟩
  | plane =>
    have y (i) (m : i ∈ C) : J.Y (K.curve i) = J.Y (K.curve t) := by
      simpa [signal,ray,sub_eq_zero] using (h.1.level _ m).self_of_nhds
    let A : Camera := ⟨J.X,J.L,J.Y⟩
    have f : Faithful A := fun u x l y => h.1.faithful u l x y
    have md (w : Line) : Dense {p : C | value (J.L ∘ K.curve) (J.Y ∘ K.curve) w p ≠ 0} := by
      apply Dense.mono _ (f.miss (K := K) (I := Ioo t (t+1)) h.2 y
        (0,w.1*J.Y (K.curve t)+w.2))
      intro p hp
      simp only [mem_ofPred_eq,value,A,Function.comp_apply,y p p.property,zero_mul,sub_zero] at hp ⊢
      rwa [← sub_sub] at hp
    filter_upwards [s,rational_generic l (J.Y.continuous.comp K.continuous) md] with p i j
    exact ⟨i,fun _ => j⟩

theorem TraceOf.and' (h : TraceOf E a) (u : ∀ᶠ x in 𝓝 a, F x) :
    TraceOf (fun i => E i ∧ F i) a :=
  (Frequently.and_eventually h u.eventually_nhds).mono fun _ q => q.1.and q.2

theorem RationalFree.rev (h : RationalFree X L p) :
    RationalFree (fun u => X (-u)) (fun u => L (-u)) (-p) := by
  intro i j u w a b c
  apply h (-i) (-j) _ w
  · simpa only [value,neg_neg] using a
  · simpa only [value,Rat.cast_neg] using b
  · simpa only [value,Rat.cast_neg] using c
  simpa only [Rat.cast_neg] using u

theorem Listed.back (h : Listed J K p m) : Listed J K.back (-p) m :=
  ⟨h.horizontal.rev,fun e => (h.depth e).rev⟩

theorem Listed.split (h : Listed J K p m) (f : Faithful J) : Split J K p := by
  intro i j a b l r e
  apply h.horizontal i j (marks_differ f a b l r e) (through J K p (proj J K p i).1) (sub_self _)
  · rw [through_apply]
    exact sub_eq_zero.mpr l.horiz
  rw [through_apply,e]
  exact sub_eq_zero.mpr r.horiz

theorem Bond.depth_ne (h : Bond J K p a b) :
    (J.L ∘ K.curve) a ≠ (J.L ∘ K.curve) b := by
  intro e
  apply h.lt.ne
  simp only [alt,Placed.ray,map_sub,show J.L (K.curve a) = J.L (K.curve b) from e]

theorem Listed.flat_level (h : Listed J K p m) (r : Bond J K p a b)
    (u : TraceOf (fun i => ordinate J K p i = k) a)
    (v : TraceOf (fun i => ordinate J K p i = k) b)
    (e : ordinate J K p b = k) : Distinguished J K p m k := by
  by_cases z : k = 0
  · exact ⟨Or.inl z,Or.inl z⟩
  cases m with
  | straight =>
    obtain ⟨i,fi⟩ := Frequently.exists u
    exact ⟨Or.inr rfl,Or.inr (Or.inl ⟨i,fi.self_of_nhds,fi.mono fun _ a => a.le⟩)⟩
  | plane =>
    let w : Line := (k⁻¹,J.L (K.curve p)-k⁻¹*J.Y (K.curve p))
    have on (i) (g : ordinate J K p i = k ∧ front J K p i) :
        value (J.L ∘ K.curve) (J.Y ∘ K.curve) w i = 0 := by
      have l := g.2.level_iff.mpr g.1
      rw [level_apply,Placed.ray,map_sub,map_sub] at l
      simp only [value,w,Function.comp_apply]
      field_simp
      linarith
    have y := (h.depth rfl).trace (J.Y.continuous.comp K.continuous) (w := w) (sub_self _)
      ((u.and' (r.low.near tendsto_const_nhds tendsto_id).1).mono on)
      ((v.and' (r.high.near tendsto_const_nhds tendsto_id).1).mono on)
    have x := r.low.level_iff.mpr (r.on.trans e)
    have d := r.high.level_iff.mpr e
    simp only [level_apply,Placed.ray,map_sub,Function.comp_apply] at x d y
    apply False.elim
    apply r.depth_ne
    apply mul_left_cancel₀ z
    simp only [Function.comp_apply]
    rw [y] at x
    linarith only [x,d]

end
end Tame.Level
end

/-! ## Intrexagon.LineTrace -/
section

/-!
# Sloping lines, including limits of intervals

Three independent contacts in the closure of the open parts already
force a rational plane code. This works across disjoint intervals.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {X L Y : ℝ → ℝ} {a b c p t i : ℝ} {J : Camera} {K : Knot}
  {m : Mode} {V U W : Pt} {E : ℝ → Prop}

theorem det_chain (nz : V ≠ 0) (h : det V U = 0) (g : det V W = 0) :
    det U W = 0 := by
  have e := expand_det V U W
  rw [h,g,zero_smul,zero_smul,add_zero] at e
  exact (smul_eq_zero.mp e).resolve_right nz

theorem Split.other (s : Split J K p) (fa : front J K p a) (P : Pt) :
    ∃ᶠ u in 𝓝 a, proj J K p u ≠ P := by
  by_contra bad
  have e : ∀ᶠ u in 𝓝 a, proj J K p u = P := by simpa using not_frequently.mp bad
  obtain ⟨l,r,⟨la,ar⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (e.and (fa.near tendsto_const_nhds tendsto_id).1)
  obtain ⟨i,li,ir⟩ := exists_rat_btwn (la.trans ar)
  obtain ⟨j,ij,jr⟩ := exists_rat_btwn (lt_min ir (lt_add_one (i:ℝ)))
  obtain ⟨a,fi⟩ := sub ⟨li,ir⟩
  obtain ⟨b,fj⟩ := sub ⟨li.trans ij,(lt_min_iff.mp jr).1⟩
  exact s i j ij (lt_min_iff.mp jr).2 fi fj (a.trans b.symm)

theorem TraceOf.another (r : TraceOf E a) (s : Split J K p)
    (live : ∀ i, E i → front J K p i) (P : Pt) :
    ∃ b, E b ∧ TraceOf E b ∧ proj J K p b ≠ P := by
  obtain ⟨i,h⟩ := Frequently.exists r
  obtain ⟨b,ne,f⟩ := ((Split.other s (live _ h.self_of_nhds) P).and_eventually h.eventually_nhds).exists
  exact ⟨b,f.self_of_nhds,trace_here f,ne⟩

theorem det_horizontal (vx : V.1 ≠ 0) (vy : V.2 = 0) (h : det V U = 0) : U.2 = 0 :=
  (mul_eq_zero.mp (by simpa only [det,vy,zero_mul,sub_zero] using h :
    V.1*U.2 = 0)).resolve_left vx

theorem Bond.traces (f : Bond J K p a c) (ff : Faithful J) (av : Avoid J K p p) (h : Listed J K p m)
    (nz : V ≠ 0)
    (a' : TraceOf (fun i => det V (proj J K p i - proj J K p c) = 0) a)
    (c' : TraceOf (fun i => det V (proj J K p i - proj J K p c) = 0) c) :
    V.2 = 0 ∧ Distinguished J K p m (ordinate J K p c) := by
  have e : V.2 = 0 := by
    by_contra n
    have r := a'.and' (f.low.near tendsto_const_nhds tendsto_id).1
    have w := c'.and' (f.high.near tendsto_const_nhds tendsto_id).1
    obtain ⟨b,⟨hb,fb⟩,b',off⟩ := r.another (h.split ff) (fun _ g => g.2)
      (proj J K p c)
    have ne : ordinate J K p b ≠ ordinate J K p c := by
      intro q
      apply off
      apply Prod.ext _ q
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show V.2 * ((proj J K p b).1 - (proj J K p c).1) = 0 from
        (sub_eq_zero.mp hb).symm.trans (by rw [Prod.snd_sub,show (proj J K p b).2 =
          (proj J K p c).2 from q,sub_self,mul_zero]))).resolve_left n
    exact f.no_three av ne fb r b' w (fun _ z => z.2) (fun _ z => det_chain nz hb z.1)
  have x : V.1 ≠ 0 := fun u => nz (Prod.ext u e)
  exact ⟨e,h.flat_level f (a'.mono fun _ z => sub_eq_zero.mp (det_horizontal x e z))
    (c'.mono fun _ z => sub_eq_zero.mp (det_horizontal x e z)) rfl⟩

end
end Tame.Level
end

/-! ## Intrexagon.ApartGuard -/
section

/-!
# Every interleaving except the remaining ordinary fourfold fiber

The test also applies to the ends of two different intervals on one
line. In a short target that line can only be a distinguished level.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t i : ℝ} {J : Camera} {K : Knot} {m : Mode} {V U W : Pt}

theorem det_shift (e : det V (W - U) = 0) (A : Pt) :
    det V (A - W) = det V (A - U) := by
  rw [det_sub_target A W U,e,sub_zero]

/-- A common interface for the planar and general viewing arguments. -/
structure LineLaw (J : Camera) (K : Knot) (p : ℝ) (m : Mode) : Prop where
  faithful : Faithful J
  split : Split J K p
  traced : ∀ {a c : ℝ} {V U : Pt}, Bond J K p a c → V ≠ 0 →
    det V (proj J K p c - U) = 0 →
    TraceOf (fun i => det V (proj J K p i - U) = 0) a →
    TraceOf (fun i => det V (proj J K p i - U) = 0) c →
    V.2 = 0 ∧ Distinguished J K p m (ordinate J K p c)

theorem Listed.lines (h : Listed J K p m) (ff : Faithful J) (av : Avoid J K p p) :
    LineLaw J K p m := by
  refine ⟨ff,h.split ff,?_⟩
  intro a c V U f nz on ha hc
  exact f.traces ff av h nz (ha.mono fun _ r => (det_shift on _).trans r)
    (hc.mono fun _ r => (det_shift on _).trans r)

theorem Regular.lines (v : Regular J K p t m) (h : Listed J K p m) : LineLaw J K p m :=
  h.lines v.v.faithful v.avoid_self

theorem Bond.outside_ray (f : Bond J K p a c) (w : LineLaw J K p m)
    (ac : a < c) (nz : V ≠ 0)
    (ordinary : ¬ Distinguished J K p m (ordinate J K p c)) :
    ∃ i ∈ Ioo a c, det V (proj J K p i - proj J K p c) ≠ 0 := by
  by_contra! all
  exact ordinary (w.traced f nz (U := proj J K p c) (by simp [det]) (trace_Ioo ac all (left_mem_Icc.mpr ac.le))
    (trace_Ioo ac all (right_mem_Icc.mpr ac.le))).2

theorem Interlace.apart (w : Interlace J K p a b c d) (h : LineLaw J K p m)
    (ne : proj J K p b ≠ proj J K p c)
    (ordinary : ¬ Distinguished J K p m (ordinate J K p c))
    (F : OrdinaryFull J K p a c) (B : OrdinaryFull J K p d b) : Minor.HasCertificate K := by
  obtain ⟨ab,bc,cd,dp,pa⟩ := w.order
  obtain ⟨u,⟨au,uc⟩,off⟩ := w.first.outside_ray h (ab.trans bc) (sub_ne_zero.mpr ne) ordinary
  have z : Opens (proj J K p b) (proj J K p u) (proj J K p c)
      (proj J K p u - proj J K p c) :=
    ⟨1,1,one_pos,one_pos,by rw [one_smul,one_smul,sub_add_sub_cancel]⟩
  exact interleave ab bc cd dp pa au uc w.first.low w.second.high (w.inside _ ⟨au,uc⟩)
    w.first.high w.second.low w.first.lt w.second.lt w.second.same off z (B _) (Or.inl (F.room _))

def Fourfold (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  ∀ {a b c d}, Interlace J K p a b c d → proj J K p b = proj J K p c →
    ¬ Distinguished J K p m (ordinate J K p c) →
    OrdinaryFull J K p a c → OrdinaryFull J K p d b → Minor.HasCertificate K

theorem CompletePair.off_list (F : CompletePair J K p m a c)
    (h : ¬ Distinguished J K p m (ordinate J K p c))
    (s : UseLevel J K p m) (f : Bond J K p a c) : OrdinaryFull J K p a c :=
  F.fixed s f (fun _ => nondist_zero h)

theorem Interlace.unlisted (w : Interlace J K p a b c d) (v : Regular J K p t m)
    (h : Listed J K p m) (ff : Fourfold J K p m)
    (ordinary : ¬ Distinguished J K p m (ordinate J K p c))
    (F : CompletePair J K p m a c) (B : OrdinaryFull J K p d b) : Minor.HasCertificate K := by
  have f := F.off_list ordinary v.multi w.first
  exact (eq_or_ne (proj J K p b) (proj J K p c)).elim (fun e => ff w e ordinary f B)
    (fun n => w.apart (v.lines h) n ordinary f B)

theorem Interlace.full_active (w : Interlace J K p a b c d) (v : Regular J K p t m)
    (h : Listed J K p m) (q : LevelChoices J K p m) (ff : Fourfold J K p m)
    (F : CompletePair J K p m a c) (B : StraddleB J K p m b d) : Minor.HasCertificate K := by
  by_cases e : ordinate J K p b = ordinate J K p c
  · by_cases l : Distinguished J K p m (ordinate J K p b)
    · exact (w.shared v q e l).active B F
    exact w.unlisted v h ff (e ▸ l) F (B.off_list v.multi l)
  exact w.different v q e B (F.permit (sub_ne_zero.mpr e))

end
end Tame.Level
end

/-! ## Intrexagon.SectionSign -/
section

/-!
# A missed interval of chord intersections has a common side

In coordinates along and across a line, write the curve as (A,H).
An omitted gap of radius δ about the origin says each transverse
chord passes to one side. The unnormalized score has no denominator,
so it is continuous even at the line. A minimum of three functions
propagates the side without choosing components of the curve.
-/
namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

def score (A H : ℝ → ℝ) (δ i j : ℝ) := H i * (A j + δ) - H j * (A i + δ)

def Gap (A H : ℝ → ℝ) (S : Set ℝ) (δ : ℝ) :=
  ∀ i ∈ S, 0 < H i → ∀ j ∈ S, H j < 0 → score A H δ i j < 0 ∨ score (-A) H δ i j < 0

def Below (A H : ℝ → ℝ) (S : Set ℝ) (δ : ℝ) :=
  ∀ i ∈ S, 0 < H i → ∀ j ∈ S, H j < 0 → score A H δ i j < 0

variable {A H : ℝ → ℝ} {S : Set ℝ} {i j k u δ : ℝ}

theorem turn (A H : ℝ → ℝ) (δ i j : ℝ) :
    score A (-H) δ j i = score A H δ i j := by simp only [score,Pi.neg_apply]; ring

theorem Gap.turn_over (g : Gap A H S δ) : Gap A (-H) S δ := by
  intro i a h j b w
  rw [turn,turn]
  exact g _ b (by simpa using w) _ a (by simpa using h)

theorem Gap.flip (g : Gap A H S δ) : Gap (-A) H S δ := by
  intro i a h j b w
  rw [neg_neg]
  exact (g i a h j b w).symm

theorem strict (d : 0 < δ) (p : 0 < H i) (n : H j < 0) (x : score A H δ i j ≤ 0) :
    0 < score (-A) H δ i j := by
  have e : score A H δ i j + score (-A) H δ i j = 2 * δ * (H i-H j) := by
    simp only [score,Pi.neg_apply]; ring
  linarith only [x,e,mul_pos (mul_pos two_pos d) (sub_pos.mpr (n.trans p))]

theorem Gap.strict_left (g : Gap A H S δ) (d : 0 < δ) (a : i ∈ S)
    (p : 0 < H i) (b : j ∈ S) (n : H j < 0)
    (x : score A H δ i j ≤ 0) : score A H δ i j < 0 :=
  (g i a p j b n).resolve_right (strict d p n x).not_gt

theorem opposing_at_zero (d : 0 < δ) (z : H i = 0) (j0 : H j < 0) (k0 : H k < 0)
    (q : score A H δ i j ≤ 0) (r : score (-A) H δ i k ≤ 0) : False := by
  simp only [score,z,zero_mul,zero_sub,neg_nonpos,Pi.neg_apply] at q r
  have v := nonpos_of_mul_nonneg_right q j0
  have w := nonpos_of_mul_nonneg_right r k0
  linarith only [v,w,d]

theorem continuous_score (ca : ContinuousOn A S) (ch : ContinuousOn H S) (δ j : ℝ) :
    ContinuousOn (fun i => score A H δ i j) S :=
  (ch.mul continuousOn_const).sub (continuousOn_const.mul (ca.add continuousOn_const))

theorem Gap.row (g : Gap A H S δ) (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0)
    (c : k ∈ S) (m : H k < 0) (x : score A H δ i j < 0) : score A H δ i k < 0 := by
  by_contra f
  have y := (g i a p k c m).resolve_left f
  let R := fun t => min (H t) (min (-score A H δ t j) (-score (-A) H δ t k))
  have cr : ContinuousOn R S :=
    ch.inf ((continuous_score ca ch δ j).neg.inf (continuous_score ca.neg ch δ k).neg)
  have hi : 0 < R i := lt_min p (lt_min (neg_pos.mpr x) (neg_pos.mpr y))
  have hj : R j < 0 := lt_of_le_of_lt (min_le_left _ _) n
  obtain ⟨t,mt,z⟩ := conn.intermediate_value b a cr (show (0:ℝ) ∈ Icc (R j) (R i) from
    ⟨hj.le,hi.le⟩)
  have w : 0 ≤ R t := z.ge
  simp only [R,le_min_iff,neg_nonneg] at w
  rcases w.1.eq_or_lt with h|h
  · exact opposing_at_zero d h.symm n m w.2.1 w.2.2
  have s := g.strict_left d mt h b n w.2.1
  have u := g.flip.strict_left d mt h c m w.2.2
  exact (show 0 < R t from lt_min h (lt_min (neg_pos.mpr s) (neg_pos.mpr u))).ne' z

theorem Gap.extend (g : Gap A H S δ) (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0)
    (x : score A H δ i j < 0) : Below A H S δ := by
  intro u mu pu v mv nv
  rw [← turn]
  apply g.turn_over.row d conn ca ch.neg mv (by simpa using nv) a (by simpa using p)
    mu (by simpa using pu)
  rw [turn]
  exact g.row d conn ca ch a p b n mv nv x

theorem Gap.common (g : Gap A H S δ) (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0) :
    Below A H S δ ∨ Below (-A) H S δ :=
  (g i a p j b n).imp (g.extend d conn ca ch a p b n) (g.flip.extend d conn ca.neg ch a p b n)

end
end Tame.Section
end

/-! ## Intrexagon.SectionBound -/
section

/-!
# Separation at a missed gap

Opposite pairs bound a common slope from above and below. The spare
margin δ forces any point on the separating line to belong locally to
the axis. If such a hit is excluded the separation is strict.
-/
namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

def Clear (A H : ℝ → ℝ) (S : Set ℝ) :=
  ∀ i ∈ S, A i = 0 → (∀ᶠ v in 𝓝[S] i, H v = 0) → False

def StrictBound (A H : ℝ → ℝ) (S : Set ℝ) :=
  ∃ M : ℝ, ∀ i ∈ S, A i < M * H i

variable {A H : ℝ → ℝ} {S : Set ℝ} {i j u δ : ℝ}

theorem Clear.neg (h : Clear A H S) : Clear (-A) H S :=
  fun i m a => h i m (neg_eq_zero.mp a)

theorem ratio_le (hi : 0 < H i) (hj : H j < 0) (s : score A H δ i j < 0) :
    (A i + δ) / H i ≤ (A j + δ) / H j := by
  rw [div_le_iff₀ hi,div_mul_eq_mul_div,le_div_iff_of_neg hj]
  unfold score at s
  linarith only [s]

theorem Below.slope (h : Below A H S δ)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0) :
    ∃ M : ℝ, ∀ u ∈ S, H u ≠ 0 → A u + δ ≤ M * H u := by
  let G := {r | ∃ t ∈ S, 0 < H t ∧ (A t + δ) / H t = r}
  have upper {v} (m : v ∈ S) (nv : H v < 0) : (A v + δ) / H v ∈ upperBounds G := by
    rintro _ ⟨t,mt,pt,rfl⟩
    exact ratio_le pt nv (h t mt pt v m nv)
  have ub : BddAbove G := ⟨_,upper b n⟩
  have ne : G.Nonempty := ⟨_,i,a,p,rfl⟩
  refine ⟨sSup G,?_⟩
  intro t mt d
  rcases lt_or_gt_of_ne d with x|x
  · exact (le_div_iff_of_neg x).mp (csSup_le ne (upper mt x))
  exact (div_le_iff₀ x).mp (le_csSup ub ⟨t,mt,x,rfl⟩)

theorem Below.bound (h : Below A H S δ) (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S) (r : Clear A H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0) :
    StrictBound A H S := by
  obtain ⟨M,q⟩ := h.slope a p b n
  let F := fun x => A x - M * H x
  have cf : ContinuousOn F S := ca.sub (continuousOn_const.mul ch)
  have left : F i < 0 := sub_neg.mpr ((lt_add_of_pos_right _ d).trans_le (q _ a p.ne'))
  refine ⟨M,fun t mt => ?_⟩
  by_contra bad
  have right : 0 ≤ F t := sub_nonneg.mpr (le_of_not_gt bad)
  obtain ⟨u,mu,e⟩ := conn.intermediate_value a mt cf (show (0:ℝ) ∈ Icc (F i) (F t) from
    ⟨left.le,right⟩)
  have flat : ∀ᶠ v in 𝓝[S] u, H v = 0 := by
    have lt : -δ < F u := by rw [e]; exact neg_neg_of_pos d
    filter_upwards [self_mem_nhdsWithin,(cf u mu).eventually (lt_mem_nhds lt)] with v s f
    by_contra x
    have qv := q v s x
    unfold F at f
    linarith only [qv,f]
  have hz : H u = 0 := flat.self_of_nhdsWithin mu
  exact r u mu (by simpa only [F,hz,mul_zero,sub_zero] using e) flat

theorem transverse (d : 0 < δ) (conn : IsPreconnected S)
    (ca : ContinuousOn A S) (ch : ContinuousOn H S) (r : Clear A H S)
    (a : i ∈ S) (p : 0 < H i) (b : j ∈ S) (n : H j < 0)
    (l : ¬ StrictBound A H S) (u : ¬ StrictBound (-A) H S) :
    ∃ i ∈ S, 0 < H i ∧ ∃ j ∈ S, H j < 0 ∧ 0 ≤ score A H δ i j ∧ 0 ≤ score (-A) H δ i j := by
  by_contra! bad
  have g : Gap A H S δ := by
    intro x mx px y my ny
    exact or_iff_not_imp_left.mpr fun f => bad x mx px y my ny (le_of_not_gt f)
  rcases g.common d conn ca ch a p b n with v|v
  · exact l (v.bound d conn ca ch r a p b n)
  exact u (v.bound d conn ca.neg ch r.neg a p b n)

end
end Tame.Section
end

/-! ## Intrexagon.AxialCoordinates -/
section

/-!
# Coordinates for a cut in the interior of a planar convex hull
-/
namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

def along (V T P : Pt) := V.1*(P.1-T.1)+V.2*(P.2-T.2)
def across (V T P : Pt) := det (P-T) V
def norm2 (V : Pt) := V.1^2+V.2^2
def point (C V : Pt) (s : ℝ) := C+s • V

variable {F G : Pt → ℝ} {f : ℝ → Pt} {S : Set ℝ} {V T P C : Pt} {M u : ℝ}

theorem no_bound (L Y : Pt →ₗ[ℝ] ℝ) (m : T ∈ convexHull ℝ (f '' S)) :
    ¬ StrictBound (fun i => L (f i - T)) (fun i => Y (f i - T)) S := by
  rintro ⟨b,h⟩
  let Z := L - b • Y
  have sub : f '' S ⊆ {x | Z x < Z T} := by
    rintro _ ⟨i,mi,rfl⟩
    change Z (f i) < Z T
    rw [← sub_neg,← map_sub]
    exact sub_neg.mpr (h i mi)
  exact lt_irrefl (Z T) (convexHull_min sub (convex_halfSpace_lt Z.isLinear _) m)

/-- Every linear coordinate with a positive direction takes a positive
value relative to an interior point on some original mark. -/
theorem positive_mark (m : T ∈ interior (convexHull ℝ (f '' S)))
    (Y : Pt →ₗ[ℝ] ℝ) (d : 0 < Y V) : ∃ i ∈ S, 0 < Y (f i - T) := by
  by_contra! h
  have sub : f '' S ⊆ {x | Y x ≤ Y T} := by
    rintro _ ⟨i,mi,rfl⟩
    change Y (f i) ≤ Y T
    simpa only [map_sub,sub_nonpos] using h i mi
  have c : Continuous (point T V) := by unfold point; fun_prop
  have g := (c.tendsto 0).eventually (isOpen_interior.mem_nhds
    (show point T V 0 ∈ interior (convexHull ℝ (f '' S)) from by simpa [point] using m))
  obtain ⟨x,a,p⟩ := ((g.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have le : Y (point T V x) ≤ Y T :=
    convexHull_min sub (convex_halfSpace_le Y.isLinear _) (interior_subset a)
  rw [point,map_add,map_smul,smul_eq_mul,add_le_iff_nonpos_right] at le
  exact le.not_gt (mul_pos p d)

theorem resolve (nz : det V W ≠ 0) (X : Pt) :
    C + (det (X-C) W / det V W) • V + (det V (X-C) / det V W) • W = X := by
  rw [add_assoc,div_eq_inv_mul,div_eq_inv_mul,← smul_smul,← smul_smul,← smul_add,
    expand_det,inv_smul_smul₀ nz,add_sub_cancel]

theorem across_eq (V T : Pt) : across V T = fun P => Graph.form V.2 (-V.1) (P-T) := by
  funext P
  exact det_form _ _

theorem norm2_pos (n : V ≠ 0) : 0 < norm2 V := by
  by_cases a : V.1 = 0
  · have b : V.2 ≠ 0 := fun h => n (Prod.ext a h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero b)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)

theorem along_norm (V : Pt) : Graph.form V.1 V.2 V = norm2 V := by
  simp only [Graph.form_apply,norm2,sq]

theorem coordinates (n : V ≠ 0) (a : along V T P = 0) (b : across V T P = 0) : P = T := by
  have nz : det (V.2,-V.1) V ≠ 0 := by
    simpa only [det,neg_mul,sub_neg_eq_add,add_comm,norm2,sq] using (norm2_pos n).ne'
  have e : det (V.2,-V.1) (P-T) = 0 := by
    simpa only [det,neg_mul,sub_neg_eq_add,Prod.fst_sub,Prod.snd_sub,add_comm,along] using a
  have k := resolve (C := T) nz P
  rw [e,show det (P-T) V = 0 from b,zero_div,zero_smul,zero_smul,add_zero,add_zero] at k
  exact k.symm

theorem across_point (V C : Pt) (s : ℝ) (P : Pt) :
    across V (point C V s) P = across V C P := by
  have e : Graph.form V.2 (-V.1) V = 0 := by
    rw [Graph.form_apply,neg_mul,mul_comm,add_neg_cancel]
  simp only [across_eq,point,← sub_sub,map_sub,map_smul,e,smul_zero,sub_zero]

theorem interior_sides (n : V ≠ 0) (m : T ∈ interior (convexHull ℝ (f '' S))) :
    (∃ i ∈ S, 0 < across V T (f i)) ∧ (∃ j ∈ S, across V T (f j) < 0) := by
  let Y := Graph.form V.2 (-V.1)
  have p : 0 < Y (V.2,-V.1) := by
    simpa only [Y,Graph.form_apply,neg_mul_neg,add_comm,norm2,sq] using norm2_pos n
  rw [across_eq]
  refine ⟨positive_mark m Y p,?_⟩
  simpa only [LinearMap.neg_apply,neg_pos] using
    positive_mark m (-Y) (V := -(V.2,-V.1)) (by rw [LinearMap.neg_apply,map_neg,neg_neg]; exact p)

def CleanCut (f : ℝ → Pt) (S : Set ℝ) (V T : Pt) :=
  ∀ i ∈ S, f i = T → (∀ᶠ v in 𝓝[S] i, across V T (f v) = 0) → False

theorem CleanCut.clear (r : CleanCut f S V T) (n : V ≠ 0) :
    Clear (along V T ∘ f) (across V T ∘ f) S :=
  fun i m a b => r i m (coordinates n a (b.self_of_nhdsWithin m)) b

theorem cut_chord (cf : ContinuousOn f S) (s : IsPreconnected S)
    (n : V ≠ 0) (m : T ∈ interior (convexHull ℝ (f '' S)))
    (r : CleanCut f S V T) (pos : 0 < u) :
    ∃ i ∈ S, 0 < across V T (f i) ∧ ∃ j ∈ S, across V T (f j) < 0 ∧
      0 ≤ score (along V T ∘ f) (across V T ∘ f) u i j ∧
      0 ≤ score (-(along V T ∘ f)) (across V T ∘ f) u i j := by
  obtain ⟨⟨i,a,p⟩,⟨j,b,h⟩⟩ := interior_sides n m
  have ca : Continuous (along V T) := by unfold along; fun_prop
  have ch : Continuous (across V T) := by unfold across det; fun_prop
  have mem := interior_subset m
  refine transverse pos s (ca.comp_continuousOn cf) (ch.comp_continuousOn cf)
    (r.clear n) a p b h ?_ ?_
  · rw [across_eq]
    exact no_bound (Graph.form V.1 V.2) (Graph.form V.2 (-V.1)) mem
  rw [across_eq]
  exact no_bound (-(Graph.form V.1 V.2)) (Graph.form V.2 (-V.1)) mem

end
end Tame.Section
end

/-! ## Intrexagon.SectionCross -/
section

/-!
# A high transverse chord near a selected interior cut

The intercept is t/(f+s) in the determinant notation of Chord.Cross.
The height comparison is obtained before division, so that it remains
independent of how shallow the crossing angle is.
-/
namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

variable {V B X C D : Pt} {i j b x c d h u w : ℝ} {P : ℝ → Pt} {S : Set ℝ}

theorem along_point (V C : Pt) (u : ℝ) (P : Pt) :
    along V (point C V u) P = along V C P - u * norm2 V := by
  let L := Graph.form V.1 V.2
  have e : L V = norm2 V := along_norm V
  change L (P-(C+u • V)) = L (P-C) - _
  rw [← sub_sub,map_sub,map_smul,e,smul_eq_mul]

theorem intercept (V B X C : Pt) :
    across V C B * along V C X - across V C X * along V C B = t B X C * norm2 V := by
  let L := Graph.form V.1 V.2
  have e : L V = norm2 V := along_norm V
  have a := congrArg L (expand_det (B-C) V (X-C))
  rw [map_add,map_smul,map_smul,map_smul,e,det_turn V (X-C),smul_eq_mul,smul_eq_mul,
    smul_eq_mul,neg_mul,neg_add_eq_sub] at a
  exact a

theorem encircle (nz : V ≠ 0) (p : 0 < across V (point C V u) (P i))
    (n : across V (point C V u) (P j) < 0)
    (lo : 0 ≤ score (along V (point C V u) ∘ P) (across V (point C V u) ∘ P)
      (w*norm2 V) i j)
    (hi : 0 ≤ score (-(along V (point C V u) ∘ P)) (across V (point C V u) ∘ P)
      (w*norm2 V) i j) :
    t (P i) (P j) C / (across V C (P i) - across V C (P j)) ∈ Icc (u-w) (u+w) := by
  simp only [score,Pi.neg_apply,Function.comp_apply,across_point,along_point] at lo hi p n
  have h := sub_pos.mpr (n.trans p)
  have e := intercept V (P i) (P j) C
  constructor
  · apply (le_div_iff₀ h).mpr
    apply le_of_mul_le_mul_right _ (norm2_pos nz)
    linarith only [lo,e]
  apply (div_le_iff₀ h).mpr
  apply le_of_mul_le_mul_right _ (norm2_pos nz)
  linarith only [hi,e]

def safe (c d h v : ℝ) := 0 < v ∧ v < 1 ∧ v*d+(1-v)*c < h

theorem safe_near (z : safe c d h u) :
    ∃ w > 0, ∀ v ∈ Icc (u-w) (u+w), safe c d h v := by
  have g : Continuous (fun v : ℝ => v*d+(1-v)*c) := by fun_prop
  have m : ∀ᶠ v in 𝓝 u, safe c d h v :=
    (lt_mem_nhds z.1 : ∀ᶠ v in 𝓝 u, 0 < v).and
      ((gt_mem_nhds z.2.1 : ∀ᶠ v in 𝓝 u, v < 1).and ((g.tendsto _).eventually
        (gt_mem_nhds z.2.2)))
  obtain ⟨w,p,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  rw [Real.closedBall_eq_Icc] at k
  exact ⟨w,p,fun _ v => k v⟩

theorem high (hb : h < b) (hx : h < x) (a : 0 < f B C D) (g : 0 < s X C D)
    (z : safe c d h (t B X C / (f B C D + s X C D))) : Cross B X C D b x c d := by
  let M := f B C D + s X C D
  have pos : 0 < M := add_pos a g
  have tpos := (div_pos_iff_of_pos_right pos).mp z.1
  have qpos : 0 < q B X C D :=
    sub_pos.mpr ((div_lt_one pos).mp z.2.1)
  refine ⟨mul_pos a ?_,mul_pos a g,mul_pos a tpos,mul_pos a qpos⟩
  have k := mul_lt_mul_of_pos_right z.2.2 pos
  change (t B X C / M * d + (1-t B X C / M)*c) * M < h * M at k
  rw [add_mul,mul_right_comm,div_mul_cancel₀ _ pos.ne',mul_right_comm _ c,sub_mul,
    one_mul,div_mul_cancel₀ _ pos.ne',mul_comm _ d,mul_comm _ c] at k
  unfold r
  rw [sub_pos,lt_sub_iff_add_lt']
  exact k.trans (by
    rw [show h * M = h * f B C D + h * s X C D from mul_add _ _ _]
    exact add_lt_add (mul_lt_mul_of_pos_right hx a) (mul_lt_mul_of_pos_right hb g))

theorem high_chord (cf : ContinuousOn P S) (l : IsPreconnected S) (ne : D ≠ C)
    (m : point C (D-C) u ∈ interior (convexHull ℝ (P '' S)))
    (r : CleanCut P S (D-C) (point C (D-C) u)) (z : safe c d h u)
    {Z : ℝ → ℝ} (highs : ∀ i ∈ S, h < Z i) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Cross (P i) (P j) C D (Z i) (Z j) c d := by
  have nz := sub_ne_zero.mpr ne
  obtain ⟨w,wp,q⟩ := safe_near z
  obtain ⟨i,ai,p,j,bj,n,lo,hi⟩ := cut_chord cf l nz m r (mul_pos wp (norm2_pos nz))
  have g := q _ (encircle nz p n lo hi)
  refine ⟨i,ai,j,bj,by rintro rfl; exact p.not_gt n,?_⟩
  rw [across_point] at p n
  apply high (highs _ ai) (highs _ bj) p (neg_pos.mpr n)
  simpa only [f,s,across,sub_eq_add_neg] using g

end
end Tame.Section
end

/-! ## Intrexagon.CleanSection -/
section

/-!
# Choosing the cut just before the low end

The image of the trace on a closed interval is compact. A low end
outside it supplies an open range of clean cuts approaching that end.
-/
namespace Tame.Section
open Set Filter Topology Chord Level
noncomputable section

variable {S : Set ℝ} {E : ℝ → Prop} {i L R u c d h : ℝ} {C D : Pt} {P : ℝ → Pt}

theorem closed_trace (E : ℝ → Prop) : IsClosed {i | TraceOf E i} := by
  have e : {i | TraceOf E i} = closure {x | ∀ᶠ u in 𝓝 x, E u} := by
    ext i
    rw [Set.mem_ofPred_eq,mem_closure_iff_frequently]; rfl
  rw [e]
  exact isClosed_closure

theorem within_trace (lt : L < R) (m : i ∈ Icc L R) (g : ∀ᶠ x in 𝓝[Icc L R] i, E x) :
    TraceOf E i := by
  have v : ∃ᶠ x in 𝓝 i, x ∈ Ioo L R :=
    mem_closure_iff_frequently.mp (by rwa [closure_Ioo lt.ne])
  apply (v.and_eventually (eventually_nhdsWithin_iff.mp g).eventually_nhds).mono
  intro x h
  filter_upwards [isOpen_Ioo.mem_nhds h.1,h.2] with y r s
  exact s (Ioo_subset_Icc_self r)

def FreeAt (P : ℝ → Pt) (S : Set ℝ) (C D : Pt) :=
  ∀ i ∈ S, P i = D → ¬ TraceOf (fun u => across (D-C) C (P u) = 0) i

theorem clean_near (cf : ContinuousOn P (Icc L R)) (lt : L < R)
    (e : FreeAt P (Icc L R) C D) :
    ∀ᶠ u in 𝓝 1, CleanCut P (Icc L R) (D-C) (point C (D-C) u) := by
  let E := fun u => across (D-C) C (P u) = 0
  let A := Icc L R ∩ {i | TraceOf E i}
  have ca : IsCompact A := isCompact_Icc.inter_right (closed_trace E)
  have cl := (ca.image_of_continuousOn (cf.mono inter_subset_left)).isClosed
  have miss : point C (D-C) 1 ∈ (P '' A)ᶜ := by
    rw [point,one_smul,add_sub_cancel]
    rintro ⟨i,⟨mi,tr⟩,eq⟩
    exact e i mi eq tr
  have cp : Continuous (point C (D-C)) := by unfold point; fun_prop
  filter_upwards [(cp.tendsto _).eventually (cl.isOpen_compl.mem_nhds miss)] with u n
  intro i m a g
  apply n
  refine ⟨i,⟨m,within_trace lt m ?_⟩,a⟩
  exact g.mono fun _ y => (across_point _ _ _ _).symm.trans y

theorem close_chord (cf : ContinuousOn P (Icc L R)) (lt : L < R) (ne : D ≠ C)
    (e : FreeAt P (Icc L R) C D) (m : D ∈ interior (convexHull ℝ (P '' Icc L R)))
    (c : ℝ) (dh : d < h) {Z : ℝ → ℝ} (highs : ∀ i ∈ Icc L R, h < Z i) :
    ∃ i ∈ Icc L R, ∃ j ∈ Icc L R, i ≠ j ∧ Cross (P i) (P j) C D (Z i) (Z j) c d := by
  have cp : Continuous (point C (D-C)) := by unfold point; fun_prop
  have v : ∀ᶠ u in 𝓝 1, point C (D-C) u ∈ interior (convexHull ℝ (P '' Icc L R)) :=
    (cp.tendsto _).eventually (isOpen_interior.mem_nhds
      (by simpa only [point,one_smul,add_sub_cancel] using m))
  have f : Continuous (fun u => u*d + (1-u)*c) := by fun_prop
  have b : ∀ᶠ u in 𝓝 (1:ℝ), u*d + (1-u)*c < h :=
    (f.tendsto _).eventually (gt_mem_nhds (by simpa using dh))
  have r : ∃ᶠ u in 𝓝 (1:ℝ), u < 1 := by
    exact mem_closure_iff_frequently.mp (show (1:ℝ) ∈ closure (Iio (1:ℝ)) by simp)
  obtain ⟨u,⟨⟨⟨⟨g,i⟩,n⟩,a⟩,w⟩⟩ :=
    ((((r.and_eventually v).and_eventually b).and_eventually (clean_near cf lt e)).and_eventually
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).exists
  exact high_chord cf isPreconnected_Icc ne i a ⟨w,g,n⟩ highs

end
end Tame.Section
end

/-! ## Intrexagon.FreeDirection -/
section

/-!
# A free joining line near an ordinary low end

Use persistence only for a countable family of incidence tests at
rational marks. Even when a direction is forced, a second point of
the fiber cannot be a limit of intervals in the same direction.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {b d p i L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {V W C : Pt}

def PersistentLine (J : Camera) (K : Knot) (p : ℝ) (C : Pt) (d : ℝ) :=
  ∀ i : ℚ, det (proj J K p i-C) (proj J K p d-C) = 0 →
    ∀ᶠ x in 𝓝 d, det (proj J K p i-C) (proj J K p x-C) = 0

theorem view_ct (h : front J K p i) : ContinuousAt (proj J K p) i :=
  (h.near tendsto_const_nhds tendsto_id).2.2

theorem alt_ct (h : front J K p i) : ContinuousAt (alt J K p) i :=
  (h.near tendsto_const_nhds tendsto_id).2.1

theorem persist_direction (J : Camera) (K : Knot) (p : ℝ) (C : Pt) :
    ∀ᶠ d in residual ℝ, front J K p d → PersistentLine J K p C d := by
  let E (i : ℚ) := {x | det (proj J K p i-C) (proj J K p x-C) = 0}
  filter_upwards [eventually_countable_forall.mpr
    (fun i => Generic.persists (isClosed_closure (s := E i)))] with d s fd i h
  filter_upwards [s i (subset_closure (show d ∈ E i from h)),
    (fd.near tendsto_const_nhds tendsto_id).1] with x mx fx
  by_contra n
  have cf : ContinuousAt (fun u => det (proj J K p i-C) (proj J K p u-C)) x := by
    have f := view_ct fx
    unfold det
    fun_prop
  obtain ⟨_,e,b⟩ := ((mem_closure_iff_frequently.mp mx).and_eventually
    (cf.eventually_ne n)).exists
  exact b e

theorem det_rev (g : det V W = 0) : det W V = 0 := by
  rw [det_turn,g,neg_zero]

theorem PersistentLine.follow (s : PersistentLine J K p C d) (fi : front J K p i)
    (ne : proj J K p i ≠ C)
    (tr : TraceOf (fun x => across (proj J K p d-C) C (proj J K p x) = 0) i) :
    TraceOf (fun x => det (proj J K p d-C) (proj J K p x-C) = 0) d := by
  obtain ⟨j,g,b⟩ := tr.rational ((view_ct fi).eventually_ne ne)
  exact trace_here ((s j g).mono fun _ h => det_chain (sub_ne_zero.mpr b) g h)

theorem PersistentLine.free (s : PersistentLine J K p C d)
    (w : LineLaw J K p m)
    (fd : front J K p d) (ne : proj J K p d ≠ C)
    (sep : Distinguished J K p m C.2 → ordinate J K p d ≠ C.2)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (above : ∀ i ∈ Icc L R, alt J K p d < alt J K p i) :
    FreeAt (proj J K p) (Icc L R) C (proj J K p d) := by
  intro i mi e tr
  have f : Bond J K p d i := ⟨fd,live _ mi,e.symm,above _ mi⟩
  have r := s.follow (live _ mi) (e ▸ ne) tr
  have o : det (proj J K p d-C) (proj J K p i-C) = 0 := by rw [e]; simp [det,mul_comm]
  have g := w.traced f (sub_ne_zero.mpr ne) o r (tr.mono fun _ h => det_rev h)
  have y : ordinate J K p d = C.2 := sub_eq_zero.mp g.1
  exact sep (by rw [← y,f.on]; exact g.2) y

theorem Split.pick (s : Split J K p) (fd : front J K p d) (C : Pt)
    {E : ℝ → Prop} (h : ∀ᶠ x in 𝓝 d, E x) :
    ∃ u, E u ∧ front J K p u ∧ proj J K p u ≠ C ∧ PersistentLine J K p C u := by
  obtain ⟨x,n,l⟩ := ((Split.other s fd C).and_eventually
    (h.and (fd.near tendsto_const_nhds tendsto_id).1).eventually_nhds).exists
  have fx := l.self_of_nhds.2
  have g := l.and ((view_ct fx).eventually_ne n)
  obtain ⟨u,⟨⟨e,y⟩,z⟩,b⟩ := mem_closure_iff_nhds.mp
    (dense_of_mem_residual (persist_direction J K p C) x) _ g
  exact ⟨u,e,y,z,b y⟩

end
end Tame.Level
end

/-! ## Intrexagon.NudgeChord -/
section

/-!
# Moving both chord marks to the open interval

First swap the two ends if needed. Each mark can be adjusted separately
by strictness of the determinant signs.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p t i j L R : ℝ} {J : Camera} {K : Knot}

theorem over_left (g : Over J K p i j c d) (l : front J K p i) :
    ∀ᶠ u in 𝓝 i, Over J K p u j c d := by
  have u := view_ct l
  have v := alt_ct l
  have cr : ContinuousAt (fun k => r (proj J K p k) (proj J K p j) (proj J K p c)
      (proj J K p d) (alt J K p k) (alt J K p j) (alt J K p c) (alt J K p d)) i := by
    unfold r q Chord.t f s det
    fun_prop
  have ct : ContinuousAt (fun k => Chord.t (proj J K p k) (proj J K p j) (proj J K p c)) i :=
    by unfold Chord.t det; fun_prop
  have cf : ContinuousAt (fun k => f (proj J K p k) (proj J K p c) (proj J K p d)) i :=
    by unfold f det; fun_prop
  have cq : ContinuousAt (fun k => q (proj J K p k) (proj J K p j) (proj J K p c)
      (proj J K p d)) i := (cf.add continuousAt_const).sub ct
  filter_upwards [(cf.mul cr).eventually (lt_mem_nhds (Cross.above g)),
    (cf.mul continuousAt_const).eventually (lt_mem_nhds (Cross.first g)),
    (cf.mul ct).eventually (lt_mem_nhds (Cross.second g)),
    (cf.mul cq).eventually (lt_mem_nhds (Cross.third g))]
    with k w x y z
  exact ⟨w,x,y,z⟩

theorem nudge_one (h : i ∈ Icc L R) (m : j ∈ Icc L R) (lt : i < j)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (g : Over J K p i j c d) :
    ∃ u ∈ Ioo L R, ∃ v ∈ Ioo L R, u < v ∧ Over J K p u v c d := by
  have l := h.1.trans_lt (lt.trans_le m.2)
  have r {i} (hi : i ∈ Icc L R) : ∃ᶠ u in 𝓝 i, u ∈ Ioo L R :=
    mem_closure_iff_frequently.mp (by rwa [closure_Ioo l.ne])
  obtain ⟨u,w,a,x⟩ := ((r h).and_eventually
    ((over_left g (live _ h)).and (gt_mem_nhds lt))).exists
  obtain ⟨v,z,b,y⟩ := ((r m).and_eventually
    ((over_left a.swap (live _ m)).and (lt_mem_nhds x))).exists
  exact ⟨u,w,v,z,y,b.swap⟩

theorem Bond.from_chord (F : Bond J K p a c) (all : OrdinaryFull J K p a c)
    (la : a ≤ L) (rc : R ≤ c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (live : ∀ i ∈ Icc L R, front J K p i) (fd : front J K p d)
    (mi : i ∈ Icc L R) (mj : j ∈ Icc L R) (ne : i ≠ j)
    (g : Over J K p i j c d) : Minor.HasCertificate K := by
  have h : ∃ u ∈ Ioo L R, ∃ v ∈ Ioo L R, u < v ∧ Over J K p u v c d :=
    ne.lt_or_gt.elim (fun x => nudge_one mi mj x live g)
      (fun x => nudge_one mj mi x live g.swap)
  obtain ⟨u,w,v,z,lt,e⟩ := h
  exact one_chord (la.trans_lt w.1) lt (z.2.trans_le rc) cd dp pa F.low
    (live _ (Ioo_subset_Icc_self w)) (live _ (Ioo_subset_Icc_self z)) F.high fd F.lt e
    (can_aim (Or.inl (all.room _)))

end
end Tame.Level
end

/-! ## Intrexagon.HullExclusion -/
section

/-!
# A full pair excludes the low germ from a high convex hull

No chord-end disjointness from the two ends of the prescribed interval
is assumed. No assumption about finiteness of fibers is needed.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

def body (J : Camera) (K : Knot) (p L R : ℝ) :=
  convexHull ℝ (proj J K p '' Icc L R)

def SeparateLevels (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (c d : ℝ) :=
  Distinguished J K p m (ordinate J K p c) → ordinate J K p d ≠ ordinate J K p c

variable {a c d p i j L R h : ℝ} {J : Camera} {K : Knot} {m : Mode}

theorem SeparateLevels.near (s : SeparateLevels J K p m c d) (fd : front J K p d) :
    ∀ᶠ u in 𝓝 d, SeparateLevels J K p m c u := by
  by_cases e : Distinguished J K p m (ordinate J K p c)
  · have v : ContinuousAt (ordinate J K p) d := (view_ct fd).snd
    exact (v.eventually_ne (s e)).mono fun _ q _ => q
  exact Eventually.of_forall fun _ h => (e h).elim

theorem Bond.low_hit (F : Bond J K p a c) (all : OrdinaryFull J K p a c)
    (w : LineLaw J K p m)
    (la : a ≤ L) (lr : L < R) (rc : R ≤ c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (live : ∀ i ∈ Icc L R, front J K p i) (fd : front J K p d)
    (high : ∀ i ∈ Icc L R, h < alt J K p i) (low : alt J K p d < h)
    (sep : SeparateLevels J K p m c d)
    (hit : proj J K p d ∈ interior (body J K p L R)) : Minor.HasCertificate K := by
  have near : ∀ᶠ u in 𝓝 d, u ∈ Ioo c p ∧ alt J K p u < h ∧
      SeparateLevels J K p m c u ∧ proj J K p u ∈ interior (body J K p L R) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds cd dp)).and
      (((alt_ct fd).eventually (gt_mem_nhds low)).and
        ((sep.near fd).and ((view_ct fd).eventually (isOpen_interior.mem_nhds hit))))
  obtain ⟨u,⟨⟨cu,up⟩,ul,s,x⟩,fu,ne,g⟩ := Split.pick w.split fd (proj J K p c) near
  have e := g.free w fu ne s live (fun _ q => ul.trans (high _ q))
  have cf : ContinuousOn (proj J K p) (Icc L R) :=
    fun _ q => (view_ct (live _ q)).continuousWithinAt
  obtain ⟨i,mi,j,mj,dif,y⟩ := close_chord cf lr ne e x (alt J K p c) ul high
  exact F.from_chord all la rc cu up pa live fu mi mj dif y

theorem uniform_high (lr : L < R) (live : ∀ i ∈ Icc L R, front J K p i)
    (above : ∀ i ∈ Icc L R, alt J K p d < alt J K p i) :
    ∃ h, alt J K p d < h ∧ ∀ i ∈ Icc L R, h < alt J K p i := by
  have cf : ContinuousOn (alt J K p) (Icc L R) :=
    fun _ q => (alt_ct (live _ q)).continuousWithinAt
  obtain ⟨i,mi,n⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr.le) cf
  obtain ⟨h,dh,hi⟩ := exists_between (above _ mi)
  exact ⟨h,dh,fun _ m => hi.trans_le (n m)⟩

theorem Bond.exclusion (F : Bond J K p a c) (all : OrdinaryFull J K p a c)
    (w : LineLaw J K p m)
    (no : ¬ Minor.HasCertificate K)
    (la : a ≤ L) (lr : L < R) (rc : R ≤ c) (cd : c < d) (dp : d < p) (pa : p < a+1)
    (live : ∀ i ∈ Icc L R, front J K p i) (fd : front J K p d)
    (above : ∀ i ∈ Icc L R, alt J K p d < alt J K p i)
    (sep : SeparateLevels J K p m c d) :
    ∀ᶠ u in 𝓝 d, proj J K p u ∉ interior (body J K p L R) := by
  obtain ⟨_,dh,high⟩ := uniform_high lr live above
  filter_upwards [Ioo_mem_nhds cd dp,(fd.near tendsto_const_nhds tendsto_id).1,
    (alt_ct fd).eventually (gt_mem_nhds dh),sep.near fd] with u m fu lo n
  exact fun hit => no (F.low_hit all w la lr rc m.1 m.2 pa live fu high lo n hit)

end
end Tame.Level
end

/-! ## Intrexagon.HullTriangle -/
section

/-!
# The elementary planar triangle test

A convex set containing three noncollinear points has interior.
The determinant coordinates show that the three points span the plane.
-/
namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

variable {S : Set Pt} {C V W X : Pt} {a b : ℝ}

theorem triangle (c : Convex ℝ S) (x : C ∈ S) (v : C+V ∈ S) (w : C+W ∈ S)
    (nz : det V W ≠ 0) : (interior S).Nonempty := by
  rw [c.interior_nonempty_iff_affineSpan_eq_top]
  have m := subset_affineSpan ℝ S x
  have step {T P : Pt} (u : C+T ∈ S) (a : ℝ) (p : P ∈ affineSpan ℝ S) :
      P + a • T ∈ affineSpan ℝ S := by
    have d := (affineSpan ℝ S).smul_vsub_vadd_mem a (subset_affineSpan ℝ S u) m p
    simpa only [vsub_eq_sub,vadd_eq_add,add_sub_cancel_left,add_comm] using d
  refine top_unique fun X _ => ?_
  rw [← resolve (C := C) nz X]
  exact step w _ (step v _ m)

theorem collinear (c : Convex ℝ S) (e : ¬(interior S).Nonempty)
    {U V W : Pt} (x : U ∈ S) (v : V ∈ S) (w : W ∈ S) : det (V-U) (W-U) = 0 := by
  by_contra nz
  exact e (triangle c x (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]) nz)

end
end Tame.Section
end

/-! ## Intrexagon.EnterBody -/
section

/-!
# A fixed-viewer direction enters a convex body

At a full fourfold coincidence, a sufficiently short high interval
around the second mark must project to a line. Otherwise the second
pair gives a low mark entering the hull, against convex exclusion.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p t i j L R h : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {V U : Pt} {S : Set Pt}

theorem small_entry (h : Convex ℝ S) (m : U + V ∈ interior S)
    {P W : ℕ → Pt} {ε : ℕ → ℝ} (cp : Tendsto P atTop (𝓝 U))
    (cw : Tendsto W atTop (𝓝 V)) (ce : Tendsto ε atTop (𝓝 0))
    (mem : ∀ᶠ n in atTop, P n ∈ S) (pos : ∀ᶠ n in atTop, 0 < ε n) :
    ∀ᶠ n in atTop, P n + ε n • W n ∈ interior S := by
  filter_upwards [mem,pos,ce.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
    (cp.add cw).eventually (isOpen_interior.mem_nhds m)] with n q e f a
  have z := h.add_smul_sub_mem_interior q a (show ε n ∈ Ioc 0 1 from ⟨e,f.le⟩)
  rwa [add_sub_cancel_left] at z

theorem full_entry (B : OrdinaryFull J K p d b) (fb : front J K p b)
    (h : Convex ℝ S) (m : (interior S).Nonempty)
    (mem : ∀ᶠ u in 𝓝 b, proj J K p u ∈ S) :
    ∃ᶠ v in 𝓝 d, proj J K p v ∈ interior S := by
  obtain ⟨U,y⟩ := m
  obtain ⟨v,u,ε,W,cv,cu,ce,cw,r⟩ := B (U-proj J K p b)
  have g := small_entry h (by rwa [add_sub_cancel]) ((view_ct fb).tendsto.comp cu)
    cw ce (cu.eventually mem) (r.mono fun _ h => h.1)
  apply frequently_iff.mpr
  intro T t
  obtain ⟨n,⟨z,_,e⟩,w⟩ := ((g.and r).and (cv.eventually t)).exists
  exact ⟨v n,w,e.symm ▸ z⟩

theorem in_body (J : Camera) (K : Knot) (p : ℝ) (m : i ∈ Icc L R) :
    proj J K p i ∈ body J K p L R :=
  subset_convexHull ℝ _ (mem_image_of_mem _ m)

theorem Interlace.no_interior (r : Interlace J K p a b c d) (w : LineLaw J K p m) (no : ¬ Minor.HasCertificate K)
    (o : ¬ Distinguished J K p m (ordinate J K p c))
    (F : OrdinaryFull J K p a c) (B : OrdinaryFull J K p d b)
    (la : a ≤ L) (rc : R ≤ c) (mb : b ∈ Ioo L R)
    (above : ∀ i ∈ Icc L R, alt J K p d < alt J K p i) :
    ¬ (interior (body J K p L R)).Nonempty := by
  intro interior
  have e := full_entry B r.second.high (convex_convexHull ℝ _) interior
    ((eventually_mem_set.mpr (Icc_mem_nhds mb.1 mb.2)).mono fun _ => in_body _ _ _)
  have live (i) (m : i ∈ Icc L R) := r.live i (Icc_subset_Icc la (rc.trans r.order.kl.le) m)
  have h := r.first.exclusion F w no la (mb.1.trans mb.2) rc r.order.kl r.order.lp r.order.pi
    live r.second.low above (fun q => (o q).elim)
  obtain ⟨_,p,n⟩ := (e.and_eventually h).exists
  exact n p

theorem Interlace.axis (r : Interlace J K p a b c d) (w : LineLaw J K p m) (no : ¬ Minor.HasCertificate K)
    (o : ¬ Distinguished J K p m (ordinate J K p c))
    (F : OrdinaryFull J K p a c) (B : OrdinaryFull J K p d b) :
    ∃ V : Pt, V ≠ 0 ∧ ∀ᶠ i in 𝓝 b, det V (proj J K p i - proj J K p b) = 0 := by
  have m := ((alt_ct r.second.high).eventually (lt_mem_nhds r.second.lt)).and
    (eventually_mem_set.mpr (Ioo_mem_nhds r.order.ij r.order.jk))
  obtain ⟨l,u,⟨lb,bu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  obtain ⟨L,ll,lb'⟩ := exists_between lb
  obtain ⟨R,br,ru⟩ := exists_between bu
  have lt := lb'.trans br
  have h (i) (mi : i ∈ Icc L R) := sub (show i ∈ Ioo l u from
    ⟨ll.trans_le mi.1,mi.2.trans_lt ru⟩)
  have bad := r.no_interior w no o F B (h _ (left_mem_Icc.mpr lt.le)).2.1.le
    (h _ (right_mem_Icc.mpr lt.le)).2.2.le ⟨lb',br⟩ (fun _ y => (h _ y).1)
  have near := eventually_mem_set.mpr (Icc_mem_nhds lb' br)
  obtain ⟨j,x,mj⟩ := ((Split.other w.split r.second.high (proj J K p b)).and_eventually
    near).exists
  refine ⟨_,sub_ne_zero.mpr x,near.mono fun _ e => ?_⟩
  exact Section.collinear (convex_convexHull ℝ _) bad (in_body _ _ _ near.self_of_nhds)
    (in_body _ _ _ mj) (in_body _ _ _ e)

end
end Tame.Level
end

/-! ## Intrexagon.SegmentAxis -/
section

/-!
# A projected interval on an ordinary line covers both directions

Even opposite ends of separate projected intervals cannot agree.
Vertical, horizontal and oblique axes are treated uniformly.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p i j L R h : ℝ} {J : Camera} {K : Knot} {m : Mode} {V U P Q : Pt}

theorem trace_distinct (w : LineLaw J K p m) (nz : V ≠ 0)
    (ord : V.2 = 0 → ¬ Distinguished J K p m U.2)
    (fi : front J K p i) (fj : front J K p j) (ij : i < j) (ji : j < i+1)
    (on : det V (proj J K p i - U) = 0)
    (a : TraceOf (fun x => det V (proj J K p x - U) = 0) i)
    (b : TraceOf (fun x => det V (proj J K p x - U) = 0) j) :
    proj J K p i ≠ proj J K p j := by
  intro eq
  have k : V.2 = 0 ∧ Distinguished J K p m (ordinate J K p i) := by
    rcases (alt_ne_of_lt w.faithful fi fj ij ji eq).lt_or_gt with x|x
    · have f : Bond J K p i j := ⟨fi,fj,eq,x⟩
      rw [f.on]
      exact w.traced f nz (by rwa [← eq]) a b
    exact w.traced (show Bond J K p j i from ⟨fj,fi,eq.symm,x⟩) nz on b a
  have vx : V.1 ≠ 0 := fun z => nz (Prod.ext z k.1)
  have y : ordinate J K p i = U.2 := sub_eq_zero.mp (det_horizontal vx k.1 on)
  exact ord k.1 (y ▸ k.2)

theorem line_inj (w : LineLaw J K p m) (nz : V ≠ 0)
    (ord : V.2 = 0 → ¬ Distinguished J K p m U.2) (lr : L < R) (rl : R < L+1)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (on : ∀ i ∈ Icc L R, det V (proj J K p i - U) = 0) :
    InjOn (proj J K p) (Icc L R) := by
  have h (i) (mi : i ∈ Icc L R) := trace_Ioo lr
    (fun k mk => on k (Ioo_subset_Icc_self mk)) mi
  have a {i j} (x : i ∈ Icc L R) (y : j ∈ Icc L R) (d : i < j) :=
    trace_distinct w nz ord (live i x) (live j y) d
      (y.2.trans_lt (rl.trans_le (add_le_add_left x.1 1))) (on _ x) (h _ x) (h _ y)
  intro i x j y e
  exact le_antisymm (le_of_not_gt (fun z => a y x z e.symm)) (le_of_not_gt (fun z => a x y z e))

theorem along_inj (n : V ≠ 0) (a : det V (P-U) = 0) (b : det V (Q-U) = 0)
    (e : along V U P = along V U Q) : P = Q := by
  apply coordinates n (T := Q)
  · unfold along at *
    linarith
  exact det_rev ((det_shift b _).trans a)

theorem segment_cover (w : LineLaw J K p m) (nz : V ≠ 0)
    (ord : ¬ Distinguished J K p m (ordinate J K p b))
    (mb : b ∈ Ioo L R) (rl : R < L+1)
    (live : ∀ i ∈ Icc L R, front J K p i)
    (on : ∀ i ∈ Icc L R, det V (proj J K p i - proj J K p b) = 0) :
    ∀ᶠ P in 𝓝 (proj J K p b), det V (P - proj J K p b) = 0 →
      ∃ i ∈ Icc L R, proj J K p i = P := by
  have x := line_inj w nz (fun _ => ord) (mb.1.trans mb.2) rl live on
  have ca : Continuous (along V (proj J K p b)) := by unfold along; fun_prop
  have cf : ContinuousOn (proj J K p) (Icc L R) :=
    fun _ m => (view_ct (live _ m)).continuousWithinAt
  have y := interval_cover (ca.comp_continuousOn cf)
    (fun i a j c e => x a c (along_inj nz (on _ a) (on _ c) e)) mb
  filter_upwards [(ca.tendsto (proj J K p b)).eventually y] with P m k
  obtain ⟨i,mi,g⟩ := m
  exact ⟨i,mi,along_inj nz (on _ mi) k g⟩

end
end Tame.Level
end

/-! ## Intrexagon.TwoAngles -/
section

/-!
# Two distinct positive directions

One positive excursion suffices. If every mark in that open half-plane
were on one ray from the common point, the same intermediate height
on the two sides of a positive mark would give two equal projections
in the open ray. They are excluded by the trace test.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p i j x : ℝ} {J : Camera} {K : Knot} {m : Mode} {V U P Q W : Pt}

theorem two_axes (e : det V W ≠ 0) (h : det W (P-U) = 0) (g : det W (Q-U) = 0)
    (q : det V (P-U) = det V (Q-U)) : P = Q := by
  have x : det V (P-Q) = 0 := by rw [det_sub_target P Q U,q,sub_self]
  have y := (det_shift g P).trans h
  exact sub_eq_zero.mp (by_contra fun n => e (det_chain n (det_rev x) (det_rev y)))

theorem Interlace.short (r : Interlace J K p a b c d) : c < a+1 :=
  r.order.kl.trans (r.order.lp.trans r.order.pi)

theorem Interlace.second_angle (r : Interlace J K p a b c d)
    (w : LineLaw J K p m)
    (o : ¬ Distinguished J K p m (ordinate J K p c)) (mx : x ∈ Ioo a c)
    (pos : 0 < det V (proj J K p x - proj J K p c)) :
    ∃ y ∈ Ioo a c, 0 < det V (proj J K p y - proj J K p c) ∧
      det (proj J K p x - proj J K p c) (proj J K p y - proj J K p c) ≠ 0 := by
  let U := proj J K p c
  let W := proj J K p x - U
  let H := fun i => det V (proj J K p i - U)
  have nz : W ≠ 0 := fun e => pos.ne' (show det V W = 0 by rw [e]; simp [det])
  have g : Continuous (fun P => det V (P-U)) := by unfold det; fun_prop
  have cf : ContinuousOn (proj J K p) (Icc a c) := fun _ q =>
    (view_ct (r.live _ (Icc_subset_Icc_right r.order.kl.le q))).continuousWithinAt
  have ch : ContinuousOn H (Icc a c) := g.comp_continuousOn cf
  have ha : H a = 0 := by simp [H,U,r.first.same,det]
  have hc : H c = 0 := by simp [H,U,det]
  obtain ⟨z,hz,zx⟩ := exists_between (show 0 < H x from pos)
  obtain ⟨i,mi,yi⟩ := intermediate_value_Ioo mx.1.le
    (ch.mono (Icc_subset_Icc_right mx.2.le)) (show z ∈ Ioo (H a) (H x) from ⟨ha ▸ hz,zx⟩)
  obtain ⟨j,mj,yj⟩ := intermediate_value_Ioo' mx.2.le
    (ch.mono (Icc_subset_Icc_left mx.1.le)) (show z ∈ Ioo (H c) (H x) from ⟨hc ▸ hz,zx⟩)
  by_contra! all
  have on {i} (u : i ∈ Ioo a c) (e : H i = z) :
      ∀ᶠ s in 𝓝 i, det W (proj J K p s - U) = 0 := by
    have cc : ContinuousAt H i := g.continuousAt.comp (view_ct (r.inside i u))
    filter_upwards [isOpen_Ioo.mem_nhds u,cc.eventually
      (lt_mem_nhds (show 0 < H i by rwa [e]))] with s q hs
    exact all _ q hs
  have u : i ∈ Ioo a c := ⟨mi.1,mi.2.trans mx.2⟩
  have z' : j ∈ Ioo a c := ⟨mx.1.trans mj.1,mj.2⟩
  have a' := on u yi
  have b' := on z' yj
  have ne := trace_distinct w nz (fun _ => o) (r.inside _ u) (r.inside _ z')
    (mi.2.trans mj.1) (mj.2.trans (r.short.trans (add_lt_add_left mi.1 1)))
    a'.self_of_nhds (trace_here a') (trace_here b')
  exact ne (two_axes pos.ne' a'.self_of_nhds b'.self_of_nhds (yi.trans yj.symm))

theorem Bond.orient_axis (F : Bond J K p a c) (w : LineLaw J K p m) (o : ¬ Distinguished J K p m (ordinate J K p c))
    (ac : a < c) (nz : V ≠ 0) (seg : ∀ᶠ i in 𝓝 b, det V (proj J K p i - U) = 0) :
    ∃ W : Pt, W ≠ 0 ∧ (∀ᶠ i in 𝓝 b, det W (proj J K p i - U) = 0) ∧
      ∃ x ∈ Ioo a c, 0 < det W (proj J K p x - proj J K p c) := by
  obtain ⟨x,mx,ne⟩ := F.outside_ray w ac nz o
  rcases ne.lt_or_gt with k|k
  · have back (A : Pt) : det (-V) A = -det V A := by rw [det_form,det_form V,map_neg]
    refine ⟨-V,neg_ne_zero.mpr nz,seg.mono (fun _ h => ?_),x,mx,?_⟩
    · rwa [back,neg_eq_zero]
    rwa [back,neg_pos]
  exact ⟨V,nz,seg,x,mx,k⟩

end
end Tame.Level
end

/-! ## Intrexagon.InteriorMeeting -/
section

/-!
# A crossing in terms of the two interior weights

No orientation choice is needed. All four signed determinants
are positive multiples of s, or all are negative.
-/
namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

variable {B X C D : Pt} {b x c d u w : ℝ}

def Meet (B X C D : Pt) (w u : ℝ) :=
  (1-w) • (B-C) + w • (X-C) = u • (D-C)

theorem Meet.cross (m : Meet B X C D w u) (mw : w ∈ Ioo 0 1) (mu : u ∈ Ioo 0 1)
    (nz : det (X-C) (D-C) ≠ 0) (z : u*d+(1-u)*c < (1-w)*b+w*x) :
    Cross B X C D b x c d := by
  have project (P : Pt) :
      (1-w)*det (B-C) P + w*det (X-C) P = u*det (D-C) P := by
    simpa only [det_form,map_add,map_smul,smul_eq_mul] using
      congrArg (Graph.form P.2 (-P.1)) m
  have i : (1-w) * f B C D = w * s X C D := by
    rw [f,s,mul_neg,eq_neg_iff_add_eq_zero,project,det_self,mul_zero]
  have j : (1-w) * t B X C = u * s X C D := by
    have e := project (X-C)
    rw [det_self,mul_zero,add_zero,det_turn (D-C)] at e
    exact e
  have k : (1-w) * q B X C D = (1-u) * s X C D := by
    rw [q,mul_sub,mul_add,i,← add_mul,add_sub_cancel,one_mul,j,sub_mul 1 u,one_mul]
  have above : (1-w) * r B X C D b x c d =
      ((1-w)*b+w*x-(u*d+(1-u)*c)) * s X C D := by
    rw [r,mul_sub,mul_sub,mul_add,mul_left_comm (1-w) x,i,
      mul_left_comm (1-w) d,j,mul_left_comm (1-w) c,k,
      sub_mul (_+_) (_+_),add_mul,add_mul,sub_add_eq_sub_sub]
    simp only [mul_assoc,mul_comm,mul_left_comm,add_comm]
  have p := sub_pos.mpr mw.2
  have g : 0 < f B C D * s X C D := by
    apply pos_of_mul_pos_right _ p.le
    rw [← mul_assoc,i,mul_assoc]
    exact mul_pos mw.1 (mul_self_pos.mpr (neg_ne_zero.mpr nz))
  have also {v α : ℝ} (e : (1-w)*v=α*s X C D) (l : 0 < α) : 0 < f B C D*v := by
    apply pos_of_mul_pos_right _ p.le
    rw [mul_left_comm,e,mul_left_comm]
    exact mul_pos l g
  exact ⟨also above (sub_pos.mpr z),g,also j mu.1,also k (sub_pos.mpr mu.2)⟩

end
end Tame.Section
end

/-! ## Intrexagon.FootPoint -/
section

/-!
# Extend a segment back to the straight piece

The new projected point tends to the center as the low mark returns
to the common projection. Only positivity of the transverse motion
will be required from the low mark.
-/
namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

def weight (V C X : Pt) (u : ℝ) (D : Pt) := u * det V (D-C) / det V (X-C)
def foot (C X D : Pt) (u w : ℝ) := C + (1-w)⁻¹ • (u • (D-C) - w • (X-C))
def interceptAt (V C X : Pt) (u : ℝ) (D : Pt) :=
  foot C X D u (weight V C X u D)

variable {V X C D : Pt} {b c d u w : ℝ}

theorem foot_meets (C X D : Pt) (u : ℝ) (h : w < 1) :
    Meet (foot C X D u w) X C D w u := by
  unfold Meet foot
  rw [add_sub_cancel_left,smul_inv_smul₀ (sub_pos.mpr h).ne',sub_add_cancel]

theorem foot_on (V C X D : Pt) (u : ℝ) (nz : det V (X-C) ≠ 0) :
    det V (interceptAt V C X u D - C) = 0 := by
  unfold interceptAt foot
  rw [add_sub_cancel_left,det_right_form,map_smul,map_sub,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,← det_right_form,← det_right_form,weight,div_mul_cancel₀ _ nz,
    sub_self,mul_zero]

theorem weight_zero (V C X : Pt) (u : ℝ) : weight V C X u C = 0 := by simp [weight,det]

theorem intercept_zero (V C X : Pt) (u : ℝ) : interceptAt V C X u C = C := by
  simp [interceptAt,weight_zero,foot]

theorem weight_continuous (V C X : Pt) (u : ℝ) : Continuous (weight V C X u) := by
  unfold weight det
  fun_prop

theorem intercept_ct (V C X : Pt) (u : ℝ) : ContinuousAt (interceptAt V C X u) C := by
  have q : 1 - weight V C X u C ≠ 0 := by simp [weight_zero]
  have a := weight_continuous V C X u
  unfold interceptAt foot
  fun_prop (disch := exact q)

theorem weight_pos (u0 : 0 < u) (hx : 0 < det V (X-C)) (hd : 0 < det V (D-C)) :
    0 < weight V C X u D := div_pos (mul_pos u0 hd) hx

theorem choose_safe (c : ℝ) (e : d < b) : ∃ u, safe c d b u := by
  have k : Continuous (fun s => s*d+(1-s)*c) := by fun_prop
  have n : ∀ᶠ s in 𝓝 (1:ℝ), s*d+(1-s)*c < b :=
    (k.tendsto _).eventually (gt_mem_nhds (by simpa using e))
  obtain ⟨u,lt,h,v⟩ := (Level.straddle_of_nhds (inter_mem (Ioi_mem_nhds zero_lt_one) n)).1
  exact ⟨u,h,lt,v⟩

end
end Tame.Section
end

/-! ## Intrexagon.StraightReach -/
section

/-!
# Reaching a high segment through the common projection

Only an actual high lift of the new point is used. A continuous
choice of the lifts as the last mark varies is unnecessary.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p i j x h u : ℝ} {J : Camera} {K : Knot} {m : Mode} {V : Pt}

def Reaches (J : Camera) (K : Knot) (p a c h : ℝ) (V : Pt) :=
  ∀ᶠ P in 𝓝 (proj J K p c), det V (P-proj J K p c) = 0 →
    ∃ i ∈ Ioo a c, h < alt J K p i ∧ proj J K p i = P

theorem Interlace.reaches (r : Interlace J K p a b c d)
    (w : LineLaw J K p m)
    (o : ¬ Distinguished J K p m (ordinate J K p c)) (e : proj J K p b = proj J K p c)
    (hb : h < alt J K p b) (nz : V ≠ 0)
    (seg : ∀ᶠ i in 𝓝 b, det V (proj J K p i - proj J K p b) = 0) :
    Reaches J K p a c h V := by
  have g := seg.and (((alt_ct r.second.high).eventually (lt_mem_nhds hb)).and
    (eventually_mem_set.mpr (Ioo_mem_nhds r.order.ij r.order.jk)))
  obtain ⟨L,R,lr,mem,inn⟩ := exists_Icc_mem_subset_of_mem_nhds g
  have al := (inn (left_mem_Icc.mpr (lr.1.trans lr.2))).2.2.1
  have rc := (inn (right_mem_Icc.mpr (lr.1.trans lr.2))).2.2.2
  have ob : ¬ Distinguished J K p m (ordinate J K p b) := by
    unfold ordinate; rwa [e]
  have s := segment_cover w nz ob (Icc_mem_nhds_iff.mp mem)
    (rc.trans (r.short.trans (add_lt_add_left al 1)))
    (fun _ mi => r.inside _ (inn mi).2.2) (fun _ mi => (inn mi).1)
  rw [e] at s
  filter_upwards [s] with P f y
  obtain ⟨i,mi,z⟩ := f y
  exact ⟨i,(inn mi).2.2,(inn mi).2.1,z⟩

theorem Reaches.landing (r : Reaches J K p a c h V) (fd : front J K p d)
    (e : proj J K p d = proj J K p c)
    (hx : 0 < det V (proj J K p x - proj J K p c))
    (s : safe (alt J K p c) (alt J K p d) h u) :
    ∀ᶠ j in 𝓝 d, 0 < det V (proj J K p j-proj J K p c) →
      det (proj J K p x-proj J K p c) (proj J K p j-proj J K p c) ≠ 0 →
      ∃ i ∈ Ioo a c, i ≠ x ∧ Over J K p i x c j := by
  let C := proj J K p c
  let X := proj J K p x
  let q := Section.weight V C X u
  have cp : Tendsto (proj J K p) (𝓝 d) (𝓝 C) := by
    unfold C; rw [← e]; exact (view_ct fd).tendsto
  have f : Tendsto (fun j => q (proj J K p j)) (𝓝 d) (𝓝 0) := by
    have v := ((weight_continuous V C X u).tendsto C).comp cp
    rw [weight_zero] at v
    exact v
  have l : Tendsto (fun j => interceptAt V C X u (proj J K p j)) (𝓝 d) (𝓝 C) := by
    have v := (intercept_ct V C X u).tendsto.comp cp
    rw [intercept_zero] at v
    exact v
  have a := ((alt_ct fd).tendsto.const_mul u).add_const ((1-u)*alt J K p c)
  have b := ((tendsto_const_nhds (x := (1:ℝ))).sub f).mul_const h
  have z := b.add (f.mul_const (alt J K p x))
  have g := a.eventually_lt z (by simpa using s.2.2)
  filter_upwards [l.eventually r,f.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),g]
    with j reach m y pos ne
  have good := weight_pos s.1 hx pos
  have on := foot_on V C X (proj J K p j) u hx.ne'
  obtain ⟨i,mi,high,eq⟩ := reach on
  have nx : i ≠ x := by
    rintro rfl
    rw [← eq] at on
    exact hx.ne' on
  have z := foot_meets C X (proj J K p j) u m
  change Meet (interceptAt V C X u (proj J K p j)) X C _ _ _ at z
  rw [← eq] at z
  exact ⟨i,mi,nx,z.cross ⟨good,m⟩ ⟨s.1,s.2.1⟩ ne
    (y.trans (add_lt_add_left (mul_lt_mul_of_pos_left high (sub_pos.mpr m)) _))⟩

end
end Tame.Level
end

/-! ## Intrexagon.Fourfold -/
section

/-!
# The ordinary fourfold fiber and unconditional guard implications

Here the last competing perturbation always comes from the ordinary
full pair. We keep the viewer fixed. Either of two spare marks gives
the crossing, depending on the direction realized at the last end.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Section
noncomputable section

variable {a b c d p t i j x h u : ℝ} {J : Camera} {K : Knot} {m : Mode} {V U : Pt}

theorem full_side {x' : Pt} (B : OrdinaryFull J K p d b)
    (l : ∀ᶠ i in 𝓝 b, det V (proj J K p i - U) = 0)
    (g : 0 < det V x') : ∃ᶠ j in 𝓝 d, 0 < det V (proj J K p j - U) := by
  obtain ⟨v,w,ε,W,cv,cw,_,cg,y⟩ := B x'
  have z : Continuous (det V) := by unfold det; fun_prop
  have k := (z.continuousAt.tendsto.comp cg).eventually (lt_mem_nhds g)
  apply frequently_iff.mpr
  intro S s
  obtain ⟨n,⟨⟨⟨e,pos,a⟩,r⟩,m⟩⟩ := (((k.and y).and (cw.eventually l)).and (cv.eventually s)).exists
  refine ⟨v n,m,?_⟩
  rw [a,add_sub_right_comm,det_right_form,map_add,map_smul,smul_eq_mul,
    ← det_right_form,← det_right_form,r,zero_add]
  exact mul_pos pos e

theorem Interlace.land (r : Interlace J K p a b c d)
    (F : OrdinaryFull J K p a c) (s : Reaches J K p a c h V)
    (e : proj J K p d = proj J K p c) (mx : x ∈ Ioo a c)
    (pos : 0 < det V (proj J K p x - proj J K p c))
    (z : safe (alt J K p c) (alt J K p d) h u) :
    ∀ᶠ j in 𝓝 d, 0 < det V (proj J K p j-proj J K p c) →
      det (proj J K p x-proj J K p c) (proj J K p j-proj J K p c) ≠ 0 →
      Minor.HasCertificate K := by
  filter_upwards [s.landing r.second.low e pos z,Ioo_mem_nhds r.order.kl r.order.lp,
    (r.second.low.near tendsto_const_nhds tendsto_id).1] with j a l f b n
  obtain ⟨i,mi,y,g⟩ := a b n
  exact r.first.from_chord F le_rfl le_rfl l.1 l.2 r.order.pi
    (fun _ q => r.live _ (Icc_subset_Icc_right r.order.kl.le q)) f
    (Ioo_subset_Icc_self mi) (Ioo_subset_Icc_self mx) y g

theorem LineLaw.fourfold (w : LineLaw J K p m) : Fourfold J K p m := by
  intro a b c d r e o F B
  by_contra no
  obtain ⟨V,n,seg⟩ := r.axis w no o F B
  obtain ⟨W,nz,line,x,mx,hx⟩ := r.first.orient_axis w o
    (r.order.ij.trans r.order.jk) n seg
  obtain ⟨y,my,hy,ne⟩ := r.second_angle w o mx hx
  obtain ⟨h,dh,hb⟩ := exists_between r.second.lt
  have s := r.reaches w o e hb nz line
  rw [e] at line
  have q := full_side B line hx
  obtain ⟨u,z⟩ := choose_safe (alt J K p c) dh
  have a' := r.second.same.trans e
  obtain ⟨j,⟨p',l⟩,m⟩ := ((q.and_eventually (r.land F s a' mx hx z)).and_eventually
    (r.land F s a' my hy z)).exists
  have g :
    det (proj J K p x-proj J K p c) (proj J K p j-proj J K p c) = 0 := by_contra fun h => no (l p' h)
  have k :
    det (proj J K p y-proj J K p c) (proj J K p j-proj J K p c) = 0 := by_contra fun h => no (m p' h)
  have non : proj J K p j-proj J K p c ≠ 0 := fun h => p'.ne' (by rw [h]; simp [det])
  exact ne (det_chain non (det_rev g) (det_rev k))

theorem Regular.fourfold (v : Regular J K p t m) (w : Listed J K p m) : Fourfold J K p m :=
  (v.lines w).fourfold

theorem Interlace.guard (r : Interlace J K p a b c d)
    (v : Regular J K p t m) (w : Listed J K p m) (q : LevelChoices J K p m)
    (F : CompletePair J K p m a c) (B : StraddleB J K p m b d) :
    Minor.HasCertificate K := r.full_active v w q (v.fourfold w) F B

end
end Tame.Level
end

/-! ## Intrexagon.GuardConsequences -/
section

/-!
# Consequences of the guard theorem in the absence of a trefoil

Here and below OrdinaryFull is unrestricted directional access. A
complete pair includes the two-sign pairs on the special levels.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

structure Survey (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  reg : Regular J K p t m
  list : Listed J K p m
  levels : DepthChoice J K p m
  absent : ¬ Minor.HasCertificate K

def Deficient (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (i j : ℝ) :=
  Bond J K p i j → ¬ CompletePair J K p m i j

variable {a b c d p t i j x h L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {D : Set ℝ}

theorem Survey.back (v : Survey J K p t m) : Survey J K.back (-p) (backwards t) m :=
  ⟨v.reg.back,v.list.back,v.levels.back,fun x => v.absent x.back⟩

theorem Deficient.weak (h : Deficient J K p m i j) (f : Bond J K p i j) :
    ¬ OrdinaryFull J K p i j := fun x => h f (Or.inl x)

theorem Deficient.sign (h : Deficient J K p m i j) (f : Bond J K p i j)
    (s : Signed m (ordinate J K p j)) :
    ¬ Full (level J K p (ordinate J K p j)) i j := fun x => h f (Or.inr ⟨s,x⟩)

theorem CompletePair.straddle (h : CompletePair J K p m j i) (f : Bond J K p j i)
    (ne : ¬ Earlier J K p m j i) (live : ∀ u ∈ Icc i j, front J K p u) :
    StraddleB J K p m i j := by
  by_cases s : Signed m (ordinate J K p i)
  · exact f.act rfl s (active_of_full (h.signs f rfl) (gap_blocks ne s f.on live))
  cases m with
  | straight => exact (s (Or.inr rfl)).elim
  | plane =>
    have z : ordinate J K p i ≠ 0 := fun e => s (Or.inl e)
    exact f.ordinary z (h.resolve_right (fun r => s r.1))

theorem CompletePair.forward (h : CompletePair J K p m i j) (f : Bond J K p i j)
    (ne : ¬ Earlier J K p m j i) (live : ∀ u ∈ Icc i j, front J K p u) :
    StraddleF J K p m i j :=
  h.reverse.straddle f.back (fun e => ne e.unback) (back_live live)

theorem BPair.strict (B : BPair J K p m b d) (live : ∀ i ∈ Icc b d, front J K p i) :
    ¬ Earlier J K p m d b := by
  obtain ⟨_,_,lt,l,h⟩ := B.separate live
  exact fun e => lt.not_ge ((h b e).trans (l b (Or.inl le_rfl)))

theorem BPair.enclosed (B : BPair J K p m b d) (live : ∀ i ∈ Icc b d, front J K p i)
    (ab : a ≤ b) (dc : d ≤ c) : ¬ Earlier J K p m c a :=
  fun u => B.strict live (Earlier.trans (Or.inl dc) (u.trans (Or.inl ab)))

theorem Target.walk (r : Target J K p L t R) (li : L ≤ i) (jr : j ≤ R) :
    ∀ u ∈ Icc i j, front J K p u := fun _ q => r.live _ (Icc_subset_Icc li jr q)

theorem Target.guarded (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dr : d ≤ R)
    (B : StraddleB J K p m b d) : Deficient J K p m a c := by
  intro f full
  exact v.absent ((r.interlace la ab bc cd dr f B.bond).guard v.reg v.list v.levels.1 full B)

theorem Target.guarded_rev (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dr : d ≤ R)
    (F : StraddleF J K p m a c) : Deficient J K p m d b :=
  fun f full => v.back.absent ((r.interlace la ab bc cd dr F.bond f).reverse.guard v.reg.back
    v.list.back v.levels.2 full.reverse F)

theorem TerminalB.deficient (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (ma : a ∈ D) (mc : c ∈ D)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cr : c ≤ R) (dr : d ≤ R) :
    Deficient J K p m a c := by
  rcases lt_or_ge c d with cd|dc
  · exact r.guarded v la ab bc cd dr B.active
  intro f full
  exact B.containing ma mc ab.le dc
    (full.forward f (B.toBPair.enclosed (r.walk (la.trans ab.le) dr) ab.le dc) (r.walk la cr))

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryLaws -/
section

/-! # The geometric hypotheses used away from the special level -/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j : ℝ} {V U : Pt}

structure OrdinaryLaws (J : Camera) (K : Knot) (p : ℝ) : Prop where
  faithful : Faithful J
  split : Split J K p
  traces : ∀ {a c : ℝ} {V : Pt}, Bond J K p a c → V ≠ 0 →
    TraceOf (fun i => det V (proj J K p i - proj J K p c) = 0) a →
    TraceOf (fun i => det V (proj J K p i - proj J K p c) = 0) c →
    V.2 = 0 ∧ ordinate J K p c = 0

/-- The ordinary trace condition is the plane law at the endpoint of the chord. -/
theorem LineLaw.ordinary (h : LineLaw J K p .plane) : OrdinaryLaws J K p := by
  refine ⟨h.faithful,h.split,?_⟩
  intro a c V f nz ha hc
  obtain ⟨d,s,_⟩ := h.traced f nz (by rw [sub_self]; simp [det]) ha hc
  exact ⟨d,s.resolve_right (by rintro ⟨⟩)⟩

theorem OrdinaryLaws.lines (h : OrdinaryLaws J K p) : LineLaw J K p .plane := by
  refine ⟨h.faithful,h.split,?_⟩
  intro a c V U f nz on ha hc
  obtain ⟨d,z⟩ := h.traces f nz (ha.mono fun _ r => (det_shift on _).trans r)
    (hc.mono fun _ r => (det_shift on _).trans r)
  exact ⟨d,Or.inl z,Or.inl z⟩

theorem LineLaw.back (h : LineLaw J K p .plane) : LineLaw J K.back (-p) .plane := by
  refine ⟨h.faithful,split_back h.split,?_⟩
  intro a c V U f nz on ha hc
  have v : Bond J K p (backwards a) (backwards c) := by
    simpa only [back_twice,neg_neg] using f.back
  have tr (u) (y : TraceOf (fun i => det V (proj J K.back (-p) i - U) = 0) u) :
      TraceOf (fun i => det V (proj J K p i - U) = 0) (backwards u) := by
    apply (back_cont.tendsto u).frequently
    apply Frequently.mono y
    intro x hx
    filter_upwards [(back_tendsto x).eventually hx] with i k
    simpa only [reverse_proj,back_back] using k
  rw [reverse_proj] at on
  obtain ⟨d,s,_⟩ := h.traced v nz on (tr _ ha) (tr _ hc)
  have z : ordinate J K.back (-p) c = 0 := by
    rw [ordinate,reverse_proj]
    exact s.resolve_right (by rintro ⟨⟩)
  exact ⟨d,Or.inl z,Or.inl z⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryBase -/
section

/-! # Ordinary interleavings under the geometric trace hypotheses -/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j L R : ℝ}

structure OrdinaryBase (J : Camera) (K : Knot) (p : ℝ) : Prop extends OrdinaryLaws J K p where
  absent : ¬ Minor.HasCertificate K

theorem Survey.base (h : Survey J K p t .plane) : OrdinaryBase J K p :=
  ⟨(h.reg.lines h.list).ordinary,h.absent⟩

theorem OrdinaryBase.back (v : OrdinaryBase J K p) : OrdinaryBase J K.back (-p) :=
  ⟨v.lines.back.ordinary,fun z => v.absent z.back⟩

theorem OrdinaryBase.guard (v : OrdinaryBase J K p) (r : Target J K p L t R)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dr : d ≤ R)
    (f : Bond J K p a c) (g : Bond J K p d b) (nz : ordinate J K p c ≠ 0)
    (F : OrdinaryFull J K p a c) (G : OrdinaryFull J K p d b) : False := by
  have w := r.interlace la ab bc cd dr f g
  have off : ¬ Distinguished J K p .plane (ordinate J K p c) :=
    fun h => nz (h.1.resolve_right (by rintro ⟨⟩))
  apply v.absent
  rcases eq_or_ne (proj J K p b) (proj J K p c) with e|n
  · exact v.lines.fourfold w e off F G
  exact w.apart v.lines n off F G

end
end Tame.Level
end

/-! ## Intrexagon.LowerMotion -/
section

/-!
# Moving the earlier and lower mark of an error

Keep the higher piece locked and orient the same comparison tests
with the moving point first. The two stages can use different
height coordinates.
-/
namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def safeBelow (f : ℝ → Strip) (P Q : Set ℝ) (j dir : ℝ) :=
  ∀ i ∈ closure P, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
    ∀ᶠ w in 𝓝 (i,j), w ∈ tests f P Q → dir * ((f w.1).2.2 - (f w.2).2.2) ≤ 0

abbrev LowPartial (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q S : Set ℝ)
    (F : Set Strip) (δ : ℝ) := Partial M f I P Q S F δ true

variable {f : ℝ → Strip} {I P Q S : Set ℝ} {F : Set Strip} {δ i j dir : ℝ}

theorem Pieces.below (h : Pieces f I P Q) (sep : j ∉ closure P)
    (ok : safeBelow f P Q j dir) : safeSign f (reversedTests f P Q) j dir := by
  intro i m e
  have hit : (i,j) ∈ closure (tests f P Q) :=
    (MapsTo.closure (f := Prod.swap) (s := reversedTests f P Q) (t := tests f P Q)
      (fun _ v => v) continuous_swap) m
  obtain ⟨p,_,z⟩ := h.test_limit hit
  have ne : (f j).1 ≠ (f i).1 := by
    intro a
    have b := h.review.bounds hit
    have ij : i = j := h.inj b.1 b.2 (Prod.ext a.symm e.symm)
    exact sep (ij ▸ p)
  exact (continuous_swap.tendsto (j,i)).eventually (ok i p (z.lt_of_ne ne) e.symm)

theorem _root_.Tame.Level.no_lower (k : ℝ → Strip) (I : Set ℝ) : LowerBy k k I :=
  ⟨fun _ => 0,continuous_const,fun i _ => by simp⟩

theorem Pieces.low_motion (h : Pieces f I P Q) (cf : IsClosed F) (p : 0 < δ)
    (sub : S ⊆ I) (out : ∀ j ∈ S, j ∉ closure P ∧ f j ∉ F)
    (group : groupSigns f (reversedTests f P Q) S) :
    ∃ M, LowPartial M f I P Q S F δ := by
  obtain ⟨M,m,_⟩ := h.strong_motion true (Level.no_lower f I) cf p sub out group
  exact ⟨M,m⟩

theorem Pieces.mapped (v : Pieces f I P Q) (M : Strip ≃ₜ Strip) : Pieces (M ∘ f) I P Q :=
  ⟨v.comp,M.continuous.comp_continuousOn v.cont,fun _ a _ b e => v.inj a b (M.injective e),
    v.first,v.last⟩

theorem Pieces.lower {k : ℝ → Strip} (v : Pieces k I P Q) (s : LowerBy k f I) :
    Pieces f I P Q := by
  obtain ⟨G,_,e,_⟩ := s.chart
  have h := v.mapped G
  exact ⟨v.comp,h.cont.congr e.symm,fun _ a _ b d =>
    h.inj a b ((e a).trans (d.trans (e b).symm)),v.first,v.last⟩

end
end Tame.Flow
end

/-! ## Intrexagon.OpenErrors -/
section

/-!
# Open errors at the double cuts

On the middle interval an adverse comparison is a mark lying higher
than an exterior one on the same fiber. Complete pairs are excluded
even on distinguished levels for the covering and short cases.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def OnlyWeak (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (x h : ℝ) :=
  ¬ Distinguished J K p m (ordinate J K p h) → Bond J K p x h → ¬ OrdinaryFull J K p x h

def WeakMiddle (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l r R : ℝ) :=
  ∀ h ∈ Ioo l r, (∀ x ∈ Ico L l, OnlyWeak J K p m x h) ∧
    (∀ y ∈ Ioc r R, OnlyWeak J K p m y h)

def MissingMiddle (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l r R : ℝ) :=
  ∀ h ∈ Ioo l r, (∀ x ∈ Ico L l, Deficient J K p m x h) ∧
    (∀ y ∈ Ioc r R, Deficient J K p m y h)

variable {a b d p t i x h L l r R : ℝ} {J : Camera} {K : Knot} {m : Mode}

theorem Deficient.only (z : Deficient J K p m x h) : OnlyWeak J K p m x h :=
  fun _ => z.weak

theorem MissingMiddle.weak (z : MissingMiddle J K p m L l r R) : WeakMiddle J K p m L l r R :=
  fun _ e => ⟨fun _ g => ((z _ e).1 _ g).only,fun _ g => ((z _ e).2 _ g).only⟩

theorem CompletePair.hard (f : CompletePair J K p m i t)
    (b : Bond J K p i t) (v : Chosen J K p t) : Hard J K p t i := by
  have m := v.mate b.low b.same
  have z : ordinate J K p t = 0 := by rw [ordinate,on_proj v.mark]
  have w := f.signs b z
  rw [level_zero] at w
  exact ⟨⟨_,by rw [← on_alt v.mark]; exact b.lt,m⟩,w⟩

theorem Guards.right_rule (g : Guards J K p m L a l t d r R)
    (s : Target J K p L t R) (v : Survey J K p t m) (mh : h ∈ Ioo l r)
    (mx : x ∈ Ioc r R) : Deficient J K p m x h :=
  s.guarded_rev v g.start (g.al.trans_lt mh.1) mh.2 mx.1 mx.2 g.f

theorem Guards.early (g : Guards J K p m L a l t d r R)
    (s : Target J K p L t R) (v : Survey J K p t m)
    (lh : l < h) (hd : h < d) (mx : x ∈ Ico L l) : Deficient J K p m x h :=
  s.guarded v mx.1 mx.2 lh hd g.dr g.b

theorem Covered.missing (g : Covered J K p m L l t r R)
    (s : Target J K p L t R) (v : Survey J K p t m) : MissingMiddle J K p m L l r R := by
  obtain ⟨a,d,g,rd⟩ := g
  intro h mh
  exact ⟨fun _ z => g.early s v mh.1 (mh.2.trans_le rd) z,fun _ z => g.right_rule s v mh z⟩

theorem Target.only_left (s : Target J K p L t R) (lx : L ≤ x) (xh : x < h)
    (hr : h ≤ R) (n : ¬ StraddleF J K p m x h) : OnlyWeak J K p m x h := by
  intro o b f
  have y : CompletePair J K p m x h := Or.inl f
  exact n (y.forward b (fun e => o ⟨(e.distinguished xh).1,Or.inr (e.distinguished xh).2⟩)
    (s.walk lx hr))

theorem Target.only_right (s : Target J K p L t R) (lh : L ≤ h) (hx : h < x)
    (xr : x ≤ R) (n : ¬ StraddleB J K p m h x) : OnlyWeak J K p m x h := by
  intro o b f
  have y : CompletePair J K p m x h := Or.inl f
  have e : ¬ Earlier J K p m x h := by
    intro u
    have d := u.distinguished hx
    rw [b.on] at d
    exact o ⟨d.1,Or.inr d.2⟩
  exact n (y.straddle b e (s.walk lh xr))

theorem chosen_zero (v : Chosen J K p t) : ordinate J K p t = 0 := by
  rw [ordinate,on_proj v.mark]

end
end Tame.Level
end

/-! ## Intrexagon.UpperErrors -/
section

/-!
# Ordinary errors at upper cuts

On a flat half all the marks in question are on zero. A nonflat
half has an actual guard at the center, so only straddlers remain.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t x h L l r R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ}

theorem central_hit (y : signal J K p h = 0) : OnlyWeak J K p m x h := by
  have k : ordinate J K p h = 0 := by
    change alt J K p h * signal J K p h = 0
    rw [y,mul_zero]
  exact fun n => (n ⟨Or.inl k,Or.inl k⟩).elim

theorem UpperCut.left_weak (u : UpperCut J K p L l t)
    (s : Target J K p L t R) (v : Survey J K p t m)
    (mh : h ∈ Ioo l r) (mx : x ∈ Ico L l) (rr : r ≤ R)
    (no : t < h → ¬ StraddleF J K p m x h) : OnlyWeak J K p m x h := by
  rcases lt_trichotomy h t with ht|e|th
  · rcases u.guard with g|g
    · exact (s.guarded v mx.1 mx.2 mh.1 ht s.tr.le (Or.inl g)).only
    exact central_hit (g _ ⟨mx.1.trans_lt (mx.2.trans mh.1),ht⟩)
  · subst h
    exact central_hit v.reg.v.zero
  exact s.only_left mx.1 (mx.2.trans mh.1) (mh.2.le.trans rr) (no th)

theorem upper_twins (s : Target J K p L t R) (v : Survey J K p t m)
    (F : Missing (StraddleF J K p m) L t R) (B : Missing (StraddleB J K p m) L t R)
    (ll : L ≤ l) (lt : l < t) (tr : t < r) (rr : r ≤ R) (u : UpperCut J K p L l t)
    (z : UpperCut J K.back (-p) (backwards R) (backwards r) (backwards t)) :
    WeakMiddle J K p m L l r R := by
  intro h mh
  refine ⟨fun _ mx => u.left_weak s v mh mx rr (fun th =>
    F _ ⟨mx.1,mx.2.trans lt⟩ _ ⟨th,mh.2.le.trans rr⟩),?_⟩
  intro y my
  rcases lt_trichotomy h t with ht|e|th
  · exact s.only_right (ll.trans mh.1.le) (mh.2.trans my.1) my.2
      (B _ ⟨ll.trans mh.1.le,ht⟩ _ ⟨tr.trans my.1,my.2⟩)
  · subst h
    exact central_hit v.reg.v.zero
  rcases z.guard with g|g
  · exact (s.guarded_rev v s.lt.le th mh.2 my.1 my.2
      (show StraddleF J K p m t r from Or.inl g)).only
  have e := g (backwards h) ⟨sub_lt_sub_left (mh.2.trans_le rr) _,sub_lt_sub_left th _⟩
  rw [back_signal] at e
  exact central_hit e

theorem TerminalF.deficient (F : TerminalF J K p m D a c)
    (s : Target J K p L t R) (v : Survey J K p t m)
    (mb : b ∈ D) (md : d ∈ D) (la : L ≤ a) (lb : L ≤ b)
    (bc : b < c) (cd : c < d) (dr : d ≤ R) : Deficient J K p m d b := by
  intro f full
  exact F.back.deficient s.back v.back (mem_image_of_mem _ md) (mem_image_of_mem _ mb)
    (sub_le_sub_left dr _) (sub_lt_sub_left cd _) (sub_lt_sub_left bc _)
    (sub_le_sub_left lb _) (sub_le_sub_left la _) f.back full.reverse

end
end Tame.Level
end

/-! ## Intrexagon.FinalSign -/
section

/-!
# Final signs at the last mark of a pair

A final sign depends only on the last non-flat interval. Moving its
right end inside the terminal block leaves it unchanged. Extending it
to the left does too. This formulation works also for an oscillating
sequence of excursions.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def FinalSign (J : Camera) (K : Knot) (p k : ℝ) (s : Bool) (a c : ℝ) :=
  Initial (orients s (level J K.back (-p) k)) (backwards c) (backwards a)

def Access (J : Camera) (K : Knot) (p k : ℝ) (s : Bool) (a c : ℝ) :=
  Far (orients s (level J K p k)) a c

variable {a b c d p k i j u h : ℝ} {J : Camera} {K : Knot} {m : Mode} {T D : Set ℝ} {s : Bool}

theorem FinalSign.extend (f : FinalSign J K p k s b c) (ab : a ≤ b) :
    FinalSign J K p k s a c := extend_initial f (sub_le_sub_left ab _)

theorem Access.back (z : Access J K p k s i j) :
    Access J K.back (-p) k s (backwards i) (backwards j) := by
  cases s with
  | true => exact Or.imp back_plus back_minus z
  | false =>
    simp only [Access,orients,Bool.false_eq_true,↓reduceIte,Far,plus_neg,minus_neg] at z ⊢
    exact z.imp back_minus back_plus

theorem FinalSign.force (f : FinalSign J K p k s a c)
    (sg : Signed m k) (b : Bond J K p a c) (y : ordinate J K p c = k)
    (e : Access J K p k s a c) : StraddleF J K p m a c := by
  apply b.back.act (by rwa [back_ordinate]) sg
  have g := e.back
  cases s with
  | true => exact Or.inl ⟨f,g⟩
  | false => exact Or.inr ⟨f,g⟩

theorem level_final (con : IsPreconnected T)
    (z : ∀ i ∈ T, level J K p k i = 0)
    (gap : ∀ i ∈ T, NonflatGap (level J K p k) b i) :
    ∃ s, ∀ i ∈ T, FinalSign J K p k s b i := by
  have u := con.image backwards (continuous_const.sub continuous_id).continuousOn
  have q : initialChoice (level J K.back (-p) k) (backwards '' T) (backwards b) := by
    apply level_initial u
    · rintro _ ⟨i,m,rfl⟩
      rw [level,back_signal]; exact z _ m
    rintro _ ⟨i,m,rfl⟩
    exact (NonflatGap.back (J := layer J k) (gap _ m))
  rcases q with x|x
  · exact ⟨true,fun i m => x _ (mem_image_of_mem _ m)⟩
  exact ⟨false,fun i m => x _ (mem_image_of_mem _ m)⟩

theorem final_exists (h : NonflatGap (level J K p k) a c) :
    ∃ s, FinalSign J K p k s a c := by
  rcases initial_choice (NonflatGap.back (J := layer J k) h) with x|x
  · exact ⟨true,x⟩
  exact ⟨false,x⟩

theorem FinalSign.occurs (f : FinalSign J K p k s a c) :
    ∃ x ∈ Ioo a c, 0 < orients s (level J K p k) x := by
  obtain ⟨x,⟨cx,xa⟩,g⟩ := f.1
  obtain ⟨u,⟨cu,ua⟩,b⟩ := f.2 _ ⟨cx.trans xa,le_rfl⟩ f.1
  refine ⟨backwards u,⟨lt_sub_comm.mp ua,sub_lt_comm.mp cu⟩,?_⟩
  have eq := back_signal (layer J k) K p (backwards u)
  rw [back_back] at eq
  cases s <;> simpa [orients,level,eq] using b

theorem TerminalB.after (g : TerminalB J K p m D b d)
    (ma : a ∈ D) (mc : c ∈ D) (ab : a ≤ b) (dc : d ≤ c)
    (sg : Signed m k) (y : ordinate J K p c = k)
    (f : FinalSign J K p k s b c) (z : Bond J K p a c) :
    ¬ Access J K p k s a c :=
  fun u => g.containing ma mc ab dc ((f.extend ab).force sg z y u)

end
end Tame.Level
end

/-! ## Intrexagon.TerminalOff -/
section

/-!
# Consistent missing signs off the level of a terminal cut

Before the last endpoint, move towards the guard level. After the
last endpoint choose a final sign on the common block. The latter
test applies on the guard level too.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def MissingSign (J : Camera) (K : Knot) (p k : ℝ) (s : Bool) (T Q : Set ℝ) :=
  ∀ i ∈ T, ∀ j ∈ Q, Bond J K p j i → ¬ Access J K p k s j i

variable {a b c d p t k i j x L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {T D Q : Set ℝ} {s : Bool}

theorem sign_choice (z : ∃ s, MissingSign J K p k s T (closure Q)) :
    chosenSign J K p k T Q := by
  obtain ⟨s,h⟩ := z
  cases s with
  | true => exact Or.inl h
  | false => exact Or.inr h

theorem gap_left_of_level (l : front J K p b) (bc : b < c)
    (ne : ordinate J K p b ≠ k) : NonflatGap (level J K p k) b c := by
  have z : level J K p k b ≠ 0 := fun e => ne (l.level_iff.mp e)
  have n := (continuous_signal (layer J k) K p).continuousAt.eventually_ne z
  exact ((show ∀ᶠ x in 𝓝[>] b, x ∈ Ioo b c from Ioo_mem_nhdsGT bc).and
    (n.filter_mono nhdsWithin_le_nhds)).exists

theorem BPair.through (h : BPair J K p m b d) (sg : Signed m k) (dc : d ≤ c) :
    NonflatGap (level J K p k) b c := by
  by_cases e : ordinate J K p b = k
  · obtain ⟨u,⟨bu,ud⟩,z⟩ := (h.active.act e sg).gap
    exact ⟨u,⟨bu,ud.trans_le dc⟩,z⟩
  exact gap_left_of_level h.active.bond.high (h.lt.trans_le dc) e

theorem TerminalB.past (h : TerminalB J K p m D b d) (con : IsPreconnected T)
    (sg : Signed m k) (a : ∀ x ∈ Q, x ∈ D ∧ x ≤ b)
    (c : ∀ i ∈ T, i ∈ D ∧ d ≤ i ∧ front J K p i ∧ ordinate J K p i = k) :
    ∃ s, MissingSign J K p k s T Q := by
  obtain ⟨s,f⟩ := level_final con
    (fun _ mi => (c _ mi).2.2.1.level_iff.mpr (c _ mi).2.2.2)
    (fun _ mi => h.toBPair.through sg (c _ mi).2.1)
  exact ⟨s,fun i mi j mj => h.after (a _ mj).1 (c _ mi).1 (a _ mj).2 (c _ mi).2.1 sg
    (c _ mi).2.2.2 (f i mi)⟩

theorem toward_other (v : Survey J K p t m) (r : Target J K p L t R)
    (B : BPair J K p m b d) (dr : d ≤ R) (ab : a ∈ Icc L b) (bc : c ∈ Ioo b d)
    (f : Bond J K p a c) (sg : Signed m k) (e : ordinate J K p c = k)
    (ne : ordinate J K p b ≠ k)
    (h : Allowed (level J K p k) a c (ordinate J K p b - k)) : False := by
  subst k
  have lt := ab.2.lt_of_ne (fun x => ne (x ▸ f.on))
  have w := r.interlace ab.1 lt bc.1 bc.2 dr f B.active.bond
  exact v.absent (w.different v.reg v.levels.1 ne B.active (Or.inr ⟨sg,h⟩))

theorem TerminalB.off (g : TerminalB J K p m D b d)
    (v : Survey J K p t m) (r : Target J K p L t R) (dr : d ≤ R)
    (sg : Signed m k) (ne : ordinate J K p b ≠ k)
    (con : IsPreconnected T)
    (a : ∀ x ∈ Q, x ∈ D ∧ x ∈ Icc L b)
    (c : ∀ i ∈ T, i ∈ D ∧ b < i ∧ front J K p i ∧ ordinate J K p i = k) :
    ∃ s, MissingSign J K p k s T Q := by
  by_cases late : ∀ i ∈ T, d ≤ i
  · exact g.past con sg (fun _ h => ⟨(a _ h).1,(a _ h).2.2⟩)
      (fun _ h => ⟨(c _ h).1,late _ h,(c _ h).2.2⟩)
  push Not at late
  obtain ⟨j,mj,jd⟩ := late
  have early (i) (mi : i ∈ T) : i ∈ Ioo b d := by
    refine ⟨(c _ mi).2.1,lt_of_not_ge fun di => ne ?_⟩
    exact g.active.bond.on.symm.trans (c d (con.ordConnected.out mj mi ⟨jd.le,di⟩)).2.2.2
  have z (i) (mi : i ∈ T) (j) (mj : j ∈ Q) (f : Bond J K p j i) :=
    toward_other v r g.toBPair dr (a _ mj).2 (early _ mi) f sg (c _ mi).2.2.2 ne
  rcases ne.lt_or_gt with h|h
  · exact ⟨false,fun i u j b f l => z i u j b f (Or.inr ⟨sub_neg.mpr h,l⟩)⟩
  exact ⟨true,fun i u j b f l => z i u j b f (Or.inl ⟨sub_pos.mpr h,l⟩)⟩

end
end Tame.Level
end

/-! ## Intrexagon.FinalAcross -/
section

/-!
# Propagation on a flat interval

No block endpoints are chosen. Comparability in both directions is
exactly what is needed to transfer a final sign. A connected set on a
level lies through a block, or lies strictly beyond it.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t k i j x L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {T D : Set ℝ}
  {s : Bool} {g : ℝ → ℝ}

theorem orients_not (s : Bool) (g : ℝ → ℝ) : orients (!s) g = -orients s g := by
  cases s <;> simp [orients]

theorem earlier_ne (z : Earlier J K p m c d) (on : ordinate J K p c = k)
    (f : ∀ i ∈ Icc d c, front J K p i) (nz : level J K p k i ≠ 0)
    (ic : i < c) : i < d := by
  by_contra a
  have di := le_of_not_gt a
  exact nz ((f _ ⟨di,ic.le⟩).level_iff.mpr ((BlockLE.const z (di.trans_lt ic)).2 _
    ⟨di,ic.le⟩ |>.trans on))

theorem FinalSign.retarget (z : FinalSign J K p k s b d)
    (cd : Earlier J K p m c d) (dc : Earlier J K p m d c)
    (yc : ordinate J K p c = k) (yd : ordinate J K p d = k)
    (f : ∀ i ∈ Icc d c, front J K p i) (g : ∀ i ∈ Icc c d, front J K p i) :
    FinalSign J K p k s b c := by
  apply SameGap.initial (x := (backwards d,backwards b)) (y := (backwards c,backwards b))
    _ z
  intro u n
  have nz : level J K p k (backwards u) ≠ 0 := by
    intro eq
    apply n
    apply (orients_zero _ _ _).mpr
    unfold level at eq
    rw [← back_signal _ K p (backwards u),back_back] at eq
    exact eq
  have e (i) : backwards i < u ↔ backwards u < i := sub_lt_comm
  exact and_congr_left' ((e d).trans ((Iff.intro
    (earlier_ne dc yd g nz) (earlier_ne cd yc f nz)).trans (e c).symm))

theorem common_earlier (con : IsPreconnected T)
    (sg : Signed m k) (on : ∀ i ∈ T, ordinate J K p i = k)
    (mi : i ∈ T) (mj : j ∈ T) : Earlier J K p m i j := by
  right
  rw [on _ mi]
  exact ⟨sg,fun _ u => on _ (con.ordConnected.out mj mi u)⟩

theorem terminal_split (con : IsPreconnected T)
    (sg : Signed m k) (on : ∀ i ∈ T, ordinate J K p i = k) (d : ℝ) :
    (∀ i ∈ T, Earlier J K p m i d) ∨ (∀ i ∈ T, ¬ Earlier J K p m i d) := by
  by_cases f : ∃ i ∈ T, Earlier J K p m i d
  · obtain ⟨i,mi,s⟩ := f
    exact Or.inl fun j mj => (common_earlier con sg on mj mi).trans s
  exact Or.inr (by simpa using f)

theorem TerminalB.on_last (g : TerminalB J K p m D b d)
    (r : Target J K p L t R) (lb : L ≤ b) (dr : d ≤ R)
    (ma : a ∈ D) (mc : c ∈ D) (ab : a ≤ b) (dc : d ≤ c) (cr : c ≤ R)
    (through : Earlier J K p m c d) (sg : Signed m (ordinate J K p b))
    (z : FinalSign J K p (ordinate J K p b) s b d) (f : Bond J K p a c) :
    ¬ Access J K p (ordinate J K p b) s a c := by
  have y := (BlockLE.link through dc).symm.trans g.active.bond.on
  exact g.after ma mc ab dc sg y (z.retarget through (Or.inl dc) y g.active.bond.on
    (r.walk (lb.trans g.lt.le) cr) (r.walk (lb.trans (g.lt.le.trans dc)) dr)) f

end
end Tame.Level
end

/-! ## Intrexagon.ThroughSign -/
section

/-!
# The cut level through the last block

For a full guard a final sign works. For a nonfull guard the available
initial sign works if it is also final or the first mark is flat.
In the flat case the last mark itself supplies that sign.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def ThroughSign (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ)
    (L b d R : ℝ) (s : Bool) :=
  ∀ a ∈ D, ∀ c ∈ D, L ≤ a → a < b → b < c → c ≤ R →
    Earlier J K p m c d → ordinate J K p c = ordinate J K p b →
    Bond J K p a c → ¬ Access J K p (ordinate J K p b) s a c

variable {a b c d p t k L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ} {s : Bool}
  {g : ℝ → ℝ}

theorem FinalSign.of_left (e : Left (orients s (level J K p k)) d) (bd : b < d) :
    FinalSign J K p k s b d := by
  have g (u) (h : backwards d < u) :
      ∃ v ∈ Ioo (backwards d) u, 0 < orients s (level J K.back (-p) k) v := by
    obtain ⟨x,⟨l,r⟩,pos⟩ := e (backwards u) (sub_lt_comm.mp h)
    refine ⟨backwards x,⟨back_order r,sub_lt_comm.mp l⟩,?_⟩
    cases s <;> simpa [orients,level,back_signal] using pos
  obtain ⟨v,m,h⟩ := g _ (sub_lt_sub_left bd _)
  exact ⟨⟨v,m,h.ne'⟩,fun _ u _ => g _ u.1⟩

theorem TerminalB.through_full (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b)) (full : CompletePair J K p m d b)
    (endS : FinalSign J K p (ordinate J K p b) s b d) :
    ThroughSign J K p m D L b d R s := by
  intro a ma c mc la ab bc cr through same f
  rcases lt_or_ge c d with cd|dc
  · have y := (r.interlace la ab bc cd dr f B.active.bond).shared v.reg v.levels.1 same.symm sg
    obtain ⟨x,mx,h⟩ := endS.occurs
    exact fun z => v.absent (y.occurs full z mx h)
  exact B.on_last r (la.trans ab.le) dr ma mc ab.le dc cr through sg.1 endS f

theorem complete_by_dual (sg : Signed m (ordinate J K p c))
    (f : Access J K p (ordinate J K p c) s a c)
    (g : Plus (orients s (level J K p (ordinate J K p c))) c) :
    CompletePair J K p m a c := by
  right
  refine ⟨sg,?_⟩
  cases s with
  | true => exact ⟨f,Or.inr ((minus_neg _ _).mpr g)⟩
  | false => exact ⟨Or.inr ((plus_neg _ _).mp g),f⟩

theorem TerminalB.through_initial (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (init : Initial (orients s (level J K p (ordinate J K p b))) b d)
    (has : Access J K p (ordinate J K p b) s d b)
    (tail : FinalSign J K p (ordinate J K p b) s b d ∨
      Flat (level J K p (ordinate J K p b)) b) :
    ThroughSign J K p m D L b d R s := by
  intro a ma c mc la ab bc cr through same f
  rcases lt_or_ge c d with cd|dc
  · have y := (r.interlace la ab bc cd dr f B.active.bond).shared v.reg v.levels.1 same.symm sg
    exact fun z => v.absent (y.initial init has z)
  have lb := la.trans ab.le
  have end_test := fun fin => B.on_last (s := s) r lb dr ma mc ab.le dc cr through sg.1 fin f
  rcases tail with fin|flat
  · exact end_test fin
  let g := orients s (level J K p (ordinate J K p b))
  have k : Flat g b := by cases s; exact flat.neg; exact flat
  have pos : Plus g d := Or.resolve_right has (flat_iff.mp k).2
  rcases dc.eq_or_lt with e|dc
  · subst c
    intro z
    apply B.deficient r v ma mc la ab bc cr dr f
    have y := B.active.bond.on
    rw [← y] at z
    have x : Plus (orients s (level J K p (ordinate J K p d))) d := by rw [y]; exact pos
    exact complete_by_dual (by rw [y]; exact sg.1) z x
  have live := r.walk (lb.trans B.lt.le) cr
  have z : g d = 0 := (orients_zero _ _ _).mpr (B.active.bond.low.level_iff.mpr B.active.bond.on)
  apply end_test
  apply FinalSign.of_left _ B.lt
  apply (Plus.sides pos z).resolve_right
  intro h
  obtain ⟨u,m,e⟩ := h _ dc
  have y := ((BlockLE.const through dc).2 _ (Ioo_subset_Icc_self m)).trans same
  exact e.ne' ((orients_zero _ _ _).mpr ((live _ (Ioo_subset_Icc_self m)).level_iff.mpr y))

end
end Tame.Level
end

/-! ## Intrexagon.OpenSign -/
section

/-!
# All open adverse contacts of a one-cut comparison

The exceptional terminal block is dealt with by the extra replacement.
On any connected set of higher hits there is a single missing sign
against every lower hit on the open opposite piece.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ} {s : Bool}

theorem TerminalB.last_sign (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (dr : d ≤ R)
    (sg : Signed m (ordinate J K p b))
    (nf : ¬ Flat (level J K p (ordinate J K p b)) b)
    (n : ¬ CompletePair J K p m d b)
    (fin : FinalSign J K p (ordinate J K p b) s b d)
    (ma : a ∈ D) (mc : c ∈ D) (la : L ≤ a) (ab : a < b)
    (bc : b < c) (cr : c ≤ R)
    (cd : Earlier J K p m c d) (dc : Earlier J K p m d c)
    (y : ordinate J K p c = ordinate J K p b) (o : Bond J K p a c) :
    ¬ Access J K p (ordinate J K p b) s a c := by
  have last := fin.retarget cd dc y B.active.bond.on
    (r.walk (la.trans (ab.trans B.lt).le) cr) (r.walk (la.trans (ab.trans bc).le) dr)
  exact fun h => B.extra ma mc ab bc dc (r.walk la (B.lt.le.trans dr)) nf
    (fun f => n (Or.inr ⟨sg,f⟩)) ((last.extend ab.le).force sg o y h)

theorem TerminalB.early_sign (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (init : Initial (orients s (level J K p (ordinate J K p b))) b d)
    (has : Access J K p (ordinate J K p b) s d b)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (y : ordinate J K p c = ordinate J K p b) (o : Bond J K p a c) :
    ¬ Access J K p (ordinate J K p b) s a c :=
  fun e => v.absent (((r.interlace la ab bc cd dr o B.active.bond).shared v.reg v.levels.1
    y.symm sg).initial init has e)

end
end Tame.Level
end

/-! ## Intrexagon.TwoMoves -/
section

/-!
# Moving both ranks in succession

A coincidence at a height still in the wrong order has to be
original and stationary at both stages. This holds also when some
transverse levels are reserved for a separate argument.
-/
namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

structure Cleared (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q V : Set ℝ)
    (F : Set Strip) (δ : ℝ) : Prop where
  appr : Made M
  short : Small M δ
  fixed : EqOn M id F
  lock : V ⊆ {0} → ∀ i ∈ closure P, i ∈ closure Q → M (f i) = f i
  horiz : ∀ i ∈ I, (M (f i)).2.1 = (f i).2.1
  remains : ∀ i ∈ P, ∀ j ∈ Q, (M (f j)).1 < (M (f i)).1 →
    (M (f i)).2 = (M (f j)).2 → M (f i) = f i ∧ M (f j) = f j ∧ (f i).2.2 ∉ V
  thin : ∀ L R, Icc L R ⊆ I → (∀ u, Thin f (Icc L R) u) →
    ∀ u, Thin (M ∘ f) (Icc L R) u

variable {f k : ℝ → Strip} {I P Q S T V : Set ℝ} {F G : Set Strip} {δ i j : ℝ}
  {M N : Strip ≃ₜ Strip}

theorem Cleared.order (h : Cleared M f I P Q V F δ) (all : ∀ i ∈ P, (f i).2.2 ∈ V) :
    WholeBefore (M ∘ f) P Q :=
  fun i mi j mj same => le_of_not_gt fun g => (h.remains _ mi _ mj g same).2.2 (all _ mi)

theorem Partial.original (h : Partial M f I P Q S F δ) (mi : i ∈ P) (mj : j ∈ Q)
    (lo : (M (f j)).1 < (M (f i)).1) (e : (M (f i)).2 = (M (f j)).2) :
    M (f i) = f i ∧ M (f j) = f j ∧
      (f j).1 < (f i).1 ∧ (f i).2 = (f j).2 ∧ i ∉ S := by
  obtain ⟨a,b⟩ := h.remains _ mi _ mj lo e
  have q : M (f j) = f j := h.lock (subset_closure mj)
  rw [a,q] at lo e
  exact ⟨a,q,lo,e,b⟩

theorem Partial.finish (h : Partial M f I P Q S F δ)
    (cover : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
      (f i).2.2 ∈ V → i ∈ S) : Cleared M f I P Q V F δ := by
  refine ⟨h.appr,h.short,h.fixed,fun _ _ _ m => h.lock m,h.horiz,?_,h.thin⟩
  intro i mi j mj lo e
  obtain ⟨a,b,z,u,n⟩ := h.original mi mj lo e
  exact ⟨a,b,fun v => n (cover _ mi _ mj z u v)⟩

theorem small_pair (a : Small M (δ/2)) (b : Small N (δ/2)) : Small (M.trans N) δ :=
  fun x => (dist_triangle (N (M x)) (M x) x).trans_lt
    ((add_lt_add (b _) (a _)).trans_eq (add_halves δ))

theorem Partial.then_low (h : Partial M f I P Q S G (δ/2)) (fg : F ⊆ G)
    (w : LowPartial N (M ∘ f) I P Q T F (δ/2))
    (cover : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
      (f i).2.2 ∈ V → i ∈ S ∨ j ∈ T) : Cleared (M.trans N) f I P Q V F δ := by
  refine ⟨h.appr.trans w.appr,small_pair h.short w.short,?_,
    fun _ _ mi mj => (w.lock mi).trans (h.lock mj),?_,?_,?_⟩
  · intro x m
    have z : M x = x := h.fixed (fg m)
    rw [Homeomorph.trans_apply,z]
    exact w.fixed m
  · intro i mi
    exact (w.horiz i mi).trans (h.horiz i mi)
  · intro i mi j mj lo e
    obtain ⟨b,r⟩ := w.remains _ mi _ mj lo e
    have a : N ((M ∘ f) i) = (M ∘ f) i := w.lock (subset_closure mi)
    change (N ((M ∘ f) j)).1 < (N ((M ∘ f) i)).1 at lo
    change (N ((M ∘ f) i)).2 = (N ((M ∘ f) j)).2 at e
    rw [a,b] at lo e
    obtain ⟨u,v,z,y,n⟩ := h.original mi mj lo e
    exact ⟨a.trans u,b.trans v,fun t => (cover i mi j mj z y t).elim n r⟩
  exact fun L R inc tf => w.thin L R inc (h.thin L R inc tf)

def frozenPrefix (k : ℝ → Strip) (I : Set ℝ) (w y : ℝ) :=
  {i ∈ I | i ≤ w ∧ (k i).2.2 = y}

theorem Pieces.frozen {w y : ℝ} (h : Pieces k I P Q) (s : LowerBy k f I) :
    IsClosed (f '' frozenPrefix k I w y) := by
  have e : f '' frozenPrefix k I w y =
      (f '' (I ∩ Iic w)) ∩ {z : Strip | z.2.2 = y} := by
    ext x
    constructor
    · rintro ⟨i,⟨mi,iw,eq⟩,rfl⟩
      exact ⟨⟨i,⟨mi,iw⟩,rfl⟩,(congrArg Prod.snd (s.fixed mi)).trans eq⟩
    rintro ⟨⟨i,⟨mi,iw⟩,rfl⟩,eq⟩
    exact ⟨i,⟨mi,iw,(congrArg Prod.snd (s.fixed mi)).symm.trans eq⟩,rfl⟩
  rw [e]
  exact ((h.comp.inter_right isClosed_Iic).image_of_continuousOn
    ((h.lower s).cont.mono inter_subset_left)).isClosed.inter
    (isClosed_eq continuous_snd.snd continuous_const)

theorem weight_order {x y u v r : ℝ} (p : r ≠ 0)
    (lt : x < y → u < v) (gt : y < x → v < u)
    (le : r * (y-x) ≤ 0) (eq : x = y → u = v) : r * (v-u) ≤ 0 := by
  rcases lt_or_gt_of_ne p with n|n
  · have a : x ≤ y := sub_nonneg.mp (nonneg_of_mul_nonpos_right le n)
    have b : u ≤ v := a.lt_or_eq.elim (fun e => (lt e).le) (fun e => (eq e).le)
    exact mul_nonpos_of_nonpos_of_nonneg n.le (sub_nonneg.mpr b)
  have a : y ≤ x := sub_nonpos.mp (nonpos_of_mul_nonpos_right le n)
  have b : v ≤ u := a.lt_or_eq.elim (fun e => (gt e).le) (fun e => (eq e.symm).ge)
  exact mul_nonpos_of_nonneg_of_nonpos n.le (sub_nonpos.mpr b)

end
end Tame.Flow
end

/-! ## Intrexagon.ErrorGroups -/
section

/-!
# Grouping the errors that a terminal guard can already remove

The chosen higher marks need not be closed. Off the level of the cut
the missing sign against the open side is also missing against its
closure. A closed earlier interval strictly before the cut permits
work on the cut level as well.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c d p t i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {T D Q P : Set ℝ}

theorem Deficient.extreme (n : Deficient J K p m i j) (f : Bond J K p i j)
    (sg : Signed m (ordinate J K p j)) :
    ordinate J K p j ∈ extrema (ordinate J K p) := by
  by_contra u
  exact n.sign f sg (full_of_both (nonextreme f.high rfl u))

theorem one_value (c : IsPreconnected T) (live : ∀ i ∈ T, front J K p i)
    (ext : ∀ i ∈ T, ordinate J K p i ∈ extrema (ordinate J K p))
    (e : i ∈ T) : ∀ j ∈ T, ordinate J K p j = ordinate J K p i := by
  have a : ContinuousOn (ordinate J K p) T :=
    fun _ x => (view_ct (live _ x)).snd.continuousWithinAt
  have sub : ordinate J K p '' T ⊆ extrema (ordinate J K p) := by
    rintro _ ⟨j,m,rfl⟩
    exact ext j m
  exact fun _ h => (extrema_countable _).isTotallyDisconnected _ sub (c.image _ a)
    (mem_image_of_mem _ h) (mem_image_of_mem _ e)

theorem TerminalB.conflicts (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ Q, x ∈ D ∧ x ∈ Ico L b)
    (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (f : i ∈ Flow.conflicts (Chord.image J K p) P Q)
    (sg : Signed m (ordinate J K p i)) : ordinate J K p i ∈ extrema (ordinate J K p) := by
  obtain ⟨mi,j,mj,h,e⟩ := f
  obtain ⟨x,lj,jb⟩ := a _ mj
  obtain ⟨y,bi,ir⟩ := c _ mi
  exact (B.deficient r v x y lj jb bi ir dr).extreme
    ⟨r.live _ ⟨lj,jb.le.trans (B.lt.le.trans dr)⟩,r.live _ ⟨lb.trans bi.le,ir⟩,e.symm,h⟩ sg

end
end Tame.Level
end

/-! ## Intrexagon.TerminalMotion -/
section

/-!
# Small motions at a terminal cut

For line viewers this already orders the open pieces at any ordinary
terminal cut. For every viewer the same argument removes all selected
errors except those on the cut level, leaving only the original
unselected errors.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j δ : ℝ} {J : Camera} {K : Knot} {Q P S I : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {M : Strip ≃ₜ Strip}

theorem original_error (mm : Partial M f I P Q S F δ)
    (s : LowerBy (Chord.image J K p) f I)
    (tk : Pieces (Chord.image J K p) I P Q)
    (mi : i ∈ P) (mj : j ∈ Q)
    (bad : (M (f j)).1 < (M (f i)).1) (e : (M (f i)).2 = (M (f j)).2) :
    i ∈ Flow.conflicts (Chord.image J K p) P Q ∧ i ∉ S := by
  obtain ⟨h,y⟩ := mm.remains _ mi _ mj bad e
  have g : M (f j) = f j := mm.lock (subset_closure mj)
  rw [h,g] at e bad
  rw [s.fixed (tk.first mi),s.fixed (tk.last mj)] at e
  exact ⟨⟨mi,j,mj,(s.before (tk.last mj) (tk.first mi) e.symm).mp bad,e⟩,y⟩

end
end Tame.Level
end

/-! ## Intrexagon.GapOrdered -/
section

/-!
# A nonfull cut with a change of sign

The first flat block pins the cut. A subsequent return at greater
height cannot follow an excursion of the other sign before the end
of the backward pair. The two witnesses inside the gap are obtained
from the ends of the first block and a later positive excursion.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Horizontal
noncomputable section

variable {b d p t i L R u h x z y e : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ}
  {s : Bool}

theorem Chosen.ordered_gap (v : Chosen J K p t) (hd : h < d)
    (dp : d < p) (pb : p < b+1) (mb : AtPlane J K p b x z)
    (mh : AtPlane J K p h x y) (md : AtPlane J K p d x e) (high : z < y) (low : e < z)
    (live : ∀ i ∈ Ioo b d, 0 < J.L (ray K p i))
    (init : Initial (-(signal J K p)) b d) (miss : ¬ Minus (signal J K p) b)
    (plus : Plus (signal J K p) b) (bu : b < u) (uh : u < h)
    (pos : 0 < signal J K p u) : Minor.HasCertificate K := by
  have cg := continuous_signal J K p
  obtain ⟨q,⟨bq,qu⟩,block,listedQ,neg⟩ := initial_oriented (s := false)
    cg bu (uh.trans hd) mb.level pos.ne' init (fun w => miss ((plus_neg _ _).mp w))
  have pin : b ∈ pins (signal J K p) t :=
    Or.inr (Or.inr ⟨plus.mono (fun _ w => w.ne'),Or.inl ⟨q,bq,block⟩⟩)
  have qp : q ∈ pins (signal J K p) t := Or.inr (Or.inr listedQ)
  have minus : Minus (signal J K p) q := (plus_neg _ _).mp (neg.mono fun _ w => w.2)
  obtain ⟨r,⟨ur,rh⟩,rz,rp,pr⟩ := right_endpoint (t := t) cg uh pos mh.level.le
  have strict := rh.lt_of_ne fun w => v.clean.distinct mb mh high.ne pin (w ▸ rp)
  have qr := qu.trans ur
  have rd := strict.trans hd
  obtain ⟨A,U,mq⟩ : ∃ A U, AtPlane J K p q A U :=
    ⟨_,_,site (block q ⟨bq.le,le_rfl⟩) (live q ⟨bq,qr.trans rd⟩)⟩
  obtain ⟨C,V,mr⟩ : ∃ C V, AtPlane J K p r C V :=
    ⟨_,_,site rz (live r ⟨bq.trans qr,rd⟩)⟩
  have ne := v.clean.away v.faithful mb mq pin qp bq (qr.trans (rd.trans (dp.trans pb)))
  have nc := v.clean.away v.faithful mb mr pin rp (bq.trans qr) (rd.trans (dp.trans pb))
  obtain ⟨B,Q,H,D,th,td⟩ := v.clean.unit_frame mb mq mh md pin ne high.ne low.ne'
  have R := reframed mr (A-x)⁻¹ x
  have nc' : 0 ≠ change C (A-x)⁻¹ x := by
    simp [change,sub_ne_zero.mpr ne,sub_ne_zero.mpr nc]
  exact gap bq strict hd dp pb B plus Q R (Or.inl ⟨qr,minus,pr⟩) H D th.both.2 td.both.2 nc' high low

theorem Chosen.gap_side (v : Chosen J K p t) (hd : h < d)
    (dp : d < p) (pb : p < b+1) (mb : AtPlane J K p b x z)
    (mh : AtPlane J K p h x y) (md : AtPlane J K p d x e) (high : z < y) (low : e < z)
    (live : ∀ i ∈ Ioo b d, 0 < J.L (ray K p i))
    (init : Initial (orients s (signal J K p)) b d)
    (miss : ¬ Plus (orients s (signal J K p)) b) (nf : ¬ Flat (signal J K p) b)
    (bu : b < u) (uh : u < h) (pos : 0 < orients (!s) (signal J K p) u) :
    Minor.HasCertificate K := by
  cases s with
  | false =>
    have no : ¬ Minus (signal J K p) b := fun g => miss ((plus_neg _ _).mpr g)
    have yes : Plus (signal J K p) b := by_contra fun g => nf (flat_iff.mpr ⟨g,no⟩)
    exact v.ordered_gap hd dp pb mb mh md high low live init no yes bu uh pos
  | true =>
    have yes : Minus (signal J K p) b := by_contra fun g => nf (flat_iff.mpr ⟨miss,g⟩)
    refine v.flip.ordered_gap hd dp pb (flip_mark mb) (flip_mark mh) (flip_mark md)
      high low live ?_ ?_ ?_ bu uh ?_
    · rw [opposite_signal,neg_neg]
      exact init
    · rw [opposite_signal,minus_neg]
      exact miss
    · rw [opposite_signal,plus_neg]
      exact yes
    · rw [opposite_signal]
      exact pos

theorem TerminalB.no_high (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (init : Initial (orients s (level J K p (ordinate J K p b))) b d)
    (miss : ¬ Plus (orients s (level J K p (ordinate J K p b))) b)
    (nf : ¬ Flat (level J K p (ordinate J K p b)) b)
    (fin : FinalSign J K p (ordinate J K p b) (!s) b d)
    (bh : b < h) (hd : h < d) (dh : Earlier J K p m d h) :
    ¬ Bond J K p b h := by
  intro high
  have low := B.active.bond
  have pb : p < b+1 := r.pl.trans_le (by gcongr)
  have dp := dr.trans_lt r.rp
  obtain ⟨w,ch⟩ := sg.chosen v.reg v.levels.1
    ⟨sub_lt_iff_lt_add.mpr pb,B.lt.trans dp⟩ high.low rfl
  obtain ⟨u,⟨bu,uh⟩,pos⟩ := (fin.retarget (Or.inl hd.le) dh high.on.symm low.on
    (r.walk (lb.trans B.lt.le) (hd.le.trans dr)) (r.walk (lb.trans bh.le) dr)).occurs
  have mh := high.high.mark high.on.symm
  have md := low.low.mark low.on
  rw [← high.same] at mh
  rw [low.same] at md
  exact v.absent (ch.gap_side hd dp pb (high.low.mark rfl) mh md high.lt low.lt
    (fun _ m => r.live _ ⟨lb.trans m.1.le,m.2.le.trans dr⟩) init miss nf bu uh pos)

end
end Tame.Level
end

/-! ## Intrexagon.ClosedNonfull -/
section

/-!
# Closing the earlier piece at a nonfull backward cut

Only marks with a genuine open-piece error are to be moved.
This supplies one of the two missing signs even at the cut itself.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b c d p t k i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {T D Q : Set ℝ} {s : Bool}

def OpenMates (J : Camera) (K : Knot) (p b : ℝ) (T Q : Set ℝ) : Prop :=
  ∀ i ∈ T, ∃ j ∈ Q, j < b ∧ Bond J K p j i

theorem OpenMates.close (e : OpenMates J K p b T Q)
    (before : ∀ j ∈ Q, j ≤ b) (miss : ¬ Plus (orients s (level J K p k)) b)
    (h : ∀ i ∈ T, ∀ j ∈ Q, j < b → Bond J K p j i → ¬ Access J K p k s j i) :
    MissingSign J K p k s T Q := by
  intro i mi j mj f
  rcases (before j mj).lt_or_eq with u|rfl
  · exact h i mi j mj u f
  obtain ⟨x,mx,xb,g⟩ := e _ mi
  exact fun a => a.elim miss (fun z => h _ mi _ mx xb g (Or.inr z))

theorem TerminalB.closed_nonfull (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (n : ¬ CompletePair J K p m d b)
    (con : IsPreconnected T) (hits : OpenMates J K p b T Q)
    (a : ∀ x ∈ Q, x ∈ D ∧ x ∈ Icc L b)
    (c : ∀ i ∈ T, i ∈ D ∧ i ∈ Ioc b R ∧ ordinate J K p i = ordinate J K p b) :
    ∃ s, MissingSign J K p (ordinate J K p b) s T Q := by
  have on := fun i u => (c i u).2.2
  have before := fun j mj => (a j mj).2.2
  rcases terminal_split con sg.1 on d with through|past
  · have act := B.active.act rfl sg.1
    obtain ⟨s,init,f,miss⟩ := active_side act (fun z => n (Or.inr ⟨sg.1,z⟩))
    by_cases z : FinalSign J K p (ordinate J K p b) s b d ∨
        Flat (level J K p (ordinate J K p b)) b
    · refine ⟨s,hits.close before miss ?_⟩
      intro i mi j mj jb
      obtain ⟨u,⟨bi,ir⟩,y⟩ := c _ mi
      exact B.through_initial r v dr sg init f z _ (a _ mj).1 _ u
        (a _ mj).2.1 jb bi ir (through _ mi) y
    by_cases last : ∃ i ∈ T, Earlier J K p m d i
    · obtain ⟨k,mk,dk⟩ := last
      obtain ⟨w,fin⟩ := final_exists act.gap
      have ne : w ≠ s := by rintro rfl; exact z (Or.inl fin)
      have eq : w = !s := by cases w <;> cases s <;> first | rfl | exact (ne rfl).elim
      subst w
      refine ⟨!s,?_⟩
      intro i mi j mj
      obtain ⟨m,l,h⟩ := a _ mj
      obtain ⟨u,⟨y,e⟩,q⟩ := c _ mi
      have di := dk.trans (common_earlier con sg.1 on mk mi)
      rcases h.lt_or_eq with jb|rfl
      · exact B.last_sign r dr sg.1 (not_or.mp z).2 n fin m u l jb y e (through _ mi) di q
      rcases lt_or_ge i d with id'|dle
      · exact fun g => (B.no_high r v lb dr sg init miss (not_or.mp z).2 fin y id' di g).elim
      exact B.on_last r lb dr m u le_rfl dle e (through _ mi) sg.1 fin
    refine ⟨s,hits.close before miss ?_⟩
    intro i mi j mj jb
    have id' : i < d := lt_of_not_ge fun e => last ⟨i,mi,Or.inl e⟩
    exact B.early_sign r v dr sg init f (a _ mj).2.1 jb (c _ mi).2.1.1 id' (on i mi)
  apply B.past con sg.1 (fun _ y => ⟨(a _ y).1,(a _ y).2.2⟩)
  intro i mi
  have di : d ≤ i := le_of_not_gt fun e => past i mi (Or.inl e.le)
  exact ⟨(c _ mi).1,di,r.live _ ⟨lb.trans (B.lt.le.trans di),(c _ mi).2.1.2⟩,on i mi⟩

end
end Tame.Level
end

/-! ## Intrexagon.OneSidedSigns -/
section

/-!
# Signs on the piece of the germ used in the comparison

The high mark belongs to the later piece. If the earlier mark is
the cut itself, only approaches from its left can obstruct the move.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def LeftMissing (J : Camera) (K : Knot) (p b k : ℝ) (s : Bool) (T Q : Set ℝ) :=
  ∀ i ∈ T, ∀ j ∈ Q, Bond J K p j i →
    ¬ Minus (orients s (level J K p k)) i ∧
      (¬ Plus (orients s (level J K p k)) j ∨
        (j = b ∧ ¬ Left (orients s (level J K p k)) b))

variable {a b p k i j : ℝ} {J : Camera} {K : Knot} {m : Mode} {T Q P : Set ℝ} {s : Bool}
  {g : ℝ → ℝ}

theorem MissingSign.at_left (v : MissingSign J K p k s T Q) :
    LeftMissing J K p b k s T Q := by
  intro i mi j mj f
  have a := not_or.mp (v _ mi _ mj f)
  exact ⟨a.2,Or.inl a.1⟩

theorem before_cut (no : ¬ Left g b) : ∀ᶠ i in 𝓝 b, i < b → g i ≤ 0 := by
  unfold Left at no
  push Not at no
  obtain ⟨a,ab,w⟩ := no
  filter_upwards [Ioi_mem_nhds ab] with i ai ib
  exact w i ⟨ai,ib⟩

theorem after_cut (no : ¬ Right g b) : ∀ᶠ i in 𝓝 b, b < i → g i ≤ 0 := by
  unfold Right at no
  push Not at no
  obtain ⟨a,ab,w⟩ := no
  filter_upwards [Iio_mem_nhds ab] with i ai ib
  exact w i ⟨ib,ai⟩

theorem LeftMissing.safe (h : LeftMissing J K p b k s T (closure Q))
    (op : ∀ j ∈ Q, j < b) (hi : ∀ i ∈ T, front J K p i)
    (hj : ∀ j ∈ closure Q, front J K p j) (mi : i ∈ T) :
    safeAgainst (Chord.image J K p) P Q i (weight s) := by
  intro j mj z same
  have f : Bond J K p j i := ⟨hj _ mj,hi _ mi,same.symm,z⟩
  obtain ⟨a,u⟩ := h i mi j mj f
  have ht : ∀ᶠ y in 𝓝 i, 0 ≤ orients s (level J K p k) y :=
    (not_frequently.mp a).mono fun _ e => not_lt.mp e
  have low : ∀ᶠ x in 𝓝 j, x ∈ Q → orients s (level J K p k) x ≤ 0 := by
    rcases u with l|⟨rfl,l⟩
    · exact (not_frequently.mp l).mono fun _ n _ => not_lt.mp n
    exact (before_cut l).mono fun _ n m => n (op _ m)
  filter_upwards [ht.prod_nhds low,oriented_bound f.high f.low k s] with w y r u
  exact (r y.1 (y.2 u.2.1)).1

end
end Tame.Level
end

/-! ## Intrexagon.FullHinge -/
section

/-!
# The hinge test in the active coordinates

Two obstructions at the same cut force both a missing left sign
and a region in which the final sign has not yet occurred.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {a b d p t h x e z y w L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ}
  {s : Bool}

theorem Chosen.hinge_side (v : Chosen J K p t) (absent : ¬ Minor.HasCertificate K)
    (ab : a < b) (bh : b < h) (hd : h < d) (dp : d < p) (pa : p < a+1)
    (ma : AtPlane J K p a x e) (mb : AtPlane J K p b x z) (mh : AtPlane J K p h x y)
    (md : AtPlane J K p d x w) (ez : e < z) (zy : z < y) (wz : w < z)
    (l : Left (orients s (signal J K p)) b)
    (n : Right (orients (!s) (signal J K p)) b)
    (occ : ∃ i ∈ Ioo b d, 0 < orients s (signal J K p) i)
    (front : ∀ u ∈ Ioo b h, 0 < J.L (ray K p u)) :
    ¬ Left (orients (!s) (signal J K p)) b ∧
      ∀ i ∈ Ioo b h, orients s (signal J K p) i ≤ 0 := by
  cases s with
  | true =>
    exact v.clean.hinge v.faithful v.rules absent ab bh hd dp pa ma mb mh md
      ez zy wz l n occ front
  | false =>
    have hv := v.flip
    have H := hv.clean.hinge hv.faithful hv.rules absent ab bh hd dp pa
      (flip_mark ma) (flip_mark mb) (flip_mark mh) (flip_mark md) ez zy wz
    rw [opposite_signal,neg_neg] at H
    exact H l n occ front

theorem TerminalB.hinge (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (la : L ≤ a) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (ab : a < b) (bh : b < h) (hd : h < d)
    (f : Bond J K p a b) (u : Bond J K p b h)
    (l : Left (orients s (level J K p (ordinate J K p b))) b)
    (n : Right (orients (!s) (level J K p (ordinate J K p b))) b)
    (fin : FinalSign J K p (ordinate J K p b) s b d) :
    ¬ Left (orients (!s) (level J K p (ordinate J K p b))) b ∧
      ∀ i ∈ Ioo b h, orients s (level J K p (ordinate J K p b)) i ≤ 0 := by
  have pa : p < a+1 := r.pl.trans_le (by gcongr)
  have dp := dr.trans_lt r.rp
  have low := B.active.bond
  obtain ⟨_,ch⟩ := sg.chosen v.reg v.levels.1
    ⟨(sub_lt_iff_lt_add.mpr pa).trans ab,B.lt.trans dp⟩ f.high rfl
  have ma := f.low.mark f.on
  have mh := u.high.mark u.on.symm
  have md := low.low.mark low.on
  rw [f.same] at ma
  rw [← u.same] at mh
  rw [low.same] at md
  exact ch.hinge_side v.absent ab bh hd dp pa ma (f.high.mark rfl) mh md f.lt u.lt low.lt l n
    fin.occurs (fun _ m => r.live _ ⟨la.trans (ab.trans m.1).le,(m.2.trans hd).le.trans dr⟩)

end
end Tame.Level
end

/-! ## Intrexagon.ChooseHigher -/
section

/-!
# When it suffices to move the higher points

The hinge chooses the earlier split without selecting an endpoint
of the level set. A connected group meeting a blocked fiber lies
strictly before the last block. Use the other sign on that group.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def HighCase (J : Camera) (K : Knot) (p L b k : ℝ) (s : Bool) :=
  Left (orients s (level J K p k)) b →
    Right (orients (!s) (level J K p k)) b ∧ ∃ a ∈ Ico L b, Bond J K p a b

variable {a b c d p t k i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {T D Q : Set ℝ} {s : Bool}

theorem OpenMates.left_missing (e : OpenMates J K p b T Q)
    (before : ∀ j ∈ Q, j ≤ b)
    (miss : Left (orients s (level J K p k)) b → b ∈ Q → ∀ i ∈ T, ¬ Bond J K p b i)
    (h : ∀ i ∈ T, ∀ j ∈ Q, j < b → Bond J K p j i → ¬ Access J K p k s j i) :
    LeftMissing J K p b k s T Q := by
  intro i mi j mj f
  obtain ⟨x,mx,xb,g⟩ := e i mi
  refine ⟨(not_or.mp (h _ mi _ mx xb g)).2,?_⟩
  rcases (before j mj).lt_or_eq with u|rfl
  · exact Or.inl (not_or.mp (h _ mi _ mj u f)).1
  exact Or.inr ⟨rfl,fun l => miss l mj i mi f⟩

theorem TerminalB.choose_higher (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (full : CompletePair J K p m d b)
    (fin : FinalSign J K p (ordinate J K p b) s b d)
    (mode : HighCase J K p L b (ordinate J K p b) s)
    (con : IsPreconnected T) (hits : OpenMates J K p b T Q)
    (a : ∀ x ∈ Q, x ∈ D ∧ x ∈ Icc L b)
    (c : ∀ i ∈ T, i ∈ D ∧ i ∈ Ioc b R ∧ ordinate J K p i = ordinate J K p b) :
    ∃ z, LeftMissing J K p b (ordinate J K p b) z T Q := by
  have on := fun i u => (c i u).2.2
  have before := fun j mj => (a j mj).2.2
  rcases terminal_split con sg.1 on d with through|past
  · by_cases ok : Left (orients s (level J K p (ordinate J K p b))) b →
        b ∈ Q → ∀ h ∈ T, ¬ Bond J K p b h
    · refine ⟨s,hits.left_missing before ok ?_⟩
      intro i mi j mj jb
      obtain ⟨u,⟨bi,ir⟩,y⟩ := c _ mi
      exact B.through_full r v dr sg full fin _ (a _ mj).1 _ u
        (a _ mj).2.1 jb bi ir (through _ mi) y
    push Not at ok
    obtain ⟨l,mb,h,mh,hg⟩ := ok
    obtain ⟨n,x,⟨lx,xb⟩,fx⟩ := mode l
    obtain ⟨u,⟨bh,hr⟩,y⟩ := c _ mh
    have hd : h < d := lt_of_not_ge fun dh =>
      B.on_last r lb dr (a _ mb).1 u le_rfl dh hr (through _ mh) sg.1 fin hg (Or.inl l.plus)
    obtain ⟨no,noPos⟩ := B.hinge r v lx dr sg xb bh hd fx hg l n fin
    have early (i) (mi : i ∈ T) : i < d := by
      by_contra! di
      have dh : Earlier J K p m d h :=
        (show Earlier J K p m d i from Or.inl di).trans (common_earlier con sg.1 on mi mh)
      obtain ⟨w,mw,pos⟩ := (fin.retarget (through _ mh) dh y B.active.bond.on
        (r.walk (lb.trans B.lt.le) hr) (r.walk (lb.trans bh.le) dr)).occurs
      exact pos.not_ge (noPos _ mw)
    refine ⟨!s,hits.left_missing before (fun f => (no f).elim) ?_⟩
    intro i mi j mj jb f z
    obtain ⟨w,mw,pos⟩ := n d B.lt
    have same := (r.interlace (a _ mj).2.1 jb (c _ mi).2.1.1 (early i mi) dr f
      B.active.bond).shared v.reg v.levels.1 (on i mi).symm sg
    exact v.absent (same.occurs full z mw pos)
  obtain ⟨z,g⟩ := B.past (k := ordinate J K p b) con sg.1
    (fun x mx => ⟨(a x mx).1,before x mx⟩) (by
      intro i mi
      have di : d ≤ i := le_of_not_gt fun e => past i mi (Or.inl e.le)
      exact ⟨(c _ mi).1,di,r.live _ ⟨lb.trans (B.lt.le.trans di),(c _ mi).2.1.2⟩,on i mi⟩)
  exact ⟨z,g.at_left⟩

end
end Tame.Level
end

/-! ## Intrexagon.HighGroups -/
section

/-!
# Simultaneous choices for the higher side

Either all signed errors can be cleared from the higher side,
or all except a prefix of one level can be cleared that way.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def Solo (J : Camera) (K : Knot) (p L b d : ℝ) (m : Mode) :=
  Distinguished J K p m (ordinate J K p b) → CompletePair J K p m d b →
    ∃ s, FinalSign J K p (ordinate J K p b) s b d ∧
      HighCase J K p L b (ordinate J K p b) s

def marked (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (P Q : Set ℝ) :=
  {i ∈ conflicts (Chord.image J K p) P Q | Signed m (ordinate J K p i)}

variable {a b c d p t i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {T D Q P S I : Set ℝ}

theorem TerminalB.high_groups (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b)
    (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (sub : S ⊆ marked J K p m P Q)
    (mode : Solo J K p L b d m ∨ ∀ i ∈ S, ordinate J K p i = ordinate J K p b → d ≤ i)
    (tk : Pieces (Chord.image J K p) I P Q) :
    groupSigns (Chord.image J K p) (tests (Chord.image J K p) P Q) S := by
  intro T st con
  rcases T.eq_empty_or_nonempty with rfl|⟨u,mu⟩
  · exact Or.inl (by simp)
  have hi (i) (mi : i ∈ T) := c _ (sub (st mi)).1.1
  have live (i) (mi : i ∈ T) := r.live i ⟨lb.trans (hi _ mi).2.1.le,(hi _ mi).2.2⟩
  have q (j) (mj : j ∈ closure Q) := r.live j
    ⟨(a _ mj).2.1,(a _ mj).2.2.trans (B.lt.le.trans dr)⟩
  have before (x) (mx : x ∈ Q) : x ∈ D ∧ x ∈ Ico L b :=
    ⟨(a _ (subset_closure mx)).1,(a _ (subset_closure mx)).2.1,op _ mx⟩
  have ext (i) (mi : i ∈ T) :=
    B.conflicts r v lb dr before c (sub (st mi)).1 (sub (st mi)).2
  have on := one_value con live ext mu
  have hits : OpenMates J K p b T (closure Q) := by
    intro i mi
    obtain ⟨_,j,mj,h,e⟩ := (sub (st mi)).1
    exact ⟨j,subset_closure mj,op _ mj,q _ (subset_closure mj),live _ mi,e.symm,h⟩
  have sg := (sub (st mu)).2
  have choice : ∃ s, LeftMissing J K p b (ordinate J K p u) s T (closure Q) := by
    by_cases same : ordinate J K p u = ordinate J K p b
    · have dist : Distinguished J K p m (ordinate J K p b) := by
        rw [← same]; exact ⟨sg,Or.inr (ext _ mu)⟩
      have info := fun i (mi : i ∈ T) =>
        And.intro (hi _ mi).1 (And.intro (hi _ mi).2 ((on _ mi).trans same))
      rw [same]
      rcases mode with one|late
      · by_cases full : CompletePair J K p m d b
        · obtain ⟨s,fin,h⟩ := one dist full
          exact B.choose_higher r v lb dr dist full fin h con hits a info
        obtain ⟨s,h⟩ := B.closed_nonfull r v lb dr dist full con hits a info
        exact ⟨s,h.at_left⟩
      obtain ⟨s,h⟩ := B.past (Q := closure Q) con dist.1 (fun _ m => ⟨(a _ m).1,(a _ m).2.2⟩)
        (fun i mi => ⟨(hi _ mi).1,late _ (st mi) ((on _ mi).trans same),live _ mi,
          (on _ mi).trans same⟩)
      exact ⟨s,h.at_left⟩
    obtain ⟨s,h⟩ := B.off v r dr sg (Ne.symm same) con a
      (fun i mi => ⟨(hi _ mi).1,(hi _ mi).2.1,live _ mi,on _ mi⟩)
    exact ⟨s,h.at_left⟩
  obtain ⟨s,h⟩ := choice
  have out (i) (mi : i ∈ T) : i ∉ closure Q := fun e => (hi _ mi).2.1.not_ge (a _ e).2.2
  have safe := fun i (mi : i ∈ T) => tk.safe (out _ mi) (h.safe op live q mi)
  cases s with
  | true => exact Or.inl safe
  | false => exact Or.inr safe

variable {δ : ℝ} {f : ℝ → Strip} {F : Set Strip}

theorem TerminalB.solo_motion (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b) (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (tk : Pieces (Chord.image J K p) I P Q) (s : LowerBy (Chord.image J K p) f I)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ marked J K p m P Q, f i ∉ F)
    (one : Solo J K p L b d m) :
    ∃ M, Partial M f I P Q (marked J K p m P Q) F δ ∧
      (m = .straight → WholeBefore (M ∘ f) P Q) := by
  have g := B.high_groups r v lb dr a op c (Subset.refl _) (Or.inl one) tk
  obtain ⟨M,w⟩ := tk.submotion (S := marked J K p m P Q) s cf pδ
    (fun _ mi => tk.first mi.1.1)
    (fun _ mi => ⟨fun e => (c _ mi.1.1).2.1.not_ge (a _ e).2.2,away _ mi⟩) g
  refine ⟨M,w,?_⟩
  intro straight i mi j mj e
  by_contra! h
  obtain ⟨x,n⟩ := original_error w s tk mi mj h e
  exact n ⟨x,Or.inr straight⟩

end
end Tame.Level
end

/-! ## Intrexagon.GuardSplit -/
section

/-!
# Choosing the split after the last block

If any adverse pair has the chosen sign beyond the guard, minimize
the later time in the closure of those pairs. The first limiting
pair cannot lie in the last block. A time between the two and off
the level separates the two motions.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c d p t k i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {D Q P : Set ℝ} {s : Bool}

theorem Target.bond_closed (r : Target J K p L t R) (v : Chosen J K p t)
    (lj : L ≤ j) (ji : j < i) (ir : i ≤ R)
    (h : ∃ᶠ w : ℝ × ℝ in 𝓝 (i,j), Bond J K p w.2 w.1) :
    Bond J K p j i := by
  have hi := r.live i ⟨lj.trans ji.le,ir⟩
  have hj := r.live j ⟨lj,ji.le.trans ir⟩
  obtain ⟨u,cu,f⟩ := exists_seq_forall_of_frequently h
  obtain ⟨_,zi,fi⟩ := hi.near tendsto_const_nhds cu.fst_nhds
  obtain ⟨_,zj,fj⟩ := hj.near tendsto_const_nhds cu.snd_nhds
  have same := tendsto_nhds_unique (fj.congr (fun n => (f n).same)) fi
  have le := le_of_tendsto_of_tendsto zj zi (Eventually.of_forall fun n => (f n).lt.le)
  exact ⟨hj,hi,same,le.lt_of_ne (r.diff_alt v.faithful lj ji ir same)⟩

def PrefixSign (J : Camera) (K : Knot) (p k w : ℝ) (s : Bool) (P Q : Set ℝ) :=
  ∀ i ∈ P, i ≤ w → ordinate J K p i = k → ∀ j ∈ Q, Bond J K p j i →
    ¬ Access J K p k s j i

theorem TerminalB.split_after (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (sg : Distinguished J K p m (ordinate J K p b))
    (full : CompletePair J K p m d b)
    (fin : FinalSign J K p (ordinate J K p b) s b d)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b) (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (inc : ∀ i ∈ P, Icc d i ⊆ D) :
    ∃ w ∈ Icc d R, (w = R ∨ ordinate J K p w ≠ ordinate J K p b) ∧
      PrefixSign J K p (ordinate J K p b) w s P Q := by
  let k := ordinate J K p b
  let W := {u : ℝ × ℝ | u.1 ∈ P ∧ u.2 ∈ Q ∧ ordinate J K p u.1 = k ∧
    Bond J K p u.2 u.1 ∧ Access J K p k s u.2 u.1}
  by_cases hit : W.Nonempty
  · have sub : W ⊆ Icc d R ×ˢ closure Q := by
      rintro ⟨i,j⟩ ⟨mi,mj,y,f,z⟩
      obtain ⟨u,bi,ir⟩ := c _ mi
      refine ⟨⟨?_,ir⟩,subset_closure mj⟩
      have j0 := a _ (subset_closure mj)
      exact le_of_not_gt fun h => B.through_full r v dr sg full fin j j0.1 i u
        j0.2.1 (op j mj) bi ir (Or.inl h.le) y f z
    have all := closure_minimal sub (isClosed_Icc.prod isClosed_closure)
    have cq : IsCompact (closure Q) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (fun _ mj => (a _ mj).2)
    have cp := (isCompact_Icc.prod cq).of_isClosed_subset isClosed_closure all
    obtain ⟨⟨h,x⟩,hitmin,minimal⟩ := cp.exists_isMinOn (hit.mono subset_closure)
      continuous_fst.continuousOn
    obtain ⟨⟨dh,hr⟩,mx⟩ := all hitmin
    obtain ⟨ux,lx,xb⟩ := a _ mx
    obtain ⟨u,mu⟩ := hit
    have md : h ∈ D := inc _ mu.1 ⟨dh,minimal (subset_closure mu)⟩
    have near := mem_closure_iff_frequently.mp hitmin
    have bond := r.bond_closed v.reg.v lx (xb.trans_lt (B.lt.trans_le dh)) hr
      (near.mono fun _ z => z.2.2.2.1)
    have acc : Access J K p k s x h := far_closed (near.mono fun _ z => z.2.2.2.2)
    have gap : ∃ w ∈ Icc d h, ordinate J K p w ≠ k := by
      by_contra! z
      have ed : Earlier J K p m h d := by
        right
        rw [z h ⟨dh,le_rfl⟩]
        exact ⟨sg.1,z⟩
      exact B.on_last r lb dr ux md xb dh hr ed sg.1 fin bond acc
    obtain ⟨w,⟨dw,wh⟩,off⟩ := gap
    refine ⟨w,⟨dw,wh.trans hr⟩,Or.inr off,?_⟩
    intro i mi iw y j mj f z
    have hi : h ≤ i := minimal (subset_closure (show (i,j) ∈ W from ⟨mi,mj,y,f,z⟩))
    exact off ((iw.antisymm (wh.trans hi)) ▸ y)
  exact ⟨R,⟨dr,le_rfl⟩,Or.inl rfl,fun i mi _ y j mj f z =>
    hit ⟨(i,j),mi,mj,y,f,z⟩⟩

end
end Tame.Level
end

/-! ## Intrexagon.FrozenStage -/
section

/-!
# The first stage of a split move

The only part of the signed errors left for the second stage is
a prefix on the cut level. The first slide fixes all marks of
this prefix on that level. Strict inequalities are retained in
the original adverse comparisons.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def firstMoves (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (P Q : Set ℝ) (w k : ℝ) :=
  {i ∈ marked J K p m P Q | w < i ∨ ordinate J K p i ≠ k}

structure FrozenStage (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q : Set ℝ)
    (F : Set Strip) (δ w k : ℝ) : Prop where
  move : Partial M f I P Q (firstMoves J K p m P Q w k) F δ
  freeze : ∀ i ∈ I, i ≤ w → ordinate J K p i = k → M (f i) = f i
  keep : KeepsOrder (Chord.image J K p) (M ∘ f) P Q

variable {a b c d p t k i j w δ L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {D Q P I : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem TerminalB.first_moves (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b) (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (tk : Pieces (Chord.image J K p) I P Q) (s : LowerBy (Chord.image J K p) f I)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ firstMoves J K p m P Q w (ordinate J K p b), f i ∉ F)
    (dw : d ≤ w) :
    ∃ M, FrozenStage J K p m M f I P Q F δ w (ordinate J K p b) := by
  let k := ordinate J K p b
  let S := firstMoves J K p m P Q w k
  let U := f '' frozenPrefix (Chord.image J K p) I w k
  have close : IsClosed (F ∪ U) := cf.union (tk.frozen s)
  have g := B.high_groups (S := S) r v lb dr a op c (fun _ mi => mi.1)
    (Or.inr fun _ mi e => dw.trans (mi.2.resolve_right (not_not.mpr e)).le) tk
  have sub : S ⊆ I := fun _ mi => tk.first mi.1.1.1
  have out (i) (mi : i ∈ S) : i ∉ closure Q ∧ f i ∉ F ∪ U := by
    refine ⟨fun e => (c _ mi.1.1.1).2.1.not_ge (a _ e).2.2,?_⟩
    rintro (z|⟨j,⟨mj,jw,y⟩,e⟩)
    · exact away _ mi z
    obtain rfl : j = i := (tk.lower s).inj mj (sub mi) e
    exact mi.2.elim jw.not_gt (fun n => n y)
  obtain ⟨M,h,keep⟩ := tk.strong_motion false s close pδ sub out g
  exact ⟨M,{ h with fixed := h.fixed.mono subset_union_left },
    fun i mi iw y => h.fixed (Or.inr ⟨i,⟨mi,iw,y⟩,rfl⟩),keep⟩

theorem weight_ne (s : Bool) : weight s ≠ 0 := by cases s <;> simp [weight]

theorem Bond.near_height (v : Bond J K p j i) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (i,j), alt J K p u.2 < alt J K p u.1 := by
  have a := (v.high.near tendsto_const_nhds tendsto_id).2.1
  have b := (v.low.near tendsto_const_nhds tendsto_id).2.1
  exact (b.comp (continuous_snd.tendsto (i,j))).eventually_lt
    (a.comp (continuous_fst.tendsto (i,j))) v.lt

theorem FrozenStage.order_at {s : Bool} (h : FrozenStage J K p m M f I P Q F δ w k)
    (u : LowerBy (Chord.image J K p) f I) (tk : Pieces (Chord.image J K p) I P Q)
    (bond : Bond J K p j i) (early : ∀ᶠ v in 𝓝 i, v ∈ P → v ≤ w)
    (high : ∀ᶠ v in 𝓝 i, v ∈ P → 0 ≤ orients s (level J K p k) v)
    (low : ∀ᶠ v in 𝓝 j, v ∈ Q → orients s (level J K p k) v ≤ 0) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (i,j), v ∈ tests (M ∘ f) P Q →
      (-weight s) * (((M ∘ f) v.1).2.2 - ((M ∘ f) v.2).2.2) ≤ 0 := by
  filter_upwards [(early.and high).prod_nhds low,oriented_bound bond.high bond.low k s,
    bond.near_height] with v t a z q
  have mi := tk.first q.1
  have mj := tk.last q.2.1
  have x (i) (e : i ∈ I) : ((M ∘ f) i).2.1 = (proj J K p i).1 :=
    (h.move.horiz _ e).trans (congrArg Prod.fst (u.fixed e))
  have test : (v.1,v.2) ∈ tests (Chord.image J K p) P Q :=
    ⟨q.1,q.2.1,z,(x _ mi).symm.trans (q.2.2.2.trans (x _ mj))⟩
  have strict := h.keep _ _ test
  have bound := a (t.1.2 q.1) (t.2 q.2.1)
  rw [neg_mul,← mul_neg,neg_sub]
  apply weight_order (weight_ne s) strict.1 strict.2 bound.1
  intro eq
  have a1 : M (f v.1) = f v.1 := h.freeze _ mi (t.1.1 q.1) (bound.2 eq)
  have a2 : M (f v.2) = f v.2 := h.move.lock (subset_closure q.2.1)
  simp only [Function.comp_apply,a1,a2,u.fixed mi,u.fixed mj]
  exact eq

theorem Bond.of_lower (u : LowerBy (Chord.image J K p) f I)
    (mi : i ∈ I) (mj : j ∈ I) (hi : front J K p i) (hj : front J K p j)
    (lt : (f j).1 < (f i).1) (e : (f i).2 = (f j).2) : Bond J K p j i := by
  rw [u.fixed mi,u.fixed mj] at e
  exact ⟨hj,hi,e.symm,(u.before mj mi e.symm).mp lt⟩

theorem FrozenStage.survivor (h : FrozenStage J K p m M f I P Q F δ w k)
    (u : LowerBy (Chord.image J K p) f I) (tk : Pieces (Chord.image J K p) I P Q)
    (sg : Signed m k) (mi : i ∈ P) (mj : j ∈ Q)
    (hi : front J K p i) (hj : front J K p j) (y : ordinate J K p j = k)
    (lt : ((M ∘ f) j).1 < ((M ∘ f) i).1) (e : ((M ∘ f) i).2 = ((M ∘ f) j).2) :
    i ≤ w ∧ ordinate J K p i = k ∧ Bond J K p j i := by
  obtain ⟨_,_,l,a,n⟩ := h.move.original mi mj lt e
  have f0 := Bond.of_lower u (tk.first mi) (tk.last mj) hi hj l a
  have y0 := f0.on.symm.trans y
  have mark : i ∈ marked J K p m P Q :=
    ⟨⟨mi,j,mj,f0.lt,f0.same.symm⟩,y0.symm ▸ sg⟩
  exact ⟨le_of_not_gt (fun g => n ⟨mark,Or.inl g⟩),y0,f0⟩

def lowSet (J : Camera) (K : Knot) (p k w : ℝ) (P Q : Set ℝ) :=
  {j ∈ Q | ∃ i ∈ P, i ≤ w ∧ ordinate J K p i = k ∧ Bond J K p j i}

theorem low_prefix (z : w = R ∨ ordinate J K p w ≠ k)
    (pr : ∀ i ∈ P, i ≤ R) (iw : i ≤ w) (y : ordinate J K p i = k) :
    ∀ᶠ v in 𝓝 i, v ∈ P → v ≤ w := by
  rcases z with rfl|n
  · exact Eventually.of_forall pr
  have h := iw.lt_of_ne (by rintro rfl; exact n y)
  filter_upwards [Iio_mem_nhds h] with v e _
  exact le_of_lt e

end
end Tame.Level
end

/-! ## Intrexagon.PrefixSafe -/
section

/-!
# A safe sign for every remaining lower mark

All remaining errors on the distinguished level have the same
missing sign on the chosen prefix. The sole additional test, at
the cut approached from the right, is supplied by failure of the
higher-mark alternative.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c p k i j w δ L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {Q P I : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip} {s : Bool}

/-- Extra endpoints of a trimmed piece may be stationary and miss the entire
opposite projection. This allows the zero level to be treated separately. -/
def ClosingEdge (f : ℝ → Strip) (P Q : Set ℝ) (b : ℝ) (F : Set Strip) :=
  ∀ i ∈ closure P, i ∈ P ∨ i = b ∨ (f i ∈ F ∧ ∀ j ∈ Q, (f i).2 ≠ (f j).2)

theorem simple_edge (h : ∀ i ∈ closure P, i ∈ P ∨ i = b) : ClosingEdge f P Q b F :=
  fun i m => (h i m).imp_right Or.inl

theorem FrozenStage.safe_low (h : FrozenStage J K p m M f I P Q F δ w k)
    (u : LowerBy (Chord.image J K p) f I) (tk : Pieces (Chord.image J K p) I P Q)
    (sg : Signed m k) (a : ∀ j ∈ Q, j ∈ Ico L b)
    (c : ∀ i ∈ P, i ∈ Ioc b R ∧ front J K p i)
    (endP : ClosingEdge f P Q b F)
    (bw : b < w) (yb : ordinate J K p b = k) (fb : front J K p b)
    (split : w = R ∨ ordinate J K p w ≠ k)
    (pref : PrefixSign J K p k w s P Q) (mode : ¬ HighCase J K p L b k s)
    (m0 : j ∈ lowSet J K p k w P Q) : safeBelow (M ∘ f) P Q j (-weight s) := by
  obtain ⟨mj,x,mx,xw,yx,fx⟩ := m0
  have low : ∀ᶠ v in 𝓝 j, v ∈ Q → orients s (level J K p k) v ≤ 0 :=
    (not_frequently.mp (not_or.mp (pref x mx xw yx j mj fx)).1).mono
      (fun _ n _ => not_lt.mp n)
  have yj := fx.on.trans yx
  intro i mi lt eq
  have base : i ∈ P ∨ i = b := by
    rcases endP _ mi with y|y|⟨out,no⟩
    · exact Or.inl y
    · exact Or.inr y
    have stop : (M ∘ f) i = f i := h.move.fixed out
    rw [stop,h.move.lock (subset_closure mj)] at eq
    exact (no _ mj eq).elim
  rcases base with mP|rfl
  · obtain ⟨iw,y,f0⟩ := h.survivor u tk sg mP mj (c _ mP).2 fx.low yj lt eq
    have hi : ∀ᶠ v in 𝓝 i, v ∈ P → 0 ≤ orients s (level J K p k) v :=
      (not_frequently.mp (not_or.mp (pref i mP iw y j mj f0)).2).mono
        (fun _ n _ => not_lt.mp n)
    exact h.order_at u tk f0 (low_prefix split (fun _ m => (c _ m).1.2) iw y) hi low
  have inside : i ∈ I := closure_minimal tk.first tk.comp.isClosed mi
  have v1 : (M ∘ f) i = f i := h.freeze i inside bw.le yb
  have v2 : (M ∘ f) j = f j := h.move.lock (subset_closure mj)
  rw [v1,v2] at lt eq
  have f0 := Bond.of_lower u inside (tk.last mj) fb fx.low lt eq
  have no : ¬ Right (orients (!s) (level J K p k)) i :=
    fun r => mode (fun _ => ⟨r,j,a _ mj,f0⟩)
  have hi : ∀ᶠ v in 𝓝 i, v ∈ P → 0 ≤ orients s (level J K p k) v := by
    filter_upwards [after_cut no] with v g mv
    have b0 := g (c _ mv).1.1
    rwa [orients_not,Pi.neg_apply,neg_nonpos] at b0
  exact h.order_at u tk f0 ((eventually_mem_set.mpr (Iio_mem_nhds bw)).mono
    (fun _ e _ => le_of_lt e)) hi low

theorem FrozenStage.complete (h : FrozenStage J K p m M f I P Q F (δ/2) w k)
    (u : LowerBy (Chord.image J K p) f I) (tk : Pieces (Chord.image J K p) I P Q)
    (sg : Signed m k) (a : ∀ j ∈ Q, j ∈ Ico L b ∧ front J K p j)
    (c : ∀ i ∈ P, i ∈ Ioc b R ∧ front J K p i)
    (endP : ClosingEdge f P Q b F)
    (bw : b < w) (yb : ordinate J K p b = k) (fb : front J K p b)
    (split : w = R ∨ ordinate J K p w ≠ k)
    (pref : PrefixSign J K p k w s P Q) (mode : ¬ HighCase J K p L b k s)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ j ∈ lowSet J K p k w P Q, f j ∉ F) :
    ∃ N, Cleared N f I P Q {y | Signed m y} F δ := by
  let T := lowSet J K p k w P Q
  have q := (tk.lower u).mapped M
  have sep (j) (mj : j ∈ T) : j ∉ closure P := by
    intro e
    have jb := (a _ mj.1).1.2
    rcases endP _ e with v|v|v
    · exact jb.asymm (c _ v).1.1
    · exact jb.ne v
    exact v.2 _ mj.1 rfl
  have g (j) (mj : j ∈ T) := q.below (sep j mj) (h.safe_low u tk sg
    (fun _ z => (a _ z).1) c endP bw yb fb split pref mode mj)
  have ok : groupSigns (M ∘ f) (reversedTests (M ∘ f) P Q) T := by
    intro U sub _
    have z := fun i (mi : i ∈ U) => g i (sub mi)
    cases s with
    | true => exact Or.inr z
    | false => exact Or.inl (by simpa [weight] using z)
  have out (j) (mj : j ∈ T) : j ∉ closure P ∧ (M ∘ f) j ∉ F :=
    ⟨sep j mj,by rw [h.move.lock (subset_closure mj.1)]; exact away _ mj⟩
  obtain ⟨N,v⟩ := q.low_motion (S := T) cf (half_pos pδ) (fun _ z => tk.last z.1) out ok
  refine ⟨_,h.move.then_low (Subset.refl _) v ?_⟩
  intro i mi j mj lt e y
  have f0 := Bond.of_lower u (tk.first mi) (tk.last mj) (c _ mi).2 (a _ mj).2 lt e
  have sg0 : Signed m (ordinate J K p i) := by
    change Signed m (f i).2.2 at y
    rw [u.fixed (tk.first mi)] at y
    exact y
  have mark : i ∈ marked J K p m P Q := ⟨⟨mi,j,mj,f0.lt,f0.same.symm⟩,sg0⟩
  by_cases e0 : w < i ∨ ordinate J K p i ≠ k
  · exact Or.inl ⟨mark,e0⟩
  exact Or.inr ⟨mj,i,mi,le_of_not_gt (not_or.mp e0).1,not_not.mp (not_or.mp e0).2,f0⟩

end
end Tame.Level
end

/-! ## Intrexagon.SignedTerminal -/
section

/-!
# Open comparison at a terminal backward cut

In a straight view the entire open comparison follows. In the
plane view all errors at the zero level are removed and every
surviving strict error is an original, stationary one. The cut
itself is left to the separate repair step.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c d p t i j w δ L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D Q P I : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem TerminalB.signed_motion (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b) (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (endP : ClosingEdge f P Q b F)
    (inc : ∀ i ∈ P, Icc d i ⊆ D)
    (tk : Pieces (Chord.image J K p) I P Q) (u : LowerBy (Chord.image J K p) f I)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ marked J K p m P Q, f i ∉ F)
    (low : ∀ j ∈ Q, ∀ i ∈ P, Signed m (ordinate J K p i) → Bond J K p j i → f j ∉ F) :
    ∃ M, Cleared M f I P Q {y | Signed m y} F δ := by
  have a0 (j) (mj : j ∈ Q) : j ∈ Ico L b ∧ front J K p j := by
    have y := (a _ (subset_closure mj)).2
    exact ⟨⟨y.1,op j mj⟩,r.live _ ⟨y.1,y.2.trans (B.lt.le.trans dr)⟩⟩
  have c0 (i) (mi : i ∈ P) : i ∈ Ioc b R ∧ front J K p i := by
    have y := (c _ mi).2
    exact ⟨y,r.live _ ⟨lb.trans y.1.le,y.2⟩⟩
  by_cases one : Solo J K p L b d m
  · obtain ⟨M,h,_⟩ := B.solo_motion r v lb dr a op c tk u cf pδ away one
    refine ⟨M,h.finish ?_⟩
    intro i mi j mj lt e y
    have f0 := Bond.of_lower u (tk.first mi) (tk.last mj) (c0 _ mi).2 (a0 _ mj).2 lt e
    change Signed m (f i).2.2 at y
    rw [u.fixed (tk.first mi)] at y
    exact ⟨⟨mi,j,mj,f0.lt,f0.same.symm⟩,y⟩
  unfold Solo at one
  push Not at one
  obtain ⟨sg,full,no⟩ := one
  obtain ⟨z,fin⟩ := final_exists (B.active.act rfl sg.1).gap
  obtain ⟨w,⟨dw,_⟩,split,pref⟩ := B.split_after r v lb dr sg full fin a op c inc
  obtain ⟨M,h⟩ := B.first_moves r v lb dr a op c tk u cf (half_pos pδ) (fun _ mi => away _ mi.1) dw
  apply h.complete u tk sg.1 a0 c0 endP (B.lt.trans_le dw) rfl B.active.bond.high
    split pref (no z fin) cf pδ
  rintro j ⟨mj,i,mi,_,y,bond⟩
  exact low j mj i mi (y.symm ▸ sg.1) bond

end
end Tame.Level
end

/-! ## Intrexagon.ErrorEnvelope -/
section

/-!
# Preserving the germs of all nonzero errors

Take both projections of the closure of the error pairs in time.
In the moving chart those compact sets have a closed neighborhood
at every nonzero level which meets the zero level only at points
of those sets. This also covers errors accumulating at the cut.
-/
namespace Tame.Flow
open Set Filter Topology Turn Stack
noncomputable section

def traceOf (f : ℝ → Strip) (E : Set Times) : Set Strip :=
  (fun u => f u.1) '' closure E ∪ (fun u => f u.2) '' closure E

def envelope (f : ℝ → Strip) (E : Set Times) : Set Strip :=
  {x | buffer (traceOf f E) x ≤ |x.2.2|}

variable {I P Q : Set ℝ} {f : ℝ → Strip} {E : Set Times} {x : Strip} {i j : ℝ}

theorem envelope_closed (f : ℝ → Strip) (E : Set Times) : IsClosed (envelope f E) := by
  have l : LipschitzWith 1 (buffer (traceOf f E)) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa [Real.dist_eq] using buffer_lip (traceOf f E) a b
  exact isClosed_le l.continuous continuous_snd.snd.abs

theorem envelope_mem (t : x ∈ traceOf f E) (nz : x.2.2 ≠ 0) : envelope f E ∈ 𝓝 x := by
  have l : LipschitzWith 1 (buffer (traceOf f E)) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa [Real.dist_eq] using buffer_lip (traceOf f E) a b
  have h : buffer (traceOf f E) x < |x.2.2| := by rw [buffer_eq t]; exact abs_pos.mpr nz
  exact ((l.continuous.tendsto x).eventually_lt (continuous_snd.snd.abs.tendsto x) h).mono fun _ v => v.le

theorem Pieces.bounds (tk : Pieces f I P Q) (sub : E ⊆ P ×ˢ Q) : closure E ⊆ I ×ˢ I :=
  closure_minimal (sub.trans (prod_mono tk.first tk.last)) (tk.comp.prod tk.comp).isClosed

theorem Pieces.trace_closed (tk : Pieces f I P Q) (sub : E ⊆ P ×ˢ Q) :
    IsClosed (traceOf f E) := by
  have inc := tk.bounds sub
  have cp := (tk.comp.prod tk.comp).of_isClosed_subset isClosed_closure inc
  have ct := (tk.cont.prodMap tk.cont).mono inc
  exact (cp.image_of_continuousOn ct.fst).isClosed.union
    (cp.image_of_continuousOn ct.snd).isClosed

theorem Pieces.avoid (tk : Pieces f I P Q) (sub : E ⊆ P ×ˢ Q)
    (mi : i ∈ I) (z : (f i).2.2 = 0)
    (lo : ∀ j, (i,j) ∉ closure E) (hi : ∀ j, (j,i) ∉ closure E) :
    f i ∉ envelope f E := by
  have n : f i ∉ closure (traceOf f E) := by
    rw [(tk.trace_closed sub).closure_eq]
    rintro (⟨⟨a,b⟩,m,e⟩|⟨⟨a,b⟩,m,e⟩)
    · obtain rfl : a = i := tk.inj (tk.bounds sub m).1 mi e
      exact lo b m
    obtain rfl : b = i := tk.inj (tk.bounds sub m).2 mi e
    exact hi a m
  intro w
  change buffer (traceOf f E) (f i) ≤ |(f i).2.2| at w
  rw [z,abs_zero] at w
  exact (buffer_pos n).not_ge w

end
end Tame.Flow
end

/-! ## Intrexagon.OrdinaryLimits -/
section

/-!
# Which points on the zero level can ordinary errors approach?

At a signed higher point the one-sided missing sign suffices.
At an open lower point an ordinary limit from another open point
is ruled out by deficiency alone.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def ordinaryErrors (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) : Set Flow.Times :=
  {u | u.1 ∈ P ∧ u.2 ∈ Q ∧ Bond J K p u.2 u.1 ∧ ordinate J K p u.1 ≠ 0}

structure CutSetup (J : Camera) (K : Knot) (p L t R b d : ℝ)
    (m : Mode) (D I P Q : Set ℝ) (f : ℝ → Strip) : Prop where
  B : TerminalB J K p m D b d
  r : Target J K p L t R
  v : Survey J K p t m
  lb : L ≤ b
  dr : d ≤ R
  prev : ∀ j ∈ closure Q, j ∈ D ∧ j ∈ Icc L b
  earlier : ∀ j ∈ Q, j < b
  next : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R
  endP : ∀ i ∈ closure P, i ∈ P ∨ i = b
  inc : ∀ i ∈ P, Icc d i ⊆ D
  tk : Pieces (Chord.image J K p) I P Q
  lower : LowerBy (Chord.image J K p) f I

variable {a b c d p t i j L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D Q P I T : Set ℝ}
  {f : ℝ → Strip} {s : Bool}

theorem ordinary_sub : ordinaryErrors J K p P Q ⊆ P ×ˢ Q :=
  fun _ h => ⟨h.1,h.2.1⟩

theorem ordinary_closure (h : (i,j) ∈ closure (ordinaryErrors J K p P Q)) :
    i ∈ closure P ∧ j ∈ closure Q :=
  closure_minimal (ordinary_sub.trans (prod_mono subset_closure subset_closure))
    (isClosed_closure.prod isClosed_closure) h

theorem CutSetup.high (h : CutSetup J K p L t R b d m D I P Q f) (mi : i ∈ P) :
    front J K p i := h.r.live _ ⟨h.lb.trans (h.next _ mi).2.1.le,(h.next _ mi).2.2⟩

theorem CutSetup.low (h : CutSetup J K p L t R b d m D I P Q f) (mj : j ∈ closure Q) :
    front J K p j := h.r.live _ ⟨(h.prev _ mj).2.1,(h.prev _ mj).2.2.trans (h.B.lt.le.trans h.dr)⟩

theorem CutSetup.limit (h : CutSetup J K p L t R b d m D I P Q f)
    (z : (i,j) ∈ closure (ordinaryErrors J K p P Q)) (ji : j < i) :
    Bond J K p j i := by
  obtain ⟨mi,mj⟩ := ordinary_closure z
  have ir : i ≤ R := (h.endP _ mi).elim (fun u => (h.next _ u).2.2)
    (fun e => e.trans_le (h.B.lt.le.trans h.dr))
  exact h.r.bond_closed h.v.reg.v (h.prev _ mj).2.1 ji ir
    ((mem_closure_iff_frequently.mp z).mono fun _ e => e.2.2.1)

theorem CutSetup.no_interior (h : CutSetup J K p L t R b d .plane D I P Q f)
    (mi : i ∈ P) (mj : j ∈ Q) (zero : ordinate J K p i = 0) :
    (i,j) ∉ closure (ordinaryErrors J K p P Q) := by
  intro z
  have u := h.prev _ (subset_closure mj)
  have c := h.next _ mi
  have bond := h.limit z ((h.earlier _ mj).trans c.2.1)
  have miss := (h.B.deficient h.r h.v u.1 c.1 u.2.1 (h.earlier _ mj) c.2.1 c.2.2
    h.dr).sign bond (Or.inl zero)
  obtain ⟨v,e,pin⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
    (pin_level bond.high bond.low miss)).exists
  exact e.2.2.2 ((pin e.2.2.1).trans zero)

theorem LeftMissing.no_ordinary (h : LeftMissing J K p b 0 s T (closure Q))
    (op : ∀ j ∈ Q, j < b) (mi : i ∈ T) (mj : j ∈ closure Q)
    (f0 : Bond J K p j i) : (i,j) ∉ closure (ordinaryErrors J K p P Q) := by
  intro z
  obtain ⟨a,u⟩ := h i mi j mj f0
  have ht : ∀ᶠ y in 𝓝 i, 0 ≤ orients s (level J K p 0) y :=
    (not_frequently.mp a).mono fun _ e => not_lt.mp e
  have low : ∀ᶠ x in 𝓝 j, x ∈ Q → orients s (level J K p 0) x ≤ 0 := by
    rcases u with l|⟨rfl,l⟩
    · exact (not_frequently.mp l).mono fun _ n _ => not_lt.mp n
    exact (before_cut l).mono fun _ n m => n (op _ m)
  obtain ⟨v,e,⟨y,g⟩,o⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
    ((ht.prod_nhds low).and (oriented_bound f0.high f0.low 0 s))).exists
  exact e.2.2.2 ((o y (g e.2.1)).2 e.2.2.1.on.symm)

end
end Tame.Level
end

/-! ## Intrexagon.EnvelopeAvoid -/
section

/-!
# The closed envelope avoids the prescribed moving marks

For a high mark, only a limiting lower opponent at the cut needs
the one-sided sign argument. For a low mark use the prefix sign
and the right germ. No uniform distance from the cut is required.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c d p t i j w L R : ℝ} {J : Camera} {K : Knot} {D Q P I : Set ℝ} {f : ℝ → Strip}
  {s : Bool}

theorem signed_plane {y : ℝ} (z : Signed .plane y) : y = 0 :=
  z.resolve_right (by intro e; cases e)

theorem CutSetup.no_from_cut (h : CutSetup J K p L t R b d .plane D I P Q f)
    (m0 : i ∈ marked J K p .plane P Q)
    (mode : Solo J K p L b d .plane ∨ d ≤ i ∨ ordinate J K p i ≠ ordinate J K p b) :
    (i,b) ∉ closure (ordinaryErrors J K p P Q) := by
  intro z
  obtain ⟨⟨mi,x,mx,lt,eq⟩,sg⟩ := m0
  obtain ⟨u,bi,ir⟩ := h.next _ mi
  have y := signed_plane sg
  have mb := (ordinary_closure z).2
  have g := h.limit z bi
  have by0 := g.on.trans y
  have mate : OpenMates J K p b {i} (closure Q) := by
    rintro _ rfl
    exact ⟨x,subset_closure mx,h.earlier _ mx,h.low (subset_closure mx),h.high mi,eq.symm,lt⟩
  have dist : Distinguished J K p .plane (ordinate J K p b) := ⟨Or.inl by0,Or.inl by0⟩
  have info (q) (mq : q ∈ ({i} : Set ℝ)) :
      q ∈ D ∧ q ∈ Ioc b R ∧ ordinate J K p q = ordinate J K p b := by
    obtain rfl : q = i := mq
    exact ⟨u,⟨bi,ir⟩,g.on.symm⟩
  have pick : ∃ s, LeftMissing J K p b (ordinate J K p b) s {i} (closure Q) := by
    rcases mode with one|di|n
    · by_cases full : CompletePair J K p .plane d b
      · obtain ⟨s,fin,hc⟩ := one dist full
        exact h.B.choose_higher h.r h.v h.lb h.dr dist full fin hc isPreconnected_singleton
          mate h.prev info
      obtain ⟨s,f0⟩ := h.B.closed_nonfull h.r h.v h.lb h.dr dist full isPreconnected_singleton
        mate h.prev info
      exact ⟨s,f0.at_left⟩
    · obtain ⟨s,f0⟩ := h.B.past (Q := closure Q) (T := {i}) isPreconnected_singleton dist.1
        (fun _ m => ⟨(h.prev _ m).1,(h.prev _ m).2.2⟩) (by
          rintro _ rfl
          exact ⟨u,di,g.high,g.on.symm⟩)
      exact ⟨s,f0.at_left⟩
    exact (n g.on.symm).elim
  rw [by0] at pick
  obtain ⟨s,w⟩ := pick
  exact w.no_ordinary h.earlier rfl mb g z

theorem CutSetup.avoid_high (h : CutSetup J K p L t R b d .plane D I P Q f)
    (m0 : i ∈ marked J K p .plane P Q)
    (mode : Solo J K p L b d .plane ∨ d ≤ i ∨ ordinate J K p i ≠ ordinate J K p b) :
    f i ∉ envelope f (ordinaryErrors J K p P Q) := by
  have mi := m0.1.1
  have y := signed_plane m0.2
  apply (h.tk.lower h.lower).avoid ordinary_sub (h.tk.first mi)
    ((congrArg Prod.snd (h.lower.fixed (h.tk.first mi))).trans y)
  · intro j z
    obtain ⟨v,lj,jb⟩ := h.prev _ (ordinary_closure z).2
    rcases jb.lt_or_eq with jb|rfl
    · have c := h.next _ mi
      have bond := h.limit z (jb.trans c.2.1)
      have miss := (h.B.deficient h.r h.v v c.1 lj jb c.2.1 c.2.2 h.dr).sign bond m0.2
      obtain ⟨w,e,pin⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
        (pin_level bond.high bond.low miss)).exists
      exact e.2.2.2 ((pin e.2.2.1).trans y)
    exact h.no_from_cut m0 mode z
  exact fun _ z => (h.next _ mi).2.1.not_ge (h.prev _ (ordinary_closure z).2).2.2

theorem CutSetup.avoid_low (h : CutSetup J K p L t R b d .plane D I P Q f)
    (pref : PrefixSign J K p 0 w s P Q) (mode : ¬ HighCase J K p L b 0 s)
    (m0 : j ∈ lowSet J K p 0 w P Q) :
    f j ∉ envelope f (ordinaryErrors J K p P Q) := by
  obtain ⟨mj,x,mx,xw,yx,fx⟩ := m0
  have yj := fx.on.trans yx
  have jb := h.earlier _ mj
  apply (h.tk.lower h.lower).avoid ordinary_sub (h.tk.last mj)
    ((congrArg Prod.snd (h.lower.fixed (h.tk.last mj))).trans yj)
  · intro i z
    rcases h.endP _ (ordinary_closure z).1 with u|rfl
    · exact jb.asymm (h.next _ u).2.1
    exact jb.false
  intro i z
  rcases h.endP _ (ordinary_closure z).1 with mi|rfl
  · have g := h.limit z (jb.trans (h.next _ mi).2.1)
    exact h.no_interior mi mj (g.on.symm.trans yj) z
  have g := h.limit z jb
  have no : ¬ Right (orients (!s) (level J K p 0)) i :=
    fun a => mode (fun _ => ⟨a,j,⟨(h.prev _ (subset_closure mj)).2.1,jb⟩,g⟩)
  have high : ∀ᶠ v in 𝓝 i, v ∈ P → 0 ≤ orients s (level J K p 0) v := by
    filter_upwards [after_cut no] with v e mv
    have t0 := e (h.next _ mv).2.1
    rwa [orients_not,Pi.neg_apply,neg_nonpos] at t0
  have low : ∀ᶠ v in 𝓝 j, orients s (level J K p 0) v ≤ 0 :=
    (not_frequently.mp (not_or.mp (pref x mx xw yx j mj fx)).1).mono fun _ e => not_lt.mp e
  obtain ⟨v,e,⟨y,b0⟩,o⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
    ((high.prod_nhds low).and (oriented_bound g.high g.low 0 s))).exists
  exact e.2.2.2 ((o (y e.1) b0).2 e.2.2.1.on.symm)

end
end Tame.Level
end

/-! ## Intrexagon.ProtectedMotion -/
section

/-!
# The signed motion preserves ordinary error germs

In plane mode the support can miss a whole neighborhood of
each mark of every original nonzero error, while it still
removes all errors at zero.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def Protects (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (P Q : Set ℝ)
    (M : Strip ≃ₜ Strip) (f : ℝ → Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → ¬ Signed m (ordinate J K p i) →
    (M : Strip → Strip) =ᶠ[𝓝 (f i)] id ∧ (M : Strip → Strip) =ᶠ[𝓝 (f j)] id

variable {b d p t i j w δ L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D Q P I : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem CutSetup.to_marked (h : CutSetup J K p L t R b d m D I P Q f)
    (mi : i ∈ P) (mj : j ∈ Q) (lt : (f j).1 < (f i).1) (e : (f i).2 = (f j).2)
    (y : Signed m (f i).2.2) : i ∈ marked J K p m P Q := by
  have f0 := Bond.of_lower h.lower (h.tk.first mi) (h.tk.last mj)
    (h.high mi) (h.low (subset_closure mj)) lt e
  rw [h.lower.fixed (h.tk.first mi)] at y
  exact ⟨⟨mi,j,mj,f0.lt,f0.same.symm⟩,y⟩

theorem CutSetup.plane_phase (h : CutSetup J K p L t R b d .plane D I P Q f)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ marked J K p .plane P Q, f i ∉ F)
    (low : ∀ j ∈ Q, ∀ i ∈ P, Signed .plane (ordinate J K p i) → Bond J K p j i → f j ∉ F) :
    ∃ M, Cleared M f I P Q {y | Signed .plane y} (F ∪ envelope f (ordinaryErrors J K p P Q)) δ := by
  let U := F ∪ envelope f (ordinaryErrors J K p P Q)
  have cu : IsClosed U := cf.union (envelope_closed _ _)
  by_cases one : Solo J K p L b d .plane
  · have out : ∀ i ∈ marked J K p .plane P Q, f i ∉ U := fun _ z =>
      not_or.mpr ⟨away _ z,h.avoid_high z (Or.inl one)⟩
    obtain ⟨M,z,_⟩ := h.B.solo_motion h.r h.v h.lb h.dr h.prev h.earlier h.next h.tk h.lower
      cu pδ out one
    exact ⟨M,z.finish (fun _ mi _ mj => h.to_marked mi mj)⟩
  unfold Solo at one
  push Not at one
  obtain ⟨sg,full,no⟩ := one
  obtain ⟨z,fin⟩ := final_exists (h.B.active.act rfl sg.1).gap
  obtain ⟨w,⟨dw,_⟩,split,pref⟩ := h.B.split_after h.r h.v h.lb h.dr sg full fin h.prev
    h.earlier h.next h.inc
  have out : ∀ i ∈ firstMoves J K p .plane P Q w (ordinate J K p b), f i ∉ U := by
    intro i mi
    exact not_or.mpr ⟨away _ mi.1,h.avoid_high mi.1
      (Or.inr (mi.2.imp_left (fun l => dw.trans l.le)))⟩
  obtain ⟨M,g⟩ := h.B.first_moves h.r h.v h.lb h.dr h.prev h.earlier h.next h.tk h.lower
    cu (half_pos pδ) out dw
  have eq := signed_plane sg.1
  have mode := no z fin
  apply g.complete h.lower h.tk sg.1
    (fun _ e => ⟨⟨(h.prev _ (subset_closure e)).2.1,h.earlier _ e⟩,h.low (subset_closure e)⟩)
    (fun _ e => ⟨(h.next _ e).2,h.high e⟩) (simple_edge h.endP) (h.B.lt.trans_le dw) rfl
    h.B.active.bond.high split pref mode cu pδ
  rw [eq] at pref mode ⊢
  intro j mj
  refine not_or.mpr ⟨?_,h.avoid_low pref mode mj⟩
  obtain ⟨u,i,mi,_,y,f0⟩ := mj
  exact low j u i mi (Or.inl y) f0

theorem CutSetup.protected_motion (h : CutSetup J K p L t R b d m D I P Q f)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ marked J K p m P Q, f i ∉ F)
    (low : ∀ j ∈ Q, ∀ i ∈ P, Signed m (ordinate J K p i) → Bond J K p j i → f j ∉ F) :
    ∃ M, Cleared M f I P Q {y | Signed m y} F δ ∧ Protects J K p m P Q M f := by
  cases m with
  | straight =>
    obtain ⟨M,g⟩ := h.B.signed_motion h.r h.v h.lb h.dr h.prev h.earlier h.next (simple_edge h.endP) h.inc
      h.tk h.lower cf pδ away low
    exact ⟨M,g,fun _ _ _ _ _ n => (n (Or.inr rfl)).elim⟩
  | plane =>
    obtain ⟨M,g⟩ := h.plane_phase cf pδ away low
    refine ⟨M,{g with fixed := g.fixed.mono subset_union_left},?_⟩
    intro i mi j mj b0 n
    have y : ordinate J K p i ≠ 0 := fun z => n (Or.inl z)
    have m0 : (i,j) ∈ closure (ordinaryErrors J K p P Q) :=
      subset_closure ⟨mi,mj,b0,y⟩
    have fix (x) (u : x ∈ traceOf f (ordinaryErrors J K p P Q)) (nz : x.2.2 ≠ 0) :
        (M : Strip → Strip) =ᶠ[𝓝 x] id :=
      (eventually_mem_set.mpr (envelope_mem u nz)).mono fun _ m => g.fixed (Or.inr m)
    exact ⟨fix _ (Or.inl ⟨(i,j),m0,rfl⟩) (by rw [h.lower.fixed (h.tk.first mi)]; exact y),
      fix _ (Or.inr ⟨(i,j),m0,rfl⟩) (by
        rw [h.lower.fixed (h.tk.last mj)]; exact b0.on.trans_ne y)⟩

end
end Tame.Level
end

/-! ## Intrexagon.IntervalCuts -/
section

/-!
# A signed motion on an arbitrary compact subinterval

Here the later piece starts strictly after the cut and the earlier
one ends strictly before it. The two outer endpoints are included.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def StillAway (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (f : ℝ → Strip) (I : Set ℝ) (δ : ℝ) (M : Strip ≃ₜ Strip) :=
  m = .plane → ∀ i ∈ I, δ < |ordinate J K p i| → (M : Strip → Strip) =ᶠ[𝓝 (f i)] id

def stillSet (δ : ℝ) (m : Mode) : Set Strip := {x | m = .plane ∧ δ ≤ |x.2.2|}

theorem still_closed (δ : ℝ) (m : Mode) : IsClosed (stillSet δ m) :=
  isClosed_const.inter (isClosed_le continuous_const continuous_snd.snd.abs)

def ClearsSigned (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (f : ℝ → Strip) (I P Q : Set ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M, Cleared M f I P Q {y | Signed m y} F δ ∧ Protects J K p m P Q M f ∧
    StillAway J K p m f I δ M

def FreeSigned (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → Signed m (ordinate J K p i) → f i ∉ F ∧ f j ∉ F

variable {a b c d p t i j δ L R A C : ℝ} {J : Camera} {K : Knot} {m : Mode} {D Q P I : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem still_off (u : LowerBy (Chord.image J K p) f I) (mi : i ∈ I)
    (pos : 0 < δ) (y : Signed m (ordinate J K p i)) : f i ∉ stillSet δ m := by
  rintro ⟨rfl,h⟩
  rw [u.fixed mi] at h
  change δ ≤ |ordinate J K p i| at h
  rw [signed_plane y,abs_zero] at h
  exact pos.not_ge h

theorem still_yields (u : LowerBy (Chord.image J K p) f I)
    (fix : EqOn M id (stillSet δ m)) : StillAway J K p m f I δ M := by
  intro e i mi y
  have a : δ < |(f i).2.2| := by rw [u.fixed mi]; exact y
  have c : Continuous (fun x : Strip => |x.2.2|) := continuous_snd.snd.abs
  filter_upwards [(c.tendsto (f i)).eventually (lt_mem_nhds a)] with x hx
  exact fix ⟨e,le_of_lt hx⟩

theorem ClearsSigned.line (h : ClearsSigned J K p .straight f I P Q F) (pos : 0 < δ) :
    ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
      WholeBefore (M ∘ f) P Q ∧
      (∀ L R, Icc L R ⊆ I → (∀ u, Thin f (Icc L R) u) →
        ∀ u, Thin (M ∘ f) (Icc L R) u) := by
  obtain ⟨M,g,_⟩ := h δ pos
  exact ⟨M,g.appr,g.short,g.fixed,g.order (fun _ _ => Or.inr rfl),g.thin⟩

theorem CutSetup.clears (h : CutSetup J K p L t R b d m D I P Q f)
    (cf : IsClosed F) (out : FreeSigned J K p m f P Q F) :
    ClearsSigned J K p m f I P Q F := by
  intro δ pos
  have free : FreeSigned J K p m f P Q (F ∪ stillSet δ m) := by
    intro i mi j mj z y
    have a := out _ mi _ mj z y
    refine ⟨not_or.mpr ⟨a.1,still_off h.lower (h.tk.first mi) pos y⟩,not_or.mpr ⟨a.2,?_⟩⟩
    exact still_off h.lower (h.tk.last mj) pos (by rwa [z.on])
  obtain ⟨M,g,t⟩ := h.protected_motion (cf.union (still_closed δ m)) pos
    (fun _ h0 => by
      obtain ⟨⟨mi,j,mj,lt,e⟩,sg⟩ := h0
      exact (free _ mi _ mj ⟨h.low (subset_closure mj),h.high mi,e.symm,lt⟩ sg).1)
    (fun _ mj _ mi y z => (free _ mi _ mj z y).2)
  exact ⟨M,{g with fixed := g.fixed.mono subset_union_left},t,
    still_yields h.lower (g.fixed.mono subset_union_right)⟩

theorem TerminalB.interval (B : TerminalB J K p m (Icc A C) b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (ab : A ≤ b) (dc : d ≤ C) (cr : C ≤ R)
    (u : LowerBy (Chord.image J K p) f (Icc A C)) :
    CutSetup J K p L t R b d m (Icc A C) (Icc A C) (Ioc b C) (Ico A b) f := by
  have tk := r.track v.reg.v
  have inc := Icc_subset_Icc la cr
  refine ⟨B,r,v,la.trans ab,dc.trans cr,?_,fun _ h => h.2,?_,?_,?_,
    ⟨isCompact_Icc,tk.cont.mono inc,tk.inj.mono inc,?_,?_⟩,u⟩
  · intro x mx
    have e : x ∈ Icc A b := closure_minimal Ico_subset_Icc_self isClosed_Icc mx
    exact ⟨⟨e.1,e.2.trans (B.lt.le.trans dc)⟩,la.trans e.1,e.2⟩
  · intro i mi
    exact ⟨⟨ab.trans mi.1.le,mi.2⟩,mi.1,mi.2.trans cr⟩
  · intro i mi
    have e : i ∈ Icc b C := closure_minimal Ioc_subset_Icc_self isClosed_Icc mi
    exact e.1.lt_or_eq.elim (fun l => Or.inl ⟨l,e.2⟩) (fun z => Or.inr z.symm)
  · exact fun _ mi => Icc_subset_Icc (ab.trans B.lt.le) mi.2
  · exact fun _ mi => ⟨ab.trans mi.1.le,mi.2⟩
  exact fun _ mj => ⟨mj.1,mj.2.le.trans (B.lt.le.trans dc)⟩

theorem TerminalB.open_cut (B : TerminalB J K p m (Icc A C) b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (ab : A ≤ b) (dc : d ≤ C) (cr : C ≤ R)
    (u : LowerBy (Chord.image J K p) f (Icc A C))
    (cf : IsClosed F) (out : FreeSigned J K p m f (Ioc b C) (Ico A b) F) :
    ClearsSigned J K p m f (Icc A C) (Ioc b C) (Ico A b) F :=
  (B.interval r v la ab dc cr u).clears cf out

end
end Tame.Level
end

/-! ## Intrexagon.TurnCut -/
section

/-!
# The same signed motion for forward terminal pairs

Reversal preserves the actual half space, sign convention, germ
neighborhoods and thinness on every compact subinterval.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {a b c p t k i j w δ L R A C : ℝ} {J : Camera} {K : Knot} {m : Mode} {P Q U V : Set ℝ}
  {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem unturn (F : ℝ → Strip) (i : ℝ) : (F ∘ backwards) (backwards i) = F i := by
  simp only [Function.comp_apply,back_back]

theorem thin_turn {z : Z} (h : Thin f (Icc A C) z) :
    Thin (f ∘ backwards) (Icc (backwards C) (backwards A)) z := by
  intro i mi j mj ij vi vj
  obtain ⟨u,⟨ju,ui⟩,e⟩ := h _ (reverse_icc mj) _ (reverse_icc mi) (sub_lt_sub_left ij _) vj vi
  exact ⟨backwards u,⟨lt_sub_comm.mp ui,sub_lt_comm.mp ju⟩,by rwa [unturn]⟩

theorem ClearsSigned.turn (h : ClearsSigned J K.back (-p) m (f ∘ backwards)
    (Icc (backwards C) (backwards A)) U V F)
    (pu : MapsTo backwards P U) (qv : MapsTo backwards Q V) :
    ClearsSigned J K p m f (Icc A C) P Q F := by
  intro δ pos
  obtain ⟨M,g,e,k⟩ := h δ pos
  refine ⟨M,⟨g.appr,g.short,g.fixed,?_,?_,?_,?_⟩,?_,?_⟩
  · intro sub i mi mj
    simpa only [unturn] using g.lock sub _ (pu.closure back_cont mi) (qv.closure back_cont mj)
  · intro i mi
    simpa only [unturn] using g.horiz (backwards i)
      ⟨sub_le_sub_left mi.2 _,sub_le_sub_left mi.1 _⟩
  · intro i mi j mj l y
    have z := g.remains _ (pu mi) _ (qv mj)
    rw [unturn,unturn] at z
    exact z l y
  · intro l r sub tf v
    have inc : Icc (backwards r) (backwards l) ⊆ Icc (backwards C) (backwards A) := by
      intro j m
      simpa only [back_back] using back_order.antitone.mapsTo_Icc (sub (reverse_icc m))
    have t0 := thin_turn (g.thin _ _ inc (fun z => thin_turn (tf z)) v)
    simpa only [Function.comp_def,back_back] using t0
  · intro i mi j mj o n
    have a := e _ (pu mi) _ (qv mj) o.back
    rwa [back_ordinate,unturn,unturn,imp_iff_right n] at a
  intro eq i mi y
  have a := k eq (backwards i) ⟨sub_le_sub_left mi.2 _,sub_le_sub_left mi.1 _⟩
  rwa [back_ordinate,unturn,imp_iff_right y] at a

theorem FreeSigned.turn (h : FreeSigned J K p m f P Q F)
    (pu : MapsTo backwards U P) (qv : MapsTo backwards V Q) :
    FreeSigned J K.back (-p) m (f ∘ backwards) U V F := by
  intro i mi j mj o a
  have y := back_ordinate J K p (backwards i)
  rw [back_back] at y
  exact h _ (pu mi) _ (qv mj) (by simpa only [back_twice,neg_neg] using o.back) (y ▸ a)

theorem TerminalF.back_interval (h : TerminalF J K p m (Icc A C) a b) :
    TerminalB J K.back (-p) m (Icc (backwards C) (backwards A)) (backwards b) (backwards a) := by
  have e := back_icc (backwards C) (backwards A)
  rw [back_back,back_back] at e
  exact e ▸ h.back

theorem lower_turn (u : LowerBy (Chord.image J K p) f (Icc A C)) :
    LowerBy (Chord.image J K.back (-p)) (f ∘ backwards) (Icc (backwards C) (backwards A)) := by
  obtain ⟨l,g,w⟩ := u
  refine ⟨l,g,fun i mi => ?_⟩
  rw [Function.comp_apply,unturn_image]
  exact w _ (reverse_icc mi)

theorem TerminalF.open_cut (B : TerminalF J K p m (Icc A C) a b)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (aa : A ≤ a) (bc : b ≤ C) (cr : C ≤ R)
    (u : LowerBy (Chord.image J K p) f (Icc A C))
    (cf : IsClosed F) (out : FreeSigned J K p m f (Ico A b) (Ioc b C) F) :
    ClearsSigned J K p m f (Icc A C) (Ico A b) (Ioc b C) F := by
  exact ClearsSigned.turn (B.back_interval.open_cut r.back v.back (back_order.antitone cr)
    (back_order.antitone bc) (back_order.antitone aa) (back_order.antitone la) (lower_turn u)
    cf (out.turn (fun _ => reverse_ioc) (fun _ => reverse_ico)))
    back_order.mapsTo_Ico back_order.mapsTo_Ioc

end
end Tame.Level
end

/-! ## Intrexagon.HalfInterval -/
section

/-!
# The two unadjusted halves

For the earlier half the central point is locked by its height.
In the later half the same reasoning applies when both signs
occur at the center and no offset is used.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def abovePlane : Set Strip := {x | 0 ≤ x.1}
def belowPlane : Set Strip := {x | x.1 ≤ 0}

theorem above_closed : IsClosed abovePlane := isClosed_le continuous_const continuous_fst
theorem below_closed : IsClosed belowPlane := isClosed_le continuous_fst continuous_const

variable {a b d p t L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {f : ℝ → Strip}

theorem Parted.left_forward (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (ab : a ∈ Ico L b) (bt : b < t) (g : TerminalF J K p m (Icc L t) a b) :
    ClearsSigned J K p m f (Icc L t) (Ico L b) (Ioc b t) abovePlane := by
  apply g.open_cut r v le_rfl ab.1 bt.le r.tr.le u.left above_closed
  intro i mi j mj pair _
  have ii : i ∈ Ico L t := ⟨mi.1,mi.2.trans bt⟩
  have jj : j ∈ Icc L t := ⟨mi.1.trans (mi.2.trans mj.1).le,mj.2⟩
  have lt := (u.left.before jj (Ico_subset_Icc_self ii) pair.same).mpr pair.lt
  exact ⟨(u.split.below _ ii).not_ge,(lt.trans (u.split.below _ ii)).not_ge⟩

theorem Parted.left_backward (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (lb : L < b) (bd : d ∈ Ioc b t) (n : NoLower J K p L t)
    (g : TerminalB J K p m (Icc L t) b d) :
    ClearsSigned J K p m f (Icc L t) (Ioc b t) (Ico L b) abovePlane := by
  apply g.open_cut r v le_rfl lb.le bd.2 r.tr.le u.left above_closed
  intro i mi j mj pair _
  have jj : j ∈ Ico L t := ⟨mj.1,mj.2.trans (mi.1.trans_le mi.2)⟩
  have it := mi.2.lt_of_ne (by rintro rfl; exact n _ jj pair)
  exact ⟨(u.split.below _ ⟨lb.le.trans mi.1.le,it⟩).not_ge,(u.split.below _ jj).not_ge⟩

theorem Parted.unshifted (u : Parted J K p L t R ε f) (z : ε = 0) :
    LowerBy (Chord.image J K p) f (Icc t R) := by
  apply u.right.of_eq
  intro i _
  simp [shifted,shiftedY,z,Chord.image,ordinate]

theorem Parted.right_forward (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m) (z : ε = 0)
    (ab : a ∈ Ico t b) (br : b < R) (g : TerminalF J K p m (Icc t R) a b) :
    ClearsSigned J K p m f (Icc t R) (Ico t b) (Ioc b R) belowPlane := by
  have q := u.unshifted z
  apply g.open_cut r v r.lt.le ab.1 br.le le_rfl q below_closed
  intro i mi j mj pair _
  have ii : i ∈ Icc t R := ⟨mi.1,(mi.2.trans br).le⟩
  have jj : j ∈ Ioc t R := ⟨mi.1.trans_lt (mi.2.trans mj.1),mj.2⟩
  have lt := (q.before (Ioc_subset_Icc_self jj) ii pair.same).mpr pair.lt
  exact ⟨((u.split.above _ jj).trans lt).not_ge,(u.split.above _ jj).not_ge⟩

theorem Parted.right_backward (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m) (z : ε = 0)
    (tb : t < b) (bd : d ∈ Ioc b R)
    (n : NoHigher J K.back (-p) (backwards R) (backwards t))
    (g : TerminalB J K p m (Icc t R) b d) :
    ClearsSigned J K p m f (Icc t R) (Ioc b R) (Ico t b) belowPlane := by
  apply g.open_cut r v r.lt.le tb.le bd.2 le_rfl (u.unshifted z) below_closed
  intro i mi j mj pair _
  have ii : i ∈ Ioc t R := ⟨tb.trans mi.1,mi.2⟩
  have tj := mj.1.lt_of_ne (by
    rintro rfl
    exact n _ ⟨sub_le_sub_left ii.2 _,sub_lt_sub_left ii.1 _⟩ pair.back)
  exact ⟨(u.split.above _ ii).not_ge,(u.split.above _
    ⟨tj,mj.2.le.trans (bd.1.le.trans bd.2)⟩).not_ge⟩

end
end Tame.Level
end

/-! ## Intrexagon.FlatOffender -/
section

/-!
# The lower mark on a one-sign level

A nonflat lower mark would provide exactly the direction excluded
by an interleaving guard, or activate a containing pair. The proof
uses the germ of that mark and values only in the interior of
the relevant gaps.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def UniformSide (J : Camera) (K : Knot) (p : ℝ) (s : Bool) (D : Set ℝ) :=
  ∀ i ∈ D, ¬ Minus (orients s (level J K p 0)) i

variable {a b c d p t u L R : ℝ} {J : Camera} {K : Knot} {m : Mode} {D : Set ℝ} {g : ℝ → ℝ}
  {s z : Bool}

theorem uniform_value (h : ¬ Minus g u) : 0 ≤ g u :=
  not_lt.mp fun n => h (frequently_iff.mpr (fun m => ⟨u,mem_of_mem_nhds m,n⟩))

theorem uniform_sign (h : ¬ Minus (orients s g) u)
    (e : 0 < orients z g u) : z = s := by
  have y := uniform_value h
  cases s <;> cases z <;> first | rfl | (simp [orients] at e y; linarith)

theorem uniform_available (h : ¬ Minus (orients s g) a) (nf : ¬ Flat g a) :
    Far (orients s g) a c := by
  left
  by_contra n
  apply nf
  have f := flat_iff.mpr ⟨n,h⟩
  cases s with
  | true => exact f
  | false => simpa [orients] using f.neg

theorem uniform_other (fb : front J K p b) (nb : ordinate J K p b ≠ 0)
    (h : ¬ Minus (orients s (level J K p 0)) b)
    (av : Far (orients s (level J K p 0)) a c) :
    Allowed (level J K p 0) a c (ordinate J K p b - 0) := by
  have e := uniform_value h
  have b0 := (near_ordinate (k := 0) fb).self_of_nhds
  cases s with
  | true =>
    exact Or.inl ⟨sub_pos.mpr ((not_lt.mp (fun x => e.not_gt (b0.2.mpr x))).lt_of_ne nb.symm),av⟩
  | false =>
    simp only [orients,Bool.false_eq_true,↓reduceIte,Pi.neg_apply,neg_nonneg] at e
    exact Or.inr ⟨sub_neg.mpr ((not_lt.mp (fun x => e.not_gt (b0.1.mpr x))).lt_of_ne nb),av⟩

theorem BPair.uniform_flat (B : BPair J K p m b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (ma : a ∈ Ico L b) (mc : c ∈ Ioo b d) (dr : d ≤ R)
    (side : UniformSide J K p s (Ico a d))
    (f : Bond J K p a c) (y : ordinate J K p c = 0) :
    Flat (level J K p 0) a := by
  have lb := ma.1.trans ma.2.le
  have br := B.lt.le.trans dr
  by_contra nf
  have av : Far (orients s (level J K p 0)) a c :=
    uniform_available (side _ ⟨le_rfl,ma.2.trans B.lt⟩) nf
  have sg : Signed m 0 := Or.inl rfl
  by_cases q : ordinate J K p b = 0
  · have d0 : Distinguished J K p m (ordinate J K p b) := ⟨Or.inl q,Or.inl q⟩
    have w := (r.interlace ma.1 ma.2 mc.1 mc.2 dr f B.active.bond).shared v.reg v.levels.1
      (q.trans y.symm) d0
    have h := B.active.act q sg
    obtain ⟨z,init,has⟩ : ∃ z, Initial (orients z (level J K p 0)) b d ∧
        Far (orients z (level J K p 0)) d b := by
      rcases h with e|e
      · exact ⟨true,e⟩
      exact ⟨false,e⟩
    obtain ⟨u,⟨bu,ud⟩,pos⟩ := init.2 d ⟨B.lt,le_rfl⟩ init.1
    obtain rfl := uniform_sign (side _ ⟨(ma.2.trans bu).le,ud⟩) pos
    rw [q] at w
    exact v.absent (w.initial init has av)
  exact toward_other v r B dr (Ico_subset_Icc_self ma) mc f sg y q
    (uniform_other (r.live _ ⟨lb,br⟩) q (side _ ⟨ma.2.le,B.lt⟩) av)

theorem uniform_final (side : UniformSide J K p s (Ico a c))
    (gap : NonflatGap (level J K p 0) a c) (miss : ¬ StraddleF J K p m a c)
    (f : Bond J K p a c) (y : ordinate J K p c = 0) :
    Flat (level J K p 0) a := by
  obtain ⟨z,fin⟩ := final_exists gap
  obtain ⟨u,⟨au,uc⟩,pos⟩ := fin.occurs
  obtain rfl := uniform_sign (side _ ⟨au.le,uc⟩) pos
  by_contra nf
  exact miss (fin.force (Or.inl rfl) f y
    (uniform_available (side _ ⟨le_rfl,au.trans uc⟩) nf))

theorem TerminalB.flat_offender (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ a) (ab : a < b) (bc : b < c) (dr : d ≤ R)
    (ma : a ∈ D) (mc : c ∈ D) (side : UniformSide J K p s (Ico a (max c d)))
    (f : Bond J K p a c) (y : ordinate J K p c = 0) :
    Flat (level J K p 0) a := by
  rcases lt_or_ge c d with cd|dc
  · rw [max_eq_right cd.le] at side
    exact B.toBPair.uniform_flat r v ⟨la,ab⟩ ⟨bc,cd⟩ dr side f y
  rw [max_eq_left dc] at side
  obtain ⟨u,⟨bu,uc⟩,pos⟩ := B.toBPair.through (Or.inl rfl : Signed m 0) dc
  exact uniform_final side ⟨u,⟨ab.trans bu,uc⟩,pos⟩ (B.containing ma mc ab.le dc) f y

end
end Tame.Level
end

/-! ## Intrexagon.Aligned -/
section

/-!
# A chart with only one side occupied off the zero level

The unadjusted comparison chart agrees with the actual one off
zero. At zero, the adjusted marks may occupy the other side.
On the same vertical line the original lower mark was shifted
at least as far as the higher one.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def otherSide (s : Bool) : Set Strip := {x | weight s * x.2.2 ≤ 0}

theorem other_closed (s : Bool) : IsClosed (otherSide s) :=
  isClosed_le (continuous_const.mul continuous_snd.snd) continuous_const

structure Aligned (J : Camera) (K : Knot) (p : ℝ) (s : Bool)
    (I : Set ℝ) (f : ℝ → Strip) : Prop where
  raw : ∃ g, LowerBy (Chord.image J K p) g I ∧
    ∀ i ∈ I, ordinate J K p i ≠ 0 → f i = g i
  side : ∀ i ∈ I, f i ∈ otherSide s ↔ ordinate J K p i = 0
  lift : ∀ i ∈ I, ∀ j ∈ I, (f j).1 < (f i).1 → (f i).2 = (f j).2 → Bond J K p j i
  depth : ∀ i ∈ I, ∀ j ∈ I, ordinate J K p i = 0 → ordinate J K p j = 0 →
    alt J K p j < alt J K p i → (f i).2.1 = (f j).2.1 →
      weight s * ((f j).2.2 - (f i).2.2) ≤ 0

variable {p i j t L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {I : Set ℝ} {s : Bool}
  {f : ℝ → Strip}

theorem uniform_ordinate (h : ¬ Minus (orients s (level J K p 0)) i)
    (a : front J K p i) : 0 ≤ weight s * ordinate J K p i := by
  have g := uniform_value h
  have w := (near_ordinate (k := 0) a).self_of_nhds
  cases s with
  | true =>
    simp only [weight,↓reduceIte,one_mul]
    exact not_lt.mp fun n => g.not_gt (w.2.mpr n)
  | false =>
    simp [orients] at g
    simp only [weight,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_nonneg]
    exact not_lt.mp fun n => g.not_gt (w.1.mpr n)

theorem Aligned.plain (h : LowerBy (Chord.image J K p) f I)
    (live : ∀ i ∈ I, front J K p i)
    (one : ∀ i ∈ I, 0 ≤ weight s * ordinate J K p i) : Aligned J K p s I f := by
  refine ⟨⟨f,h,fun _ _ _ => rfl⟩,?_,fun _ mi _ mj =>
    Bond.of_lower h mi mj (live _ mi) (live _ mj),?_⟩
  · intro i mi
    change weight s * (f i).2.2 ≤ 0 ↔ _
    rw [h.fixed mi]
    exact ⟨fun e => (mul_eq_zero.mp (le_antisymm e (one _ mi))).resolve_left (weight_ne s),
      fun e => by change weight s * ordinate J K p i ≤ 0; rw [e,mul_zero]⟩
  intro i mi j mj hi hj _ _
  rw [h.fixed mi,h.fixed mj]
  change weight s * (ordinate J K p j - ordinate J K p i) ≤ 0
  rw [hi,hj,sub_zero,mul_zero]

theorem Parted.aligned_right (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (v : Chosen J K p t) (e : ε = weight s) :
    Aligned J K p s (Icc t R) f := by
  subst ε
  have inc := Icc_subset_Icc_left (b := R) r.lt.le
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨q,ct,atf⟩ := u.right
    refine ⟨fun i => (alt J K p i - q (proj J K p i),proj J K p i),
      ⟨q,ct,fun _ _ => rfl⟩,?_⟩
    intro i mi n
    rw [atf _ mi,(r.shift_near (inc mi) (Or.inr n)).eq_of_nhds]
    rfl
  · intro i mi
    change weight s * (f i).2.2 ≤ 0 ↔ _
    rw [u.right.fixed mi]
    change weight s * shiftedY J K p t R (weight s) i ≤ 0 ↔ _
    by_cases y : ordinate J K p i = 0
    · have a := offset_nonneg J K p t R i
      simp only [shiftedY,y]
      cases s <;> simp [weight,a]
    have pos := (r.orientation u.sign (inc mi)).lt_of_ne
      (mul_ne_zero (weight_ne s) y).symm
    simp only [shiftedY,r.off_zero (inc mi) y,mul_zero,sub_zero,not_le.mpr pos,y]
  · intro i mi j mj lt eq
    rw [u.right.fixed mi,u.right.fixed mj] at eq
    exact ⟨r.live _ (inc mj),r.live _ (inc mi),(r.refines u.sign (inc mi) (inc mj) eq).symm,
      (u.right.before mj mi eq.symm).mp lt⟩
  intro i mi j mj hi hj lt x
  rw [u.right.fixed mi,u.right.fixed mj] at x ⊢
  have off := r.offset_pair v mi mj x (hi.trans hj.symm) lt
  change weight s * (shiftedY J K p t R (weight s) j - shiftedY J K p t R (weight s) i) ≤ 0
  cases s <;> simp [weight,shiftedY,hi,hj,off]

end
end Tame.Level
end

/-! ## Intrexagon.OffStage -/
section

/-!
# Clearing nonzero levels before the one-sign move

Work in the unadjusted chart and fix the entire opposite closed
half space. On the actual curve the two readings coincide at
all points off the original zero level. A constant interval
after the move would belong entirely to one of these two parts.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def trimmed (J : Camera) (K : Knot) (p : ℝ) (P : Set ℝ) :=
  {i ∈ P | ordinate J K p i ≠ 0}

structure OffStage (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (s : Bool)
    (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q : Set ℝ)
    (F : Set Strip) (δ : ℝ) : Prop where
  appr : PL.Made M
  short : Stack.Small M δ
  fixed : EqOn M id F
  stop : EqOn M id (otherSide s)
  line : m = .straight → WholeBefore (M ∘ f) (trimmed J K p P) (trimmed J K p Q)
  plane : m = .plane → (M : Strip → Strip) = id
  horiz : ∀ i ∈ I, (M (f i)).2.1 = (f i).2.1
  thin : ∀ L R, Icc L R ⊆ I → (∀ u, Thin f (Icc L R) u) →
    ∀ u, Thin (M ∘ f) (Icc L R) u

variable {p i j b L R δ : ℝ} {J : Camera} {K : Knot} {m : Mode} {I P Q : Set ℝ} {s : Bool}
  {f g : ℝ → Strip} {M : Strip ≃ₜ Strip} {F : Set Strip}

theorem Aligned.fixed_iff (a : Aligned J K p s I f)
    (u : EqOn M id (otherSide s)) (mi : i ∈ I) :
    M (f i) ∈ otherSide s ↔ ordinate J K p i = 0 := by
  rw [← a.side i mi]
  constructor
  · intro z
    have e : M (M (f i)) = M (f i) := u z
    exact (M.injective e) ▸ z
  intro z
  have e : M (f i) = f i := u z
  rwa [e]

theorem Aligned.match_zero (a : Aligned J K p s I f)
    (u : EqOn M id (otherSide s)) (mi : i ∈ I) (mj : j ∈ I)
    (e : (M (f i)).2 = (M (f j)).2) :
    ordinate J K p i = 0 ↔ ordinate J K p j = 0 := by
  rw [← a.fixed_iff u mi,← a.fixed_iff u mj]
  change weight s * (M (f i)).2.2 ≤ 0 ↔ weight s * (M (f j)).2.2 ≤ 0
  rw [e]

theorem Aligned.thin_after (a : Aligned J K p s I f)
    (u : LowerBy (Chord.image J K p) g I)
    (same : ∀ i ∈ I, ordinate J K p i ≠ 0 → f i = g i)
    (stop : EqOn M id (otherSide s))
    (pres : ∀ L R, Icc L R ⊆ I → (∀ z, Thin g (Icc L R) z) →
      ∀ z, Thin (M ∘ g) (Icc L R) z)
    (pre : ∀ L R, Icc L R ⊆ I → ∀ z, Thin (Chord.image J K p) (Icc L R) z)
    (inc : Icc L R ⊆ I) (tf : ∀ z, Thin f (Icc L R) z) :
    ∀ z, Thin (M ∘ f) (Icc L R) z := by
  intro z i mi j mj lt xi xj
  have gi : i ∈ I := inc mi
  have gj : j ∈ I := inc mj
  have iff := a.match_zero stop gi gj (xi.trans xj.symm)
  by_cases zero : ordinate J K p i = 0
  · have yi : M (f i) = f i := stop ((a.side i gi).mpr zero)
    have yj : M (f j) = f j := stop ((a.side j gj).mpr (iff.mp zero))
    obtain ⟨w,mw,n⟩ := tf z _ mi _ mj lt ((congrArg Prod.snd yi).symm.trans xi)
      ((congrArg Prod.snd yj).symm.trans xj)
    refine ⟨w,mw,fun y => ?_⟩
    have gw := inc (Icc_subset_Icc mi.1 mj.2 (Ioo_subset_Icc_self mw))
    have yw := (a.match_zero stop gi gw (xi.trans y.symm)).mp zero
    have z0 : M (f w) = f w := stop ((a.side _ gw).mpr yw)
    exact n ((congrArg Prod.snd z0).symm.trans y)
  have t0 := pres _ _ inc (fun z => thin_on (fun _ e => (u.fixed (inc e)).symm)
    (pre _ _ inc z))
  have ix : ((M ∘ g) i).2 = z := by rwa [Function.comp_apply,← same i gi zero]
  have jx : ((M ∘ g) j).2 = z := by
    rw [Function.comp_apply,← same j gj (mt iff.mpr zero)]
    exact xj
  obtain ⟨w,mw,n⟩ := t0 z _ mi _ mj lt ix jx
  refine ⟨w,mw,fun y => ?_⟩
  have gw := inc (Icc_subset_Icc mi.1 mj.2 (Ioo_subset_Icc_self mw))
  have yw := mt (a.match_zero stop gi gw (xi.trans y.symm)).mpr zero
  apply n
  rw [Function.comp_apply,← same w gw yw]
  exact y

def OffOrders (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (I P Q : Set ℝ) :=
  m = .straight → ∀ (g : ℝ → Strip), LowerBy (Chord.image J K p) g I →
    ∀ F, IsClosed F → (∀ x : Strip, x.2.2 = 0 → x ∈ F) →
    FreeSigned J K p .straight g (trimmed J K p P) (trimmed J K p Q) F →
      ClearsSigned J K p .straight g I (trimmed J K p P) (trimmed J K p Q) F

def LowRoom (J : Camera) (K : Knot) (p : ℝ)
    (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → f j ∉ F ∧ (ordinate J K p i ≠ 0 → f i ∉ F)

theorem Aligned.preliminary (a : Aligned J K p s I f)
    (p0 : P ⊆ I) (q0 : Q ⊆ I)
    (pre : ∀ L R, Icc L R ⊆ I → ∀ z, Thin (Chord.image J K p) (Icc L R) z)
    (off : OffOrders J K p m I P Q) (cf : IsClosed F) (pos : 0 < δ)
    (out : LowRoom J K p f P Q F) :
    ∃ M, OffStage J K p m s M f I P Q F δ := by
  cases m with
  | plane =>
    exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun x => by simpa using pos,fun _ _ => rfl,fun _ _ => rfl,(by intro z; cases z),
      fun _ => rfl,fun _ _ => rfl,fun _ _ _ h => h⟩
  | straight =>
    obtain ⟨g,u,same⟩ := a.raw
    have out' : FreeSigned J K p .straight g (trimmed J K p P) (trimmed J K p Q)
        (F ∪ otherSide s) := by
      rintro i ⟨mi,yi⟩ j ⟨mj,yj⟩ b _
      rw [← same _ (p0 mi) yi,← same _ (q0 mj) yj]
      obtain ⟨y,x⟩ := out _ mi _ mj b
      exact ⟨not_or.mpr ⟨x yi,mt (a.side _ (p0 mi)).mp yi⟩,
        not_or.mpr ⟨y,mt (a.side _ (q0 mj)).mp yj⟩⟩
    have zero : ∀ x : Strip, x.2.2 = 0 → x ∈ F ∪ otherSide s :=
      fun _ z => Or.inr (by simp [otherSide,z])
    obtain ⟨M,h,_⟩ := off rfl _ u _ (cf.union (other_closed s)) zero out' δ pos
    have stop := h.fixed.mono subset_union_right
    refine ⟨M,h.appr,h.short,h.fixed.mono subset_union_left,stop,?_,(by intro z; cases z),
      ?_,fun _ _ => a.thin_after u same stop h.thin pre⟩
    · rintro _ i ⟨mi,yi⟩ j ⟨mj,yj⟩
      simp only [Function.comp_apply,same _ (p0 mi) yi,same _ (q0 mj) yj]
      exact h.order (fun _ _ => Or.inr rfl) i ⟨mi,yi⟩ j ⟨mj,yj⟩
    intro i mi
    by_cases z : ordinate J K p i = 0
    · have e : M (f i) = f i := stop ((a.side _ mi).mpr z)
      rw [e]
    rw [same _ mi z]
    exact h.horiz _ mi

end
end Tame.Level
end

/-! ## Intrexagon.ZeroRoom -/
section

/-!
# The final lower motion in the one-sign case

At a nonzero original mark the adjusted comparison is strict
in the transverse coordinate. At two zero marks use the weak
inequality on offsets and the strict original height order.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def FlatErrors (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  ∀ j ∈ Q, ∀ i ∈ P, Bond J K p j i → ordinate J K p i = 0 → Flat (level J K p 0) j

def zeroLows (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  {j ∈ Q | ∃ i ∈ P, Bond J K p j i ∧ ordinate J K p i = 0}

variable {p i j b δ : ℝ} {J : Camera} {K : Knot} {m : Mode} {I P Q : Set ℝ} {s : Bool}
  {f g : ℝ → Strip} {M : Strip ≃ₜ Strip} {F : Set Strip}

theorem OffStage.still (h : OffStage J K p m s M f I P Q F δ) (a : Aligned J K p s I f)
    (mi : i ∈ I) (zero : ordinate J K p i = 0) : (M ∘ f) i = f i :=
  h.stop ((a.side i mi).mpr zero)

theorem OffStage.zero_bond (h : OffStage J K p m s M f I P Q F δ)
    (a : Aligned J K p s I f) (mi : i ∈ I) (mj : j ∈ I)
    (yj : ordinate J K p j = 0)
    (lt : ((M ∘ f) j).1 < ((M ∘ f) i).1) (eq : ((M ∘ f) i).2 = ((M ∘ f) j).2) :
    Bond J K p j i := by
  have yi := (a.match_zero h.stop mi mj eq).mpr yj
  rw [h.still a mi yi,h.still a mj yj] at lt eq
  exact a.lift _ mi _ mj lt eq

theorem OffStage.safe_zero (h : OffStage J K p m s M f I P Q F δ)
    (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (flat : FlatErrors J K p P Q) (m0 : j ∈ zeroLows J K p P Q) :
    safeBelow (M ∘ f) P Q j (-weight s) := by
  obtain ⟨mj,l,ml,g,yl⟩ := m0
  have yj := g.on.trans yl
  have near : ∀ᶠ u in 𝓝 j, ordinate J K p u = 0 := by
    filter_upwards [flat _ mj _ ml g yl,(g.low.near tendsto_const_nhds tendsto_id).1]
      with u e live
    exact (show front J K p u from live).level_iff.mp e
  intro i mi lt eq
  have inside : i ∈ I := closure_minimal tk.first tk.comp.isClosed mi
  have v := h.zero_bond a inside (tk.last mj) yj lt eq
  filter_upwards [v.near_height,(continuous_snd.tendsto (i,j)).eventually near] with w z y q
  have iw := tk.first q.1
  have jw := tk.last q.2.1
  rw [neg_mul,← mul_neg,neg_sub]
  by_cases t0 : ordinate J K p w.1 = 0
  · have e := q.2.2.2
    rw [h.still a iw t0,h.still a jw y] at e ⊢
    exact a.depth _ iw _ jw t0 y z e
  have lo := (a.fixed_iff h.stop jw).mpr y
  have hi := mt (a.fixed_iff h.stop iw).mp t0
  rw [mul_sub]
  exact sub_nonpos.mpr (le_trans lo (not_le.mp hi).le)

def zeroShield (J : Camera) (K : Knot) (p : ℝ) (s : Bool) (I : Set ℝ) (f : ℝ → Strip) :=
  {x : Strip | buffer (f '' (I \ interior {i | ordinate J K p i = 0})) x ≤ weight s * x.2.2}

theorem shield_closed : IsClosed (zeroShield J K p s I f) := by
  have l (S : Set Strip) : LipschitzWith 1 (buffer S) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa [Real.dist_eq] using buffer_lip S a b
  exact isClosed_le (l _).continuous (continuous_const.mul continuous_snd.snd)

theorem Aligned.shield_mem (a : Aligned J K p s I f) (mi : i ∈ I)
    (y : ordinate J K p i ≠ 0) : zeroShield J K p s I f ∈ 𝓝 (f i) := by
  let B := f '' (I \ interior {i | ordinate J K p i = 0})
  have l : LipschitzWith 1 (buffer B) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa [Real.dist_eq] using buffer_lip B a b
  have mem : f i ∈ B := ⟨i,⟨mi,fun n => y (interior_subset n)⟩,rfl⟩
  have pos : buffer B (f i) < weight s * (f i).2.2 := by
    rw [buffer_eq mem]
    exact not_le.mp (mt (a.side _ mi).mp y)
  exact ((l.continuous.tendsto (f i)).eventually_lt
    ((continuous_const.mul continuous_snd.snd).tendsto (f i)) pos).mono fun _ e => e.le

theorem Aligned.shield_away (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (flat : FlatErrors J K p P Q) (m0 : j ∈ zeroLows J K p P Q) :
    f j ∉ zeroShield J K p s I f := by
  obtain ⟨mj,l,ml,g,yl⟩ := m0
  have near : j ∈ interior {i | ordinate J K p i = 0} := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [flat _ mj _ ml g yl,(g.low.near tendsto_const_nhds tendsto_id).1]
      with u e live
    exact (show front J K p u from live).level_iff.mp e
  let A := I \ interior {i | ordinate J K p i = 0}
  have cp : IsCompact A := tk.comp.diff isOpen_interior
  have closed := (cp.image_of_continuousOn (tk.cont.mono sdiff_subset)).isClosed
  have miss : f j ∉ closure (f '' A) := by
    rw [closed.closure_eq]
    rintro ⟨u,⟨mu,nu⟩,e⟩
    exact nu ((tk.inj mu (tk.last mj) e).symm ▸ near)
  have lo : weight s * (f j).2.2 ≤ 0 := (a.side _ (tk.last mj)).mpr (g.on.trans yl)
  exact fun e => (buffer_pos miss).not_ge (e.trans lo)

end
end Tame.Level
end

/-! ## Intrexagon.FreeZero -/
section

/-!
# Ordinary cuts at nonzero levels

There is no active backward pair. Choose the initial sign from
each connected group of earlier zero marks to the cut. The rule
also applies to limiting opponents at the cut itself.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j a b t A C L R : ℝ} {J : Camera} {K : Knot} {P Q T : Set ℝ} {s : Bool}
  {f : ℝ → Strip} {F : Set Strip}

theorem OrdinaryCut.signs (h : OrdinaryCut J K p A b C)
    (live : ∀ i ∈ Icc A C, front J K p i) (sub : T ⊆ Ico A b)
    (con : IsPreconnected T) (z : ∀ i ∈ T, ordinate J K p i = 0) :
    ∃ s, MissingSign J K p 0 s T (closure (Ioc b C)) := by
  have lb := live b ⟨h.ab.le,h.bc.le⟩
  have nz : level J K p 0 b ≠ 0 := fun e => h.away (lb.level_iff.mp e)
  have zero (i) (mi : i ∈ T) := (live _ (show i ∈ Icc A C from
    ⟨(sub mi).1,((sub mi).2.trans h.bc).le⟩)).level_iff.mpr (z i mi)
  have init : ∃ s, ∀ i ∈ T, Initial (orients s (level J K p 0)) i b := by
    rcases level_initial con zero (fun _ m => gap_before (continuous_signal (layer J 0) K p)
      (sub m).2 nz) with l|r
    · exact ⟨true,l⟩
    exact ⟨false,r⟩
  obtain ⟨s,w⟩ := init
  refine ⟨s,?_⟩
  intro i mi j mj g u
  have m : j ∈ Icc b C := closure_minimal Ioc_subset_Icc_self isClosed_Icc mj
  apply h.miss i (Ico_subset_Icc_self (sub mi)) j m
  apply g.act (z _ mi) (Or.inl rfl)
  have v := extend_initial (w i mi) m.1
  cases s with
  | true => exact Or.inl ⟨v,u⟩
  | false => exact Or.inr ⟨v,u⟩

theorem OrdinaryCut.flat_errors (h : OrdinaryCut J K p A b C)
    (live : ∀ i ∈ Icc A C, front J K p i) (one : UniformSide J K p s (Icc A C)) :
    FlatErrors J K p (Ico A b) (Ioc b C) := by
  intro j mj i mi g z
  by_contra nf
  have av : Far (orients s (level J K p 0)) j i :=
    uniform_available (one _ ⟨h.ab.le.trans mj.1.le,mj.2⟩) nf
  have nz : level J K p 0 b ≠ 0 :=
    fun e => h.away ((live b ⟨h.ab.le,h.bc.le⟩).level_iff.mp e)
  have init : Initial (orients s (level J K p 0)) i j := by
    refine ⟨⟨b,⟨mi.2,mj.1⟩,fun n => nz ((orients_zero _ _ _).mp n)⟩,?_⟩
    rintro u m ⟨x,xm,xn⟩
    exact ⟨x,xm,(uniform_value (one x ⟨mi.1.trans xm.1.le,
      xm.2.le.trans (m.2.trans mj.2)⟩)).lt_of_ne xn.symm⟩
  apply h.miss i (Ico_subset_Icc_self mi) j (Ioc_subset_Icc_self mj)
  apply g.act z (Or.inl rfl)
  cases s with
  | true => exact Or.inl ⟨init,av⟩
  | false => exact Or.inr ⟨init,av⟩

theorem OrdinaryCut.no_limit (h : OrdinaryCut J K p A b C)
    (r : Target J K p L t R) (v : Survey J K p t .plane)
    (la : L ≤ A) (cr : C ≤ R) (mi : i ∈ Ico A b) (y : ordinate J K p i = 0) :
    (i,j) ∉ closure (ordinaryErrors J K p (Ico A b) (Ioc b C)) := by
  intro z
  have mj := (ordinary_closure z).2
  have j0 : j ∈ Icc b C := closure_minimal Ioc_subset_Icc_self isClosed_Icc mj
  have ij := mi.2.trans_le j0.1
  have hi := r.live i ⟨la.trans mi.1,ij.le.trans (j0.2.trans cr)⟩
  have hj := r.live j ⟨la.trans (h.ab.le.trans j0.1),j0.2.trans cr⟩
  have near := mem_closure_iff_frequently.mp z
  have bond := bond_limit v.reg.v.faithful hi hj ij (r.small (la.trans mi.1) (j0.2.trans cr))
    (near.mono fun _ e => e.2.2.1)
  obtain ⟨s,w⟩ := h.signs (fun _ m => r.live _ (Icc_subset_Icc la cr m))
    (singleton_subset_iff.mpr mi) isPreconnected_singleton (by simpa using y)
  have miss : ¬ Full (level J K p 0) j i := by
    intro a
    apply w _ rfl _ mj bond
    cases s with
    | true => exact a.1
    | false => exact a.2
  obtain ⟨u,e,n⟩ := (near.and_eventually (pin_level hi hj miss)).exists
  exact e.2.2.2 (n e.2.2.1)

theorem OrdinaryCut.motion (h : OrdinaryCut J K p A b C)
    (r : Target J K p L t R) (v : Survey J K p t .plane)
    (la : L ≤ A) (cr : C ≤ R) (u : LowerBy (Chord.image J K p) f (Icc A C))
    (cf : IsClosed F)
    (away : ∀ i ∈ Ico A b, ∀ j ∈ Ioc b C, Bond J K p j i → f i ∉ F) :
    ClearsSigned J K p .plane f (Icc A C) (Ico A b) (Ioc b C) F := by
  let P := Ico A b
  let Q := Ioc b C
  let S := marked J K p .plane P Q
  let E := ordinaryErrors J K p P Q
  have live (i) (m : i ∈ Icc A C) := r.live _ (Icc_subset_Icc la cr m)
  have x := r.track v.reg.v
  have inc := Icc_subset_Icc la cr
  have tk : Pieces (Chord.image J K p) (Icc A C) P Q :=
    ⟨isCompact_Icc,x.cont.mono inc,x.inj.mono inc,
      fun _ m => ⟨m.1,(m.2.trans h.bc).le⟩,fun _ m => ⟨(h.ab.trans m.1).le,m.2⟩⟩
  have sep (i) (mi : i ∈ P) : i ∉ closure Q :=
    fun z => mi.2.not_ge (closure_minimal Ioc_subset_Icc_self isClosed_Icc z).1
  have out (i) (m : i ∈ S) : i ∉ closure Q ∧ f i ∉ F ∪ envelope f E := by
    obtain ⟨⟨mi,j,mj,lo,e⟩,sg⟩ := m
    have y := signed_plane sg
    refine ⟨sep _ mi,not_or.mpr ⟨away i mi j mj
      ⟨live _ (tk.last mj),live _ (tk.first mi),e.symm,lo⟩,?_⟩⟩
    apply (tk.lower u).avoid ordinary_sub (tk.first mi)
      ((congrArg Prod.snd (u.fixed (tk.first mi))).trans y)
    · exact fun _ => h.no_limit r v la cr mi y
    exact fun _ z => sep _ mi (ordinary_closure z).2
  have group : groupSigns (Chord.image J K p) (tests (Chord.image J K p) P Q) S := by
    intro T sub con
    have t0 : T ⊆ P := fun _ m => (sub m).1.1
    have y (i) (m : i ∈ T) := signed_plane (sub m).2
    have sg := sign_choice (h.signs live t0 con y)
    have l (i) (m : i ∈ T) := live _ (tk.first (t0 m))
    have q (j) (m : j ∈ closure Q) := live _ (closure_minimal tk.last isClosed_Icc m)
    exact (sg.safe l q).imp (fun g i mi => tk.safe (sep _ (t0 mi)) (g _ mi))
      (fun g i mi => tk.safe (sep _ (t0 mi)) (g _ mi))
  intro δ pos
  obtain ⟨M,g⟩ := tk.submotion (S := S) u
    ((cf.union (envelope_closed _ E)).union (still_closed δ .plane)) pos
    (fun _ m => tk.first m.1.1) (fun i mi => ⟨(out _ mi).1,not_or.mpr ⟨(out _ mi).2,
      still_off u (tk.first mi.1.1) pos mi.2⟩⟩) group
  have z : Cleared M f (Icc A C) P Q {y | Signed .plane y}
      ((F ∪ envelope f E) ∪ stillSet δ .plane) δ := by
    apply g.finish
    intro i mi j mj lt e y
    have a := Bond.of_lower u (tk.first mi) (tk.last mj)
      (live _ (tk.first mi)) (live _ (tk.last mj)) lt e
    change Signed .plane (f i).2.2 at y
    rw [u.fixed (tk.first mi)] at y
    exact ⟨⟨mi,j,mj,a.lt,a.same.symm⟩,y⟩
  refine ⟨M,{z with fixed := z.fixed.mono (fun _ e => Or.inl (Or.inl e))},?_,
    still_yields u (g.fixed.mono subset_union_right)⟩
  intro i mi j mj o n
  have y : ordinate J K p i ≠ 0 := fun z => n (Or.inl z)
  have pair : (i,j) ∈ closure E := subset_closure ⟨mi,mj,o,y⟩
  have fix (q) (a : q ∈ traceOf f E) (nz : q.2.2 ≠ 0) :
      (M : Strip → Strip) =ᶠ[𝓝 q] id :=
    (eventually_mem_set.mpr (envelope_mem a nz)).mono fun _ m => g.fixed (Or.inl (Or.inr m))
  exact ⟨fix _ (Or.inl ⟨(i,j),pair,rfl⟩) (by rw [u.fixed (tk.first mi)]; exact y),
    fix _ (Or.inr ⟨(i,j),pair,rfl⟩) (by rw [u.fixed (tk.last mj)]; exact o.on.trans_ne y)⟩

end
end Tame.Level
end

/-! ## Intrexagon.FinishZero -/
section

/-!
# Composing the two motions on a one-sign piece

After clearing the nonzero levels in a straight view, move just
the flat lower marks in the opposite direction. In a plane view
the other levels retain their original germs.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j b L R δ : ℝ} {J : Camera} {K : Knot} {m : Mode} {I P Q : Set ℝ} {s : Bool}
  {f g : ℝ → Strip} {M N : Strip ≃ₜ Strip} {F : Set Strip}

theorem OffStage.zero_motion (h : OffStage J K p m s M f I P Q F (δ/2))
    (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (flat : FlatErrors J K p P Q) (sep : ∀ j ∈ Q, j ∉ closure P)
    (cf : IsClosed F) (pos : 0 < δ)
    (out : ∀ j ∈ zeroLows J K p P Q, f j ∉ F) :
    ∃ N, LowPartial N (M ∘ f) I P Q (zeroLows J K p P Q)
      (F ∪ zeroShield J K p s I f) (δ/2) := by
  have q := tk.mapped M
  apply q.low_motion (S := zeroLows J K p P Q) (cf.union shield_closed) (half_pos pos) (fun _ e => tk.last e.1)
  · intro j mj
    refine ⟨sep _ mj.1,?_⟩
    obtain ⟨i,mi,b,y⟩ := mj.2
    rw [h.still a (tk.last mj.1) (b.on.trans y)]
    exact not_or.mpr ⟨out _ mj,a.shield_away tk flat mj⟩
  intro T sub _
  have ok (i) (mi : i ∈ T) :=
    q.below (sep _ (sub mi).1) (h.safe_zero a tk flat (sub mi))
  cases s with
  | true => exact Or.inr ok
  | false => exact Or.inl (by simpa [weight] using ok)

theorem OffStage.combine (h : OffStage J K p m s M f I P Q F (δ/2))
    (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (v : LowPartial N (M ∘ f) I P Q (zeroLows J K p P Q)
      (F ∪ zeroShield J K p s I f) (δ/2)) :
    Cleared (M.trans N) f I P Q {y | Signed m y} F δ ∧
      Protects J K p m P Q (M.trans N) f := by
  refine ⟨⟨h.appr.trans v.appr,small_pair h.short v.short,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x mx
    have e : M x = x := h.fixed mx
    rw [Homeomorph.trans_apply,e]
    exact v.fixed (Or.inl mx)
  · intro sub i mi _
    have e : m = .plane := by
      cases m with
      | plane => rfl
      | straight => exact (one_ne_zero (sub (show (1:ℝ) ∈ {y | Signed .straight y} from Or.inr rfl))).elim
    exact (v.lock mi).trans (congrFun (h.plane e) (f i))
  · exact fun i mi => (v.horiz i mi).trans (h.horiz i mi)
  · intro i mi j mj lt e
    obtain ⟨gj,n⟩ := v.remains _ mi _ mj lt e
    have gi : N ((M ∘ f) i) = (M ∘ f) i := v.lock (subset_closure mi)
    change (N ((M ∘ f) j)).1 < (N ((M ∘ f) i)).1 at lt
    change (N ((M ∘ f) i)).2 = (N ((M ∘ f) j)).2 at e
    rw [gj,gi] at lt e
    have ii := tk.first mi
    have jj := tk.last mj
    have mat := a.match_zero h.stop ii jj e
    have yi : ordinate J K p i ≠ 0 := fun y =>
      n ⟨mj,i,mi,h.zero_bond a ii jj (mat.mp y) lt e,y⟩
    have yj := mt mat.mpr yi
    cases m with
    | straight => exact (lt.not_ge (h.line rfl i ⟨mi,yi⟩ j ⟨mj,yj⟩ e)).elim
    | plane =>
      have stop (z : Strip) : M z = z := congrFun (h.plane rfl) z
      have nz : (f i).2.2 ≠ 0 := fun y => yi ((a.side _ ii).mp (by simp [otherSide,y]))
      exact ⟨gi.trans (stop _),gj.trans (stop _),fun y => nz (signed_plane y)⟩
  · exact fun l r inc t0 => v.thin l r inc (h.thin l r inc t0)
  intro i mi j mj b ns
  have plane : m = .plane := by cases m <;> first | rfl | exact (ns (Or.inr rfl)).elim
  have fix (x) (m0 : x ∈ I) (nz : ordinate J K p x ≠ 0) :
      ((M.trans N) : Strip → Strip) =ᶠ[𝓝 (f x)] id := by
    filter_upwards [a.shield_mem m0 nz] with y hy
    have e : M y = y := congrFun (h.plane plane) _
    rw [Homeomorph.trans_apply,e]
    exact v.fixed (Or.inr hy)
  have yi : ordinate J K p i ≠ 0 := fun z => ns (Or.inl z)
  exact ⟨fix i (tk.first mi) yi,fix j (tk.last mj) (b.on.trans_ne yi)⟩

theorem Aligned.clear (a : Aligned J K p s I f) (tk : Pieces f I P Q)
    (pre : ∀ L R, Icc L R ⊆ I → ∀ z, Thin (Chord.image J K p) (Icc L R) z)
    (off : OffOrders J K p m I P Q)
    (flat : FlatErrors J K p P Q) (sep : ∀ j ∈ Q, j ∉ closure P)
    (cf : IsClosed F) (out : LowRoom J K p f P Q F) :
    ClearsSigned J K p m f I P Q F := by
  intro δ pos
  obtain ⟨M,h⟩ := a.preliminary tk.first tk.last pre off cf (half_pos pos) out
  have low (j) (mj : j ∈ zeroLows J K p P Q) : f j ∉ F := by
    obtain ⟨m,i,mi,b,_⟩ := mj
    exact (out i mi j m b).1
  obtain ⟨N,v⟩ := h.zero_motion a tk flat sep cf pos low
  obtain ⟨g,z⟩ := h.combine a tk v
  refine ⟨M.trans N,g,z,?_⟩
  intro e i mi y
  have nz := abs_pos.mp (pos.trans y)
  filter_upwards [a.shield_mem mi nz] with x mx
  have ex : M x = x := congrFun (h.plane e) x
  rw [Homeomorph.trans_apply,ex]
  exact v.fixed (Or.inr mx)

end
end Tame.Level
end

/-! ## Intrexagon.TrimOrders -/
section

/-!
# Terminal comparisons with the zero level omitted

A deleted zero mark may be an additional endpoint of either
piece. It is stationary, and cannot have the same projection as
a retained mark. This includes a deleted center in an open half.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j a b d t A C L R δ : ℝ} {J : Camera} {K : Knot} {m : Mode} {P Q D : Set ℝ}
  {g : ℝ → Strip} {F : Set Strip}

theorem TerminalB.off_orders (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (ab : A ≤ b) (dc : d ≤ C) (cr : C ≤ R)
    (before : Icc A b ⊆ D)
    (after : ∀ i ∈ Ioc b C, ordinate J K p i ≠ 0 → Ioc b i ⊆ D) :
    OffOrders J K p m (Icc A C) (Ioc b C) (Ico A b) := by
  intro line g lower F cf zero out
  subst m
  let P := trimmed J K p (Ioc b C)
  let Q := trimmed J K p (Ico A b)
  have subP : P ⊆ Icc A C := fun _ w => ⟨ab.trans w.1.1.le,w.1.2⟩
  have subQ : Q ⊆ Icc A C := fun _ w => ⟨w.1.1,w.1.2.le.trans (B.lt.le.trans dc)⟩
  have x := r.track v.reg.v
  have sub := Icc_subset_Icc la cr
  have tk : Pieces (Chord.image J K p) (Icc A C) P Q :=
    ⟨isCompact_Icc,x.cont.mono sub,x.inj.mono sub,subP,subQ⟩
  have cut : ClosingEdge g P Q b F := by
    intro i mi
    have z : i ∈ Icc b C :=
      closure_minimal (show P ⊆ Icc b C from fun _ u => Ioc_subset_Icc_self u.1) isClosed_Icc mi
    rcases z.1.eq_or_lt with e|bi
    · exact Or.inr (Or.inl e.symm)
    by_cases y : ordinate J K p i = 0
    · have ii := lower.fixed (show i ∈ Icc A C from ⟨ab.trans bi.le,z.2⟩)
      refine Or.inr (Or.inr ⟨zero _ ((congrArg Prod.snd ii).trans y),?_⟩)
      intro j mj eq
      rw [ii,lower.fixed (subQ mj)] at eq
      exact mj.2 ((congrArg Prod.snd eq.symm).trans y)
    exact Or.inl ⟨⟨bi,z.2⟩,y⟩
  have ok (j) (mj : j ∈ closure Q) : j ∈ D ∧ j ∈ Icc L b := by
    have z : j ∈ Icc A b :=
      closure_minimal (show Q ⊆ Icc A b from fun _ u => Ico_subset_Icc_self u.1) isClosed_Icc mj
    exact ⟨before z,la.trans z.1,z.2⟩
  have on (i) (mi : i ∈ P) : i ∈ D ∧ i ∈ Ioc b R :=
    ⟨after i mi.1 mi.2 ⟨mi.1.1,le_rfl⟩,mi.1.1,mi.1.2.trans cr⟩
  have out' : ∀ i ∈ marked J K p .straight P Q, g i ∉ F := by
    rintro i ⟨⟨mi,j,mj,l,e⟩,sg⟩
    exact (out i mi j mj ⟨r.live _ (sub (subQ mj)),r.live _ (sub (subP mi)),e.symm,l⟩ sg).1
  intro δ pos
  obtain ⟨M,h⟩ := B.signed_motion r v (la.trans ab) (dc.trans cr) ok (fun _ w => w.1.2)
    on cut (fun i mi _ e => after _ mi.1 mi.2 ⟨B.lt.trans_le e.1,e.2⟩) tk lower cf pos out'
    (fun i mi j mj sg a => (out j mj i mi a sg).2)
  exact ⟨M,h,fun _ _ _ _ _ n => (n (Or.inr rfl)).elim,fun e => by cases e⟩

theorem TerminalF.off_orders (B : TerminalF J K p m (Icc A C) a b)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (aa : A ≤ a) (bc : b ≤ C) (cr : C ≤ R) :
    OffOrders J K p m (Icc A C) (Ico A b) (Ioc b C) := by
  intro line g lower F cf zero out
  subst m
  have z := B.back_interval
  have a1 := back_order.antitone aa
  have off := z.off_orders r.back v.back (back_order.antitone cr) (back_order.antitone bc) a1
    (back_order.antitone la)
    (Icc_subset_Icc_right (z.lt.le.trans a1))
    (fun _ m _ _ n => ⟨(back_order.antitone bc).trans n.1.le,n.2.trans m.2⟩)
  apply ClearsSigned.turn (off rfl _ (lower_turn lower) F cf zero (out.turn ?_ ?_))
  · exact fun i h => ⟨back_order.mapsTo_Ico h.1,(back_ordinate J K p i).trans_ne h.2⟩
  · exact fun i h => ⟨back_order.mapsTo_Ioc h.1,(back_ordinate J K p i).trans_ne h.2⟩
  · exact fun _ h => ⟨reverse_ioc h.1,by simpa only [ordinate,reverse_proj] using h.2⟩
  exact fun _ h => ⟨reverse_ico h.1,by simpa only [ordinate,reverse_proj] using h.2⟩

end
end Tame.Level
end

/-! ## Intrexagon.OneSignIntervals -/
section

/-!
# Flat actual lower marks for interval comparisons
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j a b d t A C L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {s : Bool}

theorem OneSide.sign (h : OneSide (signal J K p) A C) :
    ∃ s, UniformSide J K p s (Ico A C) := by
  rcases h with y|y
  · exact ⟨true,by simpa [UniformSide,orients,level_zero] using y⟩
  exact ⟨false,by simpa [UniformSide,orients,level_zero] using y⟩

theorem OrderedSides.sign (r : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (ne : ε ≠ 0) :
    ∃ s, ε = weight s ∧ UniformSide J K p s (Icc L R) := by
  rcases sig with ⟨z,_⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact (ne z).elim
  · exact ⟨true,rfl,fun _ mi a => h ((r.share _ mi).2 (by simpa [level_zero,orients] using a))⟩
  exact ⟨false,rfl,fun _ mi a => h ((r.share _ mi).1 (by simpa [level_zero,orients] using a))⟩

theorem UniformSide.turn (h : UniformSide J K p s (Icc A C)) :
    UniformSide J K.back (-p) s (Icc (backwards C) (backwards A)) := by
  intro i mi z
  apply h _ (reverse_icc mi)
  rw [level_zero] at z ⊢
  cases s with
  | true => simpa [back_twice,orients] using back_minus z
  | false =>
    have v := back_plus ((minus_neg _ _).mp z)
    apply (minus_neg _ _).mpr
    simpa only [back_twice,neg_neg] using v

theorem unturn_flat (h : Flat (level J K.back (-p) 0) (backwards i)) :
    Flat (level J K p 0) i := by
  rw [level_zero] at h ⊢
  simpa only [back_twice,neg_neg,back_back] using h.back

theorem TerminalB.flat_interval (B : TerminalB J K p m (Icc A C) b d)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (ab : A ≤ b) (dc : d ≤ C) (cr : C ≤ R)
    (one : UniformSide J K p s (Icc A C)) :
    FlatErrors J K p (Ioc b C) (Ico A b) := by
  intro j mj i mi pair y
  exact B.flat_offender r v (la.trans mj.1) mj.2 mi.1 (dc.trans cr)
    ⟨mj.1,(mj.2.trans mi.1).le.trans mi.2⟩ ⟨ab.trans mi.1.le,mi.2⟩
    (fun _ m => one _ ⟨mj.1.trans m.1,m.2.le.trans (max_le mi.2 dc)⟩) pair y

theorem TerminalF.flat_interval (B : TerminalF J K p m (Icc A C) a b)
    (r : Target J K p L t R) (v : Survey J K p t m)
    (la : L ≤ A) (aa : A ≤ a) (bc : b ≤ C) (cr : C ≤ R)
    (one : UniformSide J K p s (Icc A C)) :
    FlatErrors J K p (Ico A b) (Ioc b C) := by
  have g := B.back_interval.flat_interval r.back v.back (back_order.antitone cr)
    (back_order.antitone bc) (back_order.antitone aa) (back_order.antitone la) one.turn
  intro j mj i mi pair y
  exact unturn_flat (g _ (back_order.mapsTo_Ioc mj) _
    (back_order.mapsTo_Ico mi) pair.back ((back_ordinate _ _ _ _).trans y))

end
end Tame.Level
end

/-! ## Intrexagon.AdjustedHalf -/
section

/-!
# The one-sign and shifted guard motions

An open-half guard may stop strictly before the center. At the
center the mate condition replaces terminality. For the adjusted
half, the off-level motion is performed on the original projection.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p i j a b d t L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {P Q : Set ℝ} {s : Bool} {f : ℝ → Strip}

theorem Parted.left_single (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t m) (sp : Split J K p)
    (lb : L < b) (bd : d ∈ Ioo b t)
    (z : FlatLower J K p L t) (o : OneSide (signal J K p) L t)
    (B : TerminalB J K p m (Ico L t) b d) :
    ClearsSigned J K p m f (Icc L t) (Ioc b t) (Ico L b) abovePlane := by
  have bt := bd.1.trans bd.2
  obtain ⟨s,one⟩ := o.sign
  have y := chosen_zero v.reg.v
  have live (i) (mi : i ∈ Icc L t) := r.live i (Icc_subset_Icc_right r.tr.le mi)
  have align : Aligned J K p s (Icc L t) f := by
    apply Aligned.plain u.left live
    intro i mi
    rcases mi.2.lt_or_eq with it|rfl
    · exact uniform_ordinate (one _ ⟨mi.1,it⟩) (live _ mi)
    rw [y,mul_zero]
  have tk := r.track v.reg.v
  have pieces : Pieces f (Icc L t) (Ioc b t) (Ico L b) :=
    Pieces.lower ⟨isCompact_Icc,tk.cont.mono tk.left,tk.inj.mono tk.left,
      fun _ m => ⟨lb.le.trans m.1.le,m.2⟩,fun _ m => ⟨m.1,(m.2.trans bt).le⟩⟩ u.left
  have off := B.off_orders r v le_rfl lb.le bd.2.le r.tr.le
    (fun _ m => ⟨m.1,m.2.trans_lt bt⟩) (by
      intro i mi n x mx
      have it := mi.2.lt_of_ne (by rintro rfl; exact n y)
      exact ⟨(lb.trans mx.1).le,mx.2.trans_lt it⟩)
  have flat : FlatErrors J K p (Ioc b t) (Ico L b) := by
    intro j mj i mi g h
    have jt : j ∈ Ico L t := ⟨mj.1,mj.2.trans bt⟩
    rcases mi.2.lt_or_eq with it|rfl
    · exact B.flat_offender r v mj.1 mj.2 mi.1 (bd.2.trans r.tr).le
        jt ⟨(lb.trans mi.1).le,it⟩ (fun _ m => one _ ⟨mj.1.trans m.1,
          m.2.trans (max_lt it bd.2)⟩) g h
    rw [level_zero]
    exact z _ jt g
  apply align.clear pieces
    (fun _ _ sub x => (sp.thin r.short r.live x).mono (sub.trans tk.left))
    off flat (fun _ mj a => mj.2.not_ge
      (closure_minimal Ioc_subset_Icc_self isClosed_Icc a).1) above_closed
  intro i mi j mj _
  refine ⟨(u.split.below _ ⟨mj.1,mj.2.trans bt⟩).not_ge,fun n => ?_⟩
  exact (u.split.below _ ⟨(lb.trans mi.1).le,mi.2.lt_of_ne
    (by rintro rfl; exact n y)⟩).not_ge

theorem Parted.right_one (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (ne : ε ≠ 0) (subP : P ⊆ Icc t R) (subQ : Q ⊆ Icc t R)
    (off : OffOrders J K p m (Icc t R) P Q)
    (z : ∀ s, UniformSide J K p s (Icc t R) → FlatErrors J K p P Q)
    (sep : ∀ j ∈ Q, j ∉ closure P)
    (free : ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → t < j) :
    ClearsSigned J K p m f (Icc t R) P Q belowPlane := by
  obtain ⟨s,e,o⟩ := r.sign u.sign ne
  have align := u.aligned_right r v.reg.v e
  have tk := r.shift_track v.reg.v u.sign
  have pieces : Pieces f (Icc t R) P Q :=
    Pieces.lower ⟨isCompact_Icc,tk.cont.mono tk.right,tk.inj.mono tk.right,subP,subQ⟩ u.right
  apply align.clear pieces
    (fun _ _ sub x => (sp.thin r.short r.live x).mono (sub.trans tk.right)) off
    (z s (fun _ m => o _ (tk.right m))) sep below_closed
  intro i mi j mj b0
  refine ⟨(u.split.above _ ⟨free i mi j mj b0,(subQ mj).2⟩).not_ge,fun y => ?_⟩
  have t0 := chosen_zero v.reg.v
  exact (u.split.above _ ⟨(subP mi).1.lt_of_ne (by rintro rfl; exact y t0),(subP mi).2⟩).not_ge

theorem Parted.forward_all (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (ab : a ∈ Ico t b) (br : b < R) (g : TerminalF J K p m (Icc t R) a b) :
    ClearsSigned J K p m f (Icc t R) (Ico t b) (Ioc b R) belowPlane := by
  by_cases z : ε = 0
  · exact u.right_forward r.toTarget v z ab br g
  have tb := ab.1.trans_lt ab.2
  apply u.right_one (P := Ico t b) (Q := Ioc b R) r v sp z
    (fun _ m => ⟨m.1,(m.2.trans br).le⟩)
    (fun _ m => ⟨(tb.trans m.1).le,m.2⟩)
    (g.off_orders r.toTarget v r.lt.le ab.1 br.le le_rfl)
    (fun _ one => g.flat_interval r.toTarget v r.lt.le ab.1 br.le le_rfl one)
    (fun _ mj a => mj.1.not_ge (closure_minimal Ico_subset_Icc_self isClosed_Icc a).2)
    (fun _ _ _ mj _ => tb.trans mj.1)

theorem Parted.backward_all (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (tb : t < b) (bd : d ∈ Ioc b R)
    (n : NoHigher J K.back (-p) (backwards R) (backwards t))
    (g : TerminalB J K p m (Icc t R) b d) :
    ClearsSigned J K p m f (Icc t R) (Ioc b R) (Ico t b) belowPlane := by
  by_cases z : ε = 0
  · exact u.right_backward r.toTarget v z tb bd n g
  have br := bd.1.trans_le bd.2
  apply u.right_one (P := Ioc b R) (Q := Ico t b) r v sp z
    (fun _ m => ⟨(tb.trans m.1).le,m.2⟩)
    (fun _ m => ⟨m.1,(m.2.trans br).le⟩)
    (g.off_orders r.toTarget v r.lt.le tb.le bd.2 le_rfl
      (Icc_subset_Icc_right br.le) (fun _ m _ _ e => ⟨(tb.trans e.1).le,e.2.trans m.2⟩))
    (fun _ one => g.flat_interval r.toTarget v r.lt.le tb.le bd.2 le_rfl one)
    (fun _ mj a => mj.2.not_ge (closure_minimal Ioc_subset_Icc_self isClosed_Icc a).1)
  intro i mi j mj pair
  exact mj.1.lt_of_ne (by
    rintro rfl
    exact n _ ⟨sub_le_sub_left mi.2 _,sub_lt_sub_left (tb.trans mi.1) _⟩ pair.back)

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryHalf -/
section

/-!
# Ordinary plane cuts on the separated halves
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p t b L R ε : ℝ} {J : Camera} {K : Knot} {f : ℝ → Strip}

theorem Parted.left_ordinary (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (v : Survey J K p t .plane)
    (o : OrdinaryCut J K p L b t) :
    ClearsSigned J K p .plane f (Icc L t) (Ico L b) (Ioc b t) abovePlane :=
  o.motion r v le_rfl r.tr.le u.left above_closed fun _ mi _ _ _ =>
    (u.split.below _ ⟨mi.1,mi.2.trans o.bc⟩).not_ge

theorem Parted.right_ordinary (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p .plane L t R) (v : Survey J K p t .plane)
    (sp : Split J K p) (o : OrdinaryCut J K p t b R) :
    ClearsSigned J K p .plane f (Icc t R) (Ico t b) (Ioc b R) belowPlane := by
  by_cases z : ε = 0
  · have q := u.unshifted z
    apply o.motion r.toTarget v r.lt.le le_rfl q below_closed
    intro i mi j mj pair
    have ii : i ∈ Icc t R := ⟨mi.1,(mi.2.trans o.bc).le⟩
    have jj : j ∈ Ioc t R := ⟨o.ab.trans mj.1,mj.2⟩
    have lt := (q.before (Ioc_subset_Icc_self jj) ii pair.same).mpr pair.lt
    exact ((u.split.above _ jj).trans lt).not_ge
  exact u.right_one r v sp z (fun _ m => ⟨m.1,(m.2.trans o.bc).le⟩)
    (fun _ m => ⟨(o.ab.trans m.1).le,m.2⟩) (fun e => by cases e)
    (fun _ y => o.flat_errors (r.walk r.lt.le le_rfl) y)
    (fun _ mj a => mj.1.not_ge (closure_minimal Ico_subset_Icc_self isClosed_Icc a).2)
    (fun _ _ _ mj _ => o.ab.trans mj.1)

end
end Tame.Level
end

/-! ## Intrexagon.CutSource -/
section

/-!
# Certificates after the signed step

Keep the source of the cut for the ordinary geometry, as well as
the exact order the motion is intended to produce. A terminal
backward guard may omit the center only when it lies at level zero.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

inductive CutSource (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (A b C : ℝ) : Set ℝ → Set ℝ → Prop
  | forward {a} : a ∈ Ico A b → TerminalF J K p m (Icc A C) a b →
      CutSource J K p m A b C (Ico A b) (Ioc b C)
  | backward {d D} : d ∈ Ioc b C → TerminalB J K p m D b d →
      Ico A C ⊆ D → (C ∈ D ∨ ordinate J K p C = 0) →
      CutSource J K p m A b C (Ioc b C) (Ico A b)
  | ordinary : m = .plane → OrdinaryCut J K p A b C →
      CutSource J K p m A b C (Ico A b) (Ioc b C)

def EndRoom (f : ℝ → Strip) (P Q : Set ℝ) (b : ℝ) (F : Set Strip) :=
  (∀ i ∈ P, f i ∈ F → (f i).2 = (f b).2 → (f i).1 ≤ (f b).1) ∧
  (∀ j ∈ Q, f j ∈ F → (f j).2 = (f b).2 → (f b).1 ≤ (f j).1)

structure SignedCut (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (A b C : ℝ) (P Q : Set ℝ) (f : ℝ → Strip) (F : Set Strip) : Prop where
  source : CutSource J K p m A b C P Q
  room : EndRoom f P Q b F
  motion : ClearsSigned J K p m f (Icc A C) P Q F

variable {p t b d i j A C L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {P Q D : Set ℝ}
  {f : ℝ → Strip}

theorem CutSource.order (h : CutSource J K p m A b C P Q) :
    (P = Ico A b ∧ Q = Ioc b C) ∨ (P = Ioc b C ∧ Q = Ico A b) := by
  cases h <;> simp

theorem CutSource.weak (h : CutSource J K p m A b C P Q)
    (r : Target J K p L t R) (v : Survey J K p t m) (la : L ≤ A) (cr : C ≤ R)
    (mi : i ∈ P) (mj : j ∈ Q) (g : Bond J K p j i) (ns : ¬ Signed m (ordinate J K p i)) :
    ¬ OrdinaryFull J K p j i := by
  cases h with
  | forward ma z =>
    exact (z.deficient r v ⟨mi.1,(mi.2.trans mj.1).le.trans mj.2⟩
      ⟨mi.1.trans (mi.2.trans mj.1).le,mj.2⟩ (la.trans ma.1) (la.trans mi.1)
      mi.2 mj.1 (mj.2.trans cr)).weak g
  | @backward d D md z sub last =>
    have ai := mj.1.trans (mj.2.trans mi.1).le
    have inc : i ∈ D := by
      rcases mi.2.lt_or_eq with l|rfl
      · exact sub ⟨ai,l⟩
      exact last.resolve_right (fun y => ns (Or.inl y))
    exact (z.deficient r v (sub ⟨mj.1,(mj.2.trans mi.1).trans_le mi.2⟩) inc
      (la.trans mj.1) mj.2 mi.1 (mi.2.trans cr) (md.2.trans cr)).weak g
  | ordinary e z =>
    subst m
    exact z.weak (Ico_subset_Icc_self mi) (Ioc_subset_Icc_self mj) g
      (fun y => ns (Or.inl y))

theorem Parted.room_left (u : Parted J K p L t R ε f) (hb : b ∈ Ioo L t) :
    EndRoom f (Ico L b) (Ioc b t) b abovePlane := by
  refine ⟨fun i mi e _ => ((u.split.below i ⟨mi.1,mi.2.trans hb.2⟩).not_ge e).elim,?_⟩
  exact fun _ _ e _ => (u.split.below b ⟨hb.1.le,hb.2⟩).le.trans e

theorem Parted.room_right (u : Parted J K p L t R ε f) (hb : b ∈ Ioo t R) :
    EndRoom f (Ico t b) (Ioc b R) b belowPlane := by
  refine ⟨fun _ _ e _ => le_trans e (u.split.above b ⟨hb.1,hb.2.le⟩).le,?_⟩
  exact fun i mi e _ => ((u.split.above i ⟨hb.1.trans mi.1,mi.2⟩).not_ge e).elim

theorem Parted.reverse_left (u : Parted J K p L t R ε f) (hb : b ∈ Ioo L t)
    (n : (f b).2 ≠ (f t).2) : EndRoom f (Ioc b t) (Ico L b) b abovePlane := by
  refine ⟨?_,fun i mi e _ => ((u.split.below i ⟨mi.1,mi.2.trans hb.2⟩).not_ge e).elim⟩
  intro i mi e eq
  rcases mi.2.lt_or_eq with it|rfl
  · exact ((u.split.below i ⟨(hb.1.trans mi.1).le,it⟩).not_ge e).elim
  exact (n eq.symm).elim

theorem Parted.reverse_right (u : Parted J K p L t R ε f) (hb : b ∈ Ioo t R)
    (n : (f b).2 ≠ (f t).2) : EndRoom f (Ioc b R) (Ico t b) b belowPlane := by
  refine ⟨fun i mi e _ => ((u.split.above i ⟨hb.1.trans mi.1,mi.2⟩).not_ge e).elim,?_⟩
  intro i mi e eq
  rcases mi.1.lt_or_eq with it|rfl
  · exact ((u.split.above i ⟨it,(mi.2.trans hb.2).le⟩).not_ge e).elim
  exact (n eq.symm).elim

end
end Tame.Level
end

/-! ## Intrexagon.SignedGuards -/
section

/-!
# Completion of the signed part of all single guard cases

In the exceptional open half a cut on the center fiber would
force both marks of its active pair to be flat. Thus no offending
endpoint of a half is locked by the half-space support requirement.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

variable {p t a b d L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {P Q : Set ℝ} {f : ℝ → Strip}

theorem Parted.below_center (u : Parted J K p L t R ε f)
    (r : Target J K p L t R) (hb : b ∈ Ioo L t) (e : (f b).2 = (f t).2) :
    Bond J K p b t := by
  have mi : b ∈ Ico L t := ⟨hb.1.le,hb.2⟩
  have it : t ∈ Icc L t := ⟨r.lt.le,le_rfl⟩
  have g : (f b).1 < (f t).1 := (u.split.below b mi).trans_eq u.split.zero.symm
  exact Bond.of_lower u.left it (Ico_subset_Icc_self mi) (r.live _ ⟨r.lt.le,r.tr.le⟩)
    (r.live _ ⟨hb.1.le,(hb.2.trans r.tr).le⟩) g e.symm

theorem Parted.above_center (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (hb : b ∈ Ioo t R) (e : (f b).2 = (f t).2) :
    Bond J K p t b := by
  have mi : b ∈ Ioc t R := ⟨hb.1,hb.2.le⟩
  have it : t ∈ Icc t R := ⟨le_rfl,r.tr.le⟩
  have g : (f t).1 < (f b).1 := u.split.zero.trans_lt (u.split.above b mi)
  have lt := (u.right.before it (Ioc_subset_Icc_self mi)
    (by rw [← u.right.fixed it,← u.right.fixed (Ioc_subset_Icc_self mi)]; exact e.symm)).mp g
  have mb : b ∈ Icc L R := ⟨(r.lt.trans hb.1).le,hb.2.le⟩
  exact ⟨r.live _ ⟨r.lt.le,r.tr.le⟩,r.live _ mb,(u.refines r mb e).symm,lt⟩

theorem FlatLower.no_cut (h : FlatLower J K p L t) (v : Chosen J K p t)
    (hb : b ∈ Ioo L t) (hd : d ∈ Ioo b t) (B : StraddleB J K p m b d)
    (g : Bond J K p b t) : False := by
  have e := B.bond
  have low : Bond J K p d t := ⟨e.low,g.high,e.same.trans g.same,e.lt.trans g.lt⟩
  have f := h b ⟨hb.1.le,hb.2⟩ g
  have l := h d ⟨(hb.1.trans hd.1).le,hd.2⟩ low
  have a := B.act (g.on.trans (chosen_zero v)) (Or.inl rfl)
  rw [level_zero] at a
  rcases a with ⟨_,z⟩|⟨_,z⟩
  · exact z.elim (flat_iff.mp l).1 (flat_iff.mp f).2
  exact z.elim (flat_iff.mp l.neg).1 (flat_iff.mp f.neg).2

theorem LeftGuard.signed (h : LeftGuard J K p m L b t)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (u : Parted J K p L t R ε f) (hb : b ∈ Ioo L t) :
    ∃ P Q, SignedCut J K p m L b t P Q f abovePlane := by
  cases h with
  | lower ma g =>
    exact ⟨_,_,.forward ma g,u.room_left hb,u.left_forward r.toTarget v ma hb.2 g⟩
  | upper n md g =>
    have no := fun e => n b ⟨hb.1.le,hb.2⟩ (u.below_center r.toTarget hb e)
    exact ⟨_,_,.backward md g Ico_subset_Icc_self (Or.inl (right_mem_Icc.mpr r.lt.le)),
      u.reverse_left hb no,u.left_backward r.toTarget v hb.1 md n g⟩
  | single z o md g =>
    have no := fun e => z.no_cut v.reg.v hb md g.active (u.below_center r.toTarget hb e)
    exact ⟨_,_,.backward ⟨md.1,md.2.le⟩ g (Subset.refl _) (Or.inr (chosen_zero v.reg.v)),
      u.reverse_left hb no,u.left_single r.toTarget v sp hb.1 md z o g⟩
  | ordinary e o =>
    subst m
    exact ⟨_,_,.ordinary rfl o,u.room_left hb,u.left_ordinary r.toTarget v o⟩

theorem RightGuard.signed (h : RightGuard J K p m t b R)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m) (sp : Split J K p)
    (u : Parted J K p L t R ε f) (hb : b ∈ Ioo t R) :
    ∃ P Q, SignedCut J K p m t b R P Q f belowPlane := by
  cases h with
  | lower n md g =>
    have no : (f b).2 ≠ (f t).2 := fun e =>
      n _ ⟨sub_le_sub_left hb.2.le _,sub_lt_sub_left hb.1 _⟩ (u.above_center r hb e).back
    exact ⟨_,_,.backward md g Ico_subset_Icc_self (Or.inl (right_mem_Icc.mpr r.tr.le)),
      u.reverse_right hb no,u.backward_all r v sp hb.1 md n g⟩
  | upper ma g =>
    exact ⟨_,_,.forward ma g,u.room_right hb,u.forward_all r v sp ma hb.2 g⟩
  | ordinary e o =>
    subst m
    exact ⟨_,_,.ordinary rfl o,u.room_right hb,u.right_ordinary r v sp o⟩

end
end Tame.Level
end

/-! ## Intrexagon.EndpointRoom -/
section

/-!
# Room for a final repair at a single cut

Within a half the prescribed fixed set contains at most the
center of the original arc. An admissible comparison with that
point remains admissible for a sufficiently small motion.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

def SplitAt (A b C : ℝ) (P Q : Set ℝ) :=
  (P = Ico A b ∧ Q = Ioc b C) ∨ (P = Ioc b C ∧ Q = Ico A b)

def SafeSlab (F : Set Strip) :=
  ∀ x y : Strip, x ∉ F → y ∉ F → ∀ z : Strip, x.1 ≤ z.1 → z.1 ≤ y.1 → z ∉ F

theorem above_safe : SafeSlab abovePlane :=
  fun _ _ _ n _ _ l m => n (le_trans m l)

theorem below_safe : SafeSlab belowPlane :=
  fun _ _ n _ _ l _ m => n (le_trans l m)

structure HalfFrame (f : ℝ → Strip) (A b C e : ℝ) (P Q : Set ℝ) (F : Set Strip) : Prop where
  cut : b ∈ Ioo A C
  div : SplitAt A b C P Q
  tk : Pieces f (Icc A C) P Q
  thin : ∀ v, Thin f (Icc A C) v
  closed : IsClosed F
  slab : SafeSlab F
  avoid : f b ∉ F
  locked : ∀ i ∈ Icc A C, f i ∈ F → i = e
  room : EndRoom f P Q b F

variable {A b C e i j η : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem locked_image (fix : EqOn M id F) (mi : M (f i) ∈ F) :
    M (f i) = f i ∧ f i ∈ F := by
  have z : M (M (f i)) = M (f i) := fix mi
  have v := M.injective z
  exact ⟨v,v ▸ mi⟩

theorem HalfFrame.near (h : HalfFrame f A b C e P Q F) :
    ∀ᶠ x in 𝓝 (f b), (e ∈ P → f e ∈ F → (f e).2 = x.2 → (f e).1 ≤ x.1) ∧
      (e ∈ Q → f e ∈ F → (f e).2 = x.2 → x.1 ≤ (f e).1) := by
  by_cases eq : (f e).2 = (f b).2
  · by_cases g : f e ∈ F
    · have ne : (f e).1 ≠ (f b).1 := fun z => h.avoid ((Prod.ext z eq : f e = f b) ▸ g)
      rcases ne.lt_or_gt with lt|lt
      · filter_upwards [(continuous_fst.tendsto (f b)).eventually (lt_mem_nhds lt)] with x hx
        exact ⟨fun _ _ _ => le_of_lt hx,fun m => (lt.not_ge (h.room.2 e m g eq)).elim⟩
      filter_upwards [(continuous_fst.tendsto (f b)).eventually (gt_mem_nhds lt)] with x hx
      exact ⟨fun m => (lt.not_ge (h.room.1 e m g eq)).elim,fun _ _ _ => le_of_lt hx⟩
    exact Eventually.of_forall fun _ => ⟨fun _ m => (g m).elim,fun _ m => (g m).elim⟩
  filter_upwards [(continuous_snd.tendsto (f b)).eventually_ne (Ne.symm eq)] with x n
  exact ⟨fun _ _ y => (n y.symm).elim,fun _ _ y => (n y.symm).elim⟩

theorem HalfFrame.stable (h : HalfFrame f A b C e P Q F) :
    ∃ η > 0, ∀ M : Strip ≃ₜ Strip, Stack.Small M η → EqOn M id F →
      (∀ v, Thin (M ∘ f) (Icc A C) v) → HalfFrame (M ∘ f) A b C e P Q F := by
  obtain ⟨η,pos,g⟩ := Metric.mem_nhds_iff.mp h.near
  refine ⟨η,pos,?_⟩
  intro M small fix thin
  have w := g (show M (f b) ∈ ball (f b) η from small _)
  refine ⟨h.cut,h.div,h.tk.mapped M,thin,h.closed,h.slab,fun z => h.avoid (locked_image fix z).2,
    fun _ m z => h.locked _ m (locked_image fix z).2,?_,?_⟩
  · intro i mi t
    obtain ⟨eq,u⟩ := locked_image fix t
    obtain rfl := h.locked i (h.tk.first mi) u
    simp only [Function.comp_apply,eq]
    exact w.1 mi u
  intro i mi t
  obtain ⟨eq,u⟩ := locked_image fix t
  obtain rfl := h.locked i (h.tk.last mi) u
  simp only [Function.comp_apply,eq]
  exact w.2 mi u

variable {J : Camera} {K : Knot} {m : Mode} {L t R p ε : ℝ}

theorem SplitAt.pieces {k : ℝ → Strip} (h : SplitAt A b C P Q) (hb : b ∈ Ioo A C)
    (cont : ContinuousOn k (Icc A C)) (inj : InjOn k (Icc A C)) : Pieces k (Icc A C) P Q := by
  have u : Ico A b ⊆ Icc A C := fun _ a => ⟨a.1,(a.2.trans hb.2).le⟩
  have w : Ioc b C ⊆ Icc A C := fun _ a => ⟨(hb.1.trans a.1).le,a.2⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨isCompact_Icc,cont,inj,u,w⟩
  exact ⟨isCompact_Icc,cont,inj,w,u⟩

theorem SignedCut.left_frame (h : SignedCut J K p m L b t P Q f abovePlane)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m)
    (u : Parted J K p L t R ε f) (s : Split J K p) (hb : b ∈ Ioo L t) :
    HalfFrame f L b t t P Q abovePlane := by
  have cut : SplitAt L b t P Q := h.source.order
  have a := r.track v.reg.v
  have d : Icc L t ⊆ Icc L R := Icc_subset_Icc_right r.tr.le
  refine ⟨hb,cut,(cut.pieces hb (a.cont.mono d) (a.inj.mono d)).lower u.left,?_,
    above_closed,above_safe,(u.split.below b ⟨hb.1.le,hb.2⟩).not_ge,?_,h.room⟩
  · exact fun z => thin_on (fun _ m => (u.left.fixed m).symm) ((s.thin r.short r.live z).mono d)
  intro i mi l
  exact mi.2.eq_or_lt.resolve_right fun it => (u.split.below i ⟨mi.1,it⟩).not_ge l

theorem Parted.thin_right (u : Parted J K p L t R ε f)
    (r : OrderedSides J K p m L t R) (s : Split J K p) (z : Z) : Thin f (Icc t R) z := by
  have d : Icc t R ⊆ Icc L R := Icc_subset_Icc_left r.lt.le
  have same : ∀ {i j}, i ∈ Icc t R → j ∈ Icc t R → (f i).2 = (f j).2 →
      proj J K p i = proj J K p j := fun mi mj e =>
    r.refines u.sign (d mi) (d mj) ((u.right.fixed mi).symm.trans (e.trans (u.right.fixed mj)))
  intro i mi j mj lt x y
  obtain ⟨w,mw,n⟩ := s.thin r.short r.live (proj J K p i) _ (d mi) _ (d mj)
    lt rfl (same mj mi (y.trans x.symm))
  exact ⟨w,mw,fun e => n (same (Icc_subset_Icc mi.1 mj.2 (Ioo_subset_Icc_self mw))
    mi (e.trans x.symm))⟩

theorem SignedCut.right_frame (h : SignedCut J K p m t b R P Q f belowPlane)
    (r : OrderedSides J K p m L t R) (v : Survey J K p t m)
    (u : Parted J K p L t R ε f) (s : Split J K p) (hb : b ∈ Ioo t R) :
    HalfFrame f t b R t P Q belowPlane := by
  have cut : SplitAt t b R P Q := h.source.order
  have a := r.shift_track v.reg.v u.sign
  have d : Icc t R ⊆ Icc L R := Icc_subset_Icc_left r.lt.le
  refine ⟨hb,cut,(cut.pieces hb (a.cont.mono d) (a.inj.mono d)).lower u.right,
    u.thin_right r s,below_closed,below_safe,(u.split.above b ⟨hb.1,hb.2.le⟩).not_ge,?_,h.room⟩
  intro i mi l
  exact (mi.1.eq_or_lt.resolve_right fun it => (u.split.above i ⟨it,mi.2⟩).not_ge l).symm

end
end Tame.Level
end

/-! ## Intrexagon.TipFinish -/
section

/-!
# Passing from open cuts to closed cuts

The last modification can be made after the ordinary projection
coincidences have been dealt with. In line mode that stage is empty.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def OpenMotion (f : ℝ → Strip) (A C : ℝ) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
    WholeBefore (M ∘ f) P Q ∧ (∀ v, Thin (M ∘ f) (Icc A C) v)

def ClosedMotion (f : ℝ → Strip) (A b C : ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
    EitherOrder (M ∘ f) (Icc A b) (Icc b C)

/-- Retain the direction selected by the open comparison when the
cut point is added to both intervals. -/
def OrderedMotion (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
    WholeBefore (M ∘ f) P Q

def TipRepair : Prop :=
  ∀ {f A b C e P Q F}, HalfFrame f A b C e P Q F → WholeBefore f P Q →
    OrderedMotion f (insert b P) (insert b Q) F

variable {A b C e p L t R ε : ℝ} {P Q : Set ℝ} {f : ℝ → Strip}
  {F : Set Strip} {J : Camera} {K : Knot}

theorem fixed_trans {M N : Strip ≃ₜ Strip} (g : EqOn M id F) (h : EqOn N id F) :
    EqOn (M.trans N) id F := by
  intro x a
  change N (M x) = x
  rw [g a]
  exact h a

theorem HalfFrame.finish_ordered (h : HalfFrame f A b C e P Q F) (tip : TipRepair)
    (w : OpenMotion f A C P Q F) : OrderedMotion f (insert b P) (insert b Q) F := by
  obtain ⟨η,ηp,z⟩ := h.stable
  intro δ d
  obtain ⟨M,a,s,fix,m,t⟩ := w _ (lt_min (half_pos d) ηp)
  have h' := z M (fun x => (s x).trans_le (min_le_right _ _)) fix t
  obtain ⟨N,a',s',fix',c⟩ := tip h' m _ (half_pos d)
  exact ⟨M.trans N,a.trans a',small_pair (fun x => (s x).trans_le (min_le_left _ _)) s',
    fixed_trans fix fix',c⟩

theorem HalfFrame.finish (h : HalfFrame f A b C e P Q F) (tip : TipRepair)
    (w : OpenMotion f A C P Q F) : ClosedMotion f A b C F := by
  intro δ d
  obtain ⟨M,a,s,fix,o⟩ := h.finish_ordered tip w δ d
  refine ⟨M,a,s,fix,?_⟩
  rcases h.div with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [insert_right_Ico h.cut.1.le,insert_left_Ioc h.cut.2.le] at o
  · exact Or.inl o
  exact Or.inr o

theorem ClosedMotion.left (h : ClosedMotion f L b t abovePlane) : MoveLeft f L b t := by
  intro δ d
  obtain ⟨M,a,s,g,z⟩ := h δ d
  exact ⟨M,a,s,fun _ e => g e,z⟩

theorem ClosedMotion.right (h : ClosedMotion f t b R belowPlane) : MoveRight f t b R := by
  intro δ d
  obtain ⟨M,a,s,g,z⟩ := h δ d
  exact ⟨M,a,s,fun _ e => g e,z⟩

theorem SignedCut.line (h : SignedCut J K p .straight A b C P Q f F)
    (fr : HalfFrame f A b C e P Q F) : OpenMotion f A C P Q F := by
  intro δ d
  obtain ⟨M,a,s,g,z,y⟩ := h.motion.line d
  exact ⟨M,a,s,g,z,y _ _ Subset.rfl fr.thin⟩

theorem TipRepair.straight (tip : TipRepair) (v : Survey J K p t .straight) (sp : Split J K p) :
    GuardMotions J K p t .straight := by
  constructor
  · intro L R ε f b r u _ hb g
    obtain ⟨P,Q,h⟩ := g.signed r v sp u hb
    have frame := h.left_frame r v u sp hb
    exact (frame.finish tip (h.line frame)).left
  intro L R ε f b r u _ hb g
  obtain ⟨P,Q,h⟩ := g.signed r v sp u hb
  have frame := h.right_frame r v u sp hb
  exact (frame.finish tip (h.line frame)).right

end
end Tame.Level
end

/-! ## Intrexagon.HalfRead -/
section

/-!
# Original projection germs at nonzero contacts of a separated half
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def SameView (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (D : Set ℝ) (i : ℝ) :=
  ∀ᶠ x in 𝓝[D] i, (f x).2 = proj J K p x

structure HalfRead (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (D : Set ℝ) : Prop where
  real : ∀ i ∈ D, ordinate J K p i ≠ 0 → SameView J K p f D i
  see : ∀ i ∈ D, ∀ j ∈ D, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
    (f i).2.2 ≠ 0 → Bond J K p j i ∧ ordinate J K p i ≠ 0

variable {e p L t R ε i j : ℝ} {D : Set ℝ} {f : ℝ → Strip} {J : Camera} {K : Knot} {m : Mode}

theorem SameView.here (h : SameView J K p f D i) (mi : i ∈ D) :
    (f i).2 = proj J K p i := h.self_of_nhdsWithin mi

theorem SameView.map {M : Strip ≃ₜ Strip} (h : SameView J K p f D i)
    (c : ContinuousWithinAt f D i) (g : (M : Strip → Strip) =ᶠ[𝓝 (f i)] id) :
    SameView J K p (M ∘ f) D i := by
  filter_upwards [h,c.eventually g] with x eq v
  exact (congrArg Prod.snd v).trans eq

theorem Parted.read_left (u : Parted J K p L t R ε f) (r : Target J K p L t R) :
    HalfRead J K p f (Icc L t) := by
  have d : Icc L t ⊆ Icc L R := Icc_subset_Icc_right r.tr.le
  constructor
  · exact fun _ _ _ => eventually_mem_nhdsWithin.mono fun _ x => u.left.fixed x
  intro i mi j mj lt e ne
  exact ⟨Bond.of_lower u.left mi mj (r.live _ (d mi)) (r.live _ (d mj)) lt e,
    (congrArg Prod.snd (u.left.fixed mi)).symm.trans_ne ne⟩

theorem OrderedSides.unshift_contact (r : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (mi : i ∈ Icc t R) (mj : j ∈ Icc t R)
    (w : Bond J K p j i) (y : shiftedY J K p t R ε i = shiftedY J K p t R ε j)
    (ne : shiftedY J K p t R ε i ≠ 0) : ordinate J K p i ≠ 0 := by
  intro zero
  have jz := w.on.trans zero
  have ht : i ∈ zeroTail J K p t := ⟨mi.1,(at_ordinate_zero w.high).mp zero⟩
  have lt : j ∈ zeroTail J K p t := ⟨mj.1,(at_ordinate_zero w.low).mp jz⟩
  have d : ε * offset J K p t R i ≠ 0 := fun e => ne (by rw [shiftedY,e,zero,sub_zero])
  have pos := lt_of_le_of_ne (offset_nonneg J K p t R i)
    (fun e => d (by rw [← e,mul_zero]))
  have l := r.strict_offset v lt ht (congrArg Prod.fst w.same) w.lt pos
  rw [shiftedY,shiftedY,w.on,sub_right_inj] at y
  exact l.ne (mul_left_cancel₀ (fun e => d (by rw [e,zero_mul])) y)

theorem Parted.read_right (u : Parted J K p L t R ε f) (r : OrderedSides J K p m L t R)
    (v : Chosen J K p t) : HalfRead J K p f (Icc t R) := by
  have d : Icc t R ⊆ Icc L R := Icc_subset_Icc_left r.lt.le
  constructor
  · intro i mi ne
    have a := r.shift_near (ε := ε) (d mi) (Or.inr ne)
    filter_upwards [eventually_mem_nhdsWithin,a.filter_mono nhdsWithin_le_nhds] with x mx e
    exact (u.right.fixed mx).trans (congrArg Prod.snd e)
  intro i mi j mj lt e ne
  have eq := (u.right.fixed mi).symm.trans (e.trans (u.right.fixed mj))
  have w : Bond J K p j i :=
    ⟨r.live _ (d mj),r.live _ (d mi),r.refines u.sign (d mj) (d mi) eq.symm,
      (u.right.before mj mi eq.symm).mp lt⟩
  exact ⟨w,r.unshift_contact (ε := ε) v mi mj w (congrArg Prod.snd eq)
    ((congrArg Prod.snd (u.right.fixed mi)).symm.trans_ne ne)⟩

end
end Tame.Level
end

/-! ## Intrexagon.ResidualContact -/
section

/-!
# The residual ordinary pairs

A remaining error has a genuine conical bound in a rational affine
frame, on the curve after both height and signed moves. Its projection
belongs to the same small set as for the original curve.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

structure OrdinaryContact (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip)
    (D : Set ℝ) (i j : ℝ) : Prop where
  aligned : Bond J K p j i
  off : ordinate J K p i ≠ 0
  weak : ¬ OrdinaryFull J K p j i
  high : SameView J K p f D i
  low : SameView J K p f D j

def Traced (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (D P Q : Set ℝ) :=
  ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 →
    OrdinaryContact J K p f D i j

def PairCone (f : ℝ → Strip) (D : Set ℝ) (i j : ℝ) :=
  ∃ (a b : ℚ) (n : ℕ), (b:ℝ) ≠ 0 ∧
    ∀ᶠ w : ℝ × ℝ in 𝓝[D ×ˢ D] (j,i),
      (Graph.shear a b (f w.1).2).2 - (Graph.shear a b (f w.2).2).2 ≤
        (n:ℝ) * |(Graph.shear a b (f w.1).2).1 - (Graph.shear a b (f w.2).2).1|

def ErrorFootprint (f : ℝ → Strip) (P Q : Set ℝ) :=
  (fun i => (f i).2) '' conflicts f P Q

structure WeakErrors (f : ℝ → Strip) (D P Q : Set ℝ) : Prop where
  small : Graph.Thin (ErrorFootprint f P Q)
  cones : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f i).2 = (f j).2 → PairCone f D i j
  off : ∀ z ∈ ErrorFootprint f P Q, z.2 ≠ 0

variable {A b C e p L t R δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {J : Camera} {K : Knot} {M : Strip ≃ₜ Strip}

theorem OrdinaryContact.cone (h : OrdinaryContact J K p f D i j) : PairCone f D i j := by
  obtain ⟨a,b,n,nz,u⟩ := Graph.rational_test h.aligned.low h.aligned.high h.aligned.same h.weak
  refine ⟨a,b,n,nz,?_⟩
  have eq : ∀ᶠ w : ℝ × ℝ in 𝓝[D ×ˢ D] (j,i),
      (f w.1).2 = proj J K p w.1 ∧ (f w.2).2 = proj J K p w.2 := by
    rw [nhdsWithin_prod_eq]
    exact Filter.Eventually.prod_mk h.low h.high
  filter_upwards [u.filter_mono nhdsWithin_le_nhds,eq] with w l t
  unfold Graph.ConeBound at l
  rwa [t.1,t.2,← Graph.proj_look,← Graph.proj_look]

theorem Traced.errors (h : Traced J K p f D P Q) (tk : Pieces f D P Q)
    (dust : Graph.SparsePlane J K p) : WeakErrors f D P Q := by
  have inc : ErrorFootprint f P Q ⊆ Graph.weak J K p (Graph.ordinary J K p) := by
    rintro _ ⟨i,⟨mi,j,mj,lt,e⟩,rfl⟩
    have q := h _ mi _ mj lt e
    exact ⟨j,q.aligned.on.trans_ne q.off,i,q.aligned,q.weak,(q.low.here (tk.last mj)).symm.trans e.symm⟩
  obtain ⟨H,c,s⟩ := dust
  refine ⟨⟨H,c,inc.trans s⟩,fun _ a _ b l u => (h _ a _ b l u).cone,?_⟩
  intro z hz
  obtain ⟨j,m,_,_,_,rfl⟩ := inc hz
  exact m

theorem SignedCut.trace (h : SignedCut J K p .plane A b C P Q f F)
    (r : Target J K p L t R) (v : Survey J K p t .plane) (la : L ≤ A) (cr : C ≤ R)
    (a : HalfRead J K p f (Icc A C)) (tk : Pieces f (Icc A C) P Q)
    (g : Cleared M f (Icc A C) P Q {y | Signed .plane y} F δ)
    (z : Protects J K p .plane P Q M f) : Traced J K p (M ∘ f) (Icc A C) P Q := by
  intro i mi j mj lt e
  obtain ⟨ei,ej,ns⟩ := g.remains _ mi _ mj lt e
  simp only [Function.comp_apply,ei,ej] at lt e
  have hi := tk.first mi
  have hj := tk.last mj
  obtain ⟨w,ne⟩ := a.see i hi j hj lt e (fun y => ns (Or.inl y))
  have n : ¬ Signed .plane (ordinate J K p i) := fun s => ne (signed_plane s)
  obtain ⟨m1,m2⟩ := z _ mi _ mj w n
  exact ⟨w,ne,h.source.weak r v la cr mi mj w n,(a.real i hi ne).map (tk.cont i hi) m1,
    (a.real j hj (w.on.trans_ne ne)).map (tk.cont j hj) m2⟩

end
end Tame.Level
end

/-! ## Intrexagon.FixedFiber -/
section

/-!
# The cut fiber after the distinguished-level motion

A small enough motion preserves all germs on the ordinary cut
fiber and cannot introduce any new visits to that fiber.
If the original cut is on the distinguished level then no
residual pair projects there, even on the adjusted right half.
-/
namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {A b C e p δ i j : ℝ} {D P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {J : Camera}
  {K : Knot} {M : Strip ≃ₜ Strip}

theorem SplitAt.joint (s : SplitAt A b C P Q) (hb : b ∈ Ioo A C) :
    b ∈ closure P ∩ closure Q := by
  have l : b ∈ closure (Ico A b) := by rw [closure_Ico hb.1.ne]; exact ⟨hb.1.le,le_rfl⟩
  have r : b ∈ closure (Ioc b C) := by rw [closure_Ioc hb.2.ne]; exact ⟨le_rfl,hb.2.le⟩
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l,r⟩
  exact ⟨r,l⟩

theorem HalfFrame.fix_cut (h : HalfFrame f A b C e P Q F)
    (g : Cleared M f (Icc A C) P Q {y | Signed .plane y} F δ) : M (f b) = f b :=
  g.lock (fun _ m => signed_plane m) b (h.div.joint h.cut).1 (h.div.joint h.cut).2

theorem HalfRead.agree (h : HalfRead J K p f D) (inj : InjOn f D) (mi : i ∈ D) (mj : j ∈ D)
    (eq : (f i).2 = (f j).2) (ne : (f i).2.2 ≠ 0) :
    ordinate J K p i = ordinate J K p j := by
  rcases lt_trichotomy (f j).1 (f i).1 with lt|e|lt
  · exact (h.see _ mi _ mj lt eq ne).1.on.symm
  · rw [inj mj mi (Prod.ext e eq.symm)]
  exact (h.see _ mj _ mi lt eq.symm ((congrArg Prod.snd eq.symm).trans_ne ne)).1.on

theorem HalfRead.uniform (h : HalfRead J K p f D) (tk : Pieces f D P Q)
    (c : ContinuousOn (ordinate J K p) D) (mb : b ∈ D) (y : ordinate J K p b ≠ 0) :
    ∃ η > 0, ∀ i ∈ D, dist (f i).2 (f b).2 < η → η < |ordinate J K p i| := by
  let d := |ordinate J K p b| / 2
  have pos := abs_pos.mpr y
  have k : IsCompact {i ∈ D | |ordinate J K p i| ≤ d} :=
    tk.comp.of_isClosed_subset (tk.comp.isClosed.isClosed_le c.abs continuousOn_const)
      (fun _ a => a.1)
  have u := k.image_of_continuousOn (tk.cont.snd.mono (fun _ a => a.1))
  have n : (f b).2 ∈ ((fun i => (f i).2) '' {i ∈ D | |ordinate J K p i| ≤ d})ᶜ := by
    rintro ⟨i,⟨mi,hx⟩,e⟩
    have nz := (congrArg Prod.snd ((h.real b mb y).here mb)).trans_ne y
    have q := h.agree tk.inj mb mi e.symm nz
    rw [← q] at hx
    exact (half_lt_self pos).not_ge hx
  obtain ⟨ρ,pρ,r⟩ := Metric.mem_nhds_iff.mp (u.isClosed.isOpen_compl.mem_nhds n)
  refine ⟨min d ρ,lt_min (half_pos pos) pρ,?_⟩
  intro i mi l
  exact lt_of_le_of_lt (min_le_left d ρ) (lt_of_not_ge fun e =>
    r (show (f i).2 ∈ ball (f b).2 ρ from (lt_min_iff.mp l).2) ⟨i,⟨mi,e⟩,rfl⟩)

def CutFiber (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (D P Q : Set ℝ) (b : ℝ) :=
  (ordinate J K p b = 0 → (f b).2 ∉ ErrorFootprint f P Q) ∧
  (ordinate J K p b ≠ 0 → ∀ i ∈ D, (f i).2 = (f b).2 →
    SameView J K p f D i ∧ ∀ j ∈ D, (f j).2 = (f b).2 → (f j).1 < (f i).1 →
      Bond J K p j i)

theorem HalfRead.cut_fiber (h : HalfRead J K p f (Icc A C))
    (fr : HalfFrame f A b C e P Q F) (c : ContinuousOn (ordinate J K p) (Icc A C)) :
    ∃ η > 0, ∀ δ < η, ∀ M, Cleared M f (Icc A C) P Q {y | Signed .plane y} F δ →
      StillAway J K p .plane f (Icc A C) δ M →
      CutFiber J K p (M ∘ f) (Icc A C) P Q b := by
  have mb := Ioo_subset_Icc_self fr.cut
  by_cases z : ordinate J K p b = 0
  · refine ⟨1,one_pos,fun δ _ M g _ => ⟨?_,fun ne => (ne z).elim⟩⟩
    rintro _ ⟨i,⟨mi,j,mj,lt,eq⟩,e⟩
    obtain ⟨ei,ej,y⟩ := g.remains _ mi _ mj lt eq
    simp only [Function.comp_apply,ei,ej,fr.fix_cut g] at e lt eq
    have ii := fr.tk.first mi
    have ne : (f i).2.2 ≠ 0 := fun q => y (Or.inl q)
    exact (h.see _ ii _ (fr.tk.last mj) lt eq ne).2 ((h.agree fr.tk.inj ii mb e ne).trans z)
  obtain ⟨η,pos,a⟩ := h.uniform fr.tk c mb z
  refine ⟨η,pos,fun δ d M g k => ⟨fun y => (z y).elim,?_⟩⟩
  have fixed (i) (mi : i ∈ Icc A C) (eq : ((M ∘ f) i).2 = ((M ∘ f) b).2) :
      SameView J K p (M ∘ f) (Icc A C) i ∧ M (f i) = f i := by
    simp only [Function.comp_apply,fr.fix_cut g] at eq
    have dist : dist (f i).2 (f b).2 < η := by
      have s := g.short (f i)
      rw [Prod.dist_eq,max_lt_iff,eq] at s
      exact (dist_comm _ _).trans_lt (s.2.trans d)
    have y := a i mi dist
    have u := k rfl i mi (d.trans y)
    exact ⟨(h.real _ mi (abs_pos.mp (pos.trans y))).map (fr.tk.cont _ mi) u,u.eq_of_nhds⟩
  intro _ i mi eq
  obtain ⟨a1,b1⟩ := fixed i mi eq
  refine ⟨a1,?_⟩
  intro j mj ej lt
  have b2 := (fixed j mj ej).2
  simp only [Function.comp_apply,b1,b2,fr.fix_cut g] at eq ej lt
  have y := ((congrArg Prod.snd (eq.trans ((h.real b mb z).here mb)))).trans_ne z
  exact (h.see _ mi _ mj lt (eq.trans ej.symm) y).1

end
end Tame.Level
end

/-! ## Intrexagon.OrdinaryMoves -/
section

/-!
# Only ordinary open comparisons remain on either separated half

The ordinary step is supplied with the cut geometry and the
actual residual errors. No restriction is placed on other
coincidences away from the cut.
-/
namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

structure OrdinaryData (J : Camera) (K : Knot) (p L t R A b C : ℝ)
    (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) : Prop where
  target : Target J K p L t R
  survey : OrdinaryBase J K p
  dust : Graph.CleanPlane J K p
  endpoints : (A = L ∧ C = t) ∨ (A = t ∧ C = R)
  source : CutSource J K p .plane A b C P Q ∨
    (P = Ioc b C ∧ Q = Ico A b ∧ proj J K p C ≠ proj J K p b ∧
      ∃ d ∈ Ioo b C, TerminalB J K p .plane (Ico A C) b d)
  frame : HalfFrame f A b C t P Q F
  pin : f t ∈ F ∨ t ∈ Q
  center : f t ∈ F → (f t).2 ∉ ErrorFootprint f P Q
  apart : (f b).2.2 ≠ 0 → (f t).2 ≠ (f b).2
  traces : Traced J K p f (Icc A C) P Q
  weak : WeakErrors f (Icc A C) P Q
  fiber : CutFiber J K p f (Icc A C) P Q b

def OrdinaryMoves : Prop :=
  ∀ {J K p L t R A b C f P Q F}, OrdinaryData J K p L t R A b C f P Q F →
    (ErrorFootprint f P Q).Nonempty → OpenMotion f A C P Q F

def TwoCutMoves : Prop :=
  ∀ {J K p t m}, Survey J K p t m → ¬ View.BoxAt K t → Split J K p →
    Dust J K p m → Comparisons J K p t m

end
end Tame.Level
end

/-! ## Intrexagon.LocalSite -/
section

/-!
# Local interval structure needed to repair a cut
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

/-- Only intervals at visits to this fiber are needed. The time set may be
disconnected, as happens for the two exteriors in a low middle comparison. -/
def Windows (f : ℝ → Strip) (D : Set ℝ) (b : ℝ) :=
  ∀ i ∈ D, (f i).2 = (f b).2 →
    ∃ a c, a < c ∧ Icc a c ⊆ D ∧ Icc a c ∈ 𝓝[D] i ∧ (i = b → a = b ∨ c = b)

structure Site (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) (F : Set Strip) : Prop where
  cut : b ∈ Ioo A C
  tk : Pieces f (Icc A C) P Q
  thin : ∀ v, Thin f (Icc A C) v
  closed : IsClosed F
  slab : SafeSlab F
  avoid : f b ∉ F
  room : EndRoom f P Q b F
  compact : IsCompact (insert b P) ∧ IsCompact (insert b Q)
  windows : Windows f (insert b P) b ∧ Windows f (insert b Q) b
  dis : Disjoint P Q
  cover : ∀ i ∈ Icc A C, (f i).2 = (f b).2 → i ∈ insert b P ∪ insert b Q

def LocalMotion (f : ℝ → Strip) (b : ℝ) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
    (∀ x : Strip, δ ≤ dist x.2 (f b).2 → M x = x) ∧
    WholeBefore (M ∘ f) (insert b P) (insert b Q)

variable {A b C e l : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip}

theorem Site.sub (h : Site f A b C P Q F) :
    insert b P ⊆ Icc A C ∧ insert b Q ⊆ Icc A C :=
  ⟨insert_subset (Ioo_subset_Icc_self h.cut) h.tk.first,
   insert_subset (Ioo_subset_Icc_self h.cut) h.tk.last⟩

theorem endpoint_windows (l : A < C) (e : A = b ∨ C = b) : Windows f (Icc A C) b :=
  fun _ _ _ => ⟨A,C,l,Subset.rfl,self_mem_nhdsWithin,fun _ => e⟩

theorem Windows.neg (w : Windows f D b) : Windows (-f) D b :=
  fun _ m e => w _ m (neg_injective e)

end
end Tame.Tip
end

/-! ## Intrexagon.OneSidedTip -/
section

/-!
# Only low hits above the cut need to be considered
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def Rises (f : ℝ → Strip) (P : Set ℝ) (b : ℝ) :=
  ∃ i ∈ P, (f i).2 = (f b).2 ∧ (f b).1 < (f i).1

def UpperRepair : Prop :=
  ∀ {f A b C P Q F}, Site f A b C P Q F → WholeBefore f P Q →
    Rises f P b → LocalMotion f b P Q F

variable {A b C e i j l r z δ : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip}
  {M : Strip ≃ₜ Strip}

theorem sides (d : SplitAt A b C P Q) (hb : b ∈ Ioo A C) :
    (insert b P = Icc A b ∧ insert b Q = Icc b C) ∨
    (insert b P = Icc b C ∧ insert b Q = Icc A b) := by
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨insert_right_Ico hb.1.le,insert_left_Ioc hb.2.le⟩
  exact Or.inr ⟨insert_left_Ioc hb.2.le,insert_right_Ico hb.1.le⟩

theorem site (h : HalfFrame f A b C e P Q F) : Site f A b C P Q F := by
  have d : Disjoint P Q := by
    have z : Disjoint (Ico A b) (Ioc b C) :=
      disjoint_left.mpr fun _ l r => l.2.not_ge r.1.le
    exact h.div.elim (fun s => s.1.symm ▸ s.2.symm ▸ z) (fun s => s.1.symm ▸ s.2.symm ▸ z.symm)
  have hb := Ioo_subset_Icc_self h.cut
  refine ⟨h.cut,h.tk,h.thin,h.closed,h.slab,h.avoid,h.room,?_,?_,d,?_⟩
  · rcases sides h.div h.cut with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;> exact ⟨isCompact_Icc,isCompact_Icc⟩
  · rcases sides h.div h.cut with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c]
    · exact ⟨endpoint_windows h.cut.1 (.inr rfl),endpoint_windows h.cut.2 (.inl rfl)⟩
    exact ⟨endpoint_windows h.cut.2 (.inl rfl),endpoint_windows h.cut.1 (.inr rfl)⟩
  intro i m _
  rcases sides h.div h.cut with ⟨a,c⟩|⟨a,c⟩
  · rwa [a,c,Icc_union_Icc_eq_Icc hb.1 hb.2]
  rwa [a,c,union_comm,Icc_union_Icc_eq_Icc hb.1 hb.2]

theorem close_id (o : WholeBefore f P Q)
    (l : ¬ Rises f P b) (r : ¬ Rises (-f) Q b) : LocalMotion f b P Q F := by
  intro δ pos
  refine ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
    fun _ => (dist_self _).trans_lt pos,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro i (rfl|mi) j (rfl|mj) eq
  · exact le_rfl
  · exact le_of_not_gt fun z => r ⟨_,mj,congrArg Neg.neg eq.symm,neg_lt_neg z⟩
  · exact le_of_not_gt fun z => l ⟨_,mi,eq,z⟩
  exact o _ mi _ mj eq

def turn : Strip ≃ₜ Strip := (ContinuousLinearEquiv.neg ℝ (M := Strip)).toHomeomorph

theorem reflected (h : Site f A b C P Q F) :
    Site (-f) A b C Q P (turn ⁻¹' F) := by
  have z := h.tk.mapped turn
  have n (i) : turn ((-f) i) = f i := neg_neg _
  refine ⟨h.cut,⟨z.comp,z.cont,z.inj,z.last,z.first⟩,?_,h.closed.preimage turn.continuous,?_,
    fun w => h.avoid (n b ▸ (show turn ((-f) b) ∈ F from w)),⟨?_,?_⟩,h.compact.symm,
    ⟨h.windows.2.neg,h.windows.1.neg⟩,h.dis.symm,fun i m e => ?_⟩
  · intro v i mi j mj ij ei ej
    obtain ⟨w,mw,a⟩ := h.thin (-v) _ mi _ mj ij
      (by rw [← ei]; exact (neg_neg _).symm) (by rw [← ej]; exact (neg_neg _).symm)
    exact ⟨w,mw,fun t => a (by rw [← t]; exact (neg_neg _).symm)⟩
  · intro x y mx my z a c
    exact h.slab (-y) (-x) my mx (-z) (neg_le_neg c) (neg_le_neg a)
  · intro i mi g eq
    rw [mem_preimage,n] at g
    exact neg_le_neg (h.room.2 _ mi g (neg_injective eq))
  · intro i mi g eq
    rw [mem_preimage,n] at g
    exact neg_le_neg (h.room.1 _ mi g (neg_injective eq))
  exact (h.cover i m (neg_injective e)).symm

theorem reverse_order (o : WholeBefore f P Q) : WholeBefore (-f) Q P :=
  fun i mi j mj eq => neg_le_neg (o _ mj _ mi (neg_injective eq.symm))

theorem unturn (h : LocalMotion (-f) b Q P (turn ⁻¹' F)) : LocalMotion f b P Q F := by
  intro δ pos
  obtain ⟨M,a,s,g,y,z⟩ := h δ pos
  have r : PL.Made turn := (PL.linear (ContinuousLinearEquiv.neg ℝ (M := Strip))).made
  refine ⟨(turn.trans M).trans turn,(r.trans a).trans r,?_,?_,?_,reverse_order z⟩
  · intro x
    change dist (-M (-x)) x < δ
    rw [← dist_neg_neg,neg_neg]
    exact s _
  · intro x m
    have w : M (-x) = -x := g (show -x ∈ turn ⁻¹' F from by change - -x ∈ F; rwa [neg_neg])
    change -M (-x) = x
    rw [w,neg_neg]
  intro x m
  have w := y (-x) (by change δ ≤ dist (-x.2) (-(f b).2); rwa [dist_neg_neg])
  change -M (-x) = x
  rw [w,neg_neg]

theorem local_reduce (w : UpperRepair) (h : Site f A b C P Q F)
    (o : WholeBefore f P Q) : LocalMotion f b P Q F := by
  by_cases p : Rises f P b
  · exact w h o p
  by_cases q : Rises (-f) Q b
  · exact unturn (w (reflected h) (reverse_order o) q)
  exact close_id o p q

theorem reduce (w : UpperRepair) : TipRepair := by
  intro f A b C e P Q F h o δ pos
  obtain ⟨M,a,s,g,_,z⟩ := local_reduce w (site h) o δ pos
  exact ⟨M,a,s,g,z⟩

end
end Tame.Tip
end

/-! ## Intrexagon.TipCeiling -/
section

/-!
# A free height above all offending visits and below all higher-rank visits
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def MissHeight (f : ℝ → Strip) (D : Set ℝ) (u : Z) (z : ℝ) :=
  ∀ i ∈ D, (f i).2 = u → (f i).1 ≠ z

structure Ceiling (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) (F : Set Strip) (z : ℝ) : Prop where
  high : (f b).1 < z
  safe : ∀ x : Strip, (f b).1 ≤ x.1 → x.1 ≤ z → x ∉ F
  below : ∀ i ∈ P, (f i).2 = (f b).2 → (f i).1 < z
  above : ∀ j ∈ Q, (f j).2 = (f b).2 → z < (f j).1
  free : MissHeight f (Icc A C) (f b).2 z

variable {A b C e i j l r z : ℝ} {P Q : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}

theorem peak (h : Site f A b C P Q F) (hit : Rises f P b) :
    ∃ i ∈ P, (f i).2 = (f b).2 ∧ (f b).1 < (f i).1 ∧
      ∀ j ∈ P, (f j).2 = (f b).2 → (f j).1 ≤ (f i).1 := by
  obtain ⟨c,s⟩ := And.intro h.compact.1 h.sub.1
  have v := (h.tk.cont.mono s).snd.preimage_isClosed_of_isClosed c.isClosed
    (isClosed_singleton (x := (f b).2))
  obtain ⟨x,mx,a,l⟩ := hit
  have t : x ∈ insert b P ∩ (fun j => (f j).2) ⁻¹' {(f b).2} := ⟨mem_insert_of_mem _ mx,a⟩
  obtain ⟨i,⟨mi,e⟩,u⟩ := (c.of_isClosed_subset v inter_subset_left).exists_isMaxOn
    ⟨_,t⟩ (h.tk.cont.fst.mono (inter_subset_left.trans s))
  have r : (f b).1 < (f i).1 := l.trans_le (u t)
  exact ⟨i,(mem_insert_iff.mp mi).resolve_left (fun z => r.ne (by rw [z])),e,r,
    fun j mj eq => u ⟨mem_insert_of_mem _ mj,eq⟩⟩

theorem ceiling (h : Site f A b C P Q F) (ord : WholeBefore f P Q) (hit : Rises f P b) :
    ∃ z, Ceiling f A b C P Q F z := by
  obtain ⟨i,mi,eq,lt,mx⟩ := peak h hit
  obtain ⟨c,s,ds⟩ := And.intro h.compact.2 (And.intro h.sub.2 h.dis)
  have out : f i ∉ F ∪ f '' insert b Q := by
    rintro (m|⟨j,m,e⟩)
    · exact lt.not_ge (h.room.1 i mi m eq)
    have w := h.tk.inj (s m) (h.tk.first mi) e
    subst j
    exact disjoint_left.mp ds mi ((mem_insert_iff.mp m).resolve_left fun x => lt.ne (by rw [x]))
  have cl := h.closed.union (c.image_of_continuousOn (h.tk.cont.mono s)).isClosed
  obtain ⟨ρ,pos,n⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds out)
  let z := (f i).1 + ρ / 2
  have g : (f i).1 < z := lt_add_of_pos_right _ (half_pos pos)
  have near (x : Strip) (e : x.2 = (f i).2) (l : (f i).1 ≤ x.1) (r : x.1 ≤ z) :
      x ∉ F ∪ f '' insert b Q := by
    apply n
    rw [mem_ball,Prod.dist_eq,max_lt_iff,e,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
    exact ⟨by unfold z at r; linarith,pos⟩
  have safe := h.slab (f b) (z,(f i).2) h.avoid
    (fun m => near (z,(f i).2) rfl g.le le_rfl (Or.inl m))
  have low : ∀ j ∈ P, (f j).2 = (f b).2 → (f j).1 < z :=
    fun j mj e => (mx j mj e).trans_lt g
  have high : ∀ j ∈ Q, (f j).2 = (f b).2 → z < (f j).1 := by
    intro j mj e
    have y := e.trans eq.symm
    exact lt_of_not_ge fun k => near _ y (ord _ mi _ mj y.symm) k
      (Or.inr ⟨j,mem_insert_of_mem _ mj,rfl⟩)
  refine ⟨z,lt.trans g,safe,low,high,?_⟩
  intro j mj e
  rcases h.cover j mj e with (rfl|p)|(rfl|q)
  · exact (lt.trans g).ne
  · exact (low j p e).ne
  · exact (lt.trans g).ne
  exact (high j q e).ne'

end
end Tame.Tip
end

/-! ## Intrexagon.FreeBands -/
section

/-!
# Thin fibers admit a descending sequence of free levels
-/
namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

structure Ladder (f : ℝ → Strip) (D : Set ℝ) (b z : ℝ) where
  level : ℕ → ℝ
  top : level 0 = z
  anti : StrictAnti level
  above : ∀ n, (f b).1 < level n
  limit : Tendsto level atTop (𝓝 (f b).1)
  free : ∀ n, MissHeight f D (f b).2 (level n)

variable {A b C e i j l r z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {u : Z}

theorem Site.free_dense (h : Site f A b C P Q F) (u : Z) :
    Dense {x | MissHeight f (Icc A C) u x} :=
  (h.thin u).gaps h.tk.comp h.tk.cont h.tk.inj

theorem free_dense (h : HalfFrame f A b C e P Q F) (u : Z) :
    Dense {x | MissHeight f (Icc A C) u x} := (site h).free_dense u

theorem ladder (h : Site f A b C P Q F) (k : Ceiling f A b C P Q F z) :
    Nonempty (Ladder f (Icc A C) b z) := by
  obtain ⟨a,s,m,t⟩ := (h.free_dense (f b).2).exists_seq_strictAnti_tendsto_of_lt k.high
  let v : ℕ → ℝ
    | 0 => z
    | n+1 => a n
  refine ⟨v,rfl,strictAnti_nat_of_succ_lt (fun n => ?_),?_,
    (tendsto_add_atTop_iff_nat 1).mp t,?_⟩
  · cases n with
    | zero => exact (m 0).1.2
    | succ n => exact s (Nat.lt_succ_self n)
  · rintro (_|n)
    · exact k.high
    exact (m n).1.1
  rintro (_|n)
  · exact k.free
  exact (m n).2

def band (l r : ℝ) : Set Strip := {x | x.1 ∈ Ioo l r}

namespace Ladder
variable (d : Ladder f D b z)

def bands (n : ℕ) := band (d.level (n+1)) (d.level n)

theorem disjoint : Pairwise (Function.onFun Disjoint d.bands) := by
  have far {i j : ℕ} (lt : i < j) : Disjoint (d.bands i) (d.bands j) :=
    disjoint_left.mpr fun _ a b => a.1.not_ge (b.2.le.trans (d.anti.antitone lt))
  intro i j ne
  exact ne.lt_or_gt.elim far (fun l => (far l).symm)

theorem cap (n : ℕ) : d.level n ≤ z :=
  (d.anti.antitone (Nat.zero_le n)).trans_eq d.top

theorem cover (mi : i ∈ D) (u : (f i).2 = (f b).2) (l : (f b).1 < (f i).1)
    (r : (f i).1 < z) : ∃ n, f i ∈ d.bands n := by
  have hit : ∃ n, d.level n < (f i).1 := (d.limit.eventually (gt_mem_nhds l)).exists
  have y := Nat.find_spec hit
  have w := fun n => Nat.find_min hit (m := n)
  generalize hn : Nat.find hit = n at *
  cases n with
  | zero => rw [d.top] at y; exact (r.not_ge y.le).elim
  | succ n => exact ⟨n,y,(le_of_not_gt (w n (Nat.lt_succ_self n))).lt_of_ne (d.free n i mi u)⟩

end Ladder

end
end Tame.Tip
end

end
