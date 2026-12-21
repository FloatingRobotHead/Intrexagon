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
public import Intrexagon.LocalGeometry.Part02

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.StraddleCompact -/
section

/-!
# The compact rectangles for choosing opposite cuts

With lower full mates excluded on the appropriate half, taking a
closure does not add a straddler ending at the center. Time reversal gives the other rectangle.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

structure Target (J : Camera) (K : Knot) (p L t R : ℝ) : Prop where
  lt : L < t
  tr : t < R
  rp : R < p
  pl : p < L+1
  live : ∀ i ∈ Icc L R, front J K p i

def Fset (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t R : ℝ) :=
  {w : ℝ × ℝ | w.1 ∈ Icc L l ∧ w.2 ∈ Ioc t R ∧ StraddleF J K p m w.1 w.2}

def Bset (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t r R : ℝ) :=
  {w : ℝ × ℝ | w.1 ∈ Ico L t ∧ w.2 ∈ Icc r R ∧ StraddleB J K p m w.1 w.2}

variable {J : Camera} {K : Knot} {p L l i j t r R : ℝ} {m : Mode}

theorem Target.short (h : Target J K p L t R) : R < L+1 := h.rp.trans h.pl

theorem Target.small (h : Target J K p L t R) (li : L ≤ i) (jr : j ≤ R) : j < i+1 :=
  jr.trans_lt (h.short.trans_le (by gcongr))

theorem back_live (live : ∀ u ∈ Icc i j, front J K p u) :
    ∀ u ∈ Icc (backwards j) (backwards i), front J K.back (-p) u := by
  intro u m
  rw [front,reverse_ray]
  exact live _ (reverse_icc m)

theorem Target.back (h : Target J K p L t R) :
    Target J K.back (-p) (backwards R) (backwards t) (backwards L) :=
  ⟨back_order h.tr,back_order h.lt,back_lt_neg.mpr h.pl,neg_lt_back_add.mpr h.rp,
    back_live h.live⟩

theorem near_of_closure {X : Type} [TopologicalSpace X] {S : Set X} {x : X}
    (h : x ∈ closure S) : ∃ᶠ y in 𝓝 x, y ∈ S :=
  frequently_iff.mpr fun w => mem_closure_iff_nhds.mp h _ w

theorem Target.Bcompact (h : Target J K p L t R) (v : Chosen J K p t)
    (fail : ¬ View.BoxAt K t) (no : ∀ i ∈ Ioc t R, ¬ Hard J K p t i)
    (k : t < r) : IsCompact (Bset J K p m L t r R) := by
  have sub : Bset J K p m L t r R ⊆ Icc L t ×ˢ Icc r R :=
    fun _ u => ⟨⟨u.1.1,u.1.2.le⟩,u.2.1⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  rintro ⟨i,j⟩ mem
  obtain ⟨⟨li,it⟩,⟨rj,jr⟩⟩ := closure_minimal sub (isClosed_Icc.prod isClosed_Icc) mem
  have tj := k.trans_le rj
  have hi := h.live i ⟨li,it.trans (tj.le.trans jr)⟩
  have hj := h.live j ⟨(li.trans it).trans tj.le,jr⟩
  have all := near_of_closure mem
  have strict : i < t := by
    refine it.lt_of_ne ?_
    intro eq
    change i = t at eq
    subst i
    exact no _ ⟨tj,jr⟩ (v.end_B fail hj tj (h.small li jr) (all.mono fun _ z =>
      ⟨z.1.2,k.trans_le z.2.1.1,z.2.2⟩))
  exact ⟨⟨li,strict⟩,⟨rj,jr⟩,v.limit_B fail hi hj strict tj (h.small li jr)
    (all.mono fun _ z => z.2.2)⟩

/-- The forward rectangle is the reverse image of the backward one. -/
theorem compact_forward (cp : IsCompact (Bset J K.back (-p) m
    (backwards R) (backwards t) (backwards l) (backwards L))) :
    IsCompact (Fset J K p m L l t R) := by
  have inv : Function.Involutive reversePair := by
    rintro ⟨i,j⟩
    simp only [reversePair,back_back]
  have c := cp.image reverse_continuous
  rw [Set.image_eq_preimage_of_inverse inv inv] at c
  convert c using 1
  ext w
  simp only [Fset,Bset,mem_preimage,mem_ofPred_eq,reversePair,StraddleF,mem_Ico,mem_Icc,
    mem_Ioc,backwards,sub_le_sub_iff_left,sub_lt_sub_iff_left,and_assoc,and_left_comm,and_comm]

theorem Target.Fcompact (h : Target J K p L t R) (v : Chosen J K p t)
    (fail : ¬ View.BoxAt K t) (no : ∀ i ∈ Ico L t, ¬ Hard J K p t i)
    (k : l < t) : IsCompact (Fset J K p m L l t R) := by
  apply compact_forward
  apply h.back.Bcompact v.back (fun e => fail (View.box_back_iff.mp e)) _ (sub_lt_sub_left k _)
  rintro i ⟨ti,il⟩ bad
  apply no (backwards i) ⟨le_sub_comm.mp il,sub_lt_comm.mp ti⟩
  simpa only [back_twice,neg_neg,back_back] using bad.back v.back

end
end Tame.Level
end

/-! ## Intrexagon.CutMinima -/
section

/-!
# Three extrema on compact sets of active pairs

The first choice minimizes the right endpoint, breaking ties by the
left endpoint. The second maximizes the left endpoint. The third
works on a fixed projection fiber with a lower bound on the right end.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

structure ClearArc (J : Camera) (K : Knot) (p L t R : ℝ) : Prop
    extends Target J K p L t R where
  v : Chosen J K p t
  fail : ¬ View.BoxAt K t
  /-- The target is chosen inside an open neighborhood. Rational endpoints
  keep the relative germ tests countable even at the two outer ends. -/
  bounds : ∃ a b : ℚ, L = (a:ℝ) ∧ R = (b:ℝ)
  left : ∀ i ∈ Ico L t, ¬ Hard J K p t i
  right : ∀ i ∈ Ioc t R, ¬ Hard J K p t i

structure FirstF (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t R a r : ℝ) : Prop where
  mem : (a,r) ∈ Fset J K p m L l t R
  first : ∀ i c, (i,c) ∈ Fset J K p m L l t R → r ≤ c
  tie : ∀ i, (i,r) ∈ Fset J K p m L l t R → a ≤ i

structure LastB (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t r R l d : ℝ) : Prop where
  mem : (l,d) ∈ Bset J K p m L t r R
  last : ∀ i j, (i,j) ∈ Bset J K p m L t r R → i ≤ l

variable {J : Camera} {K : Knot} {p L l t r d R : ℝ} {m : Mode}

theorem FirstF.of_compact (cp : IsCompact (Fset J K p m L l t R))
    (hit : (Fset J K p m L l t R).Nonempty) :
    ∃ a r, FirstF J K p m L l t R a r := by
  obtain ⟨⟨i,r⟩,ir,low⟩ := cp.exists_isMinOn hit continuous_snd.continuousOn
  have cp' := cp.inter_right (isClosed_eq continuous_snd (continuous_const (y := r)))
  obtain ⟨⟨a,u⟩,⟨au,e⟩,min⟩ := cp'.exists_isMinOn ⟨(i,r),ir,rfl⟩ continuous_fst.continuousOn
  change u = r at e
  subst u
  exact ⟨a,r,au,fun x c h => low (a := (x,c)) h,
    fun x h => min (a := (x,r)) ⟨h,rfl⟩⟩

theorem LastB.of_compact (cp : IsCompact (Bset J K p m L t r R))
    (hit : (Bset J K p m L t r R).Nonempty) :
    ∃ b d, LastB J K p m L t r R b d := by
  obtain ⟨⟨b,d⟩,bd,max⟩ := cp.exists_isMaxOn hit continuous_fst.continuousOn
  exact ⟨b,d,bd,fun x c h => max (a := (x,c)) h⟩

theorem Target.cont_proj (s : Target J K p L t R) : ContinuousOn (proj J K p) (Icc L R) := by
  intro i m
  exact ((s.live _ m).near tendsto_const_nhds tendsto_id).2.2.mono_left nhdsWithin_le_nhds

theorem Target.cont_alt (s : Target J K p L t R) : ContinuousOn (alt J K p) (Icc L R) := by
  intro i m
  exact ((s.live _ m).near tendsto_const_nhds tendsto_id).2.1.mono_left nhdsWithin_le_nhds

theorem Target.fiber_min (s : Target J K p L t R) (cp : IsCompact (Bset J K p m L t d R))
    (hit : (l,d) ∈ Bset J K p m L t d R) :
    ∃ b y, (b,y) ∈ Bset J K p m L t d R ∧ proj J K p b = proj J K p l ∧
      ∀ i j, (i,j) ∈ Bset J K p m L t d R → proj J K p i = proj J K p l → b ≤ i := by
  have map : MapsTo Prod.fst (Bset J K p m L t d R) (Icc L R) :=
    fun _ x => ⟨x.1.1,x.1.2.le.trans s.tr.le⟩
  have c := s.cont_proj.comp continuous_fst.continuousOn map
  have cp' := cp.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed cp.isClosed (isClosed_singleton (x := proj J K p l)))
    (fun _ e => e.1)
  obtain ⟨⟨b,y⟩,⟨by',e⟩,low⟩ := cp'.exists_isMinOn ⟨(l,d),hit,rfl⟩ continuous_fst.continuousOn
  exact ⟨b,y,by',e,fun i j q w => low (a := (i,j)) ⟨q,w⟩⟩

end
end Tame.Level
end

/-! ## Intrexagon.CutShapes -/
section

/-!
# Covering guards, short guards and the reversed short case

The left guard may end exactly at the center in the higher-mate
application. For the two-straddler construction each guard crosses
the center strictly.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

structure Guards (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L a l t d r R : ℝ) : Prop where
  start : L ≤ a
  al : a ≤ l
  lt : l < t
  td : t ≤ d
  tr : t < r
  dr : d ≤ R
  endR : r ≤ R
  b : StraddleB J K p m l d
  f : StraddleF J K p m a r

structure Short (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L a l t d r R : ℝ) : Prop
    extends Guards J K p m L a l t d r R where
  gap : d < r
  noF : ∀ i ∈ Icc L l, ∀ j ∈ Ioo t r, ¬ StraddleF J K p m i j
  noB : ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p m i j

def Shape (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t r R : ℝ) (Q : Pt → Prop) :=
  (∃ a d, Guards J K p m L a l t d r R ∧ r ≤ d) ∨
  (∃ a d, Short J K p m L a l t d r R ∧ (proj J K p l ≠ proj J K p r ∨ Q (proj J K p l))) ∨
  (∃ a d, Short J K.back (-p) m (backwards R) a (backwards r) (backwards t) d
    (backwards l) (backwards L) ∧ proj J K p l ≠ proj J K p r)

variable {J : Camera} {K : Knot} {p L a l i j t r d R x y : ℝ} {m : Mode}

theorem StraddleB.back (h : StraddleB J K p m i j) :
    StraddleF J K.back (-p) m (backwards j) (backwards i) := by
  simpa only [StraddleF,back_twice,neg_neg,back_back] using h

theorem FirstF.before (f : FirstF J K p m L l t R a r) :
    ∀ i ∈ Icc L l, ∀ j ∈ Ioo t r, ¬ StraddleF J K p m i j := by
  rintro i hi j ⟨tj,jr⟩ h
  exact jr.not_ge (f.first _ _ ⟨hi,⟨tj,jr.le.trans f.mem.2.1.2⟩,h⟩)

theorem LastB.after (b : LastB J K p m L t r R x y) (xl : x < l) :
    ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p m i j := by
  rintro i ⟨li,it⟩ j hj h
  exact (xl.trans_le li).not_ge (b.last _ _ ⟨⟨b.mem.1.1.trans (xl.le.trans li),it⟩,hj,h⟩)

theorem LastB.reversed (b : LastB J K p m L t r R x y)
    (f : FirstF J K p m L l t R a r) (lt : l < t) (xa : x < a) :
    Short J K.back (-p) m (backwards R) (backwards y) (backwards r) (backwards t)
      (backwards a) (backwards x) (backwards L) := by
  obtain ⟨⟨lx,xt⟩,⟨ry,yr⟩,h⟩ := b.mem
  obtain ⟨⟨la,al⟩,⟨tr,rr⟩,q⟩ := f.mem
  have at' := al.trans_lt lt
  have xl := xa.trans_le al
  refine ⟨⟨sub_le_sub_left yr _,sub_le_sub_left ry _,sub_lt_sub_left tr _,
    sub_le_sub_left at'.le _,sub_lt_sub_left xt _,sub_le_sub_left la _,sub_le_sub_left lx _,
    q,h.back⟩,sub_lt_sub_left xa _,?_,?_⟩
  · rintro i mi j ⟨tj,jx⟩ u
    have same : StraddleB J K p m (backwards j) (backwards i) := by
      simpa only [StraddleF,back_twice,neg_neg] using u
    have xj : x < backwards j := lt_sub_comm.mp jx
    apply xj.not_ge
    exact b.last _ _ ⟨⟨lx.trans xj.le,sub_lt_comm.mp tj⟩,
      reverse_icc mi,same⟩
  rintro i mi j ⟨xj,jl⟩ u
  have same : StraddleF J K p m (backwards j) (backwards i) := by
    simpa only [StraddleF,back_back] using u
  have jx : backwards j ≤ x := sub_le_comm.mp xj
  have ja := jx.trans_lt xa
  have jl' : backwards j ∈ Icc L l := ⟨le_sub_comm.mp jl,jx.trans xl.le⟩
  have ir := reverse_ico mi
  rcases ir.2.eq_or_lt with eq|small
  · rw [eq] at same
    exact ja.not_ge (f.tie _ ⟨jl',⟨tr,rr⟩,same⟩)
  exact f.before _ jl' _ ⟨ir.1,small⟩ same

def Outer (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t d R : ℝ) :=
  ∀ i j, (i,j) ∈ Bset J K p m L t d R → proj J K p i = proj J K p l → l ≤ i

theorem cut_shapes (f : FirstF J K p m L l t R a r) (b : LastB J K p m L t r R x y)
    (lt : l < t) (td : t ≤ d) (dr : d ≤ R) (g : StraddleB J K p m l d)
    {Q : Pt → Prop} (good : Q (proj J K p l) ∨ Outer J K p m L l t d R) :
    Shape J K p m L l t r R Q ∨ Shape J K p m L x t r R Q := by
  obtain ⟨⟨lx,xt⟩,⟨ry,yr⟩,h⟩ := b.mem
  obtain ⟨⟨la,al⟩,⟨tr,rr⟩,q⟩ := f.mem
  rcases le_or_gt a x with ax|xa
  · exact Or.inr (Or.inl ⟨a,y,⟨la,ax,xt,tr.le.trans ry,tr,yr,rr,h,q⟩,ry⟩)
  have xl := xa.trans_le al
  have small : d < r := lt_of_not_ge fun rd => b.after xl l ⟨le_rfl,lt⟩ d ⟨rd,dr⟩ g
  have sh : Short J K p m L a l t d r R :=
    ⟨⟨la,al,lt,td,tr,dr,rr,g,q⟩,small,f.before,b.after xl⟩
  by_cases matchable : proj J K p l ≠ proj J K p r ∨ Q (proj J K p l)
  · exact Or.inl (Or.inr (Or.inl ⟨a,d,sh,matchable⟩))
  push Not at matchable
  have out := good.resolve_left matchable.2
  have ne : proj J K p x ≠ proj J K p r := by
    intro e
    exact xl.not_ge (out x y ⟨⟨lx,xt⟩,⟨small.le.trans ry,yr⟩,h⟩
      (e.trans matchable.1.symm))
  exact Or.inr (Or.inr (Or.inr ⟨_,_,b.reversed f lt xa,ne⟩))

end
end Tame.Level
end

/-! ## Intrexagon.FiberControl -/
section

/-!
# Localizing a fixed-fiber extremum

If every earlier mate has a neighborhood in which condition Q holds,
then any earlier point on an approaching non-Q fiber must itself be
close to the center. We need this only on one side of the center.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Confined (J : Camera) (K : Knot) (p L t : ℝ) (Q : Pt → Prop) :=
  ∀ i ∈ Ico L t, proj J K p i = proj J K p t → ∀ᶠ u in 𝓝 i, Q (proj J K p u)

variable {J : Camera} {K : Knot} {p L t R x : ℝ} {m : Mode} {Q : Pt → Prop}

theorem Target.confine (s : Target J K p L t R) (q : Confined J K p L t Q)
    (xt : x < t) :
    ∀ᶠ l in 𝓝 t, ¬ Q (proj J K p l) → ∀ i ∈ Ico L t, proj J K p i = proj J K p l → x < i := by
  let f := proj J K p
  let E := Icc L x ∩ (interior {u | Q (f u)})ᶜ
  have cp : IsCompact E := isCompact_Icc.inter_right isOpen_interior.isClosed_compl
  have inc : E ⊆ Icc L R := fun _ a => ⟨a.1.1,a.1.2.trans (xt.trans s.tr).le⟩
  have cl := (cp.image_of_continuousOn (s.cont_proj.mono inc)).isClosed
  have miss : f t ∉ f '' E := by
    rintro ⟨i,⟨⟨li,ix⟩,no⟩,e⟩
    exact no (mem_interior_iff_mem_nhds.mpr (q i ⟨li,ix.trans_lt xt⟩ e))
  have cv : Tendsto f (𝓝 t) (𝓝 (f t)) := ((s.live _ ⟨s.lt.le,s.tr.le⟩).near
    tendsto_const_nhds tendsto_id).2.2
  filter_upwards [cv.eventually (cl.isOpen_compl.mem_nhds miss)] with l h n i hi eq
  by_contra! ix
  apply h
  refine ⟨i,⟨⟨hi.1,ix⟩,?_⟩,eq⟩
  intro z
  have hi : i ∈ {u | Q (f u)} := interior_subset z
  apply n
  rw [← eq]
  exact hi

theorem Target.pick_outer (s : Target J K p L t R)
    (cpB : ∀ {d}, t < d → IsCompact (Bset J K p m L t d R))
    (near : ∀ {x}, x < t → ∀ᶠ l in 𝓝 t, ¬ Q (proj J K p l) →
      ∀ i ∈ Ico L t, ∀ j ∈ Ioc t R, StraddleB J K p m i j → proj J K p i = proj J K p l → x < i)
    (b : Across t (StraddleB J K p m)) (xt : x < t) :
    ∃ l d, x < l ∧ l ∈ Ico L t ∧ d ∈ Ioc t R ∧ StraddleB J K p m l d ∧
      (Q (proj J K p l) ∨ Outer J K p m L l t d R) := by
  obtain ⟨u,w,⟨ut,tw⟩,ok⟩ := mem_nhds_iff_exists_Ioo_subset.mp (near xt)
  obtain ⟨l,⟨ml,lt⟩,d,⟨td,dr⟩,g⟩ := b _ (max_lt (max_lt s.lt xt) ut) _ s.tr
  obtain ⟨⟨ll,xl⟩,ul⟩ := (max_lt_iff.mp ml).imp_left max_lt_iff.mp
  by_cases e : Q (proj J K p l)
  · exact ⟨l,d,xl,⟨ll.le,lt⟩,⟨td,dr.le⟩,g,Or.inl e⟩
  obtain ⟨j,y,mem,same,lo⟩ := s.fiber_min (cpB td) (l := l)
    ⟨⟨ll.le,lt⟩,⟨le_rfl,dr.le⟩,g⟩
  obtain ⟨jm,⟨dy,yr⟩,h⟩ := mem
  have xj := ok ⟨ul,lt.trans tw⟩ e j jm y ⟨td.trans_le dy,yr⟩ h same
  refine ⟨j,y,xj,jm,⟨td.trans_le dy,yr⟩,h,Or.inr ?_⟩
  rintro i k ⟨im,⟨yk,kr⟩,hit⟩ eq
  exact lo _ _ ⟨im,⟨dy.trans yk,kr⟩,hit⟩ (eq.trans same)

/-- The same two extremal cuts work for both compactness arguments.
The only local input concerns the earlier mark on the chosen fiber. -/
theorem Target.choose_cut (s : Target J K p L t R)
    (cpF : ∀ {l}, l < t → IsCompact (Fset J K p m L l t R))
    (cpB : ∀ {d}, t < d → IsCompact (Bset J K p m L t d R))
    (near : ∀ {x}, x < t → ∀ᶠ l in 𝓝 t, ¬ Q (proj J K p l) →
      ∀ i ∈ Ico L t, ∀ j ∈ Ioc t R, StraddleB J K p m i j → proj J K p i = proj J K p l → x < i)
    (b : Across t (StraddleB J K p m)) (f : Across t (StraddleF J K p m))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), Shape J K p m L l t r R Q := by
  obtain ⟨j,⟨mj,jt⟩,y,⟨ty,yr⟩,bb⟩ := b _ (max_lt s.lt ut) _ s.tr
  obtain ⟨i,⟨mi,it⟩,c,⟨tc,cy⟩,ff⟩ := f _ (max_lt s.lt ut) _ (lt_min ty (lt_min s.tr tw))
  obtain ⟨l,d,il,⟨ll,lt⟩,⟨td,dr⟩,g,good⟩ := s.pick_outer cpB near b it
  obtain ⟨cy',cs⟩ := lt_min_iff.mp cy
  have ic : (i,c) ∈ Fset J K p m L l t R :=
    ⟨⟨(max_lt_iff.mp mi).1.le,il.le⟩,⟨tc,(cy'.trans yr).le⟩,ff⟩
  obtain ⟨a,r,first⟩ := FirstF.of_compact (cpF lt) ⟨_,ic⟩
  have rc := first.first i c ic
  have ry := rc.trans_lt cy'
  have tr := first.mem.2.1.1
  have jy : (j,y) ∈ Bset J K p m L t r R :=
    ⟨⟨(max_lt_iff.mp mj).1.le,jt⟩,⟨ry.le,yr.le⟩,bb⟩
  obtain ⟨x,z,last⟩ := LastB.of_compact (cpB tr) ⟨_,jy⟩
  have jx := last.last j y jy
  rcases cut_shapes first last lt td.le dr g good with a'|b'
  · exact ⟨l,⟨mi.trans il,lt⟩,r,⟨tr,rc.trans_lt cs⟩,a'⟩
  exact ⟨x,⟨mj.trans_le jx,last.mem.1.2⟩,r,⟨tr,rc.trans_lt cs⟩,b'⟩

theorem ClearArc.choose (s : ClearArc J K p L t R) (q : Confined J K p L t Q)
    (b : Across t (StraddleB J K p m)) (f : Across t (StraddleF J K p m))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), Shape J K p m L l t r R Q := by
  apply s.choose_cut (fun lt => s.Fcompact s.v s.fail s.left lt)
    (fun tr => s.Bcompact s.v s.fail s.right tr) _ b f ut tw
  intro x xt
  filter_upwards [s.confine q xt] with l w n i mi _ _ _ eq using w n i mi eq

end
end Tame.Level
end

/-! ## Intrexagon.TargetChoice -/
section

/-!
# Reducing local exclusions to a single closed target

Signs occurring arbitrarily close to a nearby point must be among the
signs at the center after one restriction. We keep both endpoints of
the small target inside every open range used for this restriction.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Shares (g : ℝ → ℝ) (t u : ℝ) :=
  (Plus g u → Plus g t) ∧ (Minus g u → Minus g t)

def Above (J : Camera) (K : Knot) (p t i : ℝ) :=
  Higher J K p (planeSites J K p t).1 (planeSites J K p t).2 i

variable {J : Camera} {K : Knot} {p L t R i : ℝ} {g : ℝ → ℝ}

theorem shares_near (g : ℝ → ℝ) (t : ℝ) : ∀ᶠ u in 𝓝 t, Shares g t u := by
  have sign (P : ℝ → Prop) :
      ∀ᶠ u in 𝓝 t, (∃ᶠ x in 𝓝 u, P x) → (∃ᶠ x in 𝓝 t, P x) := by
    by_cases h : ∃ᶠ x in 𝓝 t, P x
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(not_frequently.mp h).eventually_nhds] with u e f
    exact (f e).elim
  exact (sign (fun x => 0 < g x)).and (sign (fun x => g x < 0))

theorem Shares.full (h : Shares g t i) (nf : ¬ Flat g i) : Full g i t := by
  rw [flat_iff,not_and_or,not_not,not_not] at nf
  rcases nf with s|s
  · exact full_of_plus s (h.1 s)
  simpa only [neg_neg] using
    (full_of_plus ((plus_neg g i).mpr s) ((plus_neg g t).mpr (h.2 s))).neg

theorem Chosen.target (v : Chosen J K p t) {P Q : ℝ → Prop}
    (a : ∀ᶠ i in 𝓝[<] t, P i) (b : ∀ᶠ i in 𝓝[>] t, Q i) :
    ∃ L R, Target J K p L t R ∧ (∀ i ∈ Icc L R, Shares (signal J K p) t i) ∧
      (∀ i ∈ Ico L t, P i) ∧ (∀ i ∈ Ioc t R, Q i) := by
  obtain ⟨l,lt,left⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp a
  obtain ⟨r,tr,right⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp b
  have pt : p-1 < t := by linarith only [v.pt]
  obtain ⟨u,w,⟨ut,tw⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((site_pos v.mark).and (shares_near (signal J K p) t)).and
      (show ∀ᶠ x in 𝓝 t, x ∈ Ioo (p-1) p from Ioo_mem_nhds pt v.tp))
  obtain ⟨L,mL,Lt⟩ := exists_between (max_lt ut (show l < t from lt))
  obtain ⟨R,tR,Rm⟩ := exists_between (lt_min tw (show t < r from tr))
  have sub := Icc_subset_Ioo (max_lt_iff.mp mL).1 (lt_min_iff.mp Rm).1
  refine ⟨L,R,⟨Lt,tR,?_,?_,fun i e => (inc (sub e)).1.1⟩,fun i e => (inc (sub e)).1.2,
    fun i e => left ⟨(max_lt_iff.mp mL).2.trans_le e.1,e.2⟩,
    fun i e => right ⟨e.1,e.2.trans_lt (lt_min_iff.mp Rm).2⟩⟩
  · exact (inc (sub (right_mem_Icc.mpr (Lt.trans tR).le))).2.2
  have le : p-1 < L := (inc (sub (left_mem_Icc.mpr (Lt.trans tR).le))).2.1
  linarith only [le]

theorem Chosen.clear (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (l : ¬ LowerFrom J K p t (𝓝[<] t)) (r : ¬ LowerFrom J K p t (𝓝[>] t))
    {P Q : ℝ → Prop} (a : ∀ᶠ i in 𝓝[<] t, P i) (b : ∀ᶠ i in 𝓝[>] t, Q i) :
    ∃ L R, ClearArc J K p L t R ∧ (∀ i ∈ Icc L R, Shares (signal J K p) t i) ∧
      (∀ i ∈ Ico L t, P i) ∧ (∀ i ∈ Ioc t R, Q i) := by
  obtain ⟨L,R,h,sh,A,B⟩ := v.target ((not_frequently.mp l).and a) ((not_frequently.mp r).and b)
  obtain ⟨u,lu,ut⟩ := exists_rat_btwn h.lt
  obtain ⟨w,tw,wr⟩ := exists_rat_btwn h.tr
  have sub := Icc_subset_Icc lu.le wr.le
  have g : Target J K p u t w := ⟨ut,tw,wr.trans h.rp,h.pl.trans (by gcongr),
    fun i m => h.live i (sub m)⟩
  have x (i) (hi : i ∈ Ico (u:ℝ) t) := A i ⟨lu.le.trans hi.1,hi.2⟩
  have y (i) (hi : i ∈ Ioc t (w:ℝ)) := B i ⟨hi.1,hi.2.trans wr.le⟩
  exact ⟨u,w,⟨g,v,fail,⟨u,w,rfl,rfl⟩,fun i hi => (x i hi).1,fun i hi => (y i hi).1⟩,
    fun i m => sh i (sub m),fun i hi => (x i hi).2,fun i hi => (y i hi).2⟩

theorem alt_ne_of_lt {j : ℝ} (f : Faithful J) (fi : front J K p i) (fj : front J K p j)
    (ij : i < j) (ji : j < i+1) (e : proj J K p i = proj J K p j) :
    alt J K p i ≠ alt J K p j := by
  have x := marks_differ f ij ji fi fj e
  intro q
  simp only [alt,Placed.ray,map_sub,inv_inj,sub_left_inj] at q
  exact x q

theorem Target.diff_alt {j : ℝ} (r : Target J K p L t R) (v : Faithful J)
    (li : L ≤ i) (ij : i < j) (jr : j ≤ R) (e : proj J K p i = proj J K p j) :
    alt J K p i ≠ alt J K p j :=
  alt_ne_of_lt v (r.live _ ⟨li,ij.le.trans jr⟩) (r.live _ ⟨li.trans ij.le,jr⟩)
    ij (r.small li jr) e

theorem Chosen.mate (v : Chosen J K p t) (hi : Chord.front J K p i)
    (same : proj J K p i = proj J K p t) :
    AtPlane J K p i (planeSites J K p t).1 (alt J K p i) := by
  have e : (proj J K p i).2 = 0 := by rw [same,on_proj v.mark]
  have z := hi.mark e
  rwa [layer_zero,same,on_proj v.mark] at z

end
end Tame.Level
end

/-! ## Intrexagon.DoubleChoice -/
section

/-!
# Cuts in the absence of higher and full lower returns

For a center with two signs the central fiber is isolated. In the
one-sign case the extra mates must lie in the interior of the planar
part. Thus the possible exception in the finite selection is confined
to level zero in the one-sign case.
-/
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

/-! ## Intrexagon.RecurringSide -/
section

/-!
# Shortening the two halves separately

After shortening, any sign admitted at a point of one half already
occurs arbitrarily close to the center on that same half. Admission
uses unrestricted neighborhoods even at the two outer endpoints.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Recurs (g : ℝ → ℝ) (L t R : ℝ) :=
  (∀ i ∈ Ico L t, Plus g i → Left g t) ∧ (∀ i ∈ Ioc t R, Plus g i → Right g t)

variable {J : Camera} {K : Knot} {p L l t r R : ℝ} {g : ℝ → ℝ}

theorem left_near (g : ℝ → ℝ) (t : ℝ) :
    ∀ᶠ i in 𝓝[<] t, Plus g i → Left g t := by
  by_cases h : Left g t
  · exact Eventually.of_forall fun _ _ => h
  unfold Left at h
  push Not at h
  obtain ⟨u,ut,n⟩ := h
  filter_upwards [Ioo_mem_nhdsLT ut] with x m f
  obtain ⟨i,mi,v⟩ := frequently_iff.mp f (isOpen_Ioo.mem_nhds m)
  exact (v.not_ge (n i mi)).elim

theorem right_near (g : ℝ → ℝ) (t : ℝ) :
    ∀ᶠ i in 𝓝[>] t, Plus g i → Right g t := by
  by_cases h : Right g t
  · exact Eventually.of_forall fun _ _ => h
  unfold Right at h
  push Not at h
  obtain ⟨u,tu,n⟩ := h
  filter_upwards [Ioo_mem_nhdsGT tu] with x m f
  obtain ⟨i,mi,v⟩ := frequently_iff.mp f (isOpen_Ioo.mem_nhds m)
  exact (v.not_ge (n i mi)).elim

theorem Recurs.shrink (v : Recurs g L t R) (ll : L ≤ l) (rr : r ≤ R) :
    Recurs g l t r :=
  ⟨fun i mi => v.1 i ⟨ll.trans mi.1,mi.2⟩,fun i mi => v.2 i ⟨mi.1,mi.2.trans rr⟩⟩

theorem Recurs.back (v : Recurs (signal J K p) L t R) :
    Recurs (signal J K.back (-p)) (backwards R) (backwards t) (backwards L) := by
  constructor
  · intro i mi u
    exact back_right (v.2 _ (reverse_ico mi) (by simpa only [back_twice,neg_neg] using back_plus u))
  intro i mi u
  exact back_left (v.1 _ (reverse_ioc mi) (by simpa only [back_twice,neg_neg] using back_plus u))

theorem Recurs.back_neg (v : Recurs (-signal J K p) L t R) :
    Recurs (-signal J K.back (-p)) (backwards R) (backwards t) (backwards L) := by
  rw [← opposite_signal] at v ⊢
  exact v.back

end
end Tame.Level
end

/-! ## Intrexagon.HalfTarget -/
section

/-!
# Preparing both half intervals at once

If an open half can be made flat, first arrange flatness on that
whole half. Otherwise every subinterval ending at the center has a
nonzero signal. Both choices are preserved under reversal.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def SideZero (g : ℝ → ℝ) (a b : ℝ) := ∀ u ∈ Ioo a b, g u = 0

structure Stable (J : Camera) (K : Knot) (p L t R : ℝ) : Prop
    extends ClearArc J K p L t R where
  positive : Recurs (signal J K p) L t R
  negative : Recurs (-signal J K p) L t R
  share : ∀ i ∈ Icc L R, Shares (signal J K p) t i
  lside : ∀ i < t, NonflatGap (signal J K p) i t ∨ SideZero (signal J K p) L t
  rside : ∀ i > t, NonflatGap (signal J K p) t i ∨ SideZero (signal J K p) t R
  flat_left : SideZero (signal J K p) L t → ∀ i ∈ Ico L t, Flat (signal J K p) i
  flat_right : SideZero (signal J K p) t R → ∀ i ∈ Ioc t R, Flat (signal J K p) i

variable {J : Camera} {K : Knot} {p L t R i j : ℝ} {g : ℝ → ℝ}

theorem fix_flat (g : ℝ → ℝ) (t : ℝ) {U : Set ℝ} (o : IsOpen U) :
    ∀ᶠ u in 𝓝[U] t, (∀ᶠ x in 𝓝[U] t, g x = 0) → Flat g u := by
  by_cases h : ∀ᶠ x in 𝓝[U] t, g x = 0
  · filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr h] with i m v _
    filter_upwards [eventually_nhdsWithin_iff.mp v,o.mem_nhds m] with x q w using q w
  exact Eventually.of_forall fun _ a => (h a).elim

theorem Chosen.stable (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (l : ¬ LowerFrom J K p t (𝓝[<] t)) (r : ¬ LowerFrom J K p t (𝓝[>] t)) :
    ∃ L R, Stable J K p L t R := by
  let g := signal J K p
  obtain ⟨L,R,s,sh,a,b⟩ := v.clear fail l r
    ((fix_flat g t isOpen_Iio).and ((left_near g t).and (left_near (-g) t)))
    ((fix_flat g t isOpen_Ioi).and ((right_near g t).and (right_near (-g) t)))
  have A := fun i m => (a i m).1
  have B := fun i m => (b i m).1
  refine ⟨L,R,s,⟨fun i m => (a i m).2.1,fun i m => (b i m).2.1⟩,
    ⟨fun i m => (a i m).2.2,fun i m => (b i m).2.2⟩,sh,?_,?_,?_,?_⟩
  · intro i it
    apply or_iff_not_imp_left.mpr
    intro n u hu
    have f : ∀ᶠ x in 𝓝[<] t, g x = 0 := by
      filter_upwards [Ioo_mem_nhdsLT it] with x hx
      exact by_contra fun nz => n ⟨x,hx,nz⟩
    exact (A u ⟨hu.1.le,hu.2⟩ f).self_of_nhds
  · intro i ti
    apply or_iff_not_imp_left.mpr
    intro n u hu
    have f : ∀ᶠ x in 𝓝[>] t, g x = 0 := by
      filter_upwards [Ioo_mem_nhdsGT ti] with x hx
      exact by_contra fun nz => n ⟨x,hx,nz⟩
    exact (B u ⟨hu.1,hu.2.le⟩ f).self_of_nhds
  · exact fun h i m => A i m ((eventually_mem_set.mpr (Ioo_mem_nhdsLT s.lt)).mono h)
  exact fun h i m => B i m ((eventually_mem_set.mpr (Ioo_mem_nhdsGT s.tr)).mono h)

theorem Shares.back (sh : Shares (signal J K p) t i) :
    Shares (signal J K.back (-p)) (backwards t) (backwards i) := by
  constructor
  · intro f
    have a := back_plus f
    rw [back_twice,neg_neg,back_back] at a
    exact back_plus (sh.1 a)
  intro f
  have a := back_minus f
  rw [back_twice,neg_neg,back_back] at a
  exact back_minus (sh.2 a)

theorem NonflatGap.back (h : NonflatGap (signal J K p) i j) :
    NonflatGap (signal J K.back (-p)) (backwards j) (backwards i) := by
  obtain ⟨u,⟨iu,uj⟩,nz⟩ := h
  exact ⟨backwards u,⟨sub_lt_sub_left uj _,sub_lt_sub_left iu _⟩,by rwa [back_signal]⟩

theorem SideZero.back (h : SideZero (signal J K p) i j) :
    SideZero (signal J K.back (-p)) (backwards j) (backwards i) := by
  intro u hu
  have e := h (backwards u) (by simpa only [back_back] using back_order.mapsTo_Ioo hu)
  simpa only [signal,Function.comp_apply,reverse_ray] using e

theorem ClearArc.back (s : ClearArc J K p L t R) :
    ClearArc J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  refine ⟨s.toTarget.back,s.v.back,fun e => s.fail (View.box_back_iff.mp e),?_,?_,?_⟩
  · obtain ⟨a,b,ea,eb⟩ := s.bounds
    exact ⟨-1-b,-1-a,by simp [backwards,eb],by simp [backwards,ea]⟩
  · intro u mi h
    apply s.right (backwards u) (reverse_ico mi)
    simpa only [back_twice,neg_neg,back_back] using h.back s.v.back
  intro u mi h
  apply s.left (backwards u) (reverse_ioc mi)
  simpa only [back_twice,neg_neg,back_back] using h.back s.v.back

theorem Flat.back (h : Flat (signal J K p) i) : Flat (signal J K.back (-p)) (backwards i) := by
  filter_upwards [(back_tendsto i).eventually h] with u z
  simpa only [signal,Function.comp_apply,reverse_ray] using z

theorem Stable.back (s : Stable J K p L t R) :
    Stable J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  refine ⟨s.toClearArc.back,s.positive.back,s.negative.back_neg,?_,?_,?_,?_,?_⟩
  · intro i mi
    have h := s.share (backwards i) (reverse_icc mi)
    simpa only [back_back] using h.back
  · intro i it
    rcases s.rside (backwards i) (lt_sub_comm.mp it) with n|z
    · exact Or.inl (by simpa only [back_back] using n.back)
    exact Or.inr z.back
  · intro i ti
    rcases s.lside (backwards i) (sub_lt_comm.mp ti) with n|z
    · exact Or.inl (by simpa only [back_back] using n.back)
    exact Or.inr z.back
  · intro z i mi
    have e : SideZero (signal J K p) t R := by
      simpa only [back_twice,neg_neg,back_back] using z.back
    have y := s.flat_right e (backwards i) (reverse_ico mi)
    simpa only [back_back] using y.back
  intro z i mi
  have e : SideZero (signal J K p) L t := by
    simpa only [back_twice,neg_neg,back_back] using z.back
  have y := s.flat_left e (backwards i) (reverse_ioc mi)
  simpa only [back_back] using y.back

end
end Tame.Level
end

/-! ## Intrexagon.HighestMate -/
section

/-!
# A highest mate on the left

The maximum is attained strictly before the center because one higher
mate exists. It controls the whole intervening portion of the central
fiber, including any returns which were not used in the selection.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

structure UpperCut (J : Camera) (K : Knot) (p L l t : ℝ) : Prop where
  bond : Bond J K p t l
  top : ∀ i ∈ Ioc l t, proj J K p i = proj J K p t → alt J K p i < alt J K p l
  guard : Backward J K p l t ∨ SideZero (signal J K p) L t

variable {J : Camera} {K : Knot} {p L l t R i : ℝ} {g : ℝ → ℝ}

theorem UpperFrom.back (h : UpperFrom J K p t (𝓝[>] t)) (v : Chosen J K p t) :
    UpperFrom J K.back (-p) (backwards t) (𝓝[<] (backwards t)) := by
  unfold UpperFrom
  rw [site_eq (back_on v.mark)]
  exact (back_nhds t).1.frequently (h.mono fun _ u => u.back)

theorem share_active (h : ∀ i ∈ Ioo l t, Shares g t i) (gap : NonflatGap g l t) :
    Active g l t := by
  rcases initial_choice gap with a|a
  · obtain ⟨i,hi,b⟩ := a.2 t ⟨(gap.choose_spec.1.1.trans gap.choose_spec.1.2),le_rfl⟩ gap
    exact Or.inl ⟨a,Or.inl ((h i hi).1 (fun e => (e.self_of_nhds b).elim))⟩
  obtain ⟨i,hi,b⟩ := a.2 t ⟨(gap.choose_spec.1.1.trans gap.choose_spec.1.2),le_rfl⟩ a.1
  have n : g i < 0 := by simpa using b
  exact Or.inr ⟨a,Or.inl ((plus_neg _ _).mpr ((h i hi).2
    (fun e => (e.self_of_nhds n).elim)))⟩

theorem Stable.at_upper (s : Stable J K p L t R) (ll : L < l) (lt : l < t)
    (b : Bond J K p t l) : Backward J K p l t ∨ SideZero (signal J K p) L t := by
  rcases s.lside _ lt with h|h
  · have act := share_active (fun i hi => s.share i ⟨(ll.trans hi.1).le,(hi.2.trans s.tr).le⟩) h
    exact Or.inl ⟨_,_,_,s.v.mate b.high b.same.symm,s.v.mark,
      by rw [← on_alt s.v.mark]; exact b.lt,act⟩
  exact Or.inr h

theorem Stable.highest (s : Stable J K p L t R) (up : UpperFrom J K p t (𝓝[<] t))
    {u : ℝ} (ut : u < t) : ∃ l ∈ Ioo (max L u) t, UpperCut J K p L l t := by
  obtain ⟨x,⟨mx,xt⟩,z,zt,site⟩ := frequently_iff.mp up (Ioo_mem_nhdsLT (max_lt s.lt ut))
  have lx := (max_lt_iff.mp mx).1
  have inc : Icc x t ⊆ Icc L R := Icc_subset_Icc lx.le s.tr.le
  have hf := (s.cont_proj.mono inc).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := proj J K p t))
  have same : proj J K p x = proj J K p t := by rw [on_proj site,on_proj s.v.mark]
  have xm : x ∈ Icc x t ∩ proj J K p ⁻¹' {proj J K p t} := ⟨⟨le_rfl,xt.le⟩,same⟩
  obtain ⟨l,⟨⟨xl,lt⟩,eq⟩,hi⟩ := (isCompact_Icc.of_isClosed_subset hf inter_subset_left).exists_isMaxOn
    ⟨x,xm⟩ (s.cont_alt.mono (inter_subset_left.trans inc))
  have tl : alt J K p t < alt J K p l := by
    apply lt_of_lt_of_le _ (hi xm)
    rwa [on_alt site,on_alt s.v.mark]
  have lt' := lt.lt_of_ne (by rintro rfl; exact tl.false)
  have ll := lx.trans_le xl
  have b : Bond J K p t l :=
    ⟨on_front s.v.mark,s.live l (inc ⟨xl,lt⟩),Eq.symm eq,tl⟩
  refine ⟨l,⟨mx.trans_le xl,lt'⟩,b,?_,s.at_upper ll lt' b⟩
  rintro i ⟨li,it⟩ e
  exact (hi (a := i) ⟨⟨xl.trans li.le,it⟩,e⟩).lt_of_ne
    (s.diff_alt s.v.faithful ll.le li (it.trans s.tr.le) (b.same.symm.trans e.symm)).symm

end
end Tame.Level
end

/-! ## Intrexagon.HighChoice -/
section

/-!
# An upper cut opposed by strictly forward straddlers

The forward guard is minimized only after choosing the highest point.
Any backward guard reaching past it gives an immediate covering pair.
Otherwise the exclusions are valid also at the endpoints used in
subsequent comparisons.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Covered (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l t r R : ℝ) :=
  ∃ a d, Guards J K p m L a l t d r R ∧ r ≤ d

structure UpperShort (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L a l t r R : ℝ) : Prop where
  high : UpperCut J K p L l t
  first : FirstF J K p m L l t R a r
  noB : ∀ i ∈ Ico l t, ∀ j ∈ Icc r R, ¬ StraddleB J K p m i j

variable {J : Camera} {K : Knot} {p L l a t R r : ℝ} {m : Mode}

theorem Stable.opposed (s : Stable J K p L t R)
    (hi : UpperFrom J K p t (𝓝[<] t)) (f : Across t (StraddleF J K p m))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w),
      Covered J K p m L l t r R ∨ ∃ a, UpperShort J K p m L a l t r R := by
  obtain ⟨i,⟨mi,it⟩,j,⟨tj,jm⟩,g⟩ := f _ (max_lt s.lt ut) _ (lt_min s.tr tw)
  obtain ⟨l,⟨ml,lt⟩,high⟩ := s.highest hi it
  have il := (max_lt_iff.mp ml).2
  have lm := mi.trans il
  have ij : (i,j) ∈ Fset J K p m L l t R :=
    ⟨⟨(max_lt_iff.mp mi).1.le,il.le⟩,⟨tj,(lt_min_iff.mp jm).1.le⟩,g⟩
  obtain ⟨a,r,first⟩ := FirstF.of_compact (s.Fcompact s.v s.fail s.left lt) ⟨_,ij⟩
  obtain ⟨⟨la,al⟩,⟨tr,rr⟩,q⟩ := first.mem
  have rm := (first.first _ _ ij).trans_lt jm
  by_cases non : ∀ x ∈ Ico l t, ∀ y ∈ Icc r R, ¬ StraddleB J K p m x y
  · exact ⟨l,⟨lm,lt⟩,r,⟨tr,rm⟩,Or.inr ⟨a,high,first,non⟩⟩
  push Not at non
  obtain ⟨x,⟨lx,xt⟩,y,⟨ry,yr⟩,b⟩ := non
  exact ⟨x,⟨lm.trans_le lx,xt⟩,r,⟨tr,rm⟩,Or.inl
    ⟨a,y,⟨la,al.trans lx,xt,tr.le.trans ry,tr,yr,rr,b,q⟩,ry⟩⟩

theorem Stable.twins (s : Stable J K p L t R)
    (hi : UpperFrom J K p t (𝓝[<] t)) (hj : UpperFrom J K p t (𝓝[>] t))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), UpperCut J K p L l t ∧
      UpperCut J K.back (-p) (backwards R) (backwards r) (backwards t) := by
  obtain ⟨l,ml,cl⟩ := s.highest hi ut
  obtain ⟨i,⟨mi,it⟩,ci⟩ := s.back.highest (hj.back s.v)
    (show backwards w < backwards t from sub_lt_sub_left tw _)
  obtain ⟨ri,wi⟩ := max_lt_iff.mp mi
  exact ⟨l,ml,backwards i,⟨lt_sub_comm.mp it,lt_min (sub_lt_comm.mp ri)
    (sub_lt_comm.mp wi)⟩,cl,by rwa [back_back]⟩

end
end Tame.Level
end

/-! ## Intrexagon.NoAcross -/
section

/-!
# From absence of approaching straddlers to a closed interval

The outer endpoints are included in the exclusions. The center is
treated separately by a height test, with exactly the flat, lower
right exception when only one sign is present.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Missing (D : ℝ → ℝ → Prop) (L t R : ℝ) : Prop :=
  ∀ i ∈ Ico L t, ∀ j ∈ Ioc t R, ¬ D i j

structure OrderedSides (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t R : ℝ) : Prop
    extends Target J K p L t R where
  share : ∀ i ∈ Icc L R, Shares (signal J K p) t i
  noB : Missing (StraddleB J K p m) L t R
  left : ∀ i ∈ Ico L t, proj J K p i = proj J K p t → alt J K p i < alt J K p t
  right : ∀ i ∈ Ioc t R, proj J K p i = proj J K p t →
    alt J K p t < alt J K p i ∨
      (alt J K p i < alt J K p t ∧ Flat (signal J K p) i ∧ t ∉ bothSet (signal J K p))

variable {J : Camera} {K : Knot} {p L t R l r : ℝ} {m : Mode} {D : ℝ → ℝ → Prop}

theorem missing_of_not_across (h : ¬ Across t D) :
    ∃ a < t, ∃ b > t, ∀ i ∈ Ioo a t, ∀ j ∈ Ioo t b, ¬ D i j := by
  unfold Across at h
  push Not at h
  exact h

theorem Chosen.orderedSides (v : Chosen J K p t)
    (l : ¬ UpperFrom J K p t (𝓝[<] t)) (r : ¬ LowerFrom J K p t (𝓝[>] t))
    (n : ¬ Across t (StraddleB J K p m)) :
    ∃ L R, OrderedSides J K p m L t R := by
  obtain ⟨a,at',b,tb,z⟩ := missing_of_not_across n
  obtain ⟨L,R,s,sh,A,B⟩ := v.target ((not_frequently.mp l).and
    (show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo a t from Ioo_mem_nhdsLT at')) ((not_frequently.mp r).and
    (show ∀ᶠ i in 𝓝[>] t, i ∈ Ioo t b from Ioo_mem_nhdsGT tb))
  refine ⟨L,R,s,sh,fun i hi j hj => z i (A i hi).2 j (B j hj).2,?_,?_⟩
  · intro i hi eq
    have m := v.mate (s.live _ ⟨hi.1,hi.2.le.trans s.tr.le⟩) eq
    exact (s.diff_alt v.faithful hi.1 hi.2 s.tr.le eq).lt_or_gt.resolve_right
      fun up => (A i hi).1 ⟨_,by rw [← on_alt v.mark]; exact up,m⟩
  intro i hi eq
  rcases (s.diff_alt v.faithful s.lt.le hi.1 hi.2 eq.symm).lt_or_gt with up|lo
  · exact Or.inl up
  have im : i ∈ Icc L R := ⟨s.lt.le.trans hi.1.le,hi.2⟩
  have site := v.mate (s.live _ im) eq
  have nfull : ¬ Full (signal J K p) i t :=
    fun f => (B i hi).1 ⟨⟨_,by rw [← on_alt v.mark]; exact lo,site⟩,f⟩
  exact Or.inr ⟨lo,by_contra fun e => nfull ((sh i im).full e),
    fun e => nfull (full_of_both e)⟩

theorem Stable.shrink (s : Stable J K p L t R) (ll : L ≤ l) (lt : l < t)
    (tr : t < r) (rr : r ≤ R) (rat : ∃ a b : ℚ, l = (a:ℝ) ∧ r = (b:ℝ)) : Stable J K p l t r := by
  have sub := Icc_subset_Icc ll rr
  exact ⟨⟨⟨lt,tr,rr.trans_lt s.rp,s.pl.trans_le (by gcongr),fun i h => s.live _ (sub h)⟩,s.v,
    s.fail,rat,fun i h => s.left i ⟨ll.trans h.1,h.2⟩,fun i h => s.right i ⟨h.1,h.2.trans rr⟩⟩,
    s.positive.shrink ll rr,s.negative.shrink ll rr,fun i h => s.share _ (sub h),
    fun x h => (s.lside x h).imp_right fun z i hi => z i ⟨ll.trans_lt hi.1,hi.2⟩,
    fun x h => (s.rside x h).imp_right fun z i hi => z i ⟨hi.1,hi.2.trans_le rr⟩,
    fun z i hi => s.flat_left ((s.lside l lt).resolve_left fun ⟨x,m,n⟩ => n (z x m))
      i ⟨ll.trans hi.1,hi.2⟩,
    fun z i hi => s.flat_right ((s.rside r tr).resolve_left fun ⟨x,m,n⟩ => n (z x m))
      i ⟨hi.1,hi.2.trans rr⟩⟩

theorem Stable.without (s : Stable J K p L t R) (f : ¬ Across t (StraddleF J K p m))
    (b : ¬ Across t (StraddleB J K p m)) :
    ∃ l r, Stable J K p l t r ∧ Missing (StraddleF J K p m) l t r ∧
      Missing (StraddleB J K p m) l t r := by
  obtain ⟨a,at',c,tc,F⟩ := missing_of_not_across f
  obtain ⟨u,ut,v,tv,B⟩ := missing_of_not_across b
  obtain ⟨l,ml,lt⟩ := exists_rat_btwn (max_lt s.lt (max_lt at' ut))
  obtain ⟨r,tr,rm⟩ := exists_rat_btwn (lt_min s.tr (lt_min tc tv))
  obtain ⟨ll,al,ul⟩ := (max_lt_iff.mp ml).imp_right max_lt_iff.mp
  obtain ⟨rr,rc,rv⟩ := (lt_min_iff.mp rm).imp_right lt_min_iff.mp
  exact ⟨l,r,s.shrink ll.le lt tr rr.le ⟨l,r,rfl,rfl⟩,
    fun i hi j hj => F _ ⟨al.trans_le hi.1,hi.2⟩ _ ⟨hj.1,hj.2.trans_lt rc⟩,
    fun i hi j hj => B _ ⟨ul.trans_le hi.1,hi.2⟩ _ ⟨hj.1,hj.2.trans_lt rv⟩⟩

end
end Tame.Level
end

/-! ## Intrexagon.ReverseCuts -/
section

/-!
# Reversing the chosen cut data

Reversal changes no spatial point. For a three-piece comparison we
pull back the two exterior sets by the same map, so their labels
stay attached to the spatial pieces.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

variable {J : Camera} {K : Knot} {p L t R i : ℝ} {m : Mode}

theorem Across.back_B (h : Across t (StraddleB J K p m)) :
    Across (backwards t) (StraddleF J K.back (-p) m) := by
  apply Across.reverse
  exact h.mono fun _ _ q => q.back

theorem LowFlat.back (h : LowFlat J K p t i) :
    LowFlat J K.back (-p) (backwards t) (backwards i) := by
  intro e
  simp only [proj,alt,back_ray] at e ⊢
  obtain ⟨lt,f,n⟩ := h e
  refine ⟨lt,f.back,?_⟩
  intro b
  obtain ⟨z,a,c⟩ := b
  rw [back_signal] at z
  exact n ⟨z,by simpa only [back_twice,neg_neg,back_back] using back_plus a,
    by simpa only [back_twice,neg_neg,back_back] using back_minus c⟩

theorem Secluded.back (s : Secluded J K p L t R) :
    Secluded J K.back (-p) (backwards R) (backwards t) (backwards L) := by
  refine ⟨s.toClearArc.back,?_,?_,?_⟩
  · intro i mi
    have h := s.rightFlat (backwards i) (reverse_ico mi)
    simpa only [back_back] using h.back
  · intro i mi
    have h := s.leftFlat (backwards i) (reverse_ioc mi)
    simpa only [back_back] using h.back
  intro i mi
  have h := s.share (backwards i) (reverse_icc mi)
  simpa only [back_back] using h.back

theorem proj_backwards (J : Camera) (K : Knot) (p i : ℝ) :
    proj J K.back (-p) (backwards i) = proj J K p i := by simp only [proj,alt,back_ray]

theorem reverse_proj (J : Camera) (K : Knot) (p i : ℝ) :
    proj J K.back (-p) i = proj J K p (backwards i) := by simp only [proj,alt,reverse_ray]

theorem split_back (s : Split J K p) : Split J K.back (-p) := by
  intro a b ab ba ha hb e
  have A : ((-1-a : ℚ) : ℝ) = backwards a := by simp [backwards]
  have B : ((-1-b : ℚ) : ℝ) = backwards b := by simp [backwards]
  apply s (-1-b) (-1-a) (by rw [A,B]; exact back_order ab)
    (by rwa [A,B,back_span])
  · rw [B]; rwa [front,reverse_ray] at hb
  · rw [A]; rwa [front,reverse_ray] at ha
  rw [A,B]
  simp only [reverse_proj] at e
  exact e.symm

end
end Tame.Level
end

/-! ## Intrexagon.CutMotion -/
section

/-!
# Small motions of fixed cuts

The three-piece order permits an arbitrary compact division of the
exterior. It is invariant under reversal. The four-piece order uses
an oriented comparison of halves, so in that case we reverse the
final enclosing box instead.
-/
namespace Tame.Stack
open Set Placed Level Turn Support
noncomputable section

variable {k : ℝ → Strip} {L l r R : ℝ} {P Q : Set ℝ}

theorem back_icc (a b : ℝ) : backwards '' Icc (backwards b) (backwards a) = Icc a b := by
  apply Subset.antisymm
  · simpa only [back_back] using back_order.antitone.image_Icc_subset
      (a := backwards b) (b := backwards a)
  exact fun i m => ⟨backwards i,back_order.antitone.mapsTo_Icc m,back_back _⟩

theorem WholeBefore.reverse (h : WholeBefore (k ∘ backwards) P Q) :
    WholeBefore k (backwards '' P) (backwards '' Q) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact h a ha b hb

theorem ThreeOrder.reverse (h : ThreeOrder (k ∘ backwards)
    (backwards R) (backwards r) (backwards l) (backwards L)) :
    ThreeOrder k L l r R := by
  obtain ⟨P,Q,cp,cq,eq,d,A,B,C⟩ := h
  have c := back_cont
  have e : Function.Injective backwards := Function.LeftInverse.injective back_back
  refine ⟨_,_,cp.image c,cq.image c,?_,?_,?_,?_,C.reverse⟩
  · rw [← image_union,eq,image_union,back_icc,back_icc,union_comm]
  · apply disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,v⟩
    exact disjoint_left.mp d hi (e v ▸ hj)
  · simpa only [back_icc] using A.reverse
  simpa only [back_icc] using B.reverse

end
end Tame.Stack

namespace Tame.Level
open Set Filter Topology Placed Chord Stack Turn Support
noncomputable section

def Movable (J : Camera) (K : Knot) (p L l r R : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧
    ThreeOrder (M ∘ Chord.image J K p) L l r R

variable {J : Camera} {K : Knot} {p L l t r R : ℝ}

theorem unturn_image (J : Camera) (K : Knot) (p i : ℝ) :
    Chord.image J K.back (-p) i = Chord.image J K p (backwards i) := by
  simp only [Chord.image,proj,alt,reverse_ray]

theorem Movable.reverse (h : Movable J K.back (-p) (backwards R) (backwards r)
    (backwards l) (backwards L)) : Movable J K p L l r R := by
  intro δ pos
  obtain ⟨M,a,b,c⟩ := h δ pos
  refine ⟨M,a,b,ThreeOrder.reverse ?_⟩
  have e : Chord.image J K.back (-p) = Chord.image J K p ∘ backwards := by
    exact funext (unturn_image J K p)
  rw [e] at c
  exact c

theorem Target.box_three (s : Target J K p L t R) (v : Chosen J K p t) (sp : Split J K p)
    (h : ∀ u < t, ∀ w > t, ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w),
      Movable J K p L l r R) : View.BoxAt K t := by
  apply sp.box v.faithful s.lt s.tr s.short s.live
  intro δ pos
  obtain ⟨l,⟨ml,lt⟩,r,⟨tr,rm⟩,a⟩ := h (t-δ) (by linarith) (t+δ) (by linarith)
  obtain ⟨M,ap,b,c⟩ := a δ pos
  exact ⟨l,⟨(max_lt_iff.mp ml).2,lt⟩,r,⟨tr,(lt_min_iff.mp rm).2⟩,M,ap,b,Or.inl c⟩

/-- An ordinary terminal adjustment may replace either cut by a closer
one, without crossing the center. -/
def Inward (J : Camera) (K : Knot) (p L l t r R : ℝ) :=
  ∃ x ∈ Ico l t, ∃ y ∈ Ioc t r, Movable J K p L x y R

theorem Movable.inward (h : Movable J K p L l r R) (lt : l < t) (tr : t < r) :
    Inward J K p L l t r R := ⟨l,⟨le_rfl,lt⟩,r,⟨tr,le_rfl⟩,h⟩

theorem Inward.reverse (h : Inward J K.back (-p) (backwards R) (backwards r)
    (backwards t) (backwards l) (backwards L)) : Inward J K p L l t r R := by
  obtain ⟨x,mx,y,my,m⟩ := h
  refine ⟨backwards y,reverse_ioc my,backwards x,reverse_ico mx,Movable.reverse ?_⟩
  rwa [back_back,back_back]

theorem Target.box_inward (s : Target J K p L t R) (v : Chosen J K p t) (sp : Split J K p)
    (h : ∀ u < t, ∀ w > t, ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w),
      Inward J K p L l t r R) : View.BoxAt K t := by
  apply s.box_three v sp
  intro u ut w tw
  obtain ⟨l,⟨ml,_⟩,r,⟨_,rm⟩,x,⟨lx,xt⟩,y,⟨ty,yr⟩,mov⟩ := h u ut w tw
  exact ⟨x,⟨ml.trans_le lx,xt⟩,y,⟨ty,yr.trans_lt rm⟩,mov⟩

end
end Tame.Level
end

/-! ## Intrexagon.FirstMotion -/
section

/-!
# One fixed change of coordinates before imposing smallness

An ambient displacement which separates the halves need not be small.
Fix it first. The cylinder and its clearance are chosen in the new
coordinates. It suffices to keep the new central fiber thin.
-/
namespace Tame.Stack
open Set Turn PL
noncomputable section

def Prepared (k : ℝ → Strip) (L t R : ℝ) :=
  ∃ F : Strip ≃ₜ Strip, Made F ∧ Thin (F ∘ k) (Icc L R) (F (k t)).2 ∧
    CanOrder (F ∘ k) L t R

variable {k : ℝ → Strip} {L t R : ℝ} {F : Strip ≃ₜ Strip}

theorem Prepared.of_preserved (a : Made F) (h : Thin k (Icc L R) (k t).2)
    (p : ∀ i ∈ Icc L R, (F (k i)).2 = (F (k t)).2 → (k i).2 = (k t).2)
    (c : CanOrder (F ∘ k) L t R) : Prepared k L t R := by
  refine ⟨F,a,?_,c⟩
  intro i hi j hj ij b d
  obtain ⟨w,m,n⟩ := h _ hi _ hj ij (p _ hi b) (p _ hj d)
  exact ⟨w,m,fun e => n (p _ ⟨hi.1.trans m.1.le,m.2.le.trans hj.2⟩ e)⟩

theorem Prepared.box {G : Space ≃ₜ Strip} {K : Knot} (h : Prepared k L t R)
    (g : Made G) (e : EqOn (trace G K) k (Icc L R)) (lt : L < t) (tr : t < R)
    (len : R < L+1) : View.BoxAt K t := by
  obtain ⟨F,a,thin,c⟩ := h
  have eq : EqOn (trace (G.trans F) K) (F ∘ k) (Icc L R) :=
    fun _ hi => congrArg F (e hi)
  have localArc : LocalArc (G.trans F) K L t R := by
    refine ⟨g.trans a,lt,tr,len,?_⟩
    intro i hi j hj ij b d
    have te := eq (show t ∈ Icc L R from ⟨lt.le,tr.le⟩)
    rw [eq hi,te] at b
    rw [eq hj,te] at d
    obtain ⟨w,m,n⟩ := thin _ hi _ hj ij b d
    refine ⟨w,m,?_⟩
    rw [eq (show w ∈ Icc L R from ⟨hi.1.trans m.1.le,m.2.le.trans hj.2⟩),te]
    exact n
  exact localArc.box (c.transfer eq.symm lt tr)

end
end Tame.Stack

namespace Tame.Level
open Set Placed Chord Stack
noncomputable section
variable {J : Camera} {K : Knot} {p L t R : ℝ}

theorem Target.prepared (s : Target J K p L t R) (v : Chosen J K p t)
    (h : Prepared (Chord.image J K p) L t R) : View.BoxAt K t := by
  obtain ⟨G,g,e⟩ := chart v.faithful (s.lt.trans s.tr).le s.live
  exact h.box g (fun _ hi => e _ hi) s.lt s.tr s.short

end
end Tame.Level
end

/-! ## Intrexagon.MotionCases -/
section

/-!
# Fixed comparisons still needed in the planar cases

The two upper cuts can be chosen independently. With one upper cut
and a forward straddler, only an upper short case and the covering
case are needed. Without upper returns, use the finite construction
and allow reversal for the short case.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord Stack
noncomputable section

structure Comparisons (J : Camera) (K : Knot) (p t : ℝ) (m : Mode) : Prop where
  cover : ∀ {L l r R}, ClearArc J K p L t R → L < l → r < R →
    Covered J K p m L l t r R → Inward J K p L l t r R
  short : ∀ {L l r R a d}, Secluded J K p L t R → L < l → r < R →
    Short J K p m L a l t d r R → (proj J K p l ≠ proj J K p r ∨ Quiet J K p t (proj J K p l)) →
    Inward J K p L l t r R
  upper : ∀ {L l r R a}, Stable J K p L t R → L < l → l < t → r < R →
    UpperShort J K p m L a l t r R → Inward J K p L l t r R
  twins : ∀ {L l r R}, Stable J K p L t R → Missing (StraddleF J K p m) L t R →
    Missing (StraddleB J K p m) L t R → L < l → l < t → t < r → r < R →
    UpperCut J K p L l t → UpperCut J K.back (-p) (backwards R) (backwards r) (backwards t) →
    Inward J K p L l t r R

variable {J : Camera} {K : Knot} {p L l t r R : ℝ} {m : Mode}

theorem Comparisons.shape (h : Comparisons J K p t m)
    (rev : Comparisons J K.back (-p) (backwards t) m) (s : Secluded J K p L t R)
    (ll : L < l) (rr : r < R) (sh : Shape J K p m L l t r R (Quiet J K p t)) :
    Inward J K p L l t r R := by
  rcases sh with c|⟨a,d,g,u⟩|⟨a,d,g,u⟩
  · exact h.cover s.toClearArc ll rr c
  · exact h.short s ll rr g u
  apply Inward.reverse
  exact rev.short s.back (sub_lt_sub_left rr _) (sub_lt_sub_left ll _) g
    (Or.inl (by simpa only [proj,alt,back_ray] using u.symm))

theorem Comparisons.opposed (h : Comparisons J K p t m) (sp : Split J K p)
    (s : Stable J K p L t R) (hi : UpperFrom J K p t (𝓝[<] t))
    (f : Across t (StraddleF J K p m)) : View.BoxAt K t := by
  apply s.box_inward s.v sp
  intro u ut w tw
  obtain ⟨x,xm,y,ym,g⟩ := s.opposed hi f ut tw
  have lx := (max_lt_iff.mp xm.1).1
  have yr := (lt_min_iff.mp ym.2).1
  refine ⟨x,xm,y,ym,?_⟩
  rcases g with c|⟨a,z⟩
  · exact h.cover s.toClearArc lx yr c
  exact h.upper s lx xm.2 yr z

theorem Comparisons.box (h : Comparisons J K p t m)
    (rev : Comparisons J K.back (-p) (backwards t) m) (v : Chosen J K p t) (sp : Split J K p)
    (ordered : ∀ {L R}, OrderedSides J K p m L t R → View.BoxAt K t)
    (back : ∀ {L R}, OrderedSides J K.back (-p) m L (backwards t) R →
      View.BoxAt K.back (backwards t))
    (fail : ¬ View.BoxAt K t) (f : Forms J K p t m) : View.BoxAt K t := by
  cases f with
  | ordered no left right =>
    obtain ⟨L,R,s⟩ := v.orderedSides left right no
    exact ordered s
  | reversed no right left =>
    have a : ¬ UpperFrom J K.back (-p) (backwards t) (𝓝[<] (backwards t)) := by
      intro x
      have b := (back_nhds (backwards t)).2.frequently
        (p := Higher J K.back.back (- -p) (planeSites J K.back (-p) (backwards t)).1
          (planeSites J K.back (-p) (backwards t)).2) (x.mono fun _ u => u.back)
      rw [site_eq (back_on v.mark)] at b
      exact right (by simpa only [UpperFrom,back_twice,neg_neg,back_back] using b)
    have b : ¬ LowerFrom J K.back (-p) (backwards t) (𝓝[>] (backwards t)) :=
      fun x => left (by simpa only [back_twice,neg_neg,back_back] using x.back v.back)
    have c : ¬ Across (backwards t) (StraddleB J K.back (-p) m) :=
      fun x => no (by simpa only [back_twice,neg_neg,back_back] using x.back_B)
    obtain ⟨L,R,s⟩ := v.back.orderedSides a b c
    exact View.box_back_iff.mp (back s)
  | high l r all =>
    obtain ⟨_,_,s⟩ := v.stable fail l r
    obtain ⟨f,b,x,y⟩ := all
    obtain ⟨_,_,s',F,B⟩ := s.without f b
    apply s'.box_inward v sp
    intro u ut w tw
    obtain ⟨i,mi,j,mj,c,d⟩ := s'.twins x y ut tw
    exact ⟨i,mi,j,mj,h.twins s' F B (max_lt_iff.mp mi.1).1 mi.2 mj.1 (lt_min_iff.mp mj.2).1 c d⟩
  | forward l r f hi =>
    obtain ⟨_,_,s⟩ := v.stable fail l r
    exact h.opposed sp s hi f
  | backward l r b hi =>
    obtain ⟨_,_,s⟩ := v.stable fail l r
    exact View.box_back_iff.mp (rev.opposed (split_back sp) s.back (hi.back v) b.back_B)
  | remaining l r both left right =>
    obtain ⟨L,R,s⟩ := v.secluded fail l r left right
    apply s.box_inward v sp
    intro u ut w tw
    obtain ⟨i,mi,j,mj,g⟩ := s.choose both.2 both.1 ut tw
    exact ⟨i,mi,j,mj,h.shape rev s (max_lt_iff.mp mi.1).1 (lt_min_iff.mp mj.2).1 g⟩


end
end Tame.Level
end

/-! ## Intrexagon.SharedGap -/
section

/-!
# A connected family with a common initial sign

No enumeration of the extreme levels is needed. On a connected
family of bad pairs, each nonzero signed level is both open and
closed. At level zero we have to rule out the diagonal separately.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

theorem locally_constant_on {α : Type} [TopologicalSpace α] {s : Set α}
    (c : IsPreconnected s) {P : α → Prop}
    (h : ∀ a ∈ s, ∀ᶠ b in 𝓝 a, b ∈ s → (P b ↔ P a))
    {x : α} (xs : x ∈ s) (p : P x) : ∀ y ∈ s, P y := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp c
  have lc : IsLocallyConstant (fun a : s => P a) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    filter_upwards [(continuous_subtype_val.tendsto a).eventually (h a a.property)]
      with b hb using propext (hb b.property)
  exact fun y ys => (lc.apply_eq_of_preconnectedSpace ⟨x,xs⟩ ⟨y,ys⟩).mp p

def SameGap (g : ℝ → ℝ) (x y : Times) :=
  ∀ u, g u ≠ 0 → (u ∈ Ioo x.1 x.2 ↔ u ∈ Ioo y.1 y.2)

variable {g : ℝ → ℝ} {x y : Times} {S : Set Times}

theorem SameGap.neg (h : SameGap g x y) : SameGap (-g) x y :=
  fun u hu => h u (by simpa using hu)

theorem SameGap.initial (h : SameGap g x y) (f : Initial g x.1 x.2) :
    Initial g y.1 y.2 := by
  obtain ⟨u,hu,nu⟩ := f.1
  refine ⟨⟨u,(h u nu).mp hu,nu⟩,?_⟩
  rintro r ⟨_,ry⟩ ⟨v,⟨yv,vr⟩,nv⟩
  obtain ⟨xv,vx⟩ := (h v nv).mpr ⟨yv,vr.trans_le ry⟩
  have vm := lt_min vr vx
  obtain ⟨w,⟨xw,wm⟩,pw⟩ := f.2 (min r x.2) ⟨xv.trans vm,min_le_right _ _⟩
    ⟨v,⟨xv,vm⟩,nv⟩
  have wy := (h w pw.ne').mp ⟨xw,wm.trans_le (min_le_right _ _)⟩
  exact ⟨w,⟨wy.1,wm.trans_le (min_le_left _ _)⟩,pw⟩

theorem same_gap (c : IsPreconnected S) (z : ∀ a ∈ S, g a.1 = 0 ∧ g a.2 = 0)
    (xs : x ∈ S) (ys : y ∈ S) : SameGap g x y := by
  have both (a b : Times) (ha : a ∈ S) (hb : b ∈ S)
      (u : ℝ) (n : g u ≠ 0) (m : u ∈ Ioo a.1 a.2) : u ∈ Ioo b.1 b.2 := by
    constructor
    · by_contra! bu
      obtain ⟨w,ws,rfl⟩ := (c.image Prod.fst continuous_fst.continuousOn).ordConnected.out
        (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) (show u ∈ Icc a.1 b.1 from ⟨m.1.le,bu⟩)
      exact n (z w ws).1
    by_contra! ub
    obtain ⟨w,ws,rfl⟩ := (c.image Prod.snd continuous_snd.continuousOn).ordConnected.out
      (mem_image_of_mem _ hb) (mem_image_of_mem _ ha) (show u ∈ Icc b.2 a.2 from ⟨ub,m.2.le⟩)
    exact n (z w ws).2
  exact fun u n => ⟨both x y xs ys u n,both y x ys xs u n⟩

variable {J : Camera} {K : Knot} {p L t R k : ℝ} {m : Mode}

theorem Target.faithful_track (h : Target J K p L t R) (v : Faithful J) :
    Flow.Track (Chord.image J K p) L t R := by
  obtain ⟨H,_,a⟩ := chart v (h.lt.le.trans h.tr.le) h.live
  refine ⟨h.lt,h.tr,(H.continuous.comp K.continuous).continuousOn.congr
    (fun i hi => (a i hi).symm),?_⟩
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|e|l
  · exact (h.diff_alt v hi.1 l hj.2 (congrArg Prod.snd eq) (congrArg Prod.fst eq)).elim
  · exact e
  exact (h.diff_alt v hj.1 l hi.2 (congrArg Prod.snd eq.symm) (congrArg Prod.fst eq.symm)).elim

theorem Target.track (h : Target J K p L t R) (v : Chosen J K p t) :
    Flow.Track (Chord.image J K p) L t R :=
  h.faithful_track v.faithful

abbrev errors (J : Camera) (K : Knot) (p L t R : ℝ) :=
  faults (Chord.image J K p) L t R

theorem Target.bond (h : Target J K p L t R)
    (a : x ∈ errors J K p L t R) : Bond J K p x.2 x.1 :=
  ⟨h.live _ (Icc_subset_Icc_left h.lt.le (Ioc_subset_Icc_self a.1.2)),
   h.live _ (Icc_subset_Icc_right h.tr.le (Ico_subset_Icc_self a.1.1)),a.2.1.symm,a.2.2⟩

theorem OrderedSides.inactive (h : OrderedSides J K p m L t R)
    (a : x ∈ errors J K p L t R) (e : ordinate J K p x.1 = k) (s : Signed m k) :
    ¬ Active (level J K p k) x.1 x.2 :=
  fun r => h.noB _ a.1.1 _ a.1.2 ((h.bond a).act e s r)

theorem OrderedSides.pinned (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (c : IsPreconnected S) (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (xs : x ∈ S) (e : ordinate J K p x.1 = k) (s : Signed m k) (nz : k ≠ 0) :
    ∀ y ∈ S, ordinate J K p y.1 = k := by
  have zero : ordinate J K p t = 0 := by rw [ordinate,on_proj v.mark]
  refine locally_constant_on c (P := fun y => ordinate J K p y.1 = k) ?_ xs e
  intro y ys
  have live : front J K p y.1 := by
    rcases inc ys with rfl|z
    · exact on_front v.mark
    exact (h.bond z).high
  by_cases onk : ordinate J K p y.1 = k
  · have ne : y ≠ (t,t) := by rintro rfl; exact nz (onk.symm.trans zero)
    have a := (inc ys).resolve_left ne
    have b := h.bond a
    have nf : ¬ Full (level J K p k) y.2 y.1 :=
      fun f => h.inactive a onk s (active_of_full f (v.cross_gap fail a.1.1.2 a.1.2.1 k))
    filter_upwards [pin_level b.high b.low nf, eventually_ne_nhds ne] with w u g ws
    exact iff_of_true (u (h.bond ((inc ws).resolve_left g))) onk
  have lim : Tendsto (fun w : Times => ordinate J K p w.1) (𝓝 y) (𝓝 (ordinate J K p y.1)) :=
    (live.near tendsto_const_nhds (continuous_fst.tendsto y)).2.2.snd_nhds
  filter_upwards [lim.eventually (eventually_ne_nhds onk)] with w z _
  exact iff_of_false z onk

theorem OrderedSides.same_gap (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (c : IsPreconnected S)
    (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (lev : ∀ w ∈ S, ordinate J K p w.1 = k) (xs : x ∈ S) (ys : y ∈ S) :
    SameGap (level J K p k) x y := by
  refine Tame.Level.same_gap c ?_ xs ys
  intro w ws
  have e := lev w ws
  rcases inc ws with rfl|a
  · exact ⟨(on_front v.mark).level_iff.mpr e,(on_front v.mark).level_iff.mpr e⟩
  have b := h.bond a
  exact ⟨b.high.level_iff.mpr e,b.low.level_iff.mpr (b.on.trans e)⟩

/-- No connected family on a common level can meet the diagonal
as well as containing a strict pair. -/
theorem OrderedSides.no_diagonal (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (c : IsPreconnected S) (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (lev : ∀ w ∈ S, ordinate J K p w.1 = k) (xs : x ∈ S)
    (a : x ∈ errors J K p L t R) : S ⊆ errors J K p L t R := by
  intro y ys
  rcases inc ys with rfl|z
  · obtain ⟨u,m,n⟩ := v.cross_gap fail a.1.1.2 a.1.2.1 k
    have bad := (h.same_gap v c inc lev xs ys u n).mp m
    exact (lt_irrefl t (bad.1.trans bad.2)).elim
  exact z

end
end Tame.Level
end

/-! ## Intrexagon.MissedDirection -/
section

/-!
# The ray missing from an entire signed component
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

variable {J : Camera} {K : Knot} {p L t R k : ℝ} {m : Mode}
  {x : Times} {S : Set Times}

theorem Bond.ray (b : Bond J K p x.2 x.1) {U : Z} (ne : U ≠ 0)
    (r : x ∈ closure (aiming (Chord.image J K p) U)) :
    Fixed J K p x.2 x.1 U := by
  obtain ⟨v,cv,ok⟩ := exists_seq_forall_of_frequently (mem_closure_iff_frequently.mp r)
  choose a pos eq using (show ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧
    proj J K p (v n).2 = proj J K p (v n).1 + a • U from ok)
  have lim : Tendsto (fun n => ‖proj J K p (v n).2 - proj J K p (v n).1‖ / ‖U‖)
      atTop (𝓝 (‖proj J K p x.2 - proj J K p x.1‖ / ‖U‖)) :=
    (((b.low.near tendsto_const_nhds cv.snd_nhds).2.2.sub
      (b.high.near tendsto_const_nhds cv.fst_nhds).2.2).norm).div_const _
  rw [b.same,sub_self,norm_zero,zero_div] at lim
  have ca : Tendsto a atTop (𝓝 0) := by
    refine lim.congr fun n => ?_
    rw [eq n,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (pos n),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr ne)]
  exact ⟨_,_,a,fun _ => U,cv.snd_nhds,cv.fst_nhds,ca,tendsto_const_nhds,
    Eventually.of_forall fun n => ⟨pos n,eq n⟩⟩

theorem Bond.missing (b : Bond J K p x.2 x.1) (f : ¬ OrdinaryFull J K p x.2 x.1) :
    ∃ n : Dir, x ∉ closure (aiming (Chord.image J K p) n.val) := by
  by_contra! allr
  apply f
  apply all_of_strict
  intro U hy
  have nz : U ≠ 0 := fun q => hy (by rw [q]; rfl)
  have pos := norm_pos_iff.mpr nz
  let n : Dir := ⟨‖U‖⁻¹ • U,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']⟩
  apply b.ray nz
  apply closure_mono _ (allr n)
  rintro y ⟨a,pa,eq⟩
  exact ⟨a * ‖U‖⁻¹,mul_pos pa (inv_pos.mpr pos),by rw [mul_smul]; exact eq⟩

theorem OrderedSides.signed_direction (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (c : IsPreconnected S) (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (lev : ∀ w ∈ S, ordinate J K p w.1 = k) (s : Signed m k) (xs : x ∈ S)
    (a : x ∈ errors J K p L t R) :
    ∃ n : Dir, S ⊆ (closure (aiming (Chord.image J K p) n.val))ᶜ := by
  have sub := h.no_diagonal v fail c inc lev xs a
  have gap := v.cross_gap fail a.1.1.2 a.1.2.1 k
  rcases initial_choice gap with i|i
  · refine ⟨⟨(0,1),by simp [Prod.norm_def]⟩,?_⟩
    intro y ys hit
    have b := h.bond (sub ys)
    exact h.inactive (sub ys) (lev y ys) s (Or.inl ⟨(h.same_gap v c inc lev xs ys).initial i,
      fixed_up b.low b.high (b.ray (U := (0,1)) (by simp) hit) one_pos⟩)
  refine ⟨⟨(0,-1),by simp [Prod.norm_def]⟩,?_⟩
  intro y ys hit
  have b := h.bond (sub ys)
  exact h.inactive (sub ys) (lev y ys) s (Or.inr ⟨(h.same_gap v c inc lev xs ys).neg.initial i,
    fixed_down b.low b.high (b.ray (U := (0,-1)) (by simp) hit) neg_one_lt_zero⟩)

end
end Tame.Level
end

/-! ## Intrexagon.ViewerChords -/
section

/-!
# Opposite secants at generic viewers

The image need not have a tangent or even contain an arc.
-/
namespace Tame.Graph
open Set Filter Topology Metric TopologicalSpace Ray
noncomputable section

variable {Y : Type} [MetricSpace Y] [SecondCountableTopology Y]
  {P : Y → Space} {p : Y} {h : Space}

def EscapesLines (P : Y → Space) :=
  ∀ W : Set Y, IsOpen W → W.Nonempty → ∀ a v : Space, ∃ q ∈ W, P q ∉ axisLine a v

def chord (P : Y → Space) (p : Y) (w : Y × ℝ × Space) :=
  0 < w.2.1 ∧ P w.1 - P p = w.2.1 • w.2.2

def Secant (P : Y → Space) (p : Y) (h : Space) :=
  ∃ (q : ℕ → Y) (δ : ℕ → ℝ) (v : ℕ → Space), Tendsto q atTop (𝓝 p) ∧
    Tendsto δ atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 h) ∧
    ∀ n, 0 < δ n ∧ P (q n) - P p = δ n • v n

def TwoSecants (P : Y → Space) (p : Y) :=
  ∃ h : Space, h ≠ 0 ∧ Secant P p h ∧ Secant P p (-h)

omit [SecondCountableTopology Y] in
theorem chord_open (c : Continuous P) (W : Set (Y × ℝ × Space)) (o : IsOpen W) :
    IsOpen {p | ∃ w ∈ W, chord P p w} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨⟨q,d,v⟩,m,pd,e⟩
  change 0 < d at pd
  change P q - P p = d • v at e
  let H (r : Y) := d⁻¹ • (P q - P r)
  have ch : Continuous H := by unfold H; fun_prop
  have hit : (q,d,H p) ∈ W := by simpa only [H,e,inv_smul_smul₀ pd.ne'] using m
  have ct : Continuous (fun r => (q,d,H r)) := continuous_const.prodMk (continuous_const.prodMk ch)
  filter_upwards [(ct.tendsto p).eventually (o.mem_nhds hit)] with r hr
  exact ⟨_,hr,pd,(smul_inv_smul₀ pd.ne' _).symm⟩

omit [SecondCountableTopology Y] in
theorem EscapesLines.secant (l : EscapesLines P) (c : Continuous P) (p : Y) :
    ∃ h : Space, h ≠ 0 ∧ Secant P p h := by
  have fr : ∃ᶠ q in 𝓝 p, P q ≠ P p := by
    apply frequently_iff.mpr
    intro U m
    obtain ⟨W,s,o,e⟩ := _root_.mem_nhds_iff.mp m
    obtain ⟨q,mq,no⟩ := l W o ⟨p,e⟩ (P p) 0
    exact ⟨q,s mq,fun a => no (by simp [a,axisLine])⟩
  obtain ⟨q,hq,neq⟩ := exists_seq_forall_of_frequently fr
  let v (n : ℕ) := P (q n) - P p
  let H (n : ℕ) := ‖v n‖⁻¹ • v n
  have pos (n) := norm_pos_iff.mpr (show v n ≠ 0 from sub_ne_zero.mpr (neq n))
  have on (n) : H n ∈ sphere (0:Space) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr (neq n))
  obtain ⟨h,m,j,s,lim⟩ := (isCompact_sphere (0:Space) 1).tendsto_subseq on
  have nz : h ≠ 0 := by intro z; simp [z] at m
  have size : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    simpa only [v,Function.comp_apply,sub_self,norm_zero] using
      (((c.tendsto p).comp hq).sub_const (P p)).norm
  exact ⟨h,nz,q ∘ j,_,_,hq.comp s.tendsto_atTop,size.comp s.tendsto_atTop,lim,
    fun n => ⟨pos (j n),(smul_inv_smul₀ (pos (j n)).ne' _).symm⟩⟩

omit [SecondCountableTopology Y] in
theorem Secant.reverse (w : Secant P p h) (a : Generic.Approximates (chord P) p) :
    Secant P p (-h) := by
  obtain ⟨q,d,v,cq,cd,cv,e⟩ := w
  have lim : Tendsto (fun n => (p,d n,-v n)) atTop (𝓝 (p,0,-h)) :=
    tendsto_const_nhds.prodMk_nhds (cd.prodMk_nhds cv.neg)
  have rev : ∀ᶠ n in atTop, chord P (q n) (p,d n,-v n) := by
    apply Eventually.of_forall
    intro n
    exact ⟨(e n).1,by change P p - P (q n) = d n • -v n; rw [smul_neg,← (e n).2,neg_sub]⟩
  obtain ⟨r,cr,z⟩ := exists_seq_forall_of_frequently (a.sequence cq lim rev)
  exact ⟨_,_,_,cr.fst_nhds,cr.snd_nhds.fst_nhds,cr.snd_nhds.snd_nhds,z⟩

theorem two_secants (l : EscapesLines P) (c : Continuous P) :
    ∀ᶠ p in residual Y, TwoSecants P p := by
  filter_upwards [Generic.approximate (R := chord P) (chord_open c)] with p a
  obtain ⟨h,n,w⟩ := l.secant c p
  exact ⟨h,n,w,w.reverse a⟩

theorem escapes_viewers {K : Knot} {I C : Set ℝ} (h : View.ViewSet K I C) :
    EscapesLines (fun p : C => K.curve p) := by
  rintro W o ⟨p,m⟩ a v
  obtain ⟨U,ou,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨q,⟨uq,cq⟩,n⟩ := h.off U ou ⟨p.val,m,p.property⟩ a v
  exact ⟨⟨q,cq⟩,uq,n⟩

end
end Tame.Graph
end

/-! ## Intrexagon.Records -/
section

/-!
# First crossings on a Lipschitz graph

Whenever the heights at the two endpoints increase, there is a compact
positive-measure set of abscissas on which the heights are monotone. We
also prove a local form of the difference-set property for any compact
set of lifts of these abscissas. No regular selection of lifts is used.
-/
namespace Tame.Graph
open Set Filter Topology MeasureTheory MeasureTheory.Measure Metric
open scoped Pointwise NNReal
noncomputable section

variable {g : ℝ → ℝ} {a b : ℝ} {C : ℝ≥0}

def records (g : ℝ → ℝ) (a b : ℝ) :=
  Icc a b ∩ (g ⁻¹' Icc (g a) (g b) ∩
    ⋂ y ∈ Icc a b, ({x | x ≤ y} ∪ {x | g y ≤ g x}))

theorem records_compact (c : Continuous g) : IsCompact (records g a b) := by
  apply isCompact_Icc.inter_right
  refine (isClosed_Icc.preimage c).inter (isClosed_biInter fun y _ => ?_)
  exact (isClosed_le continuous_id continuous_const).union (isClosed_le continuous_const c)

theorem records_mono : MonotoneOn g (records g a b) := by
  intro x hx y hy l
  rcases l.eq_or_lt with rfl|s
  · exact le_rfl
  exact (mem_iInter₂.mp hy.2.2 x hx.1).resolve_left s.not_ge

theorem records_full (h : a ≤ b) (c : Continuous g) :
    Icc (g a) (g b) ⊆ g '' records g a b := by
  intro v hv
  obtain ⟨u,mu,e⟩ := intermediate_value_Icc h c.continuousOn hv
  let E := Icc a b ∩ {x | g x = v}
  have cp : IsCompact E := isCompact_Icc.inter_right (isClosed_eq c continuous_const)
  obtain ⟨x,⟨m,q⟩,low⟩ := cp.exists_isLeast ⟨u,mu,e⟩
  change g x = v at q
  refine ⟨x,⟨m,?_,mem_iInter₂.mpr ?_⟩,q⟩
  · exact (show g x ∈ Icc (g a) (g b) by rwa [q])
  intro y my
  by_cases l : x ≤ y
  · exact Or.inl l
  right
  change g y ≤ g x
  rw [q]
  by_contra! high
  obtain ⟨w,mw,gw⟩ := intermediate_value_Icc my.1 c.continuousOn
    (show v ∈ Icc (g a) (g y) from ⟨hv.1,high.le⟩)
  exact l ((low (show w ∈ E from ⟨⟨mw.1,mw.2.trans my.2⟩,gw⟩)).trans mw.2)

theorem records_pos (l : LipschitzWith C g) (h : a ≤ b) (p : g a < g b) :
    0 < volume (records g a b) := by
  by_contra! bad
  have ub := l.hausdorffMeasure_image_le (d := 1) zero_le_one (records g a b)
  rw [hausdorffMeasure_real,nonpos_iff_eq_zero.mp bad,mul_zero] at ub
  have high : 0 < volume (Icc (g a) (g b)) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr p)
  exact high.not_ge ((measure_mono (records_full h l.continuous)).trans ub)

variable {X : Type} [MetricSpace X] {D : Set X} {f : X → ℝ}

def Repeats (D : Set X) (f : X → ℝ) (x : X) :=
  ∀ U ∈ 𝓝 x, ∀ᶠ d in 𝓝 (0:ℝ), ∃ i ∈ D ∩ U, ∃ j ∈ D ∩ U, f i - f j = d

theorem repeated_lift (cp : IsCompact D) (cf : ContinuousOn f D)
    (pos : 0 < volume (f '' D)) : ∃ x ∈ D, Repeats D f x := by
  by_contra! bad
  apply pos.ne'
  refine cp.induction_on (p := fun S => volume (f '' S) = 0) (by simp)
    (fun _ _ sub => measure_mono_null (image_mono sub))
    (fun _ _ s t => by rw [image_union]; exact measure_union_null s t) ?_
  intro x hx
  by_contra! no
  apply bad x hx
  intro U hu
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let E := D ∩ closedBall x r
  have ne := no E (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds x hr)))
  have c : IsCompact (f '' E) :=
    (cp.inter_right isClosed_closedBall).image_of_continuousOn (cf.mono inter_subset_left)
  have e := sub_mem_nhds_zero_of_addHaar_pos volume _ c.measurableSet (pos_of_ne_zero ne)
  filter_upwards [e] with d m
  obtain ⟨_,⟨i,mi,rfl⟩,_,⟨j,mj,rfl⟩,eq⟩ := Set.mem_sub.mp m
  exact ⟨i,⟨mi.1,sub mi.2⟩,j,⟨mj.1,sub mj.2⟩,eq⟩

end
end Tame.Graph
end

/-! ## Intrexagon.ConeShift -/
section

/-!
# Matching the horizontal displacement

At a point of recurrence one can arrange exact horizontal cancellation
of the first-order displacement. A lower bound on the chord slope in
one direction then yields an inequality for the displacement itself.
-/
namespace Tame.Graph
open Set Filter Topology MeasureTheory
open scoped NNReal
noncomputable section

variable {X : Type} [MetricSpace X] {D A : Set X} {f : X → ℝ} {g : ℝ → ℝ}
  {x : X} {u v : ℝ}

abbrev Test (X : Type) := ℕ × X × X

def atMark (D : Set X) (x : X) : Filter (Test X) :=
  (atTop : Filter ℕ) ×ˢ 𝓝[D] x ×ˢ 𝓝[D] x

theorem Repeats.matching (a : Repeats A f x) (ad : A ⊆ D)
    {d : ℕ → ℝ} (h : Tendsto d atTop (𝓝 0)) :
    ∃ᶠ q in atMark D x, q.2.1 ∈ A ∧ q.2.2 ∈ A ∧ f q.2.1 - f q.2.2 = d q.1 := by
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨B,b,W,w,e⟩ := mem_prod_iff.mp hu
  obtain ⟨S,s,T,t,i⟩ := mem_prod_iff.mp w
  obtain ⟨V,mv,sv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem s t)
  obtain ⟨n,nb,r,p,y,j,dn⟩ := ((eventually_mem_set.mpr b).and
    (h.eventually (a V mv))).exists
  exact ⟨(n,r,y),e ⟨nb,i ⟨(sv ⟨p.2,ad p.1⟩).1,(sv ⟨j.2,ad j.1⟩).2⟩⟩,p.1,j.1,dn⟩

def Shift (D : Set X) (f : X → ℝ) (g : ℝ → ℝ) (x : X) (u v : ℝ) :=
  ∃ (M : ℝ) (δ : ℕ → ℝ) (U V : Test X → ℝ),
    Tendsto δ atTop (𝓝 0) ∧ (∀ᶠ n in atTop, 0 < δ n) ∧
    Tendsto U (atMark D x) (𝓝 u) ∧ Tendsto V (atMark D x) (𝓝 v) ∧
    ∀ᶠ q in atMark D x,
      g (f q.2.1) - g (f q.2.2) + δ q.1 * V q ≤
        M * |f q.2.1 - f q.2.2 + δ q.1 * U q|

theorem Shift.forces (s : Shift D f g x u v) (a : Repeats A f x) (ad : A ⊆ D)
    (m : ℝ) (lo : ∀ i ∈ A, ∀ j ∈ A, ∀ r : ℝ, 0 < r → f i - f j = r * (-u) →
      m * (f i - f j) ≤ g (f i) - g (f j)) : v ≤ m*u := by
  obtain ⟨M,δ,U,V,d,p,h,k,e⟩ := s
  have step : Tendsto (fun n => δ n * -u) atTop (𝓝 0) := by
    simpa only [zero_mul] using d.mul_const (-u)
  have many := a.matching ad step
  by_contra! high
  have lim : Tendsto (fun q => M * |U q - u|) (atMark D x) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using ((h.sub_const u).abs.const_mul M)
  have bad := lim.eventually_lt (k.sub_const (m*u)) (sub_pos.mpr high)
  have pos : ∀ᶠ q in atMark D x, 0 < δ q.1 := tendsto_fst.eventually p
  obtain ⟨q,⟨i,j,dq⟩,l,u',lt⟩ := (many.and_eventually (e.and (pos.and bad))).exists
  have lower := lo _ i _ j _ u' dq
  rw [dq] at lower l
  have rewrite : δ q.1 * -u + δ q.1 * U q = δ q.1 * (U q-u) := by ring
  rw [rewrite,abs_mul,abs_of_pos u'] at l
  have strict := mul_lt_mul_of_pos_left lt u'
  linarith only [lower,l,strict]

/-- The two opposite limiting viewer secants give opposite shifts.
The factor d is the difference of the two reciprocal depths. -/
def Opposed (D : Set X) (f : X → ℝ) (g : ℝ → ℝ) (A B C : ℝ) :=
  ∀ x ∈ D, ∃ d : ℝ, d ≠ 0 ∧
    Shift D f g x (d * (C * f x - A)) (d * (C * g (f x) - B)) ∧
    Shift D f g x (-(d * (C * f x - A))) (-(d * (C * g (f x) - B)))

end
end Tame.Graph
end

/-! ## Intrexagon.TiltedRecords -/
section

/-!
# Testing projections with the first contacts of tilted lines
-/
namespace Tame.Graph
open Set Filter Topology MeasureTheory
open scoped NNReal
noncomputable section

variable {X : Type} [MetricSpace X] {D E : Set X} {f : X → ℝ} {g : ℝ → ℝ}
  {x : X} {u v s m a b A B C : ℝ} {K : ℝ≥0}

def tilt (g : ℝ → ℝ) (m s x : ℝ) := s * (g x - m*x)

theorem tilt_lip (h : LipschitzWith K g) (m s : ℝ) :
    LipschitzWith (‖s‖₊ * (K + ‖m‖₊)) (tilt g m s) := by
  have a : LipschitzWith ‖m‖₊ (fun x : ℝ => m*x) := lipschitzWith_smul m
  have b : LipschitzWith ‖s‖₊ (fun x : ℝ => s*x) := lipschitzWith_smul s
  exact b.comp (h.sub a)

theorem Shift.at_record (sh : Shift D f g x u v) (re : Repeats E f x) (ed : E ⊆ D)
    (mono : MonotoneOn (tilt g m s) (f '' E)) (sign : s*u < 0) :
    v ≤ m*u := by
  apply sh.forces re ed
  intro i mi j mj r pos eq
  rcases mul_neg_iff.mp sign with ⟨p,n⟩|⟨n,p⟩
  · have lt := sub_pos.mp (eq.symm ▸ mul_pos pos (neg_pos.mpr n) : 0 < f i - f j)
    have l := mono (mem_image_of_mem f mj) (mem_image_of_mem f mi) lt.le
    unfold tilt at l
    linarith only [le_of_mul_le_mul_left l p]
  have lt := sub_neg.mp (eq.symm ▸ mul_neg_of_pos_of_neg pos (neg_neg_of_pos p) :
    f i - f j < 0)
  have l := mono (mem_image_of_mem f mi) (mem_image_of_mem f mj) lt.le
  unfold tilt at l
  have q := neg_le_neg l
  rw [← neg_mul,← neg_mul] at q
  linarith only [le_of_mul_le_mul_left q (neg_pos.mpr n)]

theorem Opposed.record_sign (o : Opposed D f g A B C)
    (ex : x ∈ E) (re : Repeats E f x) (ed : E ⊆ D)
    (mono : MonotoneOn (tilt g m s) (f '' E)) :
    0 ≤ s * (C*f x - A) * (C*g (f x) - B - m * (C*f x - A)) := by
  obtain ⟨d,nd,q,r⟩ := o x (ed ex)
  let U := d * (C*f x - A)
  let V := d * (C*g (f x) - B)
  have ok : 0 ≤ s * U * (V - m*U) := by
    rcases lt_trichotomy (s*U) 0 with lt|eq|gt
    · exact mul_nonneg_of_nonpos_of_nonpos lt.le (sub_nonpos.mpr (q.at_record re ed mono lt))
    · rw [eq,zero_mul]
    have le : -V ≤ m * -U := r.at_record re ed mono (by rw [mul_neg]; exact neg_neg_of_pos gt)
    rw [mul_neg,neg_le_neg_iff] at le
    exact mul_nonneg gt.le (sub_nonneg.mpr le)
  apply (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero nd)).mp
  convert ok using 1
  unfold U V
  ring

theorem Opposed.intermediate (o : Opposed D f g A B C)
    (cp : IsCompact D) (cf : ContinuousOn f D) (hg : LipschitzWith K g)
    (ab : a ≤ b) (cover : Icc a b ⊆ f '' D)
    (rise : tilt g m s a < tilt g m s b) :
    ∃ w ∈ Icc a b, tilt g m s w ∈ Icc (tilt g m s a) (tilt g m s b) ∧
      0 ≤ s * (C*w - A) * (C*g w - B - m * (C*w - A)) := by
  let G := records (tilt g m s) a b
  let E := D ∩ f ⁻¹' G
  have l := tilt_lip hg m s
  have c : IsCompact E := cp.of_isClosed_subset
    (cf.preimage_isClosed_of_isClosed cp.isClosed (records_compact l.continuous).isClosed)
    inter_subset_left
  have full : G ⊆ f '' E := by
    intro y my
    obtain ⟨x,mx,rfl⟩ := cover my.1
    exact ⟨x,⟨mx,my⟩,rfl⟩
  have pos := (records_pos l ab rise).trans_le (measure_mono full)
  obtain ⟨x,mx,r⟩ := repeated_lift c (cf.mono inter_subset_left) pos
  have atx : f x ∈ G := mx.2
  refine ⟨f x,atx.1,atx.2.1,o.record_sign mx r inter_subset_left ?_⟩
  exact records_mono.mono (image_subset_iff.mpr inter_subset_right)

end
end Tame.Graph
end

/-! ## Intrexagon.ChordSlope -/
section

/-!
# The slope of every chord on a transverse interval

If a chord had nonzero signed error, use that error and the constant
sign of the horizontal coordinate to choose the inclination. Compactness
passes one record to the exact chord. Its error has the forbidden sign.
-/
namespace Tame.Graph
open Set Filter Topology MeasureTheory
open scoped NNReal
noncomputable section

variable {X : Type} [MetricSpace X] {D : Set X} {f : X → ℝ} {g : ℝ → ℝ}
  {s m a b A B C : ℝ} {K : ℝ≥0}

def passes (g : ℝ → ℝ) (a b A B C s : ℝ) : Set ℝ :=
  {r | ∃ w ∈ Icc a b, tilt g r s w ∈ Icc (tilt g r s a) (tilt g r s b) ∧
    0 ≤ s * (C*w - A) * (C*g w - B - r * (C*w - A))}

theorem passes_closed (cg : Continuous g) :
    IsClosed (passes g a b A B C s) := by
  let I := Icc a b
  let T : Set (ℝ × I) := {p | tilt g p.1 s a ≤ tilt g p.1 s p.2} ∩
    {p | tilt g p.1 s p.2 ≤ tilt g p.1 s b} ∩
    {p | 0 ≤ s * (C*p.2.val-A) * (C*g p.2.val - B - p.1 * (C*p.2.val - A))}
  have ct : IsClosed T := by
    unfold T tilt
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le continuous_const (by fun_prop))
  have e : passes g a b A B C s = Prod.fst '' T := by
    ext r
    constructor
    · rintro ⟨w,mw,⟨l,u⟩,h⟩
      exact ⟨(r,⟨w,mw⟩),⟨⟨l,u⟩,h⟩,rfl⟩
    rintro ⟨⟨r,⟨w,mw⟩⟩,⟨⟨l,u⟩,h⟩,rfl⟩
    exact ⟨w,mw,⟨l,u⟩,h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ ct

theorem Opposed.chord_test (o : Opposed D f g A B C)
    (cp : IsCompact D) (cf : ContinuousOn f D) (hg : LipschitzWith K g)
    (ab : a < b) (cover : Icc a b ⊆ f '' D)
    (ch : g b - g a = m * (b-a)) (ns : s ≠ 0) :
    ∃ w ∈ Icc a b, 0 ≤ s * (C*w - A) * (C*g a - B - m * (C*a - A)) := by
  have passing : m ∈ passes g a b A B C s := by
    apply isClosed_iff_frequently.mp (passes_closed hg.continuous)
    have rise (r : ℝ) (p : 0 < s * (m-r)) : r ∈ passes g a b A B C s := by
      apply o.intermediate cp cf hg ab.le cover
      apply sub_pos.mp
      have q : tilt g r s b - tilt g r s a = s * (m-r) * (b-a) := by
        unfold tilt
        rw [sub_eq_iff_eq_add.mp ch]
        ring
      rw [q]
      exact mul_pos p (sub_pos.mpr ab)
    rcases ns.lt_or_gt with l|l
    · exact (frequently_gt_nhds m).mono fun r mr =>
        rise r (mul_pos_of_neg_of_neg l (sub_neg.mpr mr))
    exact (frequently_lt_nhds m).mono fun r rm => rise r (mul_pos l (sub_pos.mpr rm))
  obtain ⟨w,wm,⟨lo,hi⟩,p⟩ := passing
  have e : tilt g m s b = tilt g m s a := by
    unfold tilt
    congr 1
    linarith only [ch]
  have ew := hi.antisymm (e.le.trans lo)
  rw [e] at ew
  unfold tilt at ew
  have q := mul_left_cancel₀ ns ew
  have z : C*g w - B - m * (C*w - A) = C*g a - B - m * (C*a - A) := by
    linarith only [congrArg (fun y => C*y) q]
  rw [z] at p
  exact ⟨w,wm,p⟩

theorem Opposed.line_on (o : Opposed D f g A B C)
    (cp : IsCompact D) (cf : ContinuousOn f D) (hg : LipschitzWith K g)
    (ab : a < b) (cover : Icc a b ⊆ f '' D)
    {d : ℝ} (sign : ∀ x ∈ Icc a b, 0 < d*(C*x-A)) :
    ∃ m c, ∀ w ∈ Icc a b, g w = m*w + c := by
  have ma := left_mem_Icc.mpr ab.le
  obtain ⟨hd,ne⟩ := mul_ne_zero_iff.mp (sign a ma).ne'
  let r := (C*g a - B)/(C*a-A)
  refine ⟨r,g a-r*a,?_⟩
  intro y my
  rcases my.1.eq_or_lt with rfl|lt
  · ring
  let m := (g y-g a)/(y-a)
  have eq : g y-g a = m*(y-a) := (div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')).symm
  have sub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right my.2
  have rm : r = m := by
    apply (div_eq_iff ne).mpr
    by_contra bad
    let e := C*g a - B - m*(C*a - A)
    have nz : -(d*e) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hd (sub_ne_zero.mpr bad))
    obtain ⟨w,mw,p⟩ := o.chord_test cp cf hg lt (sub.trans cover) eq nz
    change 0 ≤ -(d*e) * (C*w-A) * e at p
    rw [neg_mul,neg_mul,mul_right_comm d e,mul_assoc,neg_nonneg] at p
    exact p.not_gt (mul_pos (sign w (sub mw)) (mul_self_pos.mpr (sub_ne_zero.mpr bad)))
  rw [rm]
  linarith only [eq]

theorem Opposed.segment (o : Opposed D f g A B C)
    (cp : IsCompact D) (cf : ContinuousOn f D) (hg : LipschitzWith K g)
    (ab : a < b) (cover : Icc a b ⊆ f '' D)
    (nonzero : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ∃ l r m d : ℝ, a < l ∧ l < r ∧ r < b ∧ ∀ w ∈ Icc l r, g w = m*w + d := by
  obtain ⟨x,mx,nx⟩ : ∃ x ∈ Ioo a b, C*x-A ≠ 0 := by
    by_contra! van
    obtain ⟨x,ax,xb⟩ := exists_between ab
    obtain ⟨y,xy,yb⟩ := exists_between xb
    have p := van x ⟨ax,xb⟩
    have q := van y ⟨ax.trans xy,yb⟩
    have c : C = 0 := (mul_eq_zero.mp (show C*(x-y) = 0 by linarith only [p,q])).resolve_right
      (sub_ne_zero.mpr xy.ne)
    have z : A = 0 := by simpa [c] using p.symm
    have vol : 0 < volume (Icc a b) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ab)
    obtain ⟨w,mw,re⟩ := repeated_lift cp cf (vol.trans_le (measure_mono cover))
    have vertical {v} (h : Shift D f g w 0 v) : v ≤ 0 := by
      rw [← mul_zero (0:ℝ)]
      refine h.forces re (Subset.refl _) 0 ?_
      intro i _ j _ r _ e
      rw [neg_zero,mul_zero] at e
      simp [sub_eq_zero.mp e]
    obtain ⟨t,nt,h,k⟩ := o w mw
    simp only [c,z,zero_mul,sub_zero,mul_zero,neg_zero] at h k
    have l := (vertical h).antisymm (neg_nonpos.mp (vertical k))
    have u : B = 0 := by simpa using (mul_eq_zero.mp l).resolve_left nt
    exact nonzero.elim (· z) fun b => b.elim (· u) (· c)
  have ctr : Continuous (fun w : ℝ => C*w-A) := by fun_prop
  have keep := ((ctr.tendsto x).const_mul (C*x-A)).eventually_const_lt (mul_self_pos.mpr nx)
  obtain ⟨l,r,⟨lx,xr⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (keep.and (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds mx)))
  obtain ⟨u,lu,ux⟩ := exists_between lx
  obtain ⟨v,xv,vr⟩ := exists_between xr
  have uv := ux.trans xv
  have sub := Icc_subset_Ioo lu vr
  have all (w) (mw : w ∈ Icc u v) := inc (sub mw)
  have inside : Icc u v ⊆ Icc a b := fun w h => Ioo_subset_Icc_self (all w h).2
  obtain ⟨m,d,linear⟩ := o.line_on cp cf hg uv (inside.trans cover)
    (d := C*x-A) (fun w mw => (all w mw).1)
  exact ⟨u,v,m,d,(all u (left_mem_Icc.mpr uv.le)).2.1,uv,(all v
    (right_mem_Icc.mpr uv.le)).2.2,linear⟩

end
end Tame.Graph
end

/-! ## Intrexagon.ViewShift -/
section

/-!
# The exact first displacement of a projective reading
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord
noncomputable section

variable {J : Camera} {K : Knot} {p q i δ : ℝ} {v : Space}

def drift (J : Camera) (K : Knot) (p q i : ℝ) (v : Space) : Pt :=
  (alt J K q i * (J.L v * (proj J K p i).1 - J.X v),
   alt J K q i * (J.L v * (proj J K p i).2 - J.Y v))

private theorem row_move (F : Space →L[ℝ] ℝ)
    (hp : front J K p i) (hq : front J K q i)
    (e : K.curve q - K.curve p = δ • v) :
    alt J K q i * F (ray K q i) = alt J K p i * F (ray K p i) +
      δ * (alt J K q i * (J.L v * (alt J K p i * F (ray K p i)) - F v)) := by
  have y : ray K q i = ray K p i - δ • v := by rw [← e]; unfold ray; abel
  have r : alt J K q i * J.L (ray K q i) = 1 := inv_mul_cancel₀ (ne_of_gt hq)
  have l : alt J K p i * J.L (ray K p i) = 1 := inv_mul_cancel₀ (ne_of_gt hp)
  rw [y,map_sub,map_smul,smul_eq_mul] at r ⊢
  linear_combination (alt J K p i * F (ray K p i)) * r -
    (alt J K q i * F (ray K p i)) * l

theorem proj_move (hp : front J K p i) (hq : front J K q i)
    (e : K.curve q - K.curve p = δ • v) :
    proj J K q i = proj J K p i + δ • drift J K p q i v :=
  Prod.ext (row_move J.X hp hq e) (row_move J.Y hp hq e)

theorem drift_lim {ι : Type} {l : Filter ι} {u w : ι → ℝ} {G : ι → Space}
    (h : front J K p i) (cu : Tendsto u l (𝓝 p)) (cw : Tendsto w l (𝓝 i))
    (cg : Tendsto G l (𝓝 v)) :
    Tendsto (fun j => drift J K p (u j) (w j) (G j) ) l (𝓝 (drift J K p p i v)) := by
  have z := (h.near cu cw).2.1
  have a := (h.near tendsto_const_nhds cw).2.2
  have b := (J.L.continuous.tendsto v).comp cg
  exact (z.mul ((b.mul a.fst_nhds).sub ((J.X.continuous.tendsto v).comp cg))).prodMk_nhds
    (z.mul ((b.mul a.snd_nhds).sub ((J.Y.continuous.tendsto v).comp cg)))

abbrev Marks := ℝ × ℝ

structure Lifts (J : Camera) (K : Knot) (p : ℝ) (D : Set Marks)
    (f : Marks → ℝ) (g : ℝ → ℝ) : Prop where
  live : ∀ w ∈ D, front J K p w.1 ∧ front J K p w.2
  first : ∀ w ∈ D, proj J K p w.1 = (f w,g (f w))
  second : ∀ w ∈ D, proj J K p w.2 = (f w,g (f w))
  heights : ∀ w ∈ D, alt J K p w.1 ≠ alt J K p w.2

def ConeBound (J : Camera) (K : Knot) (p M : ℝ) (i j : ℝ) :=
  (proj J K p i).2 - (proj J K p j).2 ≤ M * |(proj J K p i).1 - (proj J K p j).1|

variable {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y} {D : Set Marks}
  {g : ℝ → ℝ} {f : Marks → ℝ} {M : ℝ} {x : Marks}

theorem Lifts.shift (h : Lifts J K (ξ r) D f g) (mx : x ∈ D)
    (c : Continuous ξ) (s : Secant (K.curve ∘ ξ) r v)
    (keep : ∀ᶠ q in 𝓝 r, ∀ a ∈ D, ∀ b ∈ D, ConeBound J K (ξ q) M a.1 b.2) :
    let d := alt J K (ξ r) x.1 - alt J K (ξ r) x.2
    Shift D f g x (d * (J.L v * f x - J.X v)) (d * (J.L v * g (f x) - J.Y v)) := by
  obtain ⟨q,δ,W,cq,cd,cw,e⟩ := s
  let l := atMark D x
  have n : Tendsto (fun z : Test Marks => z.1) l atTop := tendsto_fst
  have i : Tendsto (fun z : Test Marks => z.2.1) l (𝓝[D] x) := tendsto_fst.comp tendsto_snd
  have j : Tendsto (fun z : Test Marks => z.2.2) l (𝓝[D] x) := tendsto_snd.comp tendsto_snd
  obtain ⟨ci,mi⟩ := tendsto_nhdsWithin_iff.mp i
  obtain ⟨cj,mj⟩ := tendsto_nhdsWithin_iff.mp j
  have cv : Tendsto (fun z : Test Marks => ξ (q z.1)) l (𝓝 (ξ r)) :=
    ((c.tendsto r).comp cq).comp n
  let G (z : Test Marks) := drift J K (ξ r) (ξ (q z.1)) z.2.1.1 (W z.1) -
    drift J K (ξ r) (ξ (q z.1)) z.2.2.2 (W z.1)
  have hi := (h.live x mx).1
  have hj := (h.live x mx).2
  have cg := (drift_lim hi cv ci.fst_nhds (cw.comp n)).sub
    (drift_lim hj cv cj.snd_nhds (cw.comp n))
  have zlim : Tendsto G l (𝓝
      ((alt J K (ξ r) x.1 - alt J K (ξ r) x.2) * (J.L v * f x - J.X v),
       (alt J K (ξ r) x.1 - alt J K (ξ r) x.2) * (J.L v * g (f x) - J.Y v))) := by
    have eq : drift J K (ξ r) (ξ r) x.1 v - drift J K (ξ r) (ξ r) x.2 v =
        ((alt J K (ξ r) x.1 - alt J K (ξ r) x.2) * (J.L v * f x - J.X v),
         (alt J K (ξ r) x.1 - alt J K (ξ r) x.2) * (J.L v * g (f x) - J.Y v)) := by
      simp only [drift,h.first _ mx,h.second _ mx,Prod.mk_sub_mk,sub_mul]
    rw [← eq]
    exact cg
  refine ⟨M,δ,_,_,cd,Eventually.of_forall fun n => (e n).1,zlim.fst_nhds,zlim.snd_nhds,?_⟩
  filter_upwards [mi,mj,(hi.near cv ci.fst_nhds).1,(hj.near cv cj.snd_nhds).1,
    (cq.comp n).eventually keep] with z ma mb u w k
  have b := k _ ma _ mb
  have step : K.curve (ξ (q z.1)) - K.curve (ξ r) = δ z.1 • W z.1 := (e z.1).2
  have eq : proj J K (ξ (q z.1)) z.2.1.1 - proj J K (ξ (q z.1)) z.2.2.2 =
      ((f z.2.1,g (f z.2.1)) - (f z.2.2,g (f z.2.2))) + δ z.1 • G z := by
    rw [proj_move (h.live _ ma).1 u step,proj_move (h.live _ mb).2 w step,
      h.first _ ma,h.second _ mb]
    unfold G
    rw [smul_sub]
    abel
  change (proj J K (ξ (q z.1)) z.2.1.1 - proj J K (ξ (q z.1)) z.2.2.2).2 ≤
    M * |(proj J K (ξ (q z.1)) z.2.1.1 - proj J K (ξ (q z.1)) z.2.2.2).1| at b
  rw [eq] at b
  exact b

theorem Lifts.opposed (h : Lifts J K (ξ r) D f g)
    (c : Continuous ξ) (s : TwoSecants (K.curve ∘ ξ) r) (a : Support.Faithful J)
    (keep : ∀ᶠ q in 𝓝 r, ∀ i ∈ D, ∀ j ∈ D, ConeBound J K (ξ q) M i.1 j.2) :
    ∃ A B C, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ Opposed D f g A B C := by
  obtain ⟨v,nv,u,w⟩ := s
  refine ⟨J.X v,J.Y v,J.L v,?_,?_⟩
  · by_contra! z
    exact nv (a v z.2.2 z.1 z.2.1)
  intro x m
  refine ⟨_,sub_ne_zero.mpr (h.heights x m),h.shift m c u keep,?_⟩
  have neg := h.shift m c w keep
  simp only [map_neg,neg_mul,sub_neg_eq_add] at neg
  convert neg using 1 <;> ring

end
end Tame.Graph
end

/-! ## Intrexagon.CoincidentGraph -/
section

/-!
# A common projected image under a uniform cone bound

We retain the larger neighborhoods on which the inequalities hold
at the original viewer, to obtain supporting planes at the end.
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord
open scoped NNReal
noncomputable section

def pairs (J : Camera) (K : Knot) (p : ℝ) (S T : Set ℝ) :=
  S ×ˢ T ∩ {w : Marks | proj J K p w.1 = proj J K p w.2}

def abscissa (J : Camera) (K : Knot) (p : ℝ) (w : Marks) :=
  (proj J K p w.1).1

def common (J : Camera) (K : Knot) (p : ℝ) (S T : Set ℝ) :=
  (fun w : Marks => proj J K p w.1) '' pairs J K p S T

structure Patch (J : Camera) (K : Knot) (p : ℝ) (M : ℝ≥0) (S T : Set ℝ) : Prop where
  cs : IsCompact S
  ct : IsCompact T
  ls : ∀ i ∈ S, front J K p i
  lt : ∀ j ∈ T, front J K p j
  nz : ∀ i ∈ S, ∀ j ∈ T, alt J K p i ≠ alt J K p j
  first : ∀ i ∈ S, ∀ᶠ u in 𝓝 i, ∀ j ∈ T, ConeBound J K p M u j
  second : ∀ j ∈ T, ∀ᶠ u in 𝓝 j, ∀ i ∈ S, ConeBound J K p M i u

variable {J : Camera} {K : Knot} {p : ℝ} {S T : Set ℝ} {M : ℝ≥0}

theorem proj_cont (a : ∀ i ∈ S, front J K p i) : ContinuousOn (proj J K p) S :=
  fun i m => ((a i m).near tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).2.2

theorem Patch.cont (h : Patch J K p M S T) :
    ContinuousOn (fun w : Marks => proj J K p w.1) (pairs J K p S T) :=
  (proj_cont h.ls).comp continuous_fst.continuousOn (fun _ m => m.1.1)

theorem Patch.compact (h : Patch J K p M S T) : IsCompact (pairs J K p S T) := by
  have cp := h.cs.prod h.ct
  have c : ContinuousOn (fun w : Marks => proj J K p w.1 - proj J K p w.2) (S ×ˢ T) :=
    ((proj_cont h.ls).comp continuous_fst.continuousOn (show MapsTo Prod.fst (S ×ˢ T) S from fun _ m => m.1)).sub
      ((proj_cont h.lt).comp continuous_snd.continuousOn (show MapsTo Prod.snd (S ×ˢ T) T from fun _ m => m.2))
  have eq : pairs J K p S T = S ×ˢ T ∩ (fun w : Marks => proj J K p w.1 - proj J K p w.2)
      ⁻¹' {0} := by ext; simp [pairs,sub_eq_zero]
  rw [eq]
  exact cp.of_isClosed_subset (c.preimage_isClosed_of_isClosed cp.isClosed isClosed_singleton)
    inter_subset_left

theorem Patch.common_compact (h : Patch J K p M S T) : IsCompact (common J K p S T) :=
  h.compact.image_of_continuousOn h.cont

theorem Patch.lower (h : Patch J K p M S T) {u v : Pt} (a : u ∈ common J K p S T)
    (b : v ∈ common J K p S T) : u.2 - v.2 ≤ M * |u.1-v.1| := by
  obtain ⟨i,mi,rfl⟩ := a
  obtain ⟨j,mj,rfl⟩ := b
  have e : proj J K p j.1 = proj J K p j.2 := mj.2
  dsimp only
  rw [e]
  exact (h.first _ mi.1.1).self_of_nhds _ mj.1.2

theorem Patch.lip (h : Patch J K p M S T) {u v : Pt} (a : u ∈ common J K p S T)
    (b : v ∈ common J K p S T) : dist u.2 v.2 ≤ M * dist u.1 v.1 := by
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have r := h.lower b a
  rw [abs_sub_comm] at r
  exact ⟨by linarith only [r],h.lower a b⟩

theorem Patch.graph (h : Patch J K p M S T) :
    ∃ g : ℝ → ℝ, LipschitzWith M g ∧
      Lifts J K p (pairs J K p S T) (abscissa J K p) g := by
  let D := common J K p S T
  let U := Prod.fst '' D
  have full (x : ℝ) : ∃ y, x ∈ U → (x,y) ∈ D := by
    by_cases hx : x ∈ U
    · obtain ⟨⟨u,v⟩,m,rfl⟩ := hx
      exact ⟨v,fun _ => m⟩
    exact ⟨0,fun m => (hx m).elim⟩
  choose g r using full
  have l : LipschitzOnWith M g U := lipschitzOnWith_iff_dist_le_mul.mpr
    (fun x hx y hy => h.lip (r x hx) (r y hy))
  obtain ⟨G,lg,on⟩ := l.extend_real
  have eq (w) (m : w ∈ pairs J K p S T) :
      proj J K p w.1 = (abscissa J K p w,G (abscissa J K p w)) := by
    have z : proj J K p w.1 ∈ D := mem_image_of_mem (fun v : Marks => proj J K p v.1) m
    have a : abscissa J K p w ∈ U := mem_image_of_mem Prod.fst z
    rw [← on a]
    refine Prod.ext rfl (dist_le_zero.mp ?_)
    have b := h.lip z (r _ a)
    simpa [abscissa] using b
  exact ⟨G,lg,fun _ a => ⟨h.ls _ a.1.1,h.lt _ a.1.2⟩,eq,fun w m =>
    (show proj J K p w.1 = proj J K p w.2 from m.2).symm.trans (eq _ m),
    fun _ a => h.nz _ a.1.1 _ a.1.2⟩

end
end Tame.Graph
end

/-! ## Tame.SupportPlanes -/
section

/-!
# Countability of planes with three noncollinear one-sided contacts

No convex hull is needed. Take two nearby records with matching choices
of side. Scale their affine equations to agree on a transverse direction.
Their difference vanishes between each pair of corresponding contacts by
the intermediate value theorem. The three new points still span with the
transverse direction, so the equations coincide. Thus the plane is locally
constant on a second countable space of records.
-/
namespace Tame.Support
open Filter Topology Set
noncomputable section
abbrev Times := Fin 3 → ℝ
abbrev Form := Space →L[ℝ] ℝ

variable (K : Knot)

def frame (n : Space) (t : Times) : Fin 3 → Space :=
  ![K.curve (t 1) - K.curve (t 0), K.curve (t 2) - K.curve (t 0), n]

lemma frame_range (n : Space) (t : Times) :
    range (frame K n t) =
      {K.curve (t 1) - K.curve (t 0), K.curve (t 2) - K.curve (t 0), n} := by
  ext x
  simp [frame, Matrix.range_cons, or_comm, or_left_comm]

def Spans (n : Space) (t : Times) : Prop :=
  Submodule.span ℝ (range (frame K n t)) = ⊤

lemma stable {n : Space} {t : Times} (h : Spans K n t) :
    ∀ᶠ u in 𝓝 t, Spans K n u := by
  have card : Fintype.card (Fin 3) = Module.finrank ℝ Space := by
    simp [Space, finrank_euclideanSpace]
  have ind := linearIndependent_of_top_le_span_of_card_eq_finrank
    (show ⊤ ≤ Submodule.span ℝ (range (frame K n t)) from le_of_eq h.symm) card
  have c : Continuous (frame K n) := by
    apply continuous_pi
    intro i
    have ct := K.continuous
    fin_cases i <;> simp [frame] <;> fun_prop
  exact ((c.tendsto t).eventually ind.eventually).mono fun _ e =>
    e.span_eq_top_of_card_eq_finrank card

lemma unique {n : Space} {t : Times} (h : Spans K n t)
    (G : Form) (b : ℝ) (hn : G n = 0)
    (eq : ∀ i, G (K.curve (t i)) = b) (x : Space) : G x = b := by
  have htop : ⊤ ≤ LinearMap.ker G.toLinearMap := by
    unfold Spans at h
    rw [← h,frame_range]
    apply Submodule.span_le.mpr
    intro y hy
    change G y = 0
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl <;> simp [eq,hn]
  have hz (y : Space) : G y = 0 := htop (Submodule.mem_top (x := y))
  exact (hz x).trans ((hz _).symm.trans (eq 0))

abbrev Data := Times × Form × ℝ × ℝ
def plane (x : Data) := {z : Space | x.2.1 z = x.2.2.1}

structure Good (σ : Fin 3 → Bool) (x : Data) : Prop where
  pos : 0 < x.2.2.2
  at_time : ∀ i, x.2.1 (K.curve (x.1 i)) = x.2.2.1
  side : ∀ i u, dist u (x.1 i) < x.2.2.2 →
    if σ i then x.2.2.1 ≤ x.2.1 (K.curve u) else x.2.1 (K.curve u) ≤ x.2.2.1
  transverse : ∃ n, x.2.1 n = 1 ∧ Spans K n x.1

variable {K} {σ : Fin 3 → Bool}
lemma compare {x y : Data} (hx : Good K σ x) (hy : Good K σ y)
    {n : Space} (hn : x.2.1 n = 1) (hp : 0 < y.2.1 n)
    {δ : ℝ} (hd : 0 < δ) (hs : ∀ u, dist u x.1 < δ → Spans K n u)
    (near : ∀ i, dist (y.1 i) (x.1 i) < min δ (min x.2.2.2 y.2.2.2)) :
    plane y = plane x := by
  let G : Form := (y.2.1 n) • x.2.1 - y.2.1
  let b := y.2.1 n * x.2.2.1 - y.2.2.1
  have hit (i : Fin 3) : ∃ u, dist u (x.1 i) < δ ∧ G (K.curve u) = b := by
    obtain ⟨d,dx,dy⟩ := (show dist (y.1 i) (x.1 i) < δ ∧
        dist (y.1 i) (x.1 i) < x.2.2.2 ∧ dist (y.1 i) (x.1 i) < y.2.2.2 by
      simpa only [lt_min_iff] using near i)
    have sx := hx.side i _ dx
    have sy := hy.side i (x.1 i) (by rwa [dist_comm])
    have mid : b ∈ uIcc (G (K.curve (x.1 i))) (G (K.curve (y.1 i))) := by
      rw [mem_uIcc]
      simp only [G,b,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,hx.at_time,hy.at_time]
      cases h : σ i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at sx sy
      · exact Or.inr ⟨sub_le_sub_right (mul_le_mul_of_nonneg_left sx hp.le) _, sub_le_sub_left sy _⟩
      · exact Or.inl ⟨sub_le_sub_left sy _,sub_le_sub_right (mul_le_mul_of_nonneg_left sx hp.le) _⟩
    obtain ⟨u,hu,eq⟩ := intermediate_value_uIcc
      (a := x.1 i) (b := y.1 i) (G.continuous.comp K.continuous).continuousOn mid
    refine ⟨u,?_,eq⟩
    rw [Real.dist_eq,abs_lt] at d ⊢
    rcases mem_uIcc.mp hu with h|h <;> constructor <;> linarith
  choose u du hu using hit
  have eq := unique K (hs u ((dist_pi_lt_iff hd).mpr du)) G b (by simp [G,hn]) hu
  ext z
  have e := eq z
  simp only [G,b,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at e
  change y.2.1 z = y.2.2.1 ↔ x.2.1 z = x.2.2.1
  constructor
  · intro h
    exact mul_left_cancel₀ hp.ne' (by linarith)
  · intro h
    rw [h] at e
    linarith
abbrev Witness (K : Knot) (σ : Fin 3 → Bool) := {x : Data // Good K σ x}

lemma locally (x : Witness K σ) :
    ∀ᶠ y : Witness K σ in 𝓝 x, plane y.val = plane x.val := by
  obtain ⟨n, hn, hs⟩ := x.property.transverse
  obtain ⟨δ, hd, span⟩ := Metric.eventually_nhds_iff.mp (stable K hs)
  have pos : ∀ᶠ y : Witness K σ in 𝓝 x, 0 < y.val.2.1 n := by
    have c : Continuous (fun y : Witness K σ => y.val.2.1 n) :=
      (ContinuousLinearMap.apply ℝ ℝ n).continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    exact (c.tendsto x).eventually (lt_mem_nhds (hn.symm ▸ zero_lt_one : 0 < x.val.2.1 n))
  have near : ∀ᶠ y : Witness K σ in 𝓝 x, ∀ i, dist (y.val.1 i) (x.val.1 i) <
      min δ (min x.val.2.2.2 y.val.2.2.2) := by
    rw [eventually_all]
    intro i
    have op : IsOpen {y : Witness K σ | dist (y.val.1 i) (x.val.1 i) <
        min δ (min x.val.2.2.2 y.val.2.2.2)} := isOpen_lt (by fun_prop) (by fun_prop)
    exact op.mem_nhds (by simp [hd, x.property.pos])
  filter_upwards [pos,near] with y hy hn'
  exact compare x.property y.property hn hy hd (fun _ h => span h) hn'

lemma countable_pattern (K : Knot) (σ : Fin 3 → Bool) :
    (range (fun x : Witness K σ => plane x.val)).Countable := by
  obtain ⟨s, hc, hs⟩ := TopologicalSpace.exists_countable_dense (Witness K σ)
  apply (hc.image (fun x => plane x.val)).mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,e⟩ := hs.inter_nhds_nonempty (locally x)
  exact ⟨y,hy,e⟩

def planes (K : Knot) : Set (Set Space) :=
    {P : Set Space | ∃ (H : Space →L[ℝ] ℝ) (a : ℝ) (t : Fin 3 → ℝ) (n : Space),
      P = {x | H x = a} ∧ H n = 1 ∧
      Submodule.span ℝ {K.curve (t 1) - K.curve (t 0), K.curve (t 2) - K.curve (t 0), n} = ⊤ ∧
      (∀ i, H (K.curve (t i)) = a) ∧ ∀ i, (∀ᶠ u in 𝓝 (t i), a ≤ H (K.curve u)) ∨
        (∀ᶠ u in 𝓝 (t i), H (K.curve u) ≤ a)}

theorem countable_planes (K : Knot) : (planes K).Countable := by
  apply (countable_iUnion (countable_pattern K)).mono
  rintro _ ⟨H,a,t,n,rfl,hn,span,eq,sign⟩
  have choice (i : Fin 3) : ∃ s : Bool, ∀ᶠ u in 𝓝 (t i),
      if s then a ≤ H (K.curve u) else H (K.curve u) ≤ a := by
    rcases sign i with h|h
    · exact ⟨true,by simpa using h⟩
    · exact ⟨false,by simpa using h⟩
  choose σ hσ using choice
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i u, dist u (t i) < r →
      if σ i then a ≤ H (K.curve u) else H (K.curve u) ≤ a := by
    rw [eventually_all]
    intro i
    obtain ⟨ε, he, h⟩ := Metric.eventually_nhds_iff.mp (hσ i)
    filter_upwards [eventually_lt_nhds he |>.filter_mono nhdsWithin_le_nhds] with r hr u hu
    exact h (hu.trans hr)
  have positive : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,side⟩ := (positive.and small).exists
  have g : Good K σ (t,H,a,r) := by
    refine ⟨hr,eq,side,n,hn,?_⟩
    unfold Spans
    rw [frame_range]
    exact span
  exact mem_iUnion.mpr ⟨σ,⟨⟨(t,H,a,r),g⟩,rfl⟩⟩
end
end Tame.Support
end

/-! ## Intrexagon.LiftPlane -/
section

/-!
# The plane through a straight subsegment and the viewer
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support
noncomputable section

def normal (J : Camera) (m d : ℝ) := J.Y - m • J.X - d • J.L

def crossRow (J : Camera) (x : ℝ) := J.X - x • J.L

variable {J : Camera} {K : Knot} {p i j k x m d : ℝ} {u v n : Space}

theorem axes (a : Faithful J) :
    ∃ n : Space, J.L n = 0 ∧ J.X n = 0 ∧ J.Y n = 1 := by
  obtain ⟨A,e⟩ := frame_equiv a
  obtain ⟨n,h⟩ := A.surjective (0,0,1)
  rw [e] at h
  exact ⟨n,by simpa using h⟩

theorem normal_axis (e : J.L n = 0 ∧ J.X n = 0 ∧ J.Y n = 1) : normal J m d n = 1 := by
  simp [normal,e.1,e.2.1,e.2.2]

theorem cross_row (h : front J K p i) :
    crossRow J x (ray K p i) = J.L (ray K p i) * ((proj J K p i).1 - x) := by
  simp only [crossRow,sub_apply,smul_apply,smul_eq_mul,
    proj,alt,mul_sub,mul_inv_cancel_left₀ (ne_of_gt h),mul_comm x]

theorem lifted_span (e : J.L n = 0 ∧ J.X n = 0 ∧ J.Y n = 1)
    (li : front J K p i) (lj : front J K p j) (lk : front J K p k)
    (ht : alt J K p i ≠ alt J K p j)
    (same : (proj J K p j).1 = (proj J K p i).1)
    (diff : (proj J K p k).1 ≠ (proj J K p i).1) :
    Submodule.span ℝ {K.curve j-K.curve i,K.curve k-K.curve i,n} = ⊤ := by
  have eq (r : ℝ) : K.curve r - K.curve i = ray K p r - ray K p i :=
    (sub_sub_sub_cancel_right _ _ _).symm
  rw [eq j,eq k]
  refine Arc.span_with_normal (H := crossRow J (proj J K p i).1)
    (n := ray K p k - ray K p i) (u := n) (v := ray K p j - ray K p i)
    ?_ ?_ ?_ ?_ (Arc.off_span J.L e.1 ?_) (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · erw [map_sub,cross_row li,cross_row lk,sub_self,mul_zero,sub_zero]
    exact mul_ne_zero (ne_of_gt lk) (sub_ne_zero.mpr diff)
  · simp [crossRow,e.1,e.2.1]
  · erw [map_sub,cross_row li,cross_row lj,same,sub_self,mul_zero,mul_zero,sub_zero]
  · exact fun z => one_ne_zero (e.2.2.symm.trans (z ▸ map_zero J.Y))
  rw [map_sub]
  exact sub_ne_zero.mpr fun r => ht (congrArg Inv.inv r.symm)

theorem signed_reading (h : front J K p i) :
    normal J m d (K.curve i) - normal J m d (K.curve p) =
      J.L (ray K p i) * ((proj J K p i).2 - (m * (proj J K p i).1 + d)) := by
  rw [← map_sub]
  change normal J m d (ray K p i) = _
  simp only [normal,sub_apply,smul_apply,smul_eq_mul,
    proj,alt,mul_sub,mul_add,mul_left_comm (J.L _) m,mul_inv_cancel_left₀ (ne_of_gt h)]
  ring

/-- The first two contacts lie above one image point. A third one
at a different abscissa makes the plane a member of the countable list. -/
theorem three_listed (a : Faithful J)
    (si : front J K p i) (sj : front J K p j) (sk : front J K p k)
    (ht : alt J K p i ≠ alt J K p j) (same : proj J K p i = proj J K p j)
    (diff : (proj J K p k).1 ≠ (proj J K p j).1)
    (ej : (proj J K p j).2 = m*(proj J K p j).1+d)
    (ek : (proj J K p k).2 = m*(proj J K p k).1+d)
    (y : ∀ᶠ u in 𝓝 i, (proj J K p u).2 ≤ m*(proj J K p u).1+d)
    (z : ∀ᶠ u in 𝓝 j, m*(proj J K p u).1+d ≤ (proj J K p u).2)
    (v : ∀ᶠ u in 𝓝 k, (proj J K p u).2 ≤ m*(proj J K p u).1+d) :
    {x | normal J m d x = normal J m d (K.curve p)} ∈ planes K ∧
      normal J m d (K.curve i) = normal J m d (K.curve p) := by
  obtain ⟨n,e⟩ := axes a
  have q := lifted_span e si sj sk ht (by rw [same]) (by rwa [same])
  let F := normal J m d
  have hit {u : ℝ} (f : front J K p u) (w : (proj J K p u).2 = m*(proj J K p u).1+d) :
      F (K.curve u) = F (K.curve p) := by
    apply sub_eq_zero.mp
    rw [show F = normal J m d from rfl,signed_reading f,w,sub_self,mul_zero]
  have ei := hit si (by rw [same]; exact ej)
  have below {t : ℝ} (h : front J K p t)
      (r : ∀ᶠ u in 𝓝 t, (proj J K p u).2 ≤ m*(proj J K p u).1+d) :
      ∀ᶠ u in 𝓝 t, F (K.curve u) ≤ F (K.curve p) := by
    filter_upwards [r,(h.near tendsto_const_nhds tendsto_id).1] with u l g
    apply sub_nonpos.mp
    rw [show F = normal J m d from rfl,signed_reading (show front J K p u from g)]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt g) (sub_nonpos.mpr l)
  refine ⟨⟨F,F (K.curve p),![i,j,k],n,rfl,normal_axis e,q,?_,?_⟩,ei⟩
  · intro w
    fin_cases w
    · exact ei
    · exact hit sj ej
    exact hit sk ek
  intro w
  fin_cases w
  · exact .inr (below si y)
  · left
    filter_upwards [z,(sj.near tendsto_const_nhds tendsto_id).1] with u l g
    apply sub_nonneg.mp
    change F (K.curve u) - F (K.curve p) ≥ 0
    rw [show F = normal J m d from rfl,signed_reading (show front J K p u from g)]
    exact mul_nonneg (le_of_lt g) (sub_nonneg.mpr l)
  exact .inr (below sk v)

variable {S T : Set ℝ} {M : NNReal} {l r : ℝ}

theorem low_support {B : ℝ} (hi : front J K p i)
    (cover : ∀ᶠ x in 𝓝 (proj J K p i).1, ∃ y ∈ T, proj J K p y = (x,m*x+d))
    (test : ∀ᶠ x in 𝓝 i, ∀ y ∈ T, ConeBound J K p B x y) :
    ∀ᶠ x in 𝓝 i, (proj J K p x).2 ≤ m*(proj J K p x).1+d := by
  filter_upwards [test,(hi.near tendsto_const_nhds tendsto_id).2.2.fst_nhds.eventually cover] with x b v
  obtain ⟨y,h,eq⟩ := v
  have w := b _ h
  dsimp only [id] at eq
  simpa only [ConeBound,eq,sub_self,abs_zero,mul_zero,sub_nonpos] using w

theorem common_pair (e : (x,m*x+d) ∈ common J K p S T) :
    ∃ i ∈ S, ∃ j ∈ T, proj J K p i = (x,m*x+d) ∧ proj J K p j = (x,m*x+d) := by
  obtain ⟨⟨i,j⟩,⟨⟨mi,mj⟩,z⟩,w⟩ := e
  exact ⟨i,mi,j,mj,w,(show proj J K p i = proj J K p j from z).symm.trans w⟩

theorem Patch.listed (h : Patch J K p M S T)
    (a : Faithful J) (lr : l < r)
    (seg : ∀ x ∈ Icc l r, (x,m*x+d) ∈ common J K p S T) :
    {z | normal J m d z = normal J m d (K.curve p)} ∈ planes K ∧
      ∃ i ∈ S, normal J m d (K.curve i) = normal J m d (K.curve p) := by
  obtain ⟨x,lx,xr⟩ := exists_between lr
  obtain ⟨y,xy,yr⟩ := exists_between xr
  obtain ⟨i,mi,j,mj,ai,aj⟩ := common_pair (seg x ⟨lx.le,xr.le⟩)
  obtain ⟨k,mk,_,_,ak,_⟩ := common_pair (seg y ⟨(lx.trans xy).le,yr.le⟩)
  have cover {u z : ℝ} (hu : proj J K p u = (z,m*z+d)) (lz : l < z) (zr : z < r) :
      ∀ᶠ s in 𝓝 (proj J K p u).1, ∃ w ∈ T, proj J K p w = (s,m*s+d) := by
    rw [hu]
    filter_upwards [Icc_mem_nhds lz zr] with s ms
    obtain ⟨_,_,w,mw,_,ew⟩ := common_pair (seg _ ms)
    exact ⟨w,mw,ew⟩
  have high : ∀ᶠ u in 𝓝 j, m*(proj J K p u).1+d ≤ (proj J K p u).2 := by
    have c := (h.lt _ mj).near tendsto_const_nhds tendsto_id
    filter_upwards [h.second _ mj,c.2.2.fst_nhds.eventually
      (show Icc l r ∈ 𝓝 (proj J K p j).1 by rw [aj]; exact Icc_mem_nhds lx xr)] with u b eye
    obtain ⟨v,mv,_,_,eq,_⟩ := common_pair (seg _ eye)
    dsimp only [id] at eq
    simpa only [ConeBound,eq,sub_self,abs_zero,mul_zero,sub_nonpos] using b _ mv
  obtain ⟨listed,hit⟩ := three_listed a (h.ls _ mi) (h.lt _ mj) (h.ls _ mk) (h.nz _ mi _ mj)
    (ai.trans aj.symm) (by rw [ak,aj]; exact xy.ne') (m:=m) (d:=d) (by rw [aj]) (by rw [ak])
    (low_support (h.ls _ mi) (cover ai lx xr) (h.first _ mi)) high
    (low_support (h.ls _ mk) (cover ak (lx.trans xy) yr) (h.first _ mk))
  exact ⟨listed,i,mi,hit⟩

end
end Tame.Graph
end

/-! ## Intrexagon.WeakPatch -/
section

/-!
# Weak contact patches have singleton components

An interval in the abscissas of common projections would force a
straight subsegment and therefore three supports in the same plane.
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support
open scoped NNReal
noncomputable section

variable {J : Camera} {K : Knot} {p : ℝ} {S T : Set ℝ} {M : ℝ≥0}
  {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

def BoundOn (J : Camera) (K : Knot) (p : ℝ) (M : ℝ≥0) (S T : Set ℝ) :=
  ∀ i ∈ S, ∀ j ∈ T, ConeBound J K p M i j

def Avoids (J : Camera) (K : Knot) (p : ℝ) (S : Set ℝ) :=
  ∀ m d : ℝ, {z | normal J m d z = normal J m d (K.curve p)} ∈ planes K →
    ∀ i ∈ S, normal J m d (K.curve i) ≠ normal J m d (K.curve p)

theorem Patch.no_interval (h : Patch J K (ξ r) M S T) (a : Faithful J)
    (s : TwoSecants (K.curve ∘ ξ) r) (c : Continuous ξ)
    (keep : ∀ᶠ q in 𝓝 r, BoundOn J K (ξ q) M S T)
    (avoid : Avoids J K (ξ r) S)
    {u w : ℝ} (uw : u < w) (iv : Icc u w ⊆ Prod.fst '' common J K (ξ r) S T) : False := by
  obtain ⟨g,l,lift⟩ := h.graph
  obtain ⟨A,B,C,nz,op⟩ := lift.opposed (M := M) c s a
    (keep.mono fun _ z i mi j mj => z _ mi.1.1 _ mj.1.2)
  have hit : Icc u w ⊆ abscissa J K (ξ r) '' pairs J K (ξ r) S T := by
    intro y m
    obtain ⟨_,⟨q,mq,rfl⟩,rfl⟩ := iv m
    exact ⟨q,mq,rfl⟩
  obtain ⟨b,d,m,y,ub,bd,dw,seg⟩ := op.segment h.compact h.cont.fst l uw hit nz
  have line (x) (mx : x ∈ Icc b d) : (x,m*x+y) ∈ common J K (ξ r) S T := by
    have gy := seg x mx
    obtain ⟨q,mq,rfl⟩ := hit ⟨ub.le.trans mx.1,mx.2.trans dw.le⟩
    exact ⟨q,mq,by dsimp only; rw [lift.first q mq,gy]⟩
  obtain ⟨plane,i,mi,eq⟩ := h.listed a bd line
  exact avoid m y plane i mi eq

theorem Patch.disconnected (h : Patch J K (ξ r) M S T) (a : Faithful J)
    (s : TwoSecants (K.curve ∘ ξ) r) (c : Continuous ξ)
    (keep : ∀ᶠ q in 𝓝 r, BoundOn J K (ξ q) M S T)
    (avoid : Avoids J K (ξ r) S) : IsTotallyDisconnected (common J K (ξ r) S T) := by
  intro D b conn
  have no (x) (mx : x ∈ D) (y) (my : y ∈ D) : y.1 ≤ x.1 := by
    by_contra! xy
    have o := (conn.image Prod.fst continuous_fst.continuousOn).ordConnected
    exact h.no_interval a s c keep avoid xy
      ((o.out (mem_image_of_mem _ mx) (mem_image_of_mem _ my)).trans (image_mono b))
  intro x mx y my
  have ex := (no y my x mx).antisymm (no x mx y my)
  have e := h.lip (b mx) (b my)
  rw [ex,dist_self,mul_zero] at e
  exact Prod.ext ex (dist_le_zero.mp e)

end
end Tame.Graph
end

/-! ## Intrexagon.PlaneEscape -/
section

/-!
# Which three-support planes can contain a generic viewer?

At each residual mark, a plane containing the viewer must contain a
whole relative neighborhood of viewers. In the planar case that
neighborhood determines the viewing plane.
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support Ray
noncomputable section

variable {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y} {P : Y → Space}
  {J : Camera} {K : Knot} {S : Set ℝ}

def Stays (K : Knot) (P : Y → Space) (r : Y) :=
  ∀ H ∈ planes K, P r ∈ H → ∀ᶠ q in 𝓝 r, P q ∈ H

theorem stays (K : Knot) (c : Continuous P) : ∀ᶠ r in residual Y, Stays K P r := by
  unfold Stays
  refine (eventually_countable_ball (countable_planes K)).mpr ?_
  intro Q mq
  have cl : IsClosed Q := by
    obtain ⟨H,b,_,_,rfl,_⟩ := mq
    exact isClosed_eq H.continuous continuous_const
  exact Generic.persists (cl.preimage c)

theorem EscapesLines.not_axis (l : EscapesLines P) (r : Y) (n : Space) :
    ¬ ∀ᶠ q in 𝓝 r, P q ∈ axisLine (P r) n := by
  intro e
  obtain ⟨U,sub,o,m⟩ := mem_nhds_iff.mp e
  obtain ⟨q,mq,f⟩ := l U o ⟨r,m⟩ (P r) n
  exact f (sub mq)

theorem axis_direction (a : Faithful J) {m d : ℝ} (ne : m ≠ 0 ∨ d ≠ 0) :
    ∃ n : Space, ∀ z, J.Y z = 0 → normal J m d z = 0 → z ∈ Submodule.span ℝ {n} := by
  rcases ne with m0|d0
  · obtain ⟨n,e⟩ := a.direction (-d/m)
    refine ⟨n,fun z yz b => Submodule.mem_span_singleton.mpr ⟨J.L z,e z yz ?_⟩⟩
    simp only [normal,sub_apply,smul_apply,smul_eq_mul,yz] at b
    field_simp
    linarith only [b]
  let R : Camera := ⟨J.X,J.L,J.Y⟩
  have f : Faithful R := fun i x l y => a i l x y
  obtain ⟨n,e⟩ := f.direction (-m/d)
  refine ⟨n,fun z yz b => Submodule.mem_span_singleton.mpr ⟨J.X z,e z yz ?_⟩⟩
  simp only [normal,sub_apply,smul_apply,smul_eq_mul,yz] at b
  change J.L z = -m/d * J.X z
  field_simp
  linarith only [b]

theorem Stays.avoids (p : Stays K (K.curve ∘ ξ) r) (l : EscapesLines (K.curve ∘ ξ))
    (a : Faithful J) (flat : ∀ q, J.Y (K.curve (ξ q) - K.curve (ξ r)) = 0)
    (off : ∀ i ∈ S, (proj J K (ξ r) i).2 ≠ 0) :
    Avoids J K (ξ r) S := by
  intro m d listed i mi e
  have ne : m ≠ 0 ∨ d ≠ 0 := by
    by_contra! bad
    have same : J.Y (K.curve i) = J.Y (K.curve (ξ r)) := by
      simpa [normal,bad.1,bad.2] using e
    exact off i mi (by simp [proj,ray,same])
  obtain ⟨n,b⟩ := axis_direction a ne
  apply l.not_axis r n
  filter_upwards [p _ listed (show normal J m d (K.curve (ξ r)) = _ from rfl)] with q u
  apply b _ (flat q)
  rw [map_sub]
  exact sub_eq_zero.mpr u

end
end Tame.Graph
end

/-! ## Intrexagon.ConePersistence -/
section

/-!
# Persistence of countably many cone tests
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord
open scoped NNReal
noncomputable section

variable {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {K : Knot} {J : Camera}
  {p : Y} {S T : Set ℝ} {M : ℝ≥0}

theorem whole_front (c : Continuous ξ) (cp : IsCompact S)
    (good : ∀ i ∈ S, front J K (ξ p) i) :
    ∀ᶠ q in 𝓝 p, ∀ i ∈ S, front J K (ξ q) i :=
  cp.eventually_forall_of_forall_eventually fun i mi =>
    ((good i mi).near ((c.tendsto p).comp (continuous_fst.tendsto (p,i)))
      (continuous_snd.tendsto (p,i))).1

theorem bound_close (c : Continuous ξ)
    (a : p ∈ closure {q | BoundOn J K (ξ q) M S T})
    (l : ∀ i ∈ S, front J K (ξ p) i) (r : ∀ j ∈ T, front J K (ξ p) j) :
    BoundOn J K (ξ p) M S T := by
  intro i mi j mj
  have fi := ((l _ mi).near (c.tendsto p) tendsto_const_nhds).2.2
  have fj := ((r _ mj).near (c.tendsto p) tendsto_const_nhds).2.2
  exact le_of_tendsto_of_tendsto_of_frequently (fi.snd_nhds.sub fj.snd_nhds)
    ((fi.fst_nhds.sub fj.fst_nhds).abs.const_mul (M:ℝ))
    ((mem_closure_iff_frequently.mp a).mono fun _ h => h _ mi _ mj)

theorem keep_bound (J : Camera) (K : Knot) (c : Continuous ξ) (M : ℝ≥0) (S T : Set ℝ) :
    ∀ᶠ p in residual Y, Patch J K (ξ p) M S T →
      ∀ᶠ q in 𝓝 p, BoundOn J K (ξ q) M S T := by
  let E := {q | BoundOn J K (ξ q) M S T}
  filter_upwards [Generic.persists (isClosed_closure (s := E))] with p a h
  have ep : p ∈ E := fun i mi j mj => (h.first i mi).self_of_nhds j mj
  filter_upwards [a (subset_closure ep),whole_front c h.cs h.ls,whole_front c h.ct h.lt]
    with q e l r
  exact bound_close c e l r

abbrev BoxCode := ℚ × ℚ

def times (b : BoxCode) := Icc (b.1:ℝ) (b.2:ℝ)

theorem inner_box {i : ℝ} {A : Set ℝ} (m : A ∈ 𝓝 i) :
    ∃ b : BoxCode, times b ∈ 𝓝 i ∧ times b ⊆ interior A := by
  obtain ⟨l,r,⟨li,ir⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr m))
  obtain ⟨u,lu,ui⟩ := exists_rat_btwn li
  obtain ⟨w,iw,wr⟩ := exists_rat_btwn ir
  exact ⟨(u,w),Icc_mem_nhds ui iw,(Icc_subset_Ioo lu wr).trans sub⟩

def regular (J : Camera) (K : Knot) (ξ : Y → ℝ) (p : Y) :=
  ∀ (i : ℕ) (a b : BoxCode), Patch J K (ξ p) (i:ℝ≥0) (times a) (times b) →
    ∀ᶠ q in 𝓝 p, BoundOn J K (ξ q) i (times a) (times b)

theorem regular_generic (J : Camera) (K : Knot) (c : Continuous ξ) :
    ∀ᶠ p in residual Y, regular J K ξ p := by
  unfold regular
  exact eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun a =>
    eventually_countable_forall.mpr fun b => keep_bound J K c i (times a) (times b)

end
end Tame.Graph
end

/-! ## Intrexagon.RationalFrame -/
section

/-!
# Countably many frames suffice for the cone test
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support
open scoped NNReal
noncomputable section

def look (J : Camera) (a b : ℝ) : Camera :=
  ⟨J.L, J.X - (a/b) • J.Y, b⁻¹ • J.Y⟩

def shear (a b : ℝ) (z : Pt) : Pt := (z.1 - (a/b)*z.2,b⁻¹*z.2)
def unshear (a b : ℝ) (z : Pt) : Pt := (z.1+a*z.2,b*z.2)

variable {J : Camera} {K : Knot} {p i j a b : ℝ}

theorem shear_eq (a b : ℝ) :
    shear a b = ⇑((LinearMap.fst ℝ ℝ ℝ - (a/b) • LinearMap.snd ℝ ℝ ℝ).prod
      (b⁻¹ • LinearMap.snd ℝ ℝ ℝ)) := rfl

theorem undo (a : ℝ) (nz : b ≠ 0) : Function.LeftInverse (unshear a b) (shear a b) := by
  intro z
  simp [shear,unshear,div_eq_mul_inv,mul_assoc,mul_inv_cancel_left₀ nz]

theorem cont_shear (a b : ℝ) : Continuous (shear a b) := by
  rw [shear_eq]; exact LinearMap.continuous_of_finiteDimensional _

theorem proj_look (J : Camera) (K : Knot) (a b p i : ℝ) :
    proj (look J a b) K p i = shear a b (proj J K p i) := by
  ext <;> simp [look,shear,proj,alt,sub_apply,smul_apply] <;> ring

theorem orig (J : Camera) (K : Knot) (a p i : ℝ) (nz : b ≠ 0) :
    proj J K p i = unshear a b (proj (look J a b) K p i) := by
  rw [proj_look,undo a nz _]

theorem faithful_look (f : Faithful J) (a : ℝ) (nz : b ≠ 0) : Faithful (look J a b) := by
  intro z l x y
  simp only [look,sub_apply,smul_apply,smul_eq_mul] at x y
  have y0 := (mul_eq_zero.mp y).resolve_left (inv_ne_zero nz)
  exact f z l (by simpa only [y0,mul_zero,sub_zero] using x) y0

theorem missed (h : ¬ OrdinaryFull J K p i j) :
    ∃ a b : ℚ, (b:ℝ) ≠ 0 ∧ ¬ Fixed J K p i j ((a:ℝ),(b:ℝ)) := by
  by_contra! all
  apply h
  apply all_of_strict
  intro U nz
  have d : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨s,m,c⟩ := mem_closure_iff_seq_limit.mp (d U)
  refine fixed_limit tendsto_const_nhds tendsto_const_nhds c ?_
  filter_upwards [c.snd_nhds.eventually_ne nz] with n l
  obtain ⟨⟨a,b⟩,e⟩ := m n
  rw [← e] at l ⊢
  exact all a b l

theorem finite_slope (hi : front J K p i) (hj : front J K p j)
    (same : proj J K p i = proj J K p j) (nz : b ≠ 0) (bad : ¬ Fixed J K p i j (a,b)) :
    ∃ n : ℕ, ∀ᶠ w : Marks in 𝓝 (i,j), ConeBound (look J a b) K p n w.1 w.2 := by
  let R := look J a b
  let F := proj R K p
  have e : F i = F j := by unfold F R; rw [proj_look,proj_look,same]
  by_contra none
  have fail (n : ℕ) : ∃ w : Marks, dist w (i,j) < scale n ∧
      ((n:ℝ)+1) * |(F w.1).1 - (F w.2).1| < (F w.1).2 - (F w.2).2 := by
    by_contra! ok
    apply none
    refine ⟨n+1,?_⟩
    filter_upwards [Metric.ball_mem_nhds (i,j) (scale_pos n)] with w m
    unfold ConeBound
    rw [Nat.cast_add,Nat.cast_one]
    exact ok _ m
  choose w near lt using fail
  have c : Tendsto w atTop (𝓝 (i,j)) := Metric.tendsto_nhds.mpr fun δ d =>
    (scale_small.eventually (gt_mem_nhds d)).mono fun n z => (near n).trans z
  let X (n : ℕ) := (F (w n).1).1 - (F (w n).2).1
  let Y (n : ℕ) := (F (w n).1).2 - (F (w n).2).2
  have pos (n) : 0 < Y n := lt_of_le_of_lt (by positivity) (lt n)
  have u := ((show front R K p i from hi).near tendsto_const_nhds c.fst_nhds).2.2
  have v := ((show front R K p j from hj).near tendsto_const_nhds c.snd_nhds).2.2
  have cy : Tendsto Y atTop (𝓝 0) := by
    have t : Tendsto Y atTop (𝓝 ((F i).2-(F j).2)) := u.snd_nhds.sub v.snd_nhds
    rwa [e,sub_self] at t
  have cx : Tendsto (fun n => X n / Y n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) scale_small
    simp only [Function.comp_apply,abs_div,abs_of_pos (pos n),scale]
    apply le_of_lt
    rw [div_lt_div_iff₀ (pos n) (by positivity),one_mul,mul_comm]
    exact lt n
  have ca : Tendsto (fun n => X n / Y n + a) atTop (𝓝 a) := by simpa using cx.add_const a
  apply bad
  refine ⟨_,_,Y,_,c.fst_nhds,c.snd_nhds,cy,ca.prodMk_nhds tendsto_const_nhds,
    Eventually.of_forall fun n => ⟨pos n,?_⟩⟩
  have h : Y n * (X n / Y n) = X n := mul_div_cancel₀ _ (pos n).ne'
  rw [orig J K a p _ nz,orig J K a p (w n).2 nz]
  change unshear a b (F (w n).1) = unshear a b (F (w n).2) + Y n • (X n/Y n+a,b)
  ext
  · simp only [unshear,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_add,h]
    unfold X Y
    ring
  simp only [unshear,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  unfold Y
  ring

theorem rational_test (hi : front J K p i) (hj : front J K p j)
    (same : proj J K p i = proj J K p j) (weak : ¬ OrdinaryFull J K p i j) :
    ∃ (a b : ℚ) (n : ℕ), (b:ℝ) ≠ 0 ∧
      ∀ᶠ w : Marks in 𝓝 (i,j), ConeBound (look J a b) K p n w.1 w.2 := by
  obtain ⟨a,b,nz,bad⟩ := missed weak
  obtain ⟨n,test⟩ := finite_slope hi hj same nz bad
  exact ⟨a,b,n,nz,test⟩

end
end Tame.Graph
end

/-! ## Intrexagon.TypicalViewer -/
section

/-!
# Uniform data at a typical viewer and small rational boxes
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support
open scoped NNReal
noncomputable section

variable {J : Camera} {K : Knot} {p i j a b : ℝ} {S T D : Set ℝ}
  {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

theorem common_look (J : Camera) (K : Knot) (p a : ℝ) (S T : Set ℝ) (nz : b ≠ 0) :
    common (look J a b) K p S T = shear a b '' common J K p S T := by
  have e : pairs (look J a b) K p S T = pairs J K p S T := by
    ext w
    simp only [pairs,mem_inter_iff,mem_ofPred_eq,proj_look,(undo a nz).injective.eq_iff]
  simp only [common,e,image_image,proj_look]

theorem unframe (nz : b ≠ 0)
    (c : IsCompact (common (look J a b) K p S T))
    (d : IsTotallyDisconnected (common (look J a b) K p S T)) :
    IsCompact (common J K p S T) ∧ IsTotallyDisconnected (common J K p S T) := by
  rw [common_look J K p a S T nz] at c d
  refine ⟨?_,isTotallyDisconnected_of_image (cont_shear _ _).continuousOn (undo a nz).injective d⟩
  have cc := c.image (show Continuous (unshear a b) by unfold unshear; fun_prop)
  simpa only [image_image,undo a nz _,image_id'] using cc

theorem patch_inside (hi : front J K p i) (hj : front J K p j)
    (ne : alt J K p i ≠ alt J K p j) (md : D ∈ 𝓝 i) {n : ℕ}
    (bd : ∀ᶠ w : Marks in 𝓝 (i,j), ConeBound J K p n w.1 w.2) :
    ∃ A B : BoxCode, times A ∈ 𝓝 i ∧ times B ∈ 𝓝 j ∧ times A ⊆ D ∧
      Patch J K p n (times A) (times B) := by
  obtain ⟨l,x,_⟩ := hi.near tendsto_const_nhds (continuous_fst.tendsto (i,j))
  obtain ⟨r,y,_⟩ := hj.near tendsto_const_nhds (continuous_snd.tendsto (i,j))
  have e : ∀ᶠ w : Marks in 𝓝 (i,j), w.1 ∈ D ∧ front J K p w.1 ∧ front J K p w.2 ∧
      alt J K p w.1 ≠ alt J K p w.2 ∧ ConeBound J K p n w.1 w.2 := by
    filter_upwards [(continuous_fst.tendsto (i,j)).eventually md,l,r,
      (x.sub y).eventually_ne (sub_ne_zero.mpr ne),bd] with w d u v z t
    exact ⟨d,u,v,sub_ne_zero.mp z,t⟩
  obtain ⟨U,mu,V,mv,good⟩ := mem_nhds_prod_iff.mp e
  obtain ⟨A,ia,sa⟩ := inner_box mu
  obtain ⟨B,jb,sb⟩ := inner_box mv
  have ma := mem_of_mem_nhds ia
  have mb := mem_of_mem_nhds jb
  have su := sa.trans interior_subset
  have sv := sb.trans interior_subset
  have g (x) (u : x ∈ U) (y) (v : y ∈ V) := good (show (x,y) ∈ U ×ˢ V from ⟨u,v⟩)
  refine ⟨A,B,ia,jb,fun _ m => (g _ (su m) _ (sv mb)).1,
    isCompact_Icc,isCompact_Icc,fun _ m => (g _ (su m) _ (sv mb)).2.1,
    fun _ m => (g _ (su ma) _ (sv m)).2.2.1,fun _ m _ k => (g _ (su m) _ (sv k)).2.2.2.1,?_,?_⟩
  · intro x m
    filter_upwards [mem_interior_iff_mem_nhds.mp (sa m)] with u f y k
    simpa using (g _ f _ (sv k)).2.2.2.2
  intro y m
  filter_upwards [mem_interior_iff_mem_nhds.mp (sb m)] with v f x k
  simpa using (g _ (su k) _ f).2.2.2.2

structure Typical (J : Camera) (K : Knot) (ξ : Y → ℝ) (r : Y) : Prop where
  move : TwoSecants (K.curve ∘ ξ) r
  plane : Stays K (K.curve ∘ ξ) r
  cone : ∀ a b : ℚ, regular (look J a b) K ξ r

theorem typical [SecondCountableTopology Y] (J : Camera) (c : Continuous ξ)
    (l : EscapesLines (K.curve ∘ ξ)) : ∀ᶠ r in residual Y, Typical J K ξ r := by
  have R : ∀ᶠ r in residual Y, ∀ a b : ℚ, regular (look J a b) K ξ r :=
    eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b =>
      regular_generic _ _ c
  filter_upwards [two_secants l (K.continuous.comp c),stays K (K.continuous.comp c),R]
    with r u v w
  exact ⟨u,v,w⟩

/-- A typical viewer needs only the countable list of projected pairs of boxes,
in the original coordinates. The bound is allowed to use a different frame per hit. -/
theorem Typical.box (h : Typical J K ξ r) (f : Faithful J) (c : Continuous ξ)
    (hi : front J K (ξ r) i) (hj : front J K (ξ r) j)
    (same : proj J K (ξ r) i = proj J K (ξ r) j) (ne : alt J K (ξ r) i ≠ alt J K (ξ r) j)
    (weak : ¬ OrdinaryFull J K (ξ r) i j)
    (md : D ∈ 𝓝 i) (away : ∀ a b : ℚ, (b:ℝ) ≠ 0 → ∀ S ⊆ D, Avoids (look J a b) K (ξ r) S) :
    ∃ A B : BoxCode, let Q := common J K (ξ r) (times A) (times B)
                     proj J K (ξ r) i ∈ Q ∧ IsCompact Q ∧ IsTotallyDisconnected Q := by
  obtain ⟨a,b,n,nz,bd⟩ := rational_test hi hj same weak
  obtain ⟨A,B,ia,jb,sa,p⟩ := patch_inside (J := look J a b) hi hj ne md bd
  exact ⟨A,B,⟨(i,j),⟨⟨mem_of_mem_nhds ia,mem_of_mem_nhds jb⟩,same⟩,rfl⟩,unframe (J := J) nz p.common_compact
    (p.disconnected (faithful_look f a nz) h.move c (h.cone a b n A B p) (away a b nz _ sa))⟩

end
end Tame.Graph
end

/-! ## Intrexagon.ClopenPieces -/
section

/-!
# Separation in a countable union of totally disconnected compacta

Start with two closed sets. At each stage cover the next compactum
by the interiors of an enlarged pair of disjoint closed sets.
-/
namespace Tame.Graph
open Set Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T4Space X]

def Thin (P : Set X) := ∃ H : ℕ → Set X, (∀ n, IsCompact (H n) ∧ IsTotallyDisconnected (H n)) ∧
  P ⊆ ⋃ n, H n

omit [T4Space X] in
theorem thin_of_boxes {P : Set X} {ι : Type} [Nonempty ι] [Countable ι] (H : ι → Set X)
    (h : ∀ u ∈ P, ∃ i, u ∈ H i ∧ IsCompact (H i) ∧ IsTotallyDisconnected (H i)) : Thin P := by
  classical
  obtain ⟨s,m⟩ := exists_surjective_nat ι
  let ok i := IsCompact (H i) ∧ IsTotallyDisconnected (H i)
  refine ⟨fun n => if ok (s n) then H (s n) else ∅,?_,?_⟩
  · intro n
    dsimp only
    split
    · assumption
    exact ⟨isCompact_empty,isTotallyDisconnected_empty⟩
  intro u mu
  obtain ⟨i,mi,good⟩ := h u mu
  obtain ⟨n,rfl⟩ := m i
  exact mem_iUnion.mpr ⟨n,by simpa only [ite_eq_left (show ok _ from good)] using mi⟩

structure Sides (X : Type) [TopologicalSpace X] where
  A : Set X
  B : Set X
  ca : IsClosed A
  cb : IsClosed B
  sep : Disjoint A B

private theorem Sides.cover (s : Sides X) {H : Set X} (c : IsCompact H)
    (d : IsTotallyDisconnected H) :
    ∃ t : Sides X, s.A ⊆ t.A ∧ s.B ⊆ t.B ∧ H ⊆ t.A ∪ t.B := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp c
  have : TotallyDisconnectedSpace H := totallyDisconnectedSpace_subtype_iff.mpr d
  let f := (Subtype.val : H → X)
  obtain ⟨U,u,a,b⟩ := exists_clopen_of_closed_subset_open
    (s.ca.preimage continuous_subtype_val) (s.cb.isOpen_compl.preimage (show Continuous f from
    continuous_subtype_val)) (fun _ m => disjoint_left.mp s.sep m)
  have e : Disjoint (s.A ∪ f '' U) (s.B ∪ f '' Uᶜ) := by
    apply disjoint_left.mpr
    rintro x (xA|⟨y,yU,rfl⟩) (xB|⟨z,zU,e⟩)
    · exact disjoint_left.mp s.sep xA xB
    · exact zU (a (by change f z ∈ s.A; rwa [e]))
    · exact b yU xB
    · exact zU ((show z = y from Subtype.ext e).symm ▸ yU)
  refine ⟨⟨_,_,s.ca.union (u.isClosed.isCompact.image continuous_subtype_val).isClosed,
    s.cb.union (u.compl.isClosed.isCompact.image continuous_subtype_val).isClosed,e⟩,
    subset_union_left,subset_union_left,?_⟩
  intro x m
  by_cases z : (⟨x,m⟩ : H) ∈ U
  · exact Or.inl (Or.inr ⟨_,z,rfl⟩)
  exact Or.inr (Or.inr ⟨⟨x,m⟩,z,rfl⟩)

private theorem Sides.enlarge (s : Sides X) :
    ∃ t : Sides X, s.A ⊆ interior t.A ∧ s.B ⊆ interior t.B := by
  obtain ⟨U,o,a,b⟩ := normal_exists_closure_subset s.ca s.cb.isOpen_compl
    (fun _ m => disjoint_left.mp s.sep m)
  obtain ⟨V,q,v,u⟩ := normal_exists_closure_subset s.cb isClosed_closure.isOpen_compl
    (show s.B ⊆ (closure U)ᶜ from fun _ m n => b n m)
  exact ⟨⟨_,_,isClosed_closure,isClosed_closure,disjoint_left.mpr (fun _ m n => u n m)⟩,
    a.trans (interior_maximal subset_closure o),v.trans (interior_maximal subset_closure q)⟩

private theorem Sides.grow (s : Sides X) {H : Set X} (c : IsCompact H)
    (d : IsTotallyDisconnected H) :
    ∃ t : Sides X, s.A ⊆ interior t.A ∧ s.B ⊆ interior t.B ∧
      H ⊆ interior t.A ∪ interior t.B := by
  obtain ⟨u,a,b,j⟩ := s.cover c d
  obtain ⟨t,k,l⟩ := u.enlarge
  exact ⟨t,a.trans k,b.trans l,j.trans (union_subset_union k l)⟩

variable {P A B : Set X}

theorem Thin.separate (h : Thin P) (a : IsClosed A) (b : IsClosed B) (ab : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∧ B ⊆ V ∧ P ⊆ U ∪ V := by
  obtain ⟨H,c,sub⟩ := h
  choose step ok using fun n (s : Sides X) => s.grow (c n).1 (c n).2
  let s : ℕ → Sides X := Nat.rec ⟨A,B,a,b,ab⟩ step
  have e (n : ℕ) : (s n).A ⊆ interior (s (n+1)).A ∧ (s n).B ⊆ interior (s (n+1)).B ∧
      H n ⊆ interior (s (n+1)).A ∪ interior (s (n+1)).B := ok n (s n)
  have ma : Monotone fun n => (s n).A :=
    monotone_nat_of_le_succ fun n => (e n).1.trans interior_subset
  have mb : Monotone fun n => (s n).B :=
    monotone_nat_of_le_succ fun n => (e n).2.1.trans interior_subset
  refine ⟨⋃ n, interior (s n).A,⋃ n, interior (s n).B,isOpen_iUnion fun _ => isOpen_interior,
    isOpen_iUnion fun _ => isOpen_interior,?_,(e 0).1.trans (subset_iUnion (fun n => interior (s n).A) (0+1)),
    (e 0).2.1.trans (subset_iUnion (fun n => interior (s n).B) (0+1)),?_⟩
  · exact disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j =>
      ((s (max i j)).sep).mono (interior_subset.trans (ma (le_max_left _ _)))
        (interior_subset.trans (mb (le_max_right _ _)))
  exact sub.trans (iUnion_subset fun i => (e i).2.2.trans
    (union_subset_union (subset_iUnion (fun n => interior (s n).A) (i+1)) (subset_iUnion (fun n => interior (s n).B) (i+1))))

theorem Thin.isolated (h : Thin P) (b : IsClosed B) {D : Set X}
    (c : IsPreconnected D) (sub : D ⊆ B ∪ P) {u : X} (m : u ∈ D) (off : u ∉ B) :
    D.Subsingleton := by
  suffices ∀ v ∈ D, u = v from fun x mx y my => (this x mx).symm.trans (this y my)
  intro v mv
  by_contra ne
  obtain ⟨U,V,o,q,d,l,r,cover⟩ := h.separate (isClosed_singleton (x := u))
    (b.union (isClosed_singleton (x := v)))
    (disjoint_singleton_left.mpr (show u ∉ B ∪ {v} from fun z => z.elim off ne))
  have all : D ⊆ U ∪ V := sub.trans (union_subset
    ((show B ⊆ B ∪ {v} from subset_union_left).trans (r.trans subset_union_right)) cover)
  have choice := isPreconnected_iff_subset_of_disjoint.mp c U V o q all (by rw [d.inter_eq,inter_empty])
  exact choice.elim (fun f => disjoint_left.mp d (f mv) (r (Or.inr rfl)))
    (fun f => disjoint_left.mp d (l rfl) (f m))

theorem Thin.disconnected (h : Thin P) : IsTotallyDisconnected P := by
  intro D sub c
  rcases D.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · exact subsingleton_empty
  exact h.isolated isClosed_empty c (sub.trans subset_union_right) m (notMem_empty x)

end
end Tame.Graph
end

/-! ## Intrexagon.WeakVision -/
section

/-!
# All weak ordinary projections at one viewer
-/
namespace Tame.Graph
open Set Filter Topology Placed Support Chord Level
noncomputable section

def weak (J : Camera) (K : Knot) (p : ℝ) (D : Set ℝ) : Set Pt :=
  {u | ∃ i ∈ D, ∃ j, Bond J K p i j ∧ ¬ OrdinaryFull J K p i j ∧ proj J K p i = u}

def ordinary (J : Camera) (K : Knot) (p : ℝ) : Set ℝ :=
  {i | (proj J K p i).2 ≠ 0}

def SparsePlane (J : Camera) (K : Knot) (p : ℝ) :=
  Thin (weak J K p (ordinary J K p))

variable {J : Camera} {K : Knot} {D : Set ℝ} {Y : Type} [MetricSpace Y]
  {ξ : Y → ℝ} {r : Y}

theorem Typical.small (h : Typical J K ξ r) (f : Faithful J) (c : Continuous ξ)
    (away : ∀ a b : ℚ, (b:ℝ) ≠ 0 → ∀ S ⊆ D, Avoids (look J a b) K (ξ r) S)
    (nh : ∀ i ∈ D, front J K (ξ r) i → D ∈ 𝓝 i) : Thin (weak J K (ξ r) D) := by
  refine thin_of_boxes (fun w : BoxCode × BoxCode => common J K (ξ r) (times w.1) (times w.2)) ?_
  rintro _ ⟨i,m,j,k,w,rfl⟩
  obtain ⟨A,B,g⟩ := h.box f c k.low k.high k.same k.lt.ne w (nh i m k.low) away
  exact ⟨(A,B),g⟩

theorem Typical.planar (h : Typical J K ξ r) (f : Faithful J) (c : Continuous ξ)
    (l : EscapesLines (K.curve ∘ ξ))
    (flat : ∀ q, J.Y (K.curve (ξ q) - K.curve (ξ r)) = 0) :
    SparsePlane J K (ξ r) := by
  apply h.small f c
  · intro a b nz S sub
    apply h.plane.avoids l (faithful_look f a nz)
    · intro q
      simp [look,flat]
    intro i m
    rw [proj_look]
    exact mul_ne_zero (inv_ne_zero nz) (sub m)
  intro i m hi
  exact (hi.near tendsto_const_nhds tendsto_id).2.2.snd_nhds.eventually_ne m

end
end Tame.Graph
end

/-! ## Intrexagon.SightTriple -/
section

/-!
# A collinear triple and its image from another eye
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

abbrev ThreeTimes := ℝ × ℝ × ℝ

structure OnBeam (K : Knot) (q : ℝ) (w : ThreeTimes) : Prop where
  middle : ∀ p, ray K p w.2.1 ∈ openSegment ℝ (ray K p w.1) (ray K p w.2.2)
  spine : ∀ p, ∃ a b : ℝ, ray K p q = a • ray K p w.1 + b • ray K p w.2.2

theorem same_beam (f : Faithful J) (a : front J K p h) (b : front J K p x)
    (m : proj J K p h = proj J K p x) :
    ray K p x = (alt J K p h / alt J K p x) • ray K p h := by
  have k : alt J K p h • ray K p h = alt J K p x • ray K p x := by
    apply sub_eq_zero.mp
    apply f
    · simp only [map_sub,map_smul,smul_eq_mul,alt,inv_mul_cancel₀ (ne_of_gt a),
        inv_mul_cancel₀ (ne_of_gt b),sub_self]
    · rw [map_sub,map_smul,map_smul]
      exact sub_eq_zero.mpr (congrArg Prod.fst m)
    · rw [map_sub,map_smul,map_smul]
      exact sub_eq_zero.mpr (congrArg Prod.snd m)
  rw [div_eq_inv_mul, mul_smul,k,inv_smul_smul₀ b.pos.ne']

theorem build_beam (f : Faithful J) (a : Bond J K q e h) (b : Bond J K q x e) :
    OnBeam K q (h,e,x) := by
  let u := alt J K q e / alt J K q h
  let v := alt J K q e / alt J K q x
  have small : u < 1 := (div_lt_one a.high.pos).mpr a.lt
  have large : 1 < v := (one_lt_div b.low.pos).mpr b.lt
  have nz := sub_ne_zero.mpr (small.trans large).ne'
  have l : ray K q h = u • ray K q e := same_beam f a.low a.high a.same
  have k : ray K q x = v • ray K q e := same_beam f b.high b.low b.same.symm
  have eq (p i : ℝ) : ray K p i = ray K q i + ray K p q := by unfold ray; abel
  have rep (p i j : ℝ) (w : i+j=1) :
      i • ray K p h + j • ray K p x = (i*u + j*v) • ray K q e + ray K p q := by
    rw [eq p h,eq p x,l,k,smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
      ← add_smul,← add_smul,w,one_smul]
  constructor
  · intro p
    let i := (v-1)/(v-u)
    let j := (1-u)/(v-u)
    have sum : i+j = 1 := by unfold i j; field_simp; ring
    have c : i*u+j*v = 1 := by unfold i j; field_simp; ring
    have pos := sub_pos.mpr (small.trans large)
    refine ⟨i,j,div_pos (sub_pos.mpr large) pos,div_pos (sub_pos.mpr small) pos,sum,?_⟩
    change i • ray K p h + j • ray K p x = ray K p e
    rw [rep p i j sum,c,one_smul,← eq]
  intro p
  let i := v/(v-u)
  let j := -u/(v-u)
  have sum : i+j = 1 := by unfold i j; field_simp; ring
  have z : i*u+j*v = 0 := by unfold i j; field_simp; ring
  refine ⟨i,j,?_⟩
  change ray K p q = i • ray K p h + j • ray K p x
  rw [rep p i j sum,z,zero_smul,zero_add]

theorem OnBeam.between {w : ThreeTimes} (s : OnBeam K q w)
    (a : front J K p w.1) (b : front J K p w.2.2) (d : front J K p w.2.1) :
    proj J K p w.2.1 ∈ openSegment ℝ (proj J K p w.1) (proj J K p w.2.2) := by
  obtain ⟨i,j,pi,pj,_,rep⟩ := s.middle p
  let u := i * J.L (ray K p w.1) * alt J K p w.2.1
  let v := j * J.L (ray K p w.2.2) * alt J K p w.2.1
  have sum : u+v = 1 := by
    unfold u v
    rw [← add_mul,← smul_eq_mul i,← map_smul,← smul_eq_mul j,← map_smul,← map_add,rep,
      alt,mul_inv_cancel₀ (ne_of_gt d)]
  have ua : u * alt J K p w.1 = i * alt J K p w.2.1 := by
    unfold u alt
    field_simp [ne_of_gt a]
  have vb : v * alt J K p w.2.2 = j * alt J K p w.2.1 := by
    unfold v alt
    field_simp [ne_of_gt b]
  refine ⟨u,v,mul_pos (mul_pos pi a) d.pos,mul_pos (mul_pos pj b) d.pos,sum,?_⟩
  apply Prod.ext <;> simp only [proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,← mul_assoc,ua,vb,← rep,map_add,map_smul] <;> ring

theorem OnBeam.distinct {w : ThreeTimes} (s : OnBeam K q w) (f : Faithful J)
    (a : front J K p w.1) (b : front J K p w.2.2) (ord : (proj J K p w.1).2 ≠ 0)
    (flat : J.Y (ray K p q) = 0) (ne : K.curve q ≠ K.curve p) :
    proj J K p w.1 ≠ proj J K p w.2.2 := by
  intro eq
  obtain ⟨i,j,r⟩ := s.spine p
  rw [same_beam f a b eq,smul_smul,← add_smul] at r
  have nz : J.Y (ray K p w.1) ≠ 0 := fun n => ord (by simp [proj,n])
  rw [r,map_smul,smul_eq_mul] at flat
  rw [(mul_eq_zero.mp flat).resolve_right nz,zero_smul] at r
  exact ne (sub_eq_zero.mp r)

end
end Tame.Graph
end

/-! ## Intrexagon.SupportFace -/
section

/-!
# Locally constant face of a noncollapsed supporting segment

The supporting functional itself need not vary continuously. Instead
we intersect the perturbed chords with a fixed line from an interior
point. The line has just one possible boundary intersection locally.
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

structure SupportsAt (H : Set Pt) (t : Pt) (φ : Pt →L[ℝ] ℝ) : Prop where
  le : ∀ z ∈ H, φ z ≤ φ t
  lt : ∀ z ∈ interior H, φ z < φ t

theorem supports_at (c : Convex ℝ H) (n : (interior H).Nonempty) (m : t ∉ interior H) :
    ∃ φ, SupportsAt H t φ := by
  obtain ⟨φ,b⟩ := geometric_hahn_banach_open_point c.interior isOpen_interior m
  refine ⟨φ,?_,b⟩
  have sub : closure (interior H) ⊆ {z | φ z ≤ φ t} :=
    closure_minimal (fun z h => (b z h).le) (isClosed_le φ.continuous continuous_const)
  rw [c.closure_interior_eq_closure_of_nonempty_interior n] at sub
  exact fun z h => sub (subset_closure h)

theorem SupportsAt.both {u : Pt} (s : SupportsAt H t φ) (a : A ∈ H) (b : B ∈ H)
    (m : u ∈ openSegment ℝ A B) (e : φ u = φ t) : φ A = φ t ∧ φ B = φ t := by
  have h : φ t ∈ openSegment ℝ (φ A) (φ B) := by
    change φ t ∈ openSegment ℝ (φ.toLinearMap.toAffineMap A) (φ.toLinearMap.toAffineMap B)
    rw [← image_openSegment]
    exact ⟨_,m,e⟩
  by_cases same : φ A = φ B
  · rw [← same,openSegment_same,mem_singleton_iff] at h
    exact ⟨h.symm,same.symm.trans h.symm⟩
  rw [openSegment_eq_Ioo' same] at h
  exact (h.2.not_ge (max_le (s.le A a) (s.le B b))).elim

theorem det_segment (V t A B : Pt) :
    (fun Z => det V (Z-t)) '' openSegment ℝ A B =
      openSegment ℝ (det V (A-t)) (det V (B-t)) := by
  let L := (form V.2 (-V.1)).toAffineMap
  let F := AffineMap.const ℝ Pt (L t) - L
  have e (P : Pt) : det V (P-t) = F P := by
    rw [det_turn,det_form,map_sub,neg_sub]; rfl
  simp only [e]
  exact image_openSegment ℝ F A B

theorem along_of_det {v w : Pt} (n : v ≠ 0) (z : det v w = 0) : ∃ l : ℝ, w = l • v := by
  obtain ⟨p,hp⟩ : ∃ p, det v p ≠ 0 := by
    by_contra! h
    exact n (Prod.ext (by simpa [det] using h (0,1)) (by simpa [det] using h (1,0)))
  have k := expand_det v w p
  rw [z,zero_smul,add_zero] at k
  exact ⟨det w p / det v p,by rw [div_eq_inv_mul,← smul_smul,k,inv_smul_smul₀ hp]⟩

theorem SupportsAt.cross (s : SupportsAt H t φ) (a : A ∈ H) (b : B ∈ H)
    (m : t ∈ openSegment ℝ A B) (ab : A ≠ B) (my : y ∈ interior H) :
    det (y-t) (A-t) * det (y-t) (B-t) < 0 := by
  have ne : y ≠ t := fun e => (s.lt y my).ne (congrArg φ e)
  have l := s.both a b m rfl
  have no {z : Pt} (hz : φ z = φ t) (d : det (y-t) (z-t) = 0) : z = t := by
    obtain ⟨r,eq⟩ := along_of_det (sub_ne_zero.mpr ne) d
    have v := congrArg φ eq
    simp only [map_sub,hz,sub_self,map_smul,smul_eq_mul] at v
    have z0 := (mul_eq_zero.mp v.symm).resolve_right (sub_ne_zero.mpr (s.lt y my).ne)
    apply sub_eq_zero.mp
    rw [eq,z0,zero_smul]
  have z : (0:ℝ) ∈ openSegment ℝ (det (y-t) (A-t)) (det (y-t) (B-t)) := by
    rw [← det_segment]
    exact ⟨_,m,by simp [det]⟩
  rcases lt_trichotomy (det (y-t) (A-t)) (det (y-t) (B-t)) with h|h|h
  · rw [openSegment_eq_Ioo h] at z
    exact mul_neg_of_neg_of_pos z.1 z.2
  · rw [← h,openSegment_same,mem_singleton_iff] at z
    exact (ab ((no l.1 z.symm).trans (no l.2 (h.symm.trans z.symm)).symm)).elim
  rw [openSegment_symm,openSegment_eq_Ioo h] at z
  exact mul_neg_of_pos_of_neg z.2 z.1

end
end Tame.Graph
end

/-! ## Intrexagon.SteadyFace -/
section

/-!
# A boundary chord cannot move to another face by small perturbations
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

theorem chord_cross (d : det (y-t) (A-t) * det (y-t) (B-t) < 0) :
    ∃ u ∈ openSegment ℝ A B, det (y-t) (u-t) = 0 := by
  suffices (0:ℝ) ∈ openSegment ℝ (det (y-t) (A-t)) (det (y-t) (B-t)) by
    rw [← det_segment] at this
    exact this
  rcases mul_neg_iff.mp d with h|h
  · rw [openSegment_symm]
    exact Ioo_subset_openSegment ⟨h.2,h.1⟩
  exact Ioo_subset_openSegment h

theorem SupportsAt.lock (s : SupportsAt H t φ) (c : Convex ℝ H)
    (n : (interior H).Nonempty) (a : A ∈ H) (b : B ∈ H)
    (m : t ∈ openSegment ℝ A B) (ab : A ≠ B) :
    ∀ᶠ w : Pt × Pt in 𝓝 (A,B), w.1 ∈ H → w.2 ∈ H →
      ∀ v ∈ openSegment ℝ w.1 w.2, v ∉ interior H → φ w.1 = φ t ∧ φ w.2 = φ t := by
  obtain ⟨y,my⟩ := n
  have ne : y ≠ t := fun e => (s.lt y my).ne (congrArg φ e)
  have lt := s.lt y my
  have old := s.both a b m rfl
  let f (w : Pt × Pt) := det (y-t) (w.1-t) * det (y-t) (w.2-t)
  have cf : Continuous f := by unfold f det; fun_prop
  have x : ∀ᶠ w in 𝓝 (A,B), f w < 0 :=
    (cf.tendsto _).eventually (gt_mem_nhds (s.cross a b m ab my))
  have a' : ∀ᶠ w : Pt × Pt in 𝓝 (A,B), φ y < φ w.1 :=
    ((φ.continuous.comp continuous_fst).tendsto _).eventually (lt_mem_nhds (lt.trans_eq old.1.symm))
  have b' : ∀ᶠ w : Pt × Pt in 𝓝 (A,B), φ y < φ w.2 :=
    ((φ.continuous.comp continuous_snd).tendsto _).eventually (lt_mem_nhds (lt.trans_eq old.2.symm))
  filter_upwards [x,a',b'] with w d la lb ma mb v mv out
  obtain ⟨z,mz,hz⟩ := chord_cross d
  obtain ⟨l,eq⟩ := along_of_det (sub_ne_zero.mpr ne) hz
  have h : φ t - φ z = l * (φ t - φ y) := by
    rw [← neg_sub,← neg_sub (φ y),mul_neg]
    exact congrArg Neg.neg (by simpa only [map_sub,map_smul,smul_eq_mul] using congrArg φ eq)
  have h₁ := s.le z (c.openSegment_subset ma mb mz)
  have h₂ : φ y < φ z := (convex_halfSpace_gt φ.toLinearMap.isLinear (φ y)).openSegment_subset la lb mz
  apply s.both ma mb mz
  by_contra diff
  have p : 0 < l := pos_of_mul_pos_left (h ▸ sub_pos.mpr (h₁.lt_of_ne diff)) (sub_pos.mpr lt).le
  have hi : l ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
    rw [one_mul,← h]
    exact sub_le_sub le_rfl h₂.le
  have zi : z ∈ interior H := by
    rw [show z = t + l • (y-t) by rw [← eq,add_sub_cancel]]
    exact c.add_smul_mem_interior (c.openSegment_subset a b m)
      (by simpa only [add_sub_cancel] using my) ⟨p,hi⟩
  apply out
  rw [openSegment_eq_image_lineMap] at mz
  obtain ⟨q,_,e⟩ := mz
  exact (openSegment_subset_union _ _ (z := z) ⟨q,e⟩).trans
    (insert_subset_iff.mpr ⟨zi,union_subset (c.openSegment_self_interior_subset_interior ma zi)
      (c.openSegment_interior_self_subset_interior zi mb)⟩) mv

end
end Tame.Graph
end

/-! ## Intrexagon.Rerun -/
section

/-!
# Moving the middle mark, or holding it fixed

For a relation on a second-countable data space, a successful test at
a generic viewer forces a set of successful viewers somewhere dense,
even after any open restriction on the data. A second residual test
lets us move a scalar parameter to the right or else insist that it
remain exactly fixed.
-/
namespace Tame.Generic
open Filter Set Topology TopologicalSpace
noncomputable section

variable {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A] {R : Y → A → Prop}

def Retest (R : Y → A → Prop) (q : Y) :=
  ∀ a, R q a → ∀ W ∈ 𝓝 a, ∀ S : Set Y, IsClosed S →
    (∀ p b, b ∈ W → R p b → p ∈ S) → S ∈ 𝓝 q

theorem retest [SecondCountableTopology A] (R : Y → A → Prop) :
    ∀ᶠ q in residual Y, Retest R q := by
  obtain ⟨B,c,_,base⟩ := exists_countable_basis A
  have each : ∀ᶠ q in residual Y, ∀ V ∈ B, q ∈ closure {p | ∃ b ∈ V, R p b} →
      closure {p | ∃ b ∈ V, R p b} ∈ 𝓝 q :=
    (eventually_countable_ball c).mpr fun V _ => persists isClosed_closure
  filter_upwards [each] with q h a yes W nw S cl sub
  obtain ⟨V,vb,av,vw⟩ := base.mem_nhds_iff.mp nw
  apply mem_of_superset (h V vb (subset_closure ⟨a,av,yes⟩))
  apply closure_minimal _ cl
  rintro p ⟨b,bv,r⟩
  exact sub p b (vw bv) r

def Raise (R : Y → A → Prop) (v : A → ℝ) (q : Y) :=
  ∀ a, R q a → ∀ W ∈ 𝓝 a,
    Retest (fun p b => R p b ∧ v b = v a) q ∨
    ∀ S : Set Y, IsClosed S → S ∉ 𝓝 q →
      (∀ p ∈ S, S ∉ 𝓝 p) →
      ∃ p, p ∉ S ∧ Retest R p ∧ ∃ b ∈ W, R p b ∧ v a < v b

theorem raise [SecondCountableTopology A] (R : Y → A → Prop) {v : A → ℝ} (cv : Continuous v) :
    ∀ᶠ q in residual Y, Raise R v q := by
  let G (p : Y) := Retest R p ∧ Retest (fun z b => R z b ∧ Retest R z) p
  obtain ⟨B,c,_,base⟩ := exists_countable_basis A
  let top (V : Set A) := sSup (v '' {b | b ∈ V ∧ ∃ p, G p ∧ R p b})
  have fixed : ∀ᶠ q in residual Y, ∀ V ∈ B, Retest (fun p b => R p b ∧ v b = top V) q :=
    (eventually_countable_ball c).mpr fun V _ => retest _
  filter_upwards [fixed,show ∀ᶠ q in residual Y, G q from (retest R).and (retest _)] with q h g a yes W nw
  obtain ⟨V,vb,av,vw⟩ := base.mem_nhds_iff.mp nw
  by_cases mx : ∀ b ∈ V, ∀ p, G p → R p b → v b ≤ v a
  · left
    have e : top V = v a := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨a,⟨av,q,g,yes⟩,rfl⟩,?_⟩
      rintro _ ⟨b,⟨m,p,d,r⟩,rfl⟩
      exact mx b m p d r
    rw [← e]
    exact h V vb
  push Not at mx
  obtain ⟨b,m,p,d,r,gt⟩ := mx
  right
  intro S cl _ empty
  by_contra no
  have hit : S ∈ 𝓝 p := by
    apply d.2 b ⟨r,d.1⟩ (V ∩ v ⁻¹' Ioi (v a))
      (inter_mem ((base.isOpen vb).mem_nhds m) (cv.continuousAt (Ioi_mem_nhds gt))) S cl
    exact fun z i u t => by_contra fun bad => no ⟨z,bad,t.2,i,vw u.1,t.1,u.2⟩
  exact empty p (mem_of_mem_nhds hit) hit

end
end Tame.Generic
end

/-! ## Intrexagon.SightPlane -/
section

/-!
# A fixed supporting line cannot carry persistent triples

The common condition on the viewers rules out every persistent
linear relation except one involving the ordinate alone.
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

def faceRow (J : Camera) (φ : Pt →L[ℝ] ℝ) (t : Pt) :=
  φ.comp (J.X.prod J.Y) - φ t • J.L

theorem on_face (a : front J K p h) (v : φ (proj J K p h) = φ t) :
    faceRow J φ t (ray K p h) = 0 := by
  have e : proj J K p h = alt J K p h • (J.X (ray K p h),J.Y (ray K p h)) := rfl
  rw [e,map_smul,smul_eq_mul] at v
  simp only [faceRow,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    smul_apply,smul_eq_mul,← v,alt]
  field_simp [ne_of_gt a]
  ring

def Constrained (J : Camera) (P : Y → Space) :=
  ∀ (q : Y) (a b c : ℝ),
    (∀ᶠ i in 𝓝 q, a * J.X (P i - P q) + b * J.Y (P i - P q) - c * J.L (P i - P q) = 0) →
      a = 0 ∧ c = 0

theorem constrained_flat (f : Faithful J) {P : Y → Space} (l : EscapesLines P)
    (flat : ∀ i j, J.Y (P i - P j) = 0) : Constrained J P := by
  intro q a b c e
  by_contra! z
  have ne : a ≠ 0 ∨ c ≠ 0 := or_iff_not_imp_left.mpr fun n => z (not_not.mp n)
  obtain ⟨n,k⟩ := axis_direction f (m := -a) (d := c) (ne.imp_left neg_ne_zero.mpr)
  apply l.not_axis q n
  filter_upwards [e] with i h
  have y := flat i q
  apply k _ y
  simp only [normal,sub_apply,smul_apply,smul_eq_mul,y] at h ⊢
  linarith

theorem fixed_beams {R : Y → ThreeTimes → Prop} {w : ThreeTimes} {V : Set ThreeTimes}
    (c : Continuous ξ) (avoid : Constrained J (K.curve ∘ ξ))
    (rt : Generic.Retest R r) (yes : R r w) (W : V ∈ 𝓝 w)
    (s : SupportsAt H t φ) (n : (interior H).Nonempty) (ord : t.2 ≠ 0)
    (sub : ∀ i u, u ∈ V → R i u → OnBeam K (ξ i) u ∧
      front J K p u.1 ∧ front J K p u.2.2 ∧
      φ (proj J K p u.1) = φ t ∧ φ (proj J K p u.2.2) = φ t) : False := by
  let F := faceRow J φ t
  let P := K.curve ∘ ξ
  have cp : Continuous P := K.continuous.comp c
  have edge : ∀ᶠ i in 𝓝 r, F (P i) = F (K.curve p) := by
    apply rt w yes V W {i | F (P i) = F (K.curve p)}
      (isClosed_eq (F.continuous.comp cp) continuous_const)
    intro i u m h
    obtain ⟨b,a,d,y,z⟩ := sub i u m h
    obtain ⟨j,k,rp⟩ := b.spine p
    change F (K.curve (ξ i)) = _
    apply sub_eq_zero.mp
    rw [← map_sub]
    change faceRow J φ t (ray K p (ξ i)) = _
    rw [rp,map_add,map_smul,map_smul,on_face a y,on_face d z,smul_zero,smul_zero,add_zero]
  let a := φ (1,0)
  have coeff (w : Pt) : φ w = w.1*a + w.2*φ (0,1) := by
    have v : w.1 • ((1,0) : Pt) + w.2 • ((0,1) : Pt) = w := by ext <;> simp
    simpa only [map_add,map_smul,smul_eq_mul,a] using (congrArg φ v).symm
  obtain ⟨ha,ht⟩ := avoid r a (φ (0,1)) (φ t) (by
    filter_upwards [edge] with i hi
    have hz : F (P i - P r) = 0 := by
      rw [map_sub,hi,edge.self_of_nhds,sub_self]
    simp only [F,faceRow,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      smul_apply,smul_eq_mul] at hz
    rw [coeff] at hz
    change a * J.X (P i-P r) + φ (0,1) * J.Y (P i-P r) - φ t * J.L (P i-P r) = 0
    simpa only [mul_comm] using hz)
  have y := coeff t
  rw [ha,mul_zero,zero_add,ht] at y
  have y0 := (mul_eq_zero.mp y.symm).resolve_left ord
  obtain ⟨z,mz⟩ := n
  have bad := s.lt z mz
  rw [coeff z,ht,ha,y0,mul_zero,mul_zero,add_zero] at bad
  exact lt_irrefl _ bad

end
end Tame.Graph
end

/-! ## Intrexagon.ThreeHeights -/
section

/-!
# Three heights for ordinary projections in either viewing family

This version takes an arbitrary convex body. The two outer germs
project into it, while the middle germ on the right avoids its
interior. No regularity of the embedded circle beyond continuity is
used. Local rigidity of a noncollapsed face replaces a count of all
straight faces.
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

def ThreeOn (J : Camera) (K : Knot) (p : ℝ) (I : Set ℝ) :=
  ∀ {h e x : ℝ}, x ∈ I → Bond J K p e h → Bond J K p x e → ordinate J K p e ≠ 0 →
    ∀ {H : Set Pt}, Convex ℝ H → (interior H).Nonempty →
    (∀ᶠ i in 𝓝 h, proj J K p i ∈ H) →
    (∀ᶠ i in 𝓝[I] x, proj J K p i ∈ H) →
    (∀ᶠ i in 𝓝[>] e, proj J K p i ∉ interior H) → False

theorem same_viewer_empty (l : EscapesLines (K.curve ∘ ξ)) (p : ℝ)
    (m : K.curve (ξ r) = K.curve p) : {i | K.curve (ξ i) = K.curve p} ∉ 𝓝 r := by
  intro sub
  apply l.not_axis r 0
  filter_upwards [sub] with q h
  change K.curve (ξ q) = K.curve p at h
  simp [Ray.axisLine,h,m]

structure FrameHit (J : Camera) (K : Knot) (p : ℝ) (H : Set Pt) (w : ThreeTimes) : Prop where
  first : front J K p w.1
  mid : front J K p w.2.1
  last : front J K p w.2.2
  in₁ : proj J K p w.1 ∈ H
  in₂ : proj J K p w.2.2 ∈ H
  ord : (proj J K p w.1).2 ≠ 0
  ord' : (proj J K p w.2.1).2 ≠ 0

def Beam (K : Knot) (ξ : Y → ℝ) (X : Set ℝ) (i : Y) (w : ThreeTimes) :=
  OnBeam K (ξ i) w ∧ w.2.2 ∈ X

def Repeated (K : Knot) (ξ : Y → ℝ) (X : Set ℝ) (i : Y) (w : ThreeTimes) :=
  Beam K ξ X i w ∧ Generic.Retest (Beam K ξ X) i

theorem collapses {X : Set ℝ} {w₀ : ThreeTimes} (c : Continuous ξ)
    (avoid : Constrained J (K.curve ∘ ξ))
    (cv : Convex ℝ H) (n : (interior H).Nonempty) (yes : Repeated K ξ X r w₀)
    (zone : ∀ᶠ z in 𝓝 w₀, z.2.2 ∈ X → FrameHit J K p H z ∧
      proj J K p z.2.1 ∉ interior H) :
    proj J K p w₀.1 = proj J K p w₀.2.2 := by
  by_contra diff
  obtain ⟨b,out⟩ := zone.self_of_nhds yes.1.2
  obtain ⟨φ,s⟩ := supports_at cv n out
  have lock := s.lock cv n b.in₁ b.in₂ (yes.1.1.between b.first b.last b.mid) diff
  have lift := ((b.first.near tendsto_const_nhds (continuous_fst.tendsto w₀)).2.2.prodMk_nhds
    (b.last.near tendsto_const_nhds ((continuous_snd.comp continuous_snd).tendsto w₀)).2.2).eventually lock
  refine fixed_beams (p := p) c avoid yes.2 yes.1 (inter_mem zone lift) s n b.ord' ?_
  intro j x m a
  obtain ⟨h,o⟩ := m.1 a.2
  exact ⟨a.1,h.first,h.last,m.2 h.in₁ h.in₂ _ (a.1.between h.first h.last h.mid) o⟩

def Obstructed (J : Camera) (K : Knot) (p : ℝ) (H : Set Pt) (w : ThreeTimes) :=
  FrameHit J K p H w ∧ alt J K p w.2.1 < alt J K p w.1 ∧
    proj J K p w.2.1 ∉ interior H

theorem three_on_of (X : Set ℝ) (c : Continuous ξ) (f : Faithful J)
    (l : EscapesLines (K.curve ∘ ξ)) (avoid : Constrained J (K.curve ∘ ξ))
    (moving : ∀ᶠ r in residual Y, ∀ {H : Set Pt} {i : Y} {w : ThreeTimes},
      Convex ℝ H → (interior H).Nonempty → Generic.Retest (Repeated K ξ X) i →
      Repeated K ξ X i w → K.curve (ξ i) ≠ K.curve (ξ r) →
      (∀ᶠ z in 𝓝 w, z.2.2 ∈ X → Obstructed J K (ξ r) H z) → False) :
    ∀ᶠ r in residual Y, ThreeOn J K (ξ r) X := by
  let R := Repeated K ξ X
  let θ (u : ThreeTimes) := u.2.1
  filter_upwards [moving,Generic.retest (Beam K ξ X),
    Generic.raise R (v := θ) (continuous_fst.comp continuous_snd)]
    with r outside reg ret h e x mx a b ord H cv n high low right
  let w : ThreeTimes := (h,e,x)
  let P := proj J K (ξ r)
  have yes : R r w := ⟨⟨build_beam f a b,mx⟩,reg⟩
  have ch := a.high.near tendsto_const_nhds (continuous_fst.tendsto w)
  have ce := a.low.near tendsto_const_nhds ((continuous_fst.comp continuous_snd).tendsto w)
  have cx := b.low.near tendsto_const_nhds ((continuous_snd.comp continuous_snd).tendsto w)
  have oh : (P h).2 ≠ 0 := by unfold P; rw [← a.same]; exact ord
  have zone : ∀ᶠ u in 𝓝 w, u.2.2 ∈ X → FrameHit J K (ξ r) H u ∧ alt J K (ξ r) u.2.1 < alt J K (ξ r) u.1 ∧
      (e < θ u → P u.2.1 ∉ interior H) := by
    have ry : ∀ᶠ k in 𝓝 e, k ∈ Ioi e → P k ∉ interior H :=
      eventually_nhdsWithin_iff.mp right
    filter_upwards [ch.1,ce.1,cx.1,(continuous_fst.tendsto w).eventually high,
        ((continuous_snd.comp continuous_snd).tendsto w).eventually (eventually_nhdsWithin_iff.mp low),
        ch.2.2.snd_nhds.eventually_ne oh,ce.2.2.snd_nhds.eventually_ne ord,
        ce.2.1.eventually_lt ch.2.1 a.lt,
        ((continuous_fst.comp continuous_snd).tendsto w).eventually ry]
      with u p₁ p₂ p₃ m₁ m₂ u₁ u₂ az o using fun z => ⟨⟨p₁,p₂,p₃,m₁,m₂ z,u₁,u₂⟩,az,o⟩
  obtain ⟨V,sub,op,hit⟩ := mem_nhds_iff.mp zone
  rcases ret w yes V (op.mem_nhds hit) with rt|mv
  · have out : P e ∉ interior H := by
      intro bad
      have good := (a.low.near tendsto_const_nhds tendsto_id).2.2.eventually
        (isOpen_interior.mem_nhds bad)
      obtain ⟨k,m,hk⟩ := (right.and (good.filter_mono nhdsWithin_le_nhds)).exists
      exact m hk
    obtain ⟨φ,s⟩ := supports_at cv n out
    refine fixed_beams (p := ξ r) c avoid rt ⟨yes,rfl⟩ (op.mem_nhds hit) s n ord ?_
    rintro i u hu ⟨k,eq⟩
    have z := (sub hu k.1.2).1
    refine ⟨k.1.1,z.first,z.last,s.both z.in₁ z.in₂ (k.1.1.between z.first z.last z.mid) ?_⟩
    change u.2.1 = e at eq
    rw [eq]
  have cp := K.continuous.comp c
  obtain ⟨i,ne,rt,u',mu,on,lt⟩ := mv {i | K.curve (ξ i) = K.curve (ξ r)}
    (isClosed_eq cp continuous_const) (same_viewer_empty l _ rfl)
    (fun _ m => same_viewer_empty l _ m)
  apply outside cv n rt on ne
  have gt := ((continuous_fst.comp continuous_snd).tendsto u').eventually (lt_mem_nhds lt)
  filter_upwards [op.mem_nhds mu,gt] with z m h using fun z' =>
    ⟨(sub m z').1,(sub m z').2.1,(sub m z').2.2 h⟩

theorem three_on (X : Set ℝ) (c : Continuous ξ) (f : Faithful J) (l : EscapesLines (K.curve ∘ ξ))
    (flat : ∀ i j, J.Y (K.curve (ξ i) - K.curve (ξ j)) = 0) :
    ∀ᶠ r in residual Y, ThreeOn J K (ξ r) X := by
  have avoid := constrained_flat f l flat
  apply three_on_of X c f l avoid
  refine Eventually.of_forall fun r H i w cv n _ yes ne zone => ?_
  have b := (zone.self_of_nhds yes.1.2).1
  apply yes.1.1.distinct f b.first b.last b.ord (flat i r) ne
  apply collapses (p := ξ r) c avoid cv n yes
  filter_upwards [zone] with z h m using ⟨(h m).1,(h m).2.2⟩

def ThreeHeights (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ L R : ℚ, ThreeOn J K p (Icc L R)

theorem three_heights (c : Continuous ξ) (f : Faithful J) (l : EscapesLines (K.curve ∘ ξ))
    (flat : ∀ i j, J.Y (K.curve (ξ i) - K.curve (ξ j)) = 0) :
    ∀ᶠ r in residual Y, ThreeHeights J K (ξ r) :=
  eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
    three_on _ c f l flat

end
end Tame.Graph
end

/-! ## Intrexagon.RationalSupport -/
section

/-!
# Two ordinary visits cannot share a fixed rational supporting normal

For each normal this is an application of countability of common
support lines in depth coordinates. The relative interval in the
statement allows the lower visit to be an endpoint.
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

def lev (J : Camera) (K : Knot) (a b : ℝ) (s : ℝ) :=
  a * J.X (K.curve s) + b * J.Y (K.curve s)

def ExcludesLines (J : Camera) (K : Knot) (p : ℝ) (I : Set ℝ) (a b : ℝ) :=
  ∀ w ∈ exceptional (lev J K a b) (J.L ∘ K.curve) I I, a ≠ 0 ∨ w.1 ≠ 0 →
    value (lev J K a b) (J.L ∘ K.curve) w p ≠ 0

theorem excludes_lines (I : Set ℝ) (a b : ℝ) (c : Continuous ξ)
    (avoid : Constrained J (K.curve ∘ ξ)) :
    ∀ᶠ r in residual Y, ExcludesLines J K (ξ r) I a b := by
  have cl := J.L.continuous.comp K.continuous
  have cx : Continuous (lev J K a b) := (continuous_const.mul
    (J.X.continuous.comp K.continuous)).add (continuous_const.mul (J.Y.continuous.comp K.continuous))
  unfold ExcludesLines
  refine (eventually_countable_ball (exceptional_countable _ cl I I)).mpr ?_
  intro w _
  have cv : Continuous (fun i => value (lev J K a b) (J.L ∘ K.curve) w (ξ i)) :=
    ((cx.comp c).sub (continuous_const.mul (cl.comp c))).sub continuous_const
  filter_upwards [Generic.persists (isClosed_eq cv (continuous_const (y := 0)))] with r test ne m
  obtain ⟨ha,hm⟩ := avoid r a b w.1 (by
    filter_upwards [test m] with i hi
    change value (lev J K a b) (J.L ∘ K.curve) w (ξ i) = 0 at hi
    simp only [value,lev,Function.comp_apply,map_sub] at m hi ⊢
    linarith only [hi,m])
  exact ne.elim (fun h => h ha) (fun h => h hm)

def supportLine (J : Camera) (K : Knot) (p a b m : ℝ) : Line :=
  (m,lev J K a b p - m * J.L (K.curve p))

theorem supportValue {i : ℝ} (fi : front J K p i) (a b m : ℝ) :
    value (lev J K a b) (J.L ∘ K.curve) (supportLine J K p a b m) i =
      J.L (ray K p i) * (form a b (proj J K p i) - m) := by
  have d := ne_of_gt fi
  rw [form_apply]
  simp only [value,lev,supportLine,Function.comp_apply,proj,alt]
  field_simp
  simp only [ray,map_sub]
  ring

theorem support_touch {i a b m : ℝ} {I : Set ℝ} (fi : front J K p i) (mi : i ∈ I)
    (v : form a b (proj J K p i) = m)
    (z : ∀ᶠ j in 𝓝[I] i, m ≤ form a b (proj J K p j)) :
    Touch (lev J K a b) (J.L ∘ K.curve) (supportLine J K p a b m) I i := by
  refine ⟨mi,by rw [supportValue fi,v,sub_self,mul_zero],?_⟩
  intro d
  obtain ⟨j,⟨mj,l⟩,fj,k⟩ := (d.1.and_eventually
    (((fi.near tendsto_const_nhds tendsto_id).1).and (eventually_nhdsWithin_iff.mp z))).exists
  change front J K p j at fj
  rw [supportValue fj] at l
  exact l.not_ge (mul_nonneg (le_of_lt fj) (sub_nonneg.mpr (k mj)))

def NoTwins (J : Camera) (K : Knot) (p : ℝ) (I : Set ℝ) :=
  ∀ (a b : ℚ), (a:ℝ) ≠ 0 ∨ (b:ℝ) ≠ 0 →
    ∀ {x i : ℝ}, Bond J K p x i → ordinate J K p i ≠ 0 → x ∈ I → i ∈ I →
    (∀ᶠ j in 𝓝[I] i, form a b (proj J K p i) ≤ form a b (proj J K p j)) →
    (∀ᶠ j in 𝓝[I] x, form a b (proj J K p i) ≤ form a b (proj J K p j)) → False

theorem no_twins (I : Set ℝ) (c : Continuous ξ)
    (avoid : Constrained J (K.curve ∘ ξ)) :
    ∀ᶠ r in residual Y, NoTwins J K (ξ r) I := by
  unfold NoTwins
  refine eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b => ?_
  filter_upwards [excludes_lines I a b c avoid] with r clean n x i g nz mx mi vi vx
  let m := form a b (proj J K (ξ r) i)
  let w := supportLine J K (ξ r) a b m
  have ne : (a:ℝ) ≠ 0 ∨ w.1 ≠ 0 := by
    by_cases h : (a:ℝ) = 0
    · right
      change form a b (proj J K (ξ r) i) ≠ 0
      rw [form_apply,h,zero_mul,zero_add]
      exact mul_ne_zero (n.resolve_left (not_not.mpr h)) nz
    exact .inl h
  have tx := support_touch g.low mx (congrArg (form a b) g.same) vx
  have ti := support_touch g.high mi rfl vi
  apply clean w _ ne
  · simp only [value,w,supportLine,Function.comp_apply,sub_self]
  have dn : (J.L ∘ K.curve) x ≠ (J.L ∘ K.curve) i := by
    intro e
    apply g.lt.ne
    simp only [alt,Placed.ray,map_sub,show J.L (K.curve x) = J.L (K.curve i) from e]
  rcases dn.lt_or_gt with k|k
  · exact ⟨x,i,k,tx,ti⟩
  exact ⟨i,x,k,ti,tx⟩

def Corner (J : Camera) (K : Knot) (p i : ℝ) :=
  ∃ a b : ℚ, ((a:ℝ) ≠ 0 ∨ (b:ℝ) ≠ 0) ∧
    ∀ᶠ j in 𝓝 i, form a b (proj J K p i) ≤ form a b (proj J K p j)

def SeparateCorners (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ L R : ℚ, NoTwins J K p (Icc (L:ℝ) R)

theorem separate_corners (c : Continuous ξ)
    (avoid : Constrained J (K.curve ∘ ξ)) :
    ∀ᶠ r in residual Y, SeparateCorners J K (ξ r) :=
  eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
    no_twins _ c avoid

end
end Tame.Graph
end

/-! ## Intrexagon.CleanPlane -/
section

/-!
# Retain the three-support plane avoidance used to obtain the sparse projection set
-/
namespace Tame.Graph
open Set Filter Topology Placed Chord Support
noncomputable section

structure CleanPlane (J : Camera) (K : Knot) (p : ℝ) : Prop where
  sparse : SparsePlane J K p
  three : ThreeHeights J K p
  corners : SeparateCorners J K p
  avoid : ∀ a b : ℚ, (b:ℝ) ≠ 0 → Avoids (look J a b) K p (ordinary J K p)

variable {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {J : Camera} {K : Knot}

theorem clean_plane [SecondCountableTopology Y] (f : Faithful J) (c : Continuous ξ)
    (l : EscapesLines (K.curve ∘ ξ))
    (flat : ∀ q r, J.Y (K.curve (ξ q) - K.curve (ξ r)) = 0) :
    ∀ᶠ r in residual Y, CleanPlane J K (ξ r) := by
  filter_upwards [typical J c l,three_heights c f l flat,separate_corners c (constrained_flat f l flat)] with r h three corners
  refine ⟨h.planar f c l (fun q => flat q r),three,corners,?_⟩
  intro a b n
  apply h.plane.avoids l (faithful_look f a n)
  · intro q
    simp [look,flat]
  intro i m
  rw [proj_look]
  exact mul_ne_zero (inv_ne_zero n) m

end
end Tame.Graph
end

/-! ## Intrexagon.FaultComponents -/
section

/-!
# From the absence of active straddlers to a componentwise direction
-/
namespace Tame.Clear
open Set Flow Turn Stack

def visits (f : ℝ → Strip) (I : Set ℝ) (u : Z) := {s ∈ I | (f s).2 = u}

theorem visits_sparse {f : ℝ → Strip} {I : Set ℝ} {u : Z} (a : Thin f I u) : IsTotallyDisconnected (visits f I u) := by
  intro V w b i y j z
  have l (s t) (p : s ∈ V) (q : t ∈ V) : ¬ s < t := by
    intro lt
    obtain ⟨v,m,e⟩ := a _ (w p).1 _ (w q).1 lt (w p).2 (w q).2
    exact e (w (b.Icc_subset p q (Ioo_subset_Icc_self m))).2
  exact le_antisymm (not_lt.mp (l _ _ z y)) (not_lt.mp (l _ _ y z))

end Tame.Clear

namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode} {x : Flow.Times} {S : Set Flow.Times}

def Dust (J : Camera) (K : Knot) (p : ℝ) (m : Mode) := m = .plane → Graph.CleanPlane J K p

/-- In a connected family, a single projection outside the exceptional closed set
forces first the projection and then both times to be constant. -/
theorem Target.misses_away (h : Target J K p L t R)
    (hi : Flow.Track (Chord.image J K p) L t R) (sp : Split J K p)
    (dust : Graph.SparsePlane J K p) (miss : Missing (StraddleB J K p .plane) L t R)
    {B : Set Z} (cl : IsClosed B) (center : proj J K p t ∈ B)
    (off : ∀ i ∈ Icc L R, proj J K p i ∉ B → ordinate J K p i ≠ 0)
    (c : IsPreconnected S) (inc : S ⊆ insert (t,t) (errors J K p L t R))
    (xs : x ∈ S) (nz : proj J K p x.1 ∉ B) :
    S.Subsingleton ∧ ∃ n : Dir, S ⊆ (closure (aiming (Chord.image J K p) n.val))ᶜ := by
  let f (w : Flow.Times) := proj J K p w.1
  have info (w : Flow.Times) (ws : w ∈ S) :
      w.1 ∈ Icc L R ∧ w.2 ∈ Icc L R ∧ proj J K p w.1 = proj J K p w.2 := by
    rcases inc ws with rfl|b
    · exact ⟨⟨h.lt.le,h.tr.le⟩,⟨h.lt.le,h.tr.le⟩,rfl⟩
    exact ⟨hi.left (Ico_subset_Icc_self b.1.1),hi.right (Ioc_subset_Icc_self b.1.2),b.2.1⟩
  have bad (w : Flow.Times) (ws : w ∈ S) (n : f w ∉ B) :
      Bond J K p w.2 w.1 ∧ ¬ OrdinaryFull J K p w.2 w.1 := by
    rcases inc ws with rfl|b
    · exact (n center).elim
    have e := h.bond b
    exact ⟨e,fun z => miss _ b.1.1 _ b.1.2 (e.ordinary (off _ (info _ ws).1 n) z)⟩
  have cf : ContinuousOn f S := hi.cont.snd.comp continuous_fst.continuousOn
    (fun _ e => (info _ e).1)
  have sub : f '' S ⊆ B ∪ Graph.weak J K p (Graph.ordinary J K p) := by
    rintro _ ⟨w,ws,rfl⟩
    by_cases e : f w ∈ B
    · exact Or.inl e
    obtain ⟨b,m⟩ := bad _ ws e
    exact Or.inr ⟨w.2,show ordinate J K p w.2 ≠ 0 from fun z =>
      off _ (info _ ws).1 e (b.on.symm.trans z),w.1,b,m,b.same⟩
  have one := Graph.Thin.isolated dust cl (c.image f cf) sub (mem_image_of_mem f xs) nz
  have thin := Clear.visits_sparse (sp.thin h.short h.live (f x))
  have first : (Prod.fst '' S).Subsingleton := by
    refine thin _ ?_ (c.image Prod.fst continuous_fst.continuousOn)
    rintro _ ⟨w,ws,rfl⟩
    exact ⟨(info _ ws).1,one (mem_image_of_mem f ws) (mem_image_of_mem f xs)⟩
  have second : (Prod.snd '' S).Subsingleton := by
    refine thin _ ?_ (c.image Prod.snd continuous_snd.continuousOn)
    rintro _ ⟨w,ws,rfl⟩
    exact ⟨(info _ ws).2.1,(info _ ws).2.2.symm.trans (one (mem_image_of_mem f ws) (mem_image_of_mem f xs))⟩
  obtain ⟨b,m⟩ := bad _ xs nz
  obtain ⟨v,u⟩ := b.missing m
  have single : S.Subsingleton := fun _ a _ b => Prod.ext (first (mem_image_of_mem _ a) (mem_image_of_mem _ b))
    (second (mem_image_of_mem _ a) (mem_image_of_mem _ b))
  exact ⟨single,v,fun y my => (single xs my) ▸ u⟩

theorem OrderedSides.missing_rays (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sp : Split J K p) (dust : Dust J K p m) :
    ∀ S, IsPreconnected S → S ⊆ insert (t,t) (errors J K p L t R) →
      ∀ x ∈ S, x ∈ errors J K p L t R → S ⊆ errors J K p L t R ∧
        ∃ n : Dir, S ⊆ (closure (aiming (Chord.image J K p) n.val))ᶜ := by
  intro S c inc x xs a
  by_cases z : ∀ y ∈ S, ordinate J K p y.1 = 0
  · exact ⟨h.no_diagonal v fail c inc z xs a,h.signed_direction v fail c inc z (Or.inl rfl) xs a⟩
  push Not at z
  obtain ⟨y,ys,ny⟩ := z
  by_cases s : m = .straight
  · have sg : Signed m (ordinate J K p y.1) := Or.inr s
    have lev := h.pinned v fail c inc ys rfl sg ny
    exact ⟨h.no_diagonal v fail c inc lev xs a,h.signed_direction v fail c inc lev sg xs a⟩
  have plane : m = .plane := by cases m <;> simp_all only [not_true_eq_false]
  subst m
  obtain ⟨one,ray⟩ := h.toTarget.misses_away (h.track v) sp (dust rfl).sparse h.noB
    (B := {u | u.2 = 0}) (isClosed_eq continuous_snd continuous_const)
    (show (proj J K p t).2 = 0 by rw [on_proj v.mark]) (fun _ _ n => n) c inc ys ny
  exact ⟨fun _ ws => (one xs ws) ▸ a,ray⟩

end
end Tame.Level
end

/-! ## Intrexagon.UpwardDistance -/
section

/-!
# Moving flat marks off the central level

On the (height, abscissa) plane the distance to a union of upward
rays is nonincreasing along vertical lines. Multiplication by the
exponential gives strict decrease while the value is positive.
-/
namespace Tame.Flow
open Set Filter Topology Turn Metric PL
noncomputable section

def upward (C : Set Z) : Set Z := {p | ∃ q ∈ C, q.1 ≤ p.1 ∧ q.2 = p.2}

def depth (C : Set Z) (p : Z) := Real.exp (-p.1) * infDist p (upward C)

variable {C : Set Z} {p q : Z}

theorem upwards_closed (c : IsCompact C) : IsClosed (upward C) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp c
  let A : Set (Z × C) := {x | x.2.val.1 ≤ x.1.1} ∩ {x | x.2.val.2 = x.1.2}
  have a : IsClosed A := (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
  have e : upward C = Prod.fst '' A := by
    ext x
    constructor
    · rintro ⟨y,m,h,k⟩
      exact ⟨(x,⟨y,m⟩),⟨h,k⟩,rfl⟩
    rintro ⟨⟨x,⟨y,m⟩⟩,⟨h,k⟩,rfl⟩
    exact ⟨y,m,h,k⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ a

theorem upwards_ne (c : C.Nonempty) : (upward C).Nonempty := by
  obtain ⟨q,h⟩ := c
  exact ⟨q,q,h,le_rfl,rfl⟩

theorem depth_cont (C : Set Z) : Continuous (depth C) :=
  (Real.continuous_exp.comp continuous_fst.neg).mul (continuous_infDist_pt _)

theorem depth_nn (C : Set Z) (p : Z) : 0 ≤ depth C p :=
  mul_nonneg (Real.exp_pos _).le infDist_nonneg

theorem depth_zero (h : p ∈ C) : depth C p = 0 := by
  have m : p ∈ upward C := ⟨p,h,le_rfl,rfl⟩
  rw [depth,infDist_zero_of_mem m,mul_zero]

theorem depth_pos (c : IsCompact C) (n : C.Nonempty) :
    0 < depth C p ↔ p ∉ upward C := by
  rw [depth,mul_pos_iff_of_pos_left (Real.exp_pos _)]
  exact ((upwards_closed c).notMem_iff_infDist_pos (upwards_ne n)).symm

theorem higher_dist (n : C.Nonempty) (x : p.2 = q.2) (z : p.1 ≤ q.1) :
    infDist q (upward C) ≤ infDist p (upward C) := by
  let a : Z := (q.1 - p.1,0)
  have e : p + a = q := Prod.ext (add_sub_cancel _ _) (by simpa [a] using x)
  apply (le_infDist (upwards_ne n)).mpr
  rintro w ⟨v,m,l,u⟩
  have wa : w + a ∈ upward C :=
    ⟨v,m,l.trans (le_add_of_nonneg_right (sub_nonneg.mpr z)),by simpa [a] using u⟩
  exact (infDist_le_dist_of_mem wa).trans_eq
    (show dist q (w+a) = dist p w by rw [← e,dist_add_right])

theorem depth_strict (n : C.Nonempty) (x : p.2 = q.2) (z : p.1 < q.1)
    (pos : 0 < depth C q) : depth C q < depth C p := by
  have pq := (mul_pos_iff_of_pos_left (Real.exp_pos (-q.1))).mp pos
  exact (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg z)) pq).trans_le
    (mul_le_mul_of_nonneg_left (higher_dist n x z.le) (Real.exp_pos _).le)

/-- The third coordinate can be prescribed on a compact curve as
long as order on each of the parallel lines is respected exactly. -/
theorem prescribe_y {k : ℝ → Strip} {I : Set ℝ} {g : ℝ → ℝ}
    (c : IsCompact I) (ne : I.Nonempty) (ck : ContinuousOn k I) (cg : ContinuousOn g I)
    (ord : ∀ i ∈ I, ∀ j ∈ I, (k i).1 = (k j).1 → (k i).2.1 = (k j).2.1 →
      ((k i).2.2 ≤ (k j).2.2 ↔ g i ≤ g j)) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ ∀ i ∈ I, F (k i) = ((k i).1,(k i).2.1,g i) := by
  let : CompactSpace I := isCompact_iff_compactSpace.mp c
  let : Nonempty I := ne.to_subtype
  have d : Vertical.Data (fun i : I => ((k i).1,(k i).2.1)) (fun i => (k i).2.2)
      (fun i => g i) := by
    have a : Continuous (fun i : I => k i) := continuousOn_iff_continuous_domRestrict.mp ck
    exact ⟨a.fst.prodMk a.snd.fst,a.snd.snd,continuousOn_iff_continuous_domRestrict.mp cg,
      fun i j h => ord i i.property j j.property (Prod.mk.inj h).1 (Prod.mk.inj h).2⟩
  obtain ⟨G,ag,_,on⟩ := d.approximate
  let T := Stack.roll.toHomeomorph
  have at' : Made T := (PL.linear Stack.roll).made
  refine ⟨(T.symm.trans G).trans T,(at'.symm.trans ag).trans at',?_⟩
  intro i hi
  exact congrArg T (on ⟨i,hi⟩)

end
end Tame.Flow
end

/-! ## Intrexagon.RightPlane -/
section

/-!
# A continuous shift on just the right flat points

We include the center in the closed half level. The zero set of the
shift contains its relative boundary even at the outer cut.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

def zx (J : Camera) (K : Knot) (p i : ℝ) : Z := (alt J K p i,(proj J K p i).1)

def zeroTail (J : Camera) (K : Knot) (p t : ℝ) : Set ℝ :=
  Ici t ∩ {j | signal J K p j = 0}

def bases (J : Camera) (K : Knot) (p t R : ℝ) :=
  zx J K p '' (Icc t R ∩ frontier (zeroTail J K p t))

def offset (J : Camera) (K : Knot) (p t R : ℝ) : ℝ → ℝ := by
  classical
  exact (zeroTail J K p t).piecewise (fun i => depth (bases J K p t R) (zx J K p i)) (fun _ => 0)

variable {J : Camera} {K : Knot} {p t L R i j : ℝ} {m : Mode}

theorem closed_tail (J : Camera) (K : Knot) (p t : ℝ) : IsClosed (zeroTail J K p t) := by
  have c : Continuous (signal J K p) :=
    J.Y.continuous.comp (K.continuous.sub continuous_const)
  exact isClosed_Ici.inter (isClosed_eq c continuous_const)

theorem to_tail (h : i ∈ frontier (zeroTail J K p t)) : i ∈ zeroTail J K p t :=
  ((closed_tail _ _ _ _).closure_eq ▸ frontier_subset_closure h : i ∈ zeroTail J K p t)

theorem frontier_character (h : i ∈ frontier (zeroTail J K p t)) :
    i = t ∨ ¬ Flat (signal J K p) i := by
  rcases (show t ≤ i from (to_tail h).1).eq_or_lt with e|lt
  · exact Or.inl e.symm
  right
  intro flat
  exact h.2 (mem_interior_iff_mem_nhds.mpr
    (inter_mem (Ici_mem_nhds lt) (show {j | signal J K p j = 0} ∈ 𝓝 i from flat)))

theorem Chosen.center_tail (v : Chosen J K p t) :
    t ∈ frontier (zeroTail J K p t) := by
  refine ⟨subset_closure ⟨self_mem_Ici,v.mark.level⟩,?_⟩
  intro a
  have r : t ∈ interior (Ici t) := interior_mono
    (show zeroTail J K p t ⊆ Ici t from inter_subset_left) a
  simp at r

theorem Chosen.center_base (v : Chosen J K p t) (tr : t ≤ R) :
    zx J K p t ∈ bases J K p t R :=
  mem_image_of_mem _ ⟨⟨le_rfl,tr⟩,v.center_tail⟩

theorem Target.zx_cont (h : Target J K p L t R) (v : Chosen J K p t) :
    ContinuousOn (zx J K p) (Icc L R) := by
  have c := (h.track v).cont
  exact c.fst.prodMk c.snd.fst

theorem Target.bases_compact (h : Target J K p L t R) (v : Chosen J K p t) :
    IsCompact (bases J K p t R) :=
  (isCompact_Icc.inter_right isClosed_frontier).image_of_continuousOn
    ((h.zx_cont v).mono (inter_subset_left.trans (h.track v).right))

theorem offset_zero (e : i ∉ zeroTail J K p t) : offset J K p t R i = 0 := by
  classical
  exact piecewise_eq_of_notMem _ _ _ e

theorem offset_at (e : i ∈ zeroTail J K p t) :
    offset J K p t R i = depth (bases J K p t R) (zx J K p i) := by
  classical
  exact piecewise_eq_of_mem _ _ _ e

theorem offset_nonneg (J : Camera) (K : Knot) (p t R i : ℝ) :
    0 ≤ offset J K p t R i := by
  by_cases a : i ∈ zeroTail J K p t
  · rw [offset_at a]
    exact depth_nn _ _
  exact (offset_zero a).ge

theorem Target.offset_left (h : Target J K p L t R) (v : Chosen J K p t) (l : i ≤ t) :
    offset J K p t R i = 0 := by
  rcases l.eq_or_lt with rfl|a
  · rw [offset_at (to_tail v.center_tail)]
    exact depth_zero (v.center_base h.tr.le)
  exact offset_zero (fun b => a.not_ge b.1)

theorem Target.offset_cont (h : Target J K p L t R) (v : Chosen J K p t) :
    ContinuousOn (offset J K p t R) (Icc L R) := by
  classical
  apply ContinuousOn.piecewise _ (((depth_cont _).comp_continuousOn
    (h.zx_cont v)).mono inter_subset_left) continuousOn_const
  rintro a ⟨m,e⟩
  exact depth_zero (mem_image_of_mem _ ⟨⟨(to_tail e).1,m.2⟩,e⟩)

theorem Target.off_fixed (h : Target J K p L t R) (im : i ∈ Icc L R)
    (ne : ordinate J K p i ≠ 0) : ∀ᶠ a in 𝓝 i, offset J K p t R a = 0 := by
  have out : i ∉ zeroTail J K p t := by
    intro m
    exact ne ((h.live _ im).level_iff.mp (by rw [level_zero]; exact m.2))
  filter_upwards [(closed_tail J K p t).isOpen_compl.mem_nhds out] with a ha
  exact offset_zero ha

theorem OrderedSides.strict_offset (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (a : i ∈ zeroTail J K p t) (b : j ∈ zeroTail J K p t)
    (x : (proj J K p i).1 = (proj J K p j).1)
    (z : alt J K p i < alt J K p j) (pos : 0 < offset J K p t R j) :
    offset J K p t R j < offset J K p t R i := by
  rw [offset_at b] at pos ⊢
  rw [offset_at a]
  exact depth_strict ⟨_,v.center_base h.tr.le⟩ x z pos

/-- A zero coefficient records the case where both signs occur at
the center and no adjustment of the right side is needed. -/
def MoveSign (g : ℝ → ℝ) (t ε : ℝ) :=
  (ε = 0 ∧ t ∈ bothSet g) ∨ (ε = 1 ∧ ¬ Minus g t) ∨ (ε = -1 ∧ ¬ Plus g t)

variable {ε : ℝ}

theorem Chosen.move_sign (v : Chosen J K p t) : ∃ ε, MoveSign (signal J K p) t ε := by
  by_cases minus : Minus (signal J K p) t
  · by_cases plus : Plus (signal J K p) t
    · exact ⟨0,Or.inl ⟨rfl,v.mark.level,plus,minus⟩⟩
    exact ⟨-1,Or.inr (Or.inr ⟨rfl,plus⟩)⟩
  exact ⟨1,Or.inr (Or.inl ⟨rfl,minus⟩)⟩

theorem OrderedSides.clean_sign (h : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (mi : i ∈ Icc L R) :
    0 ≤ ε * signal J K p i := by
  rcases sig with ⟨rfl,_⟩|⟨rfl,miss⟩|⟨rfl,miss⟩
  · simp
  · rw [one_mul]
    exact not_lt.mp fun bad => miss ((h.share i mi).2 (frequently_iff.mpr fun m => ⟨i,mem_of_mem_nhds m,bad⟩))
  rw [neg_one_mul,neg_nonneg]
  exact not_lt.mp fun bad => miss ((h.share i mi).1
    (frequently_iff.mpr fun m => ⟨i,mem_of_mem_nhds m,bad⟩))

theorem OrderedSides.orientation (h : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (mi : i ∈ Icc L R) :
    0 ≤ ε * ordinate J K p i := by
  change 0 ≤ ε * (alt J K p i * signal J K p i)
  rw [mul_left_comm]
  exact mul_nonneg (h.live _ mi).pos.le (h.clean_sign sig mi)

private theorem initial_nonneg {g : ℝ → ℝ} (gap : NonflatGap g i j)
    (pos : ∀ u ∈ Ioo i j, 0 ≤ g u) : Initial g i j := by
  refine ⟨gap,?_⟩
  rintro r ⟨_,rj⟩ ⟨u,⟨iu,ur⟩,n⟩
  exact ⟨u,⟨iu,ur⟩,(pos _ ⟨iu,ur.trans_le rj⟩).lt_of_ne n.symm⟩

theorem OrderedSides.edge_active (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (ne : ε ≠ 0)
    (mi : i ∈ Ico L t) (mj : j ∈ Ioc t R) (nf : ¬ Flat (signal J K p) j) :
    Active (signal J K p) i j := by
  have gap := v.cross_gap fail mi.2 mj.1 0
  rw [level_zero] at gap
  have sh := h.share j ⟨h.lt.le.trans mj.1.le,mj.2⟩
  have pos (u : ℝ) (hu : u ∈ Ioo i j) :=
    h.clean_sign sig (show u ∈ Icc L R from ⟨mi.1.trans hu.1.le,hu.2.le.trans mj.2⟩)
  rcases sig with ⟨z,_⟩|⟨rfl,no⟩|⟨rfl,no⟩
  · exact (ne z).elim
  · have pj : Plus (signal J K p) j :=
      by_contra fun a => nf (flat_iff.mpr ⟨a,mt sh.2 no⟩)
    exact Or.inl ⟨initial_nonneg gap (by simpa using pos),Or.inl pj⟩
  have mj' : Minus (signal J K p) j :=
    by_contra fun a => nf (flat_iff.mpr ⟨mt sh.1 no,a⟩)
  exact Or.inr ⟨initial_nonneg (by simpa [NonflatGap] using gap) (by simpa using pos),
    Or.inl ((plus_neg _ _).mpr mj')⟩

theorem at_ordinate_zero (hi : front J K p i) :
    ordinate J K p i = 0 ↔ signal J K p i = 0 := by
  rw [← level_zero]
  exact hi.level_iff.symm

/-- A point generating an upward ray is never strictly lower than
a left point on its projection, including the central point. -/
theorem OrderedSides.base_clear (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (ne : ε ≠ 0)
    (mi : i ∈ Icc L t) (mj : j ∈ Icc t R) (b : j ∈ frontier (zeroTail J K p t))
    (e : proj J K p i = proj J K p j) : alt J K p i ≤ alt J K p j := by
  rcases frontier_character b with rfl|nf
  · rcases mi.2.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (h.left i ⟨mi.1,lt⟩ e).le
  rcases mj.1.eq_or_lt with rfl|tj
  · rcases mi.2.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (h.left i ⟨mi.1,lt⟩ e).le
  rcases mi.2.eq_or_lt with rfl|it
  · rcases h.right j ⟨tj,mj.2⟩ e.symm with good|bad
    · exact good.le
    exact (nf bad.2.1).elim
  by_contra! bad
  have f := h.live _ ((h.track v).right mj)
  have z := (at_ordinate_zero f).mpr (to_tail b).2
  have bnd : Bond J K p j i := ⟨f,h.live _ ((h.track v).left mi),e.symm,bad⟩
  apply h.noB i ⟨mi.1,it⟩ j ⟨tj,mj.2⟩
  apply bnd.act (bnd.on.symm.trans z) (Or.inl rfl)
  rw [level_zero]
  exact h.edge_active v fail sig ne ⟨mi.1,it⟩ ⟨tj,mj.2⟩ nf

theorem OrderedSides.clear_offset (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (ne : ε ≠ 0)
    (mi : i ∈ Icc L t) (mj : j ∈ Icc t R)
    (e : proj J K p i = proj J K p j) (z : ordinate J K p j = 0)
    (bad : alt J K p j < alt J K p i) : 0 < offset J K p t R j := by
  have f := h.live _ ((h.track v).right mj)
  have mem : j ∈ zeroTail J K p t := ⟨mj.1,(at_ordinate_zero f).mp z⟩
  rw [offset_at mem,depth_pos (h.bases_compact v) ⟨_,v.center_base h.tr.le⟩]
  rintro ⟨q,⟨u,⟨mu,bu⟩,rfl⟩,ht,xx⟩
  have eu : proj J K p i = proj J K p u := by
    rw [e]
    exact Prod.ext xx.symm (z.trans ((at_ordinate_zero (h.live _ ((h.track v).right mu))).mpr
      (to_tail bu).2).symm)
  exact bad.not_ge ((h.base_clear v fail sig ne mi mu bu eu).trans ht)

end
end Tame.Level
end

/-! ## Intrexagon.ShiftCoordinate -/
section

/-!
# Realization of the right coordinate adjustment

The shifted projection refines the original fibers. At any remaining
strict fault the entire germ of each mark is unchanged.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn PL
noncomputable section

def shiftedY (J : Camera) (K : Knot) (p t R ε i : ℝ) :=
  ordinate J K p i - ε * offset J K p t R i

def shifted (J : Camera) (K : Knot) (p t R ε i : ℝ) : Strip :=
  (alt J K p i,(proj J K p i).1,shiftedY J K p t R ε i)

variable {J : Camera} {K : Knot} {p t L R i j ε : ℝ} {m : Mode}

theorem Target.off_zero (h : Target J K p L t R) (mi : i ∈ Icc L R)
    (y : ordinate J K p i ≠ 0) : offset J K p t R i = 0 :=
  (h.off_fixed mi y).self_of_nhds

theorem Target.shift_near (h : Target J K p L t R) (mi : i ∈ Icc L R)
    (o : ε = 0 ∨ ordinate J K p i ≠ 0) :
    shifted J K p t R ε =ᶠ[𝓝 i] Chord.image J K p := by
  rcases o with rfl|ne
  · exact Eventually.of_forall fun j => by simp [shifted,Chord.image,shiftedY,ordinate]
  filter_upwards [h.off_fixed mi ne] with j e
  simp only [shifted,shiftedY,e,mul_zero,sub_zero,ordinate,Chord.image,Prod.mk.eta]

theorem Target.shift_left (h : Target J K p L t R) (v : Chosen J K p t) (l : i ≤ t) :
    shifted J K p t R ε i = Chord.image J K p i := by
  simp [shifted,shiftedY,h.offset_left v l,ordinate,Chord.image]

theorem Target.shift_cont (h : Target J K p L t R) (v : Chosen J K p t) (ε : ℝ) :
    ContinuousOn (shifted J K p t R ε) (Icc L R) := by
  have c := (h.track v).cont
  exact c.fst.prodMk (c.snd.fst.prodMk
    (c.snd.snd.sub (continuousOn_const.mul (h.offset_cont v))))

theorem OrderedSides.move_le (h : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (mi : i ∈ Icc L R) (mj : j ∈ Icc L R)
    (lt : ordinate J K p i < ordinate J K p j) :
    shiftedY J K p t R ε i < shiftedY J K p t R ε j := by
  unfold shiftedY
  rcases sig with ⟨rfl,_⟩|⟨rfl,less⟩|⟨rfl,more⟩
  · simpa using lt
  · have po := h.orientation (Or.inr (Or.inl ⟨rfl,less⟩) :
        MoveSign (signal J K p) t 1) mi
    rw [one_mul] at po
    rw [h.off_zero mj (po.trans_lt lt).ne',one_mul,one_mul,sub_zero]
    exact (sub_le_self _ (offset_nonneg _ _ _ _ _ _)).trans_lt lt
  have po := h.orientation (Or.inr (Or.inr ⟨rfl,more⟩) :
      MoveSign (signal J K p) t (-1)) mj
  rw [neg_one_mul,neg_nonneg] at po
  rw [h.off_zero mi (lt.trans_le po).ne,neg_one_mul,neg_one_mul,sub_neg_eq_add,sub_neg_eq_add,
    add_zero]
  exact lt.trans_le (le_add_of_nonneg_right (offset_nonneg _ _ _ _ _ _))

theorem OrderedSides.refines (h : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (mi : i ∈ Icc L R) (mj : j ∈ Icc L R)
    (eq : (shifted J K p t R ε i).2 = (shifted J K p t R ε j).2) :
    proj J K p i = proj J K p j := by
  have ey : shiftedY J K p t R ε i = shiftedY J K p t R ε j := congrArg Prod.snd eq
  refine Prod.ext ((Prod.mk.inj eq).1) ?_
  exact le_antisymm (not_lt.mp fun a => (h.move_le sig mj mi a).ne ey.symm)
    (not_lt.mp fun a => (h.move_le sig mi mj a).ne ey)

theorem OrderedSides.realize_shift (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε) :
    ∃ F : Strip ≃ₜ Strip, Made F ∧ EqOn (F ∘ Chord.image J K p) (shifted J K p t R ε) (Icc L R) := by
  have tk := h.track v
  refine prescribe_y (k := Chord.image J K p) (g := shiftedY J K p t R ε)
    isCompact_Icc ⟨t,h.lt.le,h.tr.le⟩ tk.cont (h.shift_cont v ε).snd.snd ?_
  intro i mi j mj z x
  change ordinate J K p i ≤ ordinate J K p j ↔ _
  constructor
  · intro u
    rcases u.eq_or_lt with e|l
    · have ij := tk.inj mi mj (Prod.ext z (Prod.ext x e))
      exact le_of_eq (congrArg _ ij)
    exact (h.move_le sig mi mj l).le
  exact fun a => not_lt.mp fun l => (h.move_le sig mj mi l).not_ge a

theorem OrderedSides.shift_track (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε) :
    Flow.Track (shifted J K p t R ε) L t R := by
  obtain ⟨F,_,e⟩ := h.realize_shift v sig
  exact ⟨h.lt,h.tr,h.shift_cont v _,fun _ mi _ mj a =>
    (h.track v).inj mi mj (F.injective ((e mi).trans (a.trans (e mj).symm)))⟩

theorem OrderedSides.no_wrong_zero (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (nz : ε ≠ 0)
    (mi : i ∈ Icc L t) (mj : j ∈ Icc t R)
    (eq : (shifted J K p t R ε i).2 = (shifted J K p t R ε j).2)
    (z : ordinate J K p j = 0) : alt J K p i ≤ alt J K p j := by
  by_contra! bad
  have orig := h.refines sig ((h.track v).left mi) ((h.track v).right mj) eq
  have pos := h.clear_offset v fail sig nz mi mj orig z bad
  have e : shiftedY J K p t R ε i = shiftedY J K p t R ε j := congrArg Prod.snd eq
  have y : ordinate J K p i = ordinate J K p j := congrArg Prod.snd orig
  rw [shiftedY,shiftedY,y,h.offset_left v mi.2,mul_zero,sub_right_inj] at e
  exact (mul_ne_zero nz pos.ne') e.symm

theorem OrderedSides.ordered_shift (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) :
    OrderedAt (shifted J K p t R ε '' Icc L t) (shifted J K p t R ε '' Icc t R)
      (shifted J K p t R ε t).2 := by
  rintro _ ⟨i,mi,rfl⟩ _ ⟨j,mj,rfl⟩ ie je
  have tk := h.track v
  have tm : t ∈ Icc L R := ⟨h.lt.le,h.tr.le⟩
  have zl : alt J K p i ≤ alt J K p t := by
    rcases mi.2.eq_or_lt with rfl|l
    · exact le_rfl
    exact (h.left _ ⟨mi.1,l⟩ (h.refines sig (tk.left mi) tm ie)).le
  change alt J K p i ≤ alt J K p j
  apply zl.trans
  have e := h.refines sig (tk.right mj) tm je
  rcases mj.1.eq_or_lt with rfl|l
  · exact le_rfl
  rcases h.right j ⟨l,mj.2⟩ e with up|low
  · exact up.le
  have ne : ε ≠ 0 := by
    rcases sig with ⟨_,u⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact (low.2.2 u).elim
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  exact h.no_wrong_zero v fail sig ne (right_mem_Icc.mpr h.lt.le) mj je.symm
    (by rw [ordinate,e,on_proj v.mark])

theorem OrderedSides.shift_fault (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) {w : Flow.Times}
    (a : w ∈ faults (shifted J K p t R ε) L t R) :
    w ∈ errors J K p L t R ∧
    ∀ᶠ u in 𝓝 w, shifted J K p t R ε u.1 = Chord.image J K p u.1 ∧
      shifted J K p t R ε u.2 = Chord.image J K p u.2 := by
  have mi := Ico_subset_Icc_self a.1.1
  have mj := Ioc_subset_Icc_self a.1.2
  have li := (h.track v).left mi
  have rj := (h.track v).right mj
  have eq := h.refines sig li rj a.2.1
  have on : ε = 0 ∨ ordinate J K p w.2 ≠ 0 :=
    or_iff_not_imp_left.mpr fun nz z => a.2.2.not_ge (h.no_wrong_zero v fail sig nz mi mj a.2.1 z)
  have same : ordinate J K p w.1 = ordinate J K p w.2 := congrArg Prod.snd eq
  exact ⟨⟨a.1,eq,a.2.2⟩,(h.shift_near li (by rwa [same])).prod_nhds (h.shift_near rj on)⟩

theorem OrderedSides.shift_misses (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sig : MoveSign (signal J K p) t ε) (sp : Split J K p)
    (dust : Dust J K p m) :
    Misses (shifted J K p t R ε) L t R := by
  intro S c inc x xs a
  have sub : S ⊆ insert (t,t) (errors J K p L t R) :=
    fun _ u => (inc u).imp_right fun z => (h.shift_fault v fail sig z).1
  obtain ⟨all,n,miss⟩ := h.missing_rays v fail sp dust _ c sub _ xs (h.shift_fault v fail sig a).1
  refine ⟨n,?_⟩
  intro y ys hit
  have ok := all ys
  have w := (inc ys).resolve_left (show y ≠ (t,t) from
    fun e => ok.1.1.2.ne (congrArg Prod.fst e))
  apply miss ys
  apply mem_closure_iff_frequently.mpr
  apply ((mem_closure_iff_frequently.mp hit).and_eventually (h.shift_fault v fail sig w).2).mono
  rintro u ⟨⟨b,pos,eq⟩,l,r⟩
  exact ⟨b,pos,by rw [← l,← r]; exact eq⟩

end
end Tame.Level
end

/-! ## Intrexagon.OrderedSeparation -/
section

/-!
# The full preparation for independent half cuts

The resulting map is fixed before the clearance cylinder is selected.
It is allowed to move points a large distance.
-/
namespace Tame.Level
open Set Turn Stack PL Flow Chord Placed Support
noncomputable section

structure Parted (J : Camera) (K : Knot) (p L t R ε : ℝ) (f : ℝ → Strip) : Prop where
  sign : MoveSign (signal J K p) t ε
  split : OpenHalves f L t R
  left : LowerBy (Chord.image J K p) f (Icc L t)
  right : LowerBy (shifted J K p t R ε) f (Icc t R)

variable {J : Camera} {K : Knot} {p L t R ε : ℝ} {m : Mode}
  {f : ℝ → Strip}

theorem OrderedSides.part (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t) (sp : Split J K p)
    (dust : Dust J K p m) :
    ∃ (ε : ℝ) (M : Strip ≃ₜ Strip), Made M ∧ Parted J K p L t R ε (M ∘ Chord.image J K p) := by
  obtain ⟨ε,sig⟩ := v.move_sign
  obtain ⟨F,ap,eq⟩ := h.realize_shift v sig
  obtain ⟨G,g,cut,l,r⟩ := (h.shift_track v sig).split (h.ordered_shift v fail sig)
    (h.shift_misses v fail sig sp dust)
  let u := F.trans G ∘ Chord.image J K p
  have same : EqOn u (G ∘ shifted J K p t R ε) (Icc L R) := fun _ m => congrArg G (eq m)
  have track := h.track v
  have left := l.of_eq (show EqOn (shifted J K p t R ε) (Chord.image J K p) (Icc L t)
    from fun _ m => h.shift_left v m.2)
  refine ⟨ε,F.trans G,ap.trans g,sig,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i mi
    change (u i).1 < 0
    rw [same (track.left (Ico_subset_Icc_self mi))]
    exact cut.below i mi
  · change (u t).1 = 0
    rw [same (show t ∈ Icc L R from ⟨h.lt.le,h.tr.le⟩)]
    exact cut.zero
  · intro j mj
    change 0 < (u j).1
    rw [same (track.right (Ioc_subset_Icc_self mj))]
    exact cut.above j mj
  · obtain ⟨a,c,w⟩ := left
    exact ⟨a,c,fun i mi => (same (track.left mi)).trans (w i mi)⟩
  obtain ⟨a,c,w⟩ := r
  exact ⟨a,c,fun i mi => (same (track.right mi)).trans (w i mi)⟩

theorem Parted.refines (a : Parted J K p L t R ε f) (h : OrderedSides J K p m L t R)
    {i : ℝ} (mi : i ∈ Icc L R) (eq : (f i).2 = (f t).2) :
    proj J K p i = proj J K p t := by
  rcases le_total i t with l|r
  · exact (a.left.fixed (show i ∈ Icc L t from ⟨mi.1,l⟩)).symm.trans
      (eq.trans (a.left.fixed (right_mem_Icc.mpr h.lt.le)))
  apply h.refines a.sign mi ⟨h.lt.le,h.tr.le⟩
  exact (a.right.fixed (show i ∈ Icc t R from ⟨r,mi.2⟩)).symm.trans
    (eq.trans (a.right.fixed (left_mem_Icc.mpr h.tr.le)))

end
end Tame.Level
end

/-! ## Intrexagon.Independent -/
section

/-!
# Combining independent cuts

The homeomorphisms have disjoint open half spaces as supports. Even at
the common endpoint both comparisons apply, with no change in size bound.
-/
namespace Tame.Flow
open Set Turn Stack PL
noncomputable section

def LeftCut (k : ℝ → Strip) (L t : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ l ∈ Ioo (max L (t-δ)) t, ∃ M : Strip ≃ₜ Strip,
    Made M ∧ Small M δ ∧ (∀ x : Strip, 0 ≤ x.1 → M x = x) ∧
      EitherOrder (M ∘ k) (Icc L l) (Icc l t)

def RightCut (k : ℝ → Strip) (t R : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ r ∈ Ioo t (min R (t+δ)), ∃ M : Strip ≃ₜ Strip,
    Made M ∧ Small M δ ∧ (∀ x : Strip, x.1 ≤ 0 → M x = x) ∧
      EitherOrder (M ∘ k) (Icc t r) (Icc r R)

variable {L t R : ℝ} {k : ℝ → Strip}

theorem OpenHalves.independent (s : OpenHalves k L t R) (a : LeftCut k L t)
    (b : RightCut k t R) : CanOrder k L t R := by
  intro δ pos
  obtain ⟨l,⟨ll,lt⟩,F,ap,sm,left,o⟩ := a δ pos
  obtain ⟨r,⟨tr,rr⟩,G,bp,sn,right,p⟩ := b δ pos
  obtain ⟨Ll,dl⟩ := max_lt_iff.mp ll
  obtain ⟨rR,rd⟩ := lt_min_iff.mp rr
  have f (x : Strip) (h : x.1 ≤ 0) : (F x).1 ≤ 0 := by
    by_contra! bad
    exact bad.not_ge ((F.injective (left _ bad.le)).symm ▸ h)
  have g (x : Strip) (h : 0 ≤ x.1) : 0 ≤ (G x).1 := by
    by_contra! bad
    exact bad.not_ge ((G.injective (right _ bad.le)).symm ▸ h)
  have lo (i) (m : i ∈ Icc L t) : (k i).1 ≤ 0 := by
    rcases m.2.eq_or_lt with rfl|h
    · exact s.zero.le
    exact (s.below i ⟨m.1,h⟩).le
  have hi (j) (m : j ∈ Icc t R) : 0 ≤ (k j).1 := by
    rcases m.1.eq_or_lt with rfl|h
    · exact s.zero.ge
    exact (s.above j ⟨h,m.2⟩).le
  have fe : EqOn (F ∘ k) (F.trans G ∘ k) (Icc L t) := fun _ m =>
    (right _ (f _ (lo _ m))).symm
  have ge : EqOn (G ∘ k) (F.trans G ∘ k) (Icc t R) := fun _ m =>
    congrArg G (left _ (hi _ m)).symm
  refine ⟨l,⟨dl,lt⟩,r,⟨tr,rd⟩,F.trans G,ap.trans bp,?_,Or.inr ⟨?_,?_,?_⟩⟩
  · intro x
    rw [Homeomorph.trans_apply]
    rcases le_total x.1 0 with h|h
    · rw [right _ (f _ h)]
      exact sm x
    rw [left _ h]
    exact sn x
  · intro i mi j mj _
    rw [← fe mi,← ge mj]
    exact (f _ (lo _ mi)).trans (g _ (hi _ mj))
  · exact o.transfer fe (Icc_subset_Icc_right lt.le) (Icc_subset_Icc_left Ll.le)
  exact p.transfer ge (Icc_subset_Icc_right rR.le) (Icc_subset_Icc_left tr.le)

end
end Tame.Flow

namespace Tame.Level
open Set Turn Stack PL Flow Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode}

def Independent (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ ε f, Parted J K p L t R ε f → LeftCut f L t ∧ RightCut f t R

theorem OrderedSides.prepare_halves (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sp : Split J K p) (dust : Dust J K p m)
    (cut : Independent J K p L t R) : Prepared (Chord.image J K p) L t R := by
  obtain ⟨ε,M,a,part⟩ := h.part v fail sp dust
  obtain ⟨l,r⟩ := cut _ _ part
  exact Prepared.of_preserved a (sp.thin h.short h.live _) (fun _ mi => part.refines h mi)
    (part.split.independent l r)

end
end Tame.Level
end

/-! ## Intrexagon.SlideRadius -/
section

/-!
# Room to move after a continuous change of height

One radius controls displacement in the final chart even if the
change of coordinates is not uniformly continuous. The other
records the vertical gaps to be preserved in the projection.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL Stack
noncomputable section

def distant (G : Strip → Strip) (δ : ℝ) := {p : Strip × Strip | δ ≤ dist (G p.2) (G p.1)}

def spaceFor (G : Strip → Strip) (δ : ℝ) (x : Strip) := buffer (distant G δ) (x,x)

variable {G : Strip → Strip} {δ : ℝ} {x y : Strip}

theorem spaceFor_pos (c : Continuous G) (h : 0 < δ) (x : Strip) : 0 < spaceFor G δ x := by
  have d : IsClosed (distant G δ) :=
    isClosed_le continuous_const ((c.comp continuous_snd).dist (c.comp continuous_fst))
  apply buffer_pos
  rw [d.closure_eq]
  simpa [distant] using h

theorem spaceFor_dist (a : dist y x < spaceFor G δ x) : dist (G y) (G x) < δ := by
  by_contra! bad
  have m : (x,y) ∈ distant G δ := bad
  have e := buffer_mem m (x,x)
  rw [dist_prod_same_left,dist_comm] at e
  exact a.not_ge e

/-- The set A prescribes zero amplitude. The set E contains all pairs
of positions and step lengths to avoid. -/
def amplitude (G : Strip → Strip) (δ : ℝ) (A : Set Strip) (E : Set Event) (x : Strip) :=
  min (spaceFor G δ x) (min (buffer A x) (buffer E (x,0)))

variable {A B : Set Strip} {E F : Set Event}

theorem amplitude_nn (G δ A E x) : 0 ≤ amplitude G δ A E x :=
  le_min (buffer_nn _ _) (le_min (buffer_nn _ _) (buffer_nn _ _))

theorem amplitude_le (G δ A E x) : amplitude G δ A E x ≤ spaceFor G δ x :=
  min_le_left _ _

theorem amplitude_zero (h : x ∈ A) (G δ E) : amplitude G δ A E x = 0 :=
  le_antisymm ((min_le_right _ _).trans ((min_le_left _ _).trans_eq (buffer_eq h)))
    (amplitude_nn _ _ _ _ _)

theorem amplitude_pos (c : Continuous G) (h : 0 < δ)
    (m : x ∉ closure A) (free : (x,0) ∉ closure E) : 0 < amplitude G δ A E x :=
  lt_min (spaceFor_pos c h _) (lt_min (buffer_pos m) (buffer_pos free))

theorem amplitude_bound {a : ℝ} (m : (x,a) ∈ E) (h : 0 ≤ a) (G δ A) : amplitude G δ A E x ≤ a := by
  have e := buffer_mem m (x,0)
  rw [dist_prod_same_left,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg h] at e
  exact (min_le_right _ _).trans ((min_le_right _ _).trans e)

theorem amplitude_lip (G δ A E x y) :
    |amplitude G δ A E x - amplitude G δ A E y| ≤ dist x y := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (buffer_lip _ _ _) ?_))
  · simpa only [spaceFor,Prod.dist_eq (x := (x,x)),max_self] using buffer_lip (distant G δ) (x,x) (y,y)
  simpa only [dist_prod_same_right] using buffer_lip E (x,0) (y,0)

def stepY (G : Strip → Strip) (δ : ℝ) (A B : Set Strip) (E F : Set Event) (x : Strip) :=
  (amplitude G δ A E x - amplitude G δ B F x) / 4

theorem stepY_lip (G δ A B E F x y) :
    2 * dist (stepY G δ A B E F x) (stepY G δ A B E F y) ≤ dist x y := by
  rw [Real.dist_eq,stepY,stepY,← sub_div,sub_sub_sub_comm,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),
    ← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  have e := (abs_sub _ _).trans (add_le_add (amplitude_lip G δ A E x y) (amplitude_lip G δ B F x y))
  rw [← two_mul] at e
  exact (mul_le_mul_of_nonneg_left e zero_le_two).trans_eq (by rw [← mul_assoc,mul_comm _ (dist _ _)]; norm_num)

theorem stepY_size (c : Continuous G) (h : 0 < δ) (A B E F x) :
    |stepY G δ A B E F x| < spaceFor G δ x := by
  rw [stepY,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℝ) ≤ 4))
    (div_lt_self (spaceFor_pos c h x) (by norm_num))
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (amplitude_nn _ _ _ _ _)).trans (amplitude_le _ _ _ _ _),
     (sub_le_self _ (amplitude_nn _ _ _ _ _)).trans (amplitude_le _ _ _ _ _)⟩

theorem stepY_zero (a : x ∈ A) (b : x ∈ B) (G δ E F) : stepY G δ A B E F x = 0 := by
  rw [stepY,amplitude_zero a,amplitude_zero b,sub_self,zero_div]

theorem stepY_rise (c : Continuous G) (h : 0 < δ)
    (m : x ∉ closure A) (b : x ∈ B) (free : (x,0) ∉ closure E) (F) :
    0 < stepY G δ A B E F x := by
  rw [stepY,amplitude_zero b,sub_zero]
  exact div_pos (amplitude_pos c h m free) (by norm_num)

theorem stepY_fall (c : Continuous G) (h : 0 < δ)
    (a : x ∈ A) (m : x ∉ closure B) (free : (x,0) ∉ closure F) (E) :
    stepY G δ A B E F x < 0 := by
  rw [stepY,amplitude_zero a]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (amplitude_pos c h m free)) (by norm_num)

theorem scaled_gap {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (lt : x.2.2 < y.2.2) (u : x ∈ A ∨ (x,y.2.2-x.2.2) ∈ E)
    (v : y ∈ B ∨ (y,y.2.2-x.2.2) ∈ F) (G δ) :
    x.2.2 + a * stepY G δ A B E F x < y.2.2 + a * stepY G δ A B E F y := by
  let d := y.2.2 - x.2.2
  have p : 0 < d := sub_pos.mpr lt
  have side {z C D} (h : z ∈ C ∨ (z,d) ∈ D) {b : ℝ} (hb : 0 ≤ b) :
      amplitude G δ C D z - b ≤ d := by
    apply (sub_le_self _ hb).trans
    exact h.elim (fun m => (amplitude_zero m _ _ _).trans_le p.le)
      (fun m => amplitude_bound m p.le _ _ _)
  rw [← sub_lt_iff_lt_add,add_sub_assoc,← lt_sub_iff_add_lt',← mul_sub,stepY,stepY,← sub_div,
    sub_eq_add_neg _ (_ - _),neg_sub]
  have s := add_le_add (side u (amplitude_nn G δ B F x)) (side v (amplitude_nn G δ A E y))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s (by norm_num : (0:ℝ) ≤ 4))
    ha.1.le).trans_lt ?_
  apply (mul_le_of_le_one_left (div_nonneg (add_nonneg p.le p.le) (by norm_num : (0:ℝ) ≤ 4)) ha.2).trans_lt
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 4),← two_mul,mul_comm d]
  exact mul_lt_mul_of_pos_right (by norm_num) p

end
end Tame.Flow
end

/-! ## Intrexagon.SlideMotion -/
section

/-!
# Small motion along the second projection coordinate
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL Stack
noncomputable section

def slideY (s : Strip → ℝ) (x : Strip) : Strip := (x.1,x.2.1,x.2.2 + s x)

variable {G : Strip ≃ₜ Strip} {δ : ℝ} {s : Strip → ℝ} {A B : Set Strip} {E F : Set Event}
  {x y : Strip} {a : ℝ}

theorem slideY_near (w : ∀ x, |s x| < spaceFor G δ x) (x) :
    dist (G (slideY s x)) (G x) < δ := by
  apply spaceFor_dist
  rw [slideY,show x = (x.1,x.2.1,x.2.2) from rfl,dist_prod_same_left,dist_prod_same_left,
    Real.dist_eq,add_sub_cancel_left]
  exact w x

theorem realize_slide (g : Made G) (w : ∀ x, |s x| < spaceFor G δ x)
    (l : ∀ x y, 2 * dist (s x) (s y) ≤ dist x y) :
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧ ∀ x, M (G x) = G (slideY s x) := by
  have c : Continuous s := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
    intro x y
    simp only [NNReal.coe_one,one_mul]
    exact (le_mul_of_one_le_left dist_nonneg one_le_two).trans (l x y)
  have b (x) : |s x| ≤ 1 := (w x).le.trans (buffer_le _ _)
  have inc (x y : Strip) (h : x.1 = y.1) (e : x.2.1 = y.2.1) (lt : x.2.2 < y.2.2) :
      x.2.2 + s x < y.2.2 + s y := by
    apply drift_lt lt
    simpa only [Prod.dist_eq (x := x),Prod.dist_eq (x := x.2),h,e,dist_self,
      max_eq_right dist_nonneg] using l x y
  obtain ⟨H,p,z⟩ := horizontal_y c b inc
  let M := G.symm.trans (H.trans G)
  have m (x) : M (G x) = G (slideY s x) := by
    rw [show M = _ from rfl,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,
      Homeomorph.trans_apply,z]
    rfl
  refine ⟨M,g.symm.trans (p.trans g),?_,m⟩
  intro y
  obtain ⟨x,rfl⟩ := G.surjective y
  rw [m]
  exact slideY_near w x

theorem scaled_slide (g : Made G) (pos : 0 < δ)
    (A B : Set Strip) (E F : Set Event) (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧
      ∀ x, M (G x) = G (slideY (fun y => a * stepY G δ A B E F y) x) := by
  apply realize_slide g
  · intro x
    rw [abs_mul,abs_of_pos ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt (stepY_size G.continuous pos _ _ _ _ _)
  intro x y
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ha.1]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ha.2)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by rw [← Real.dist_eq]; exact stepY_lip _ _ _ _ _ _ _ _)

end
end Tame.Flow
end

/-! ## Intrexagon.ThinSlide -/
section

/-!
# Generic scaling prevents a constant projected interval
-/
namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def scaled (s : Strip → ℝ) (a : ℝ) := slideY (fun x => a * s x)

variable {s : Strip → ℝ} {x y : Strip} {a b : ℝ}

theorem two_scales (d : a ≠ b) (u : (scaled s a x).2 = (scaled s a y).2)
    (v : (scaled s b x).2 = (scaled s b y).2) : x.2 = y.2 := by
  obtain ⟨l,e⟩ := Prod.mk.inj u
  have h : x.2.2 + b * s x = y.2.2 + b * s y := (Prod.mk.inj v).2
  have z : (a-b)*(s x-s y) = 0 := by linear_combination e - h
  rw [sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr d))] at h
  exact Prod.ext l (add_right_cancel h)

/-- The same multiplier works for all closed subintervals on which
the original projection has no constant interval. -/
theorem choose_scale (s : Strip → ℝ) (k : ℝ → Strip) :
    ∃ a ∈ Ioc (0:ℝ) 1, ∀ L R, (∀ u, Thin k (Icc L R) u) →
      ∀ u, Thin (scaled s a ∘ k) (Icc L R) u := by
  let Bad (l r : ℚ) := {a : ℝ |
    (∃ u, ∀ i ∈ Icc (l:ℝ) (r:ℝ), (scaled s a (k i)).2 = u) ∧
    ¬ ∃ u, ∀ i ∈ Icc (l:ℝ) (r:ℝ), (k i).2 = u}
  have one (l r : ℚ) : (Bad l r).Subsingleton := by
    rintro a ⟨⟨u,f⟩,n⟩ b ⟨⟨v,g⟩,_⟩
    by_contra ne
    apply n
    by_cases h : (l:ℝ) ≤ r
    · have m := left_mem_Icc.mpr h
      exact ⟨(k l).2,fun i mi => two_scales ne ((f i mi).trans (f l m).symm)
        ((g i mi).trans (g l m).symm)⟩
    exact ⟨0,fun _ m => (h (m.1.trans m.2)).elim⟩
  have c : (⋃ l, ⋃ r, Bad l r).Countable :=
    countable_iUnion fun l => countable_iUnion fun r => (one l r).countable
  have out : ∃ a ∈ Ioc (0:ℝ) 1, a ∉ ⋃ l, ⋃ r, Bad l r := by
    by_contra! inside
    have d := c.isTotallyDisconnected _ inside isPreconnected_Ioc
    exact (by norm_num : (1/2:ℝ) ≠ 1) (d (by constructor <;> norm_num) (by constructor <;> norm_num))
  obtain ⟨a,m,good⟩ := out
  refine ⟨a,m,?_⟩
  intro L R old u i mi j mj ij _ _
  by_contra! fixed
  obtain ⟨l,il,lj⟩ := exists_rat_btwn ij
  obtain ⟨r,lr,rj⟩ := exists_rat_btwn lj
  apply good
  refine mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨r,⟨u,fun w mw => fixed w (Icc_subset_Ioo il rj mw)⟩,?_⟩⟩
  rintro ⟨v,f⟩
  have sub : Icc (l:ℝ) (r:ℝ) ⊆ Icc L R := Icc_subset_Icc (mi.1.trans il.le) (rj.le.trans mj.2)
  have left := left_mem_Icc.mpr lr.le
  have right := right_mem_Icc.mpr lr.le
  obtain ⟨w,mw,miss⟩ := old v _ (sub left) _ (sub right) lr (f _ left) (f _ right)
  exact miss (f _ (Ioo_subset_Icc_self mw))

end
end Tame.Flow
end

/-! ## Intrexagon.SignedSweep -/
section

/-!
# Clearing directed contacts by moving both sides

Pairs are oriented with the first point to move up in the image,
the second to move down. Either or both may be fixed. A surviving
coincidence requires an original coincidence and two obstructions.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL Stack
noncomputable section

def blocked (A : Set Strip) (E : Set Event) (x : Strip) := x ∈ closure A ∨ (x,0) ∈ closure E

variable {G : Strip ≃ₜ Strip} {δ a : ℝ} {x y : Strip} {A B : Set Strip} {E F : Set Event}

theorem surviving (p : 0 < δ) (ha : a ∈ Ioc (0:ℝ) 1) (l : y.2.2 ≤ x.2.2)
    (m : x ∈ B) (n : y ∈ A)
    (eq : (scaled (stepY G δ A B E F) a x).2 = (scaled (stepY G δ A B E F) a y).2) :
    x.2 = y.2 ∧ blocked A E x ∧ blocked B F y := by
  let s := stepY G δ A B E F
  have i : 0 ≤ s x := by
    unfold s
    rw [stepY,amplitude_zero m,sub_zero]
    exact div_nonneg (amplitude_nn _ _ _ _ _) (by norm_num)
  have j : s y ≤ 0 := by
    unfold s
    rw [stepY,amplitude_zero n,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (amplitude_nn _ _ _ _ _)) (by norm_num)
  have h : x.2.2 + a * s x = y.2.2 + a * s y := (Prod.mk.inj eq).2
  have lo := (le_add_of_nonneg_right (mul_nonneg ha.1.le i) : x.2.2 ≤ x.2.2 + a * s x)
  have hi := (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.1.le j) :
    y.2.2 + a * s y ≤ y.2.2)
  refine ⟨Prod.ext (Prod.mk.inj eq).1 (le_antisymm ((lo.trans_eq h).trans hi) l),?_,?_⟩
  · by_contra f
    replace f := not_or.mp f
    have w : 0 < s x := stepY_rise G.continuous p f.1 m f.2 _
    exact (lt_add_of_pos_right x.2.2 (mul_pos ha.1 w)).not_ge (h.trans_le (hi.trans l))
  by_contra f
  replace f := not_or.mp f
  have w : s y < 0 := stepY_fall G.continuous p n f.1 f.2 _
  exact (add_lt_of_neg_right y.2.2 (mul_neg_of_pos_of_neg ha.1 w)).not_ge ((l.trans lo).trans_eq h)

theorem LowerBy.chart {k f : ℝ → Strip} {I : Set ℝ} (s : LowerBy k f I) :
    ∃ G : Strip ≃ₜ Strip, Made G ∧ EqOn (G ∘ k) f I ∧
      (∀ x, (G x).2 = x.2) ∧ ∀ x y, x.2 = y.2 → ((G x).1 ≤ (G y).1 ↔ x.1 ≤ y.1) := by
  obtain ⟨r,c,b⟩ := s
  obtain ⟨G,ap,e⟩ := fiber_map (fun _ => 1) (-r) continuous_const c.neg (fun _ => one_pos)
  have a (x) : G x = (x.1 - r x.2,x.2) := by rw [e,one_mul,Pi.neg_apply,sub_eq_add_neg]
  exact ⟨G,ap,fun _ m => (a _).trans (b _ m).symm,fun x => by rw [a],
    fun x y h => by simp only [a,h,sub_le_sub_iff_right]⟩

end
end Tame.Flow
end

/-! ## Intrexagon.MotionGroups -/
section

/-!
# Passing from safe signs along each component of marked times to
two sets of motion supports in space
-/
namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

variable {X : Type} [MetricSpace X] {S I : Set ℝ} {U V F : Set X} {k : ℝ → X}

theorem embedded_on (comp : IsCompact I) (c : ContinuousOn k I) (inj : InjOn k I)
    (sub : S ⊆ I) : IsEmbedding (S.domRestrict k) := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp comp
  have e := (continuousOn_iff_continuous_domRestrict.mp c).isClosedEmbedding
    (fun i j h => Subtype.ext (inj i.property j.property h))
  exact e.isEmbedding.comp (.inclusion sub)

theorem on_components (e : IsEmbedding (S.domRestrict k))
    (u : IsOpen U) (v : IsOpen V)
    (ok : ∀ x ∈ S, MapsTo k (connectedComponentIn S x) U ∨ MapsTo k (connectedComponentIn S x) V) :
    ∃ W : Set S, IsClopen W ∧ W ⊆ S.domRestrict k ⁻¹' U ∧ Wᶜ ⊆ S.domRestrict k ⁻¹' V := by
  obtain ⟨A,a,f⟩ := isOpen_induced_iff.mp (u.preimage e.continuous)
  obtain ⟨B,b,g⟩ := isOpen_induced_iff.mp (v.preimage e.continuous)
  rw [← f,← g]
  apply two_groups a b
  intro x m
  rcases ok x m with yes|no
  · left
    intro y n
    have t : (⟨y,connectedComponentIn_subset _ _ n⟩ : S) ∈ S.domRestrict k ⁻¹' U := yes n
    rwa [← f] at t
  right
  intro y n
  have t : (⟨y,connectedComponentIn_subset _ _ n⟩ : S) ∈ S.domRestrict k ⁻¹' V := no n
  rwa [← g] at t

theorem two_stops (e : IsEmbedding (S.domRestrict k)) (cf : IsClosed F)
    (away : ∀ i ∈ S, k i ∉ F) (u : IsOpen U) (v : IsOpen V)
    (ok : ∀ x ∈ S, MapsTo k (connectedComponentIn S x) U ∨ MapsTo k (connectedComponentIn S x) V) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ F ⊆ A ∩ B ∧
      ∀ i ∈ S, (k i ∈ U ∧ k i ∉ A ∧ k i ∈ B) ∨ (k i ∈ V ∧ k i ∈ A ∧ k i ∉ B) := by
  obtain ⟨W,w,l,r⟩ := on_components e u v ok
  let H (Z : Set S) := F ∪ closure (S.domRestrict k '' Z)
  have a (Z : Set S) (h : IsClosed Z) (i : S) : k i ∈ H Z ↔ i ∈ Z := by
    change k i ∈ F ∪ closure (S.domRestrict k '' Z) ↔ i ∈ Z
    rw [mem_union,or_iff_right (away _ i.property)]
    change i ∈ S.domRestrict k ⁻¹' closure (S.domRestrict k '' Z) ↔ i ∈ Z
    rw [← e.closure_eq_preimage_closure_image,h.closure_eq]
  refine ⟨H Wᶜ,H W,cf.union isClosed_closure,cf.union isClosed_closure,
    subset_inter subset_union_left subset_union_left,?_⟩
  intro i m
  have h := a W w.isClosed ⟨i,m⟩
  have n := a Wᶜ w.compl.isClosed ⟨i,m⟩
  by_cases b : (⟨i,m⟩ : S) ∈ W
  · exact Or.inl ⟨l b,fun g => n.mp g b,h.mpr b⟩
  exact Or.inr ⟨r b,n.mpr b,fun z => b (h.mp z)⟩

end
end Tame.Flow
end

/-! ## Intrexagon.SafeSteps -/
section

/-!
# From inequalities on germs to open room for a sign move

The closure of the time-pair relation is used only at zero transverse
gap. This retains the distinction between an open piece and its cut.
-/
namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def safeSign (k : ℝ → Strip) (E : Set Times) (i : ℝ) (dir : ℝ) :=
  ∀ j, (i,j) ∈ closure E → (k i).2 = (k j).2 →
    ∀ᶠ w in 𝓝 (i,j), w ∈ E → dir * ((k w.2).2.2 - (k w.1).2.2) ≤ 0

structure Review (k : ℝ → Strip) (I : Set ℝ) (E : Set Times) : Prop where
  comp : IsCompact I
  cont : ContinuousOn k I
  inj : InjOn k I
  inside : E ⊆ I ×ˢ I
  sameX : ∀ w ∈ E, (k w.1).2.1 = (k w.2).2.1

variable {k : ℝ → Strip} {I : Set ℝ} {E : Set Times} {i dir : ℝ}

def wrongWay (k : ℝ → Strip) (E : Set Times) (dir : ℝ) :=
  {w : Times | w ∈ E ∧ 0 < dir * ((k w.2).2.2 - (k w.1).2.2)}

def gapEvent (k : ℝ → Strip) (dir : ℝ) (w : Times) : Event :=
  (k w.1,dir * ((k w.2).2.2 - (k w.1).2.2))

def events (k : ℝ → Strip) (E : Set Times) (dir : ℝ) : Set Event :=
  gapEvent k dir '' wrongWay k E dir

theorem rising_event {j} (d : (i,j) ∈ E) (lt : (k i).2.2 < (k j).2.2) :
    (k i,(k j).2.2 - (k i).2.2) ∈ events k E 1 :=
  ⟨(i,j),⟨d,by rw [one_mul]; exact sub_pos.mpr lt⟩,Prod.ext rfl (one_mul _)⟩

theorem falling_event {j} (d : (i,j) ∈ E) (lt : (k j).2.2 < (k i).2.2) :
    (k i,(k i).2.2 - (k j).2.2) ∈ events k E (-1) :=
  ⟨(i,j),⟨d,by rw [neg_one_mul,neg_sub]; exact sub_pos.mpr lt⟩,
    Prod.ext rfl ((neg_one_mul _).trans (neg_sub _ _))⟩

theorem Review.bounds (h : Review k I E) : closure E ⊆ I ×ˢ I :=
  closure_minimal h.inside (h.comp.prod h.comp).isClosed

theorem Review.agree (h : Review k I E) {w} (m : w ∈ closure E) :
    (k w.1).2.1 = (k w.2).2.1 := by
  have c := h.cont.prodMap h.cont
  have a : Tendsto (Prod.map k k) (𝓝[I ×ˢ I] w) (𝓝 (Prod.map k k w)) := c w (h.bounds m)
  have o : ∃ᶠ u in 𝓝[I ×ˢ I] w, u ∈ E :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp m).mono fun _ e => ⟨e,h.inside e⟩)
  exact tendsto_nhds_unique_of_frequently_eq a.fst_nhds.snd_nhds.fst_nhds
    a.snd_nhds.snd_nhds.fst_nhds (o.mono fun _ e => h.sameX _ e)

theorem Review.noRisk (h : Review k I E) (mi : i ∈ I) (nz : dir ≠ 0)
    (s : safeSign k E i dir) :
    (k i,0) ∉ closure (events k E dir) := by
  let C := wrongWay k E dir
  have sub : closure C ⊆ closure E := closure_mono (fun _ m => m.1)
  have pc := h.comp.prod h.comp
  have cp : IsCompact (closure C) := pc.of_isClosed_subset isClosed_closure (sub.trans h.bounds)
  have c := (h.cont.prodMap h.cont).mono (sub.trans h.bounds)
  have v : ContinuousOn (gapEvent k dir) (closure C) :=
    c.fst.prodMk (continuousOn_const.mul (c.snd.snd.snd.sub c.fst.snd.snd))
  have inc : closure (gapEvent k dir '' C) ⊆ gapEvent k dir '' closure C :=
    closure_minimal (image_mono subset_closure) (cp.image_of_continuousOn v).isClosed
  intro m
  obtain ⟨⟨a,b⟩,h0,eq⟩ := inc m
  have e := sub h0
  obtain ⟨r,z⟩ := Prod.mk.inj eq
  obtain rfl : a = i := h.inj (h.bounds e).1 mi r
  have y : (k b).2.2 = (k a).2.2 := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)
  obtain ⟨_,⟨m,p⟩,t⟩ := ((mem_closure_iff_frequently.mp h0).and_eventually
    (s b e (Prod.ext (h.agree e) y.symm))).exists
  exact p.not_ge (t m)

def groupSigns (k : ℝ → Strip) (E : Set Times) (S : Set ℝ) :=
  ∀ T ⊆ S, IsPreconnected T →
    (∀ i ∈ T, safeSign k E i 1) ∨ ∀ i ∈ T, safeSign k E i (-1)

variable {S : Set ℝ}

theorem Review.permit (h : Review k I E) (sub : S ⊆ I) (ok : groupSigns k E S) :
    ∀ x ∈ S, MapsTo k (connectedComponentIn S x) {z : Strip | (z,0) ∉ closure (events k E 1)} ∨
      MapsTo k (connectedComponentIn S x) {z : Strip | (z,0) ∉ closure (events k E (-1))} := by
  intro i _
  have q := connectedComponentIn_subset S i
  exact (ok _ q isPreconnected_connectedComponentIn).imp
    (fun a _ m => h.noRisk (sub (q m)) one_ne_zero (a _ m)) (fun b _ m => h.noRisk (sub (q m)) (neg_ne_zero.mpr one_ne_zero) (b _ m))

end
end Tame.Flow
end

/-! ## Intrexagon.AdversePairs -/
section

/-!
# Comparing a moving rank to a fixed one

The ranks need not be closed. At a targeted point one checks the
sign against the closure of the opposing rank.
-/
namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def tests (k : ℝ → Strip) (P Q : Set ℝ) : Set Times :=
  {w | w.1 ∈ P ∧ w.2 ∈ Q ∧ (k w.2).1 < (k w.1).1 ∧ (k w.1).2.1 = (k w.2).2.1}

def conflicts (k : ℝ → Strip) (P Q : Set ℝ) : Set ℝ :=
  {i | i ∈ P ∧ ∃ j ∈ Q, (k j).1 < (k i).1 ∧ (k i).2 = (k j).2}

def safeAgainst (k : ℝ → Strip) (P Q : Set ℝ) (i dir : ℝ) :=
  ∀ j ∈ closure Q, (k j).1 < (k i).1 → (k i).2 = (k j).2 →
    ∀ᶠ w in 𝓝 (i,j), w ∈ tests k P Q → dir * ((k w.2).2.2 - (k w.1).2.2) ≤ 0

def clearable (k : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ T ⊆ conflicts k P Q, IsPreconnected T →
    (∀ i ∈ T, safeAgainst k P Q i 1) ∨ (∀ i ∈ T, safeAgainst k P Q i (-1))

structure Pieces (k : ℝ → Strip) (I P Q : Set ℝ) : Prop where
  comp : IsCompact I
  cont : ContinuousOn k I
  inj : InjOn k I
  first : P ⊆ I
  last : Q ⊆ I

variable {k f : ℝ → Strip} {I P Q : Set ℝ} {i j dir δ : ℝ} {F : Set Strip}

theorem Pieces.review (h : Pieces k I P Q) : Review k I (tests k P Q) :=
  ⟨h.comp,h.cont,h.inj,fun _ a => ⟨h.first a.1,h.last a.2.1⟩,fun _ a => a.2.2.2⟩

theorem Pieces.test_limit (h : Pieces k I P Q) (m : (i,j) ∈ closure (tests k P Q)) :
    i ∈ closure P ∧ j ∈ closure Q ∧ (k j).1 ≤ (k i).1 := by
  have sub : closure (tests k P Q) ⊆ closure P ×ˢ closure Q :=
    closure_minimal (fun _ b => ⟨subset_closure b.1,subset_closure b.2.1⟩)
      (isClosed_closure.prod isClosed_closure)
  have c := (h.cont.prodMap h.cont).mono h.review.bounds
  have a : Tendsto (Prod.map k k) (𝓝[closure (tests k P Q)] (i,j))
      (𝓝 (k i,k j)) := c _ m
  have often : ∃ᶠ w in 𝓝[closure (tests k P Q)] (i,j), w ∈ tests k P Q :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp m).mono
      fun _ v => ⟨v,subset_closure v⟩)
  exact ⟨(sub m).1,(sub m).2,le_of_tendsto_of_tendsto_of_frequently
    a.snd_nhds.fst_nhds a.fst_nhds.fst_nhds (often.mono fun _ b => b.2.2.1.le)⟩

theorem Pieces.safe (h : Pieces k I P Q) (sep : i ∉ closure Q)
    (ok : safeAgainst k P Q i dir) : safeSign k (tests k P Q) i dir := by
  intro j m e
  obtain ⟨_,q,z⟩ := h.test_limit m
  have ne : (k j).1 ≠ (k i).1 := by
    intro a
    have b := h.review.bounds m
    have ij : j = i := h.inj b.2 b.1 (Prod.ext a e.symm)
    exact sep (ij ▸ q)
  exact ok j q (z.lt_of_ne ne) e

theorem Pieces.signs (h : Pieces k I P Q)
    (out : ∀ i ∈ conflicts k P Q, i ∉ closure Q) (can : clearable k P Q) :
    groupSigns k (tests k P Q) (conflicts k P Q) :=
  fun T sub c => (can T sub c).imp (fun a i m => h.safe (out _ (sub m)) (a _ m))
    (fun b i m => h.safe (out _ (sub m)) (b _ m))

end
end Tame.Flow
end

/-! ## Intrexagon.ChoiceByLevel -/
section

/-!
# A common missing sign on each connected part of a level suffices

The times which must move are at local extrema by the missing
sign test on singleton sets. Their ordinates form a countable set.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord Flow Turn Stack
noncomputable section

def chosenSign (J : Camera) (K : Knot) (p k : ℝ) (T Q : Set ℝ) :=
  (∀ i ∈ T, ∀ j ∈ closure Q, Bond J K p j i → ¬ Far (level J K p k) j i) ∨
  (∀ i ∈ T, ∀ j ∈ closure Q, Bond J K p j i → ¬ Far (-level J K p k) j i)

def byLevel (J : Camera) (K : Knot) (p : ℝ) (P Q : Set ℝ) :=
  ∀ T ⊆ conflicts (Chord.image J K p) P Q, IsPreconnected T →
    ∀ k, (∀ i ∈ T, ordinate J K p i = k) → chosenSign J K p k T Q

def orients (s : Bool) (g : ℝ → ℝ) : ℝ → ℝ := if s then g else -g

def weight (s : Bool) : ℝ := if s then 1 else -1

variable {J : Camera} {K : Knot} {p k i j : ℝ} {P Q T : Set ℝ}

theorem oriented_bound (hi : front J K p i) (hj : front J K p j) (k : ℝ) (s : Bool) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), 0 ≤ orients s (level J K p k) w.1 →
      orients s (level J K p k) w.2 ≤ 0 →
      weight s * (ordinate J K p w.2 - ordinate J K p w.1) ≤ 0 ∧
      (ordinate J K p w.1 = ordinate J K p w.2 → ordinate J K p w.1 = k) := by
  filter_upwards [(near_ordinate (k := k) hi).prod_nhds (near_ordinate (k := k) hj)]
    with w h a z
  cases s with
  | true =>
    have u : k ≤ ordinate J K p w.1 := not_lt.mp (fun n => a.not_gt (h.1.2.mpr n))
    have v : ordinate J K p w.2 ≤ k := not_lt.mp (fun n => z.not_gt (h.2.1.mpr n))
    simp only [weight,↓reduceIte,one_mul]
    exact ⟨sub_nonpos.mpr (v.trans u),fun e => (e.trans_le v).antisymm u⟩
  | false =>
    simp [orients] at a z
    have u : ordinate J K p w.1 ≤ k := not_lt.mp (fun n => a.not_gt (h.1.1.mpr n))
    have v : k ≤ ordinate J K p w.2 := not_lt.mp (fun n => z.not_gt (h.2.2.mpr n))
    simp only [weight,Bool.false_eq_true,↓reduceIte,neg_one_mul,neg_sub]
    exact ⟨sub_nonpos.mpr (u.trans v),fun e => u.antisymm (v.trans_eq e.symm)⟩

/-- A missing direction gives a weak order on nearby ordinates.
Equality forces both marks back to the chosen level. -/
theorem Bond.missing_bound {s : Bool} (o : Bond J K p j i)
    (h : ¬ Far (orients s (level J K p k)) j i) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j), weight s * (ordinate J K p w.2 - ordinate J K p w.1) ≤ 0 ∧
      (ordinate J K p w.1 = ordinate J K p w.2 → ordinate J K p w.1 = k) := by
  obtain ⟨lo,hi⟩ := not_or.mp h
  filter_upwards [(not_frequently.mp hi).prod_nhds (not_frequently.mp lo),
    oriented_bound o.high o.low k s] with w a use
  exact use (not_lt.mp a.1) (not_lt.mp a.2)

theorem chosenSign.safe (s : chosenSign J K p k T Q)
    (a : ∀ i ∈ T, front J K p i) (b : ∀ j ∈ closure Q, front J K p j) :
    (∀ i ∈ T, safeAgainst (Chord.image J K p) P Q i 1) ∨
    (∀ i ∈ T, safeAgainst (Chord.image J K p) P Q i (-1)) := by
  have safe (w : Bool) (h : ∀ i ∈ T, ∀ j ∈ closure Q, Bond J K p j i →
      ¬ Far (orients w (level J K p k)) j i) :
      ∀ i ∈ T, safeAgainst (Chord.image J K p) P Q i (weight w) := by
    intro i mi j mj z e
    have o : Bond J K p j i := ⟨b j mj,a i mi,e.symm,z⟩
    exact (o.missing_bound (h i mi j mj o)).mono fun _ v _ => v.1
  exact s.imp (safe true) (safe false)

theorem byLevel.extreme (s : byLevel J K p P Q)
    (a : ∀ i ∈ P, front J K p i) (b : ∀ j ∈ Q, front J K p j)
    (m : i ∈ conflicts (Chord.image J K p) P Q) :
    ordinate J K p i ∈ extrema (ordinate J K p) := by
  have choice := s {i} (singleton_subset_iff.mpr m) isPreconnected_singleton
    (ordinate J K p i) (by simp)
  obtain ⟨mi,j,mj,z,e⟩ := m
  have o : Bond J K p j i := ⟨b j mj,a i mi,e.symm,z⟩
  rcases choice with y|y
  · exact Or.inr ⟨i,rfl,((miss_up o.low o.high).mp (y i rfl j (subset_closure mj) o)).2⟩
  exact Or.inl ⟨i,rfl,((miss_down o.low o.high).mp (y i rfl j (subset_closure mj) o)).2⟩

/-- Connected conflicts have a single ordinate, also when only
a subset of the original conflicts survives a horizontal shift. -/
theorem byLevel.constant (s : byLevel J K p P Q)
    (a : ∀ i ∈ P, front J K p i) (b : ∀ j ∈ Q, front J K p j)
    (sub : T ⊆ conflicts (Chord.image J K p) P Q) (c : IsPreconnected T) :
    ∃ k, ∀ i ∈ T, ordinate J K p i = k := by
  have hi (i) (m : i ∈ T) := a _ (sub m).1
  have ct : ContinuousOn (ordinate J K p) T :=
    fun i m => ((hi i m).near tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)).2.2.snd_nhds
  have inc : ordinate J K p '' T ⊆ extrema (ordinate J K p) := by
    rintro _ ⟨i,m,rfl⟩
    exact s.extreme a b (sub m)
  have one := (extrema_countable _).isTotallyDisconnected _ inc (c.image _ ct)
  rcases T.eq_empty_or_nonempty with rfl|⟨i,m⟩
  · exact ⟨0,by simp⟩
  exact ⟨_,fun _ w => one (mem_image_of_mem _ w) (mem_image_of_mem _ m)⟩

theorem byLevel.motion (s : byLevel J K p P Q)
    (a : ∀ i ∈ P, front J K p i) (b : ∀ j ∈ closure Q, front J K p j) :
    clearable (Chord.image J K p) P Q := by
  intro T sub c
  obtain ⟨k,eq⟩ := s.constant a (fun _ z => b _ (subset_closure z)) sub c
  exact (s _ sub c k eq).safe (fun _ u => a _ (sub u).1) b

end
end Tame.Level
end

/-! ## Intrexagon.CompareSheet -/
section

/-!
# Ordering two pieces whose adverse pairs lie on one side

The common endpoint of the pieces and any points on a prescribed
closed set stay fixed. The change of height on each fiber is arbitrary.
-/
namespace Tame.Flow
open Set Metric Filter Topology Turn PL Stack
noncomputable section

variable {δ : ℝ} {F : Set Strip}
variable {k f : ℝ → Strip} {P Q I : Set ℝ}

def favorable (k : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ i ∈ P, ∀ j ∈ Q, (k j).1 < (k i).1 → (k i).2.1 = (k j).2.1 → (k j).2.2 ≤ (k i).2.2

def unfavorable (k : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ i ∈ P, ∀ j ∈ Q, (k j).1 < (k i).1 → (k i).2.1 = (k j).2.1 → (k i).2.2 ≤ (k j).2.2

def fixed_ok (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, (f i).2 = (f j).2 →
    (i ∈ Q ∨ f i ∈ F) → (j ∈ P ∨ f j ∈ F) → (f i).1 ≤ (f j).1

theorem LowerBy.order (s : LowerBy k f I) (p : 0 < δ)
    (cp : IsCompact P) (cq : IsCompact Q) (cf : IsClosed F) (l : P ⊆ I) (r : Q ⊆ I)
    (c : ContinuousOn k I) (inj : InjOn k I)
    (sg : favorable k P Q ∨ unfavorable k P Q) (ok : fixed_ok f P Q F) :
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧ EqOn M id F ∧ WholeBefore (M ∘ f) P Q := by
  obtain ⟨G,g,e,h,b⟩ := s.chart
  let U := (k '' P) ∪ G ⁻¹' F
  let V := (k '' Q) ∪ G ⁻¹' F
  have cu : IsClosed U := (cp.image_of_continuousOn (c.mono l)).isClosed.union
    (cf.preimage G.continuous)
  have cv : IsClosed V := (cq.image_of_continuousOn (c.mono r)).isClosed.union
    (cf.preimage G.continuous)
  obtain ⟨A,B,away,dir⟩ : ∃ A B : Set Strip, G ⁻¹' F ⊆ A ∩ B ∧
      ((A = V ∧ B = U ∧ favorable k P Q) ∨ (A = U ∧ B = V ∧ unfavorable k P Q)) := by
    rcases sg with u|v
    · exact ⟨V,U,fun _ m => ⟨Or.inr m,Or.inr m⟩,Or.inl ⟨rfl,rfl,u⟩⟩
    exact ⟨U,V,fun _ m => ⟨Or.inr m,Or.inr m⟩,Or.inr ⟨rfl,rfl,v⟩⟩
  have t : (1:ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  obtain ⟨M,ap,sm,w⟩ := scaled_slide g p A B ∅ ∅ t
  let H := scaled (stepY G δ A B ∅ ∅) 1
  refine ⟨M,ap,sm,?_,?_⟩
  · intro x m
    obtain ⟨x,rfl⟩ := G.surjective x
    rw [w]
    simp [slideY,stepY_zero (away m).1 (away m).2]
  have u (i) (mi : i ∈ I) : (M ∘ f) i = G (H (k i)) := by
    rw [Function.comp_apply,← show G (k i) = f i from e mi]
    exact w _
  intro i mi j mj z
  rw [u i (l mi),u j (r mj),h,h] at z
  rw [u i (l mi),u j (r mj),b _ _ z]
  change (k i).1 ≤ (k j).1
  by_contra! bad
  have eq := congrArg Prod.fst z
  have x : k i ∈ U := Or.inl (mem_image_of_mem _ mi)
  have y : k j ∈ V := Or.inl (mem_image_of_mem _ mj)
  have stop : (k i).2 = (k j).2 ∧ blocked V ∅ (k i) ∧ blocked U ∅ (k j) := by
    rcases dir with ⟨rfl,rfl,a⟩|⟨rfl,rfl,a⟩
    · exact surviving (G := G) p t (a i mi j mj bad eq) x y z
    have d := surviving (G := G) p t (a i mi j mj bad eq) y x z.symm
    exact ⟨d.1.symm,d.2.symm⟩
  simp only [blocked,cu.closure_eq,cv.closure_eq,closure_empty,notMem_empty,or_false] at stop
  have a : G (k i) = f i := e (l mi)
  have d : G (k j) = f j := e (r mj)
  apply bad.not_ge
  apply (b _ _ stop.1).mp
  rw [a,d]
  apply ok i mi j mj (by rw [s.fixed (l mi),s.fixed (r mj),stop.1])
  · rcases stop.2.1 with ⟨v,mv,q⟩|q
    · exact Or.inl (inj (r mv) (l mi) q ▸ mv)
    exact Or.inr (a ▸ (show G (k i) ∈ F from q))
  rcases stop.2.2 with ⟨v,mv,q⟩|q
  · exact Or.inl (inj (l mv) (r mj) q ▸ mv)
  exact Or.inr (d ▸ (show G (k j) ∈ F from q))

end
end Tame.Flow
end

/-! ## Intrexagon.HalfSheet -/
section

/-!
# Independent cuts given a common sign for the comparisons
-/
namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

variable {k f : ℝ → Strip} {L l t r R : ℝ}

theorem OpenHalves.lock_left (s : OpenHalves f L t R) (lt : l < t) :
    fixed_ok f (Icc L l) (Icc l t) {x | 0 ≤ x.1} := by
  intro i mi j mj _ a b
  have lo := s.below i ⟨mi.1,mi.2.trans_lt lt⟩
  have il := mi.2.antisymm (a.resolve_right (not_le.mpr lo)).1
  rcases b with m|m
  · exact le_of_eq (congrArg (fun w => (f w).1) (il.trans (mj.1.antisymm m.2)))
  exact lo.le.trans m

theorem OpenHalves.lock_right (s : OpenHalves f L t R) (tr : t < r) :
    fixed_ok f (Icc t r) (Icc r R) {x | x.1 ≤ 0} := by
  intro i mi j mj _ a b
  have hi := s.above j ⟨tr.trans_le mj.1,mj.2⟩
  have jr := mj.1.antisymm (b.resolve_right (not_le.mpr hi)).2
  rcases a with m|m
  · exact le_of_eq (congrArg (fun w => (f w).1) ((mi.2.antisymm m.1).trans jr))
  exact le_trans m hi.le

theorem OpenHalves.left_by (s : OpenHalves f L t R) (h : Track k L t R)
    (a : LowerBy k f (Icc L t))
    (o : ∀ l ∈ Ioo L t, favorable k (Icc L l) (Icc l t) ∨ unfavorable k (Icc L l) (Icc l t)) :
    LeftCut f L t := by
  intro δ p
  obtain ⟨l,ml,lt⟩ := exists_between (max_lt h.lt (sub_lt_self _ p))
  have ll := (max_lt_iff.mp ml).1
  obtain ⟨M,ap,sm,fx,w⟩ := a.order p isCompact_Icc isCompact_Icc
    (isClosed_le continuous_const continuous_fst) (Icc_subset_Icc_right lt.le) (Icc_subset_Icc_left ll.le)
    (h.cont.mono h.left) (h.inj.mono h.left) (o l ⟨ll,lt⟩) (s.lock_left lt)
  exact ⟨l,⟨ml,lt⟩,M,ap,sm,fun _ m => fx m,Or.inl w⟩

theorem OpenHalves.right_by (s : OpenHalves f L t R) (h : Track k L t R)
    (a : LowerBy k f (Icc t R))
    (o : ∀ r ∈ Ioo t R, favorable k (Icc t r) (Icc r R) ∨ unfavorable k (Icc t r) (Icc r R)) :
    RightCut f t R := by
  intro δ p
  obtain ⟨r,tr,rm⟩ := exists_between (lt_min h.tr (lt_add_of_pos_right _ p))
  have rr := (lt_min_iff.mp rm).1
  obtain ⟨M,ap,sm,fx,w⟩ := a.order p isCompact_Icc isCompact_Icc
    (isClosed_le continuous_fst continuous_const) (Icc_subset_Icc_right rr.le) (Icc_subset_Icc_left tr.le)
    (h.cont.mono h.right) (h.inj.mono h.right) (o r ⟨tr,rr⟩) (s.lock_right tr)
  exact ⟨r,⟨tr,rm⟩,M,ap,sm,fun _ m => fx m,Or.inl w⟩

end
end Tame.Flow
end

/-! ## Intrexagon.FlatHalves -/
section

/-!
# Cutting either flat half after the separation

The right half may already have been moved transversely. Its earlier
displacement reinforces the new motion at every adverse comparison.
-/
namespace Tame.Level
open Set Filter Topology Turn PL Stack Flow Chord Support Placed
noncomputable section

def FlatRange (J : Camera) (K : Knot) (p : ℝ) (I : Set ℝ) :=
  ∀ i ∈ I, signal J K p i = 0

variable {J : Camera} {K : Knot} {p L t R ε : ℝ} {m : Mode} {f : ℝ → Strip} {I : Set ℝ}

theorem FlatRange.zero (c : FlatRange J K p I) {i : ℝ} (mi : i ∈ I) :
    ordinate J K p i = 0 := by
  change alt J K p i * signal J K p i = 0
  rw [c i mi,mul_zero]

theorem OrderedSides.flat_left (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (d : Parted J K p L t R ε f) (c : FlatRange J K p (Icc L t)) :
    LeftCut f L t := by
  apply d.split.left_by (s.track v) d.left
  intro l ml
  left
  intro i mi j mj _ _
  change ordinate J K p j ≤ ordinate J K p i
  rw [c.zero (Icc_subset_Icc_right ml.2.le mi),c.zero (Icc_subset_Icc_left ml.1.le mj)]

theorem OrderedSides.offset_order (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (c : FlatRange J K p (Icc t R)) {i j : ℝ}
    (mi : i ∈ Icc t R) (mj : j ∈ Icc t R)
    (lt : alt J K p j < alt J K p i) (x : (proj J K p i).1 = (proj J K p j).1) :
    offset J K p t R i ≤ offset J K p t R j := by
  rcases (offset_nonneg J K p t R i).eq_or_lt with z|pos
  · exact z.ge.trans (offset_nonneg _ _ _ _ _ _)
  exact (s.strict_offset v ⟨mj.1,c _ mj⟩ ⟨mi.1,c _ mi⟩ x.symm lt pos).le

theorem OrderedSides.flat_right (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (d : Parted J K p L t R ε f) (c : FlatRange J K p (Icc t R)) :
    RightCut f t R := by
  apply d.split.right_by (s.shift_track v d.sign) d.right
  intro r mr
  have o (i) (mi : i ∈ Icc t r) (j) (mj : j ∈ Icc r R)
      (lt : alt J K p j < alt J K p i) (x : (proj J K p i).1 = (proj J K p j).1) :=
    s.offset_order v c (Icc_subset_Icc_right mr.2.le mi) (Icc_subset_Icc_left mr.1.le mj) lt x
  rcases le_total 0 ε with plus|minus
  · left
    intro i mi j mj lt x
    change shiftedY J K p t R ε j ≤ shiftedY J K p t R ε i
    rw [shiftedY,shiftedY,c.zero (Icc_subset_Icc_right mr.2.le mi),c.zero (Icc_subset_Icc_left mr.1.le mj)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (o i mi j mj lt x) plus) _
  right
  intro i mi j mj lt x
  change shiftedY J K p t R ε i ≤ shiftedY J K p t R ε j
  rw [shiftedY,shiftedY,c.zero (Icc_subset_Icc_right mr.2.le mi),c.zero (Icc_subset_Icc_left mr.1.le mj)]
  exact sub_le_sub_left (mul_le_mul_of_nonpos_left (o i mi j mj lt x) minus) _

end
end Tame.Level
end

/-! ## Intrexagon.FreeCut -/
section

/-!
# Ordinary cuts without active backward pairs

At a level which is not a local extreme an adverse pair crossing
a cut strictly spans a nonzero excursion. Its initial sign can be
chosen on each component of the earlier marks.
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn
noncomputable section

def unopposed (J : Camera) (K : Knot) (p a b c : ℝ) :=
  ∀ i ∈ Icc a b, ∀ j ∈ Icc b c, Bond J K p j i →
    ¬ Active (level J K p (ordinate J K p i)) i j

structure FreeCut (J : Camera) (K : Knot) (p a b c : ℝ) : Prop where
  ab : a < b
  bc : b < c
  live : ∀ u ∈ Icc a c, front J K p u
  value : ordinate J K p b ∉ extrema (ordinate J K p)
  free : unopposed J K p a b c

variable {J : Camera} {K : Knot} {p a b c i j k : ℝ} {g : ℝ → ℝ}

theorem extend_initial (s : Initial g i b) (bj : b ≤ j) : Initial g i j := by
  have gap := s.1
  obtain ⟨x,m,z⟩ := s.1
  refine ⟨⟨x,⟨m.1,m.2.trans_le bj⟩,z⟩,?_⟩
  intro u mu h
  rcases le_total u b with l|r
  · exact s.2 u ⟨mu.1,l⟩ h
  obtain ⟨y,⟨iy,yb⟩,pos⟩ := s.2 b ⟨m.1.trans m.2,le_rfl⟩ gap
  exact ⟨y,⟨iy,yb.trans_le r⟩,pos⟩

theorem FreeCut.left (s : FreeCut J K p a b c) : Icc a b ⊆ Icc a c :=
  Icc_subset_Icc_right s.bc.le

theorem FreeCut.right (s : FreeCut J K p a b c) : Icc b c ⊆ Icc a c :=
  Icc_subset_Icc_left s.ab.le

theorem FreeCut.miss (s : FreeCut J K p a b c)
    (mi : i ∈ Icc a b) (mj : j ∈ Icc b c) (d : Bond J K p j i) :
    ordinate J K p b ≠ ordinate J K p i := by
  intro eq
  have ne : i ≠ j := by rintro rfl; exact d.lt.false
  have ij := (mi.2.trans mj.1).lt_of_ne ne
  have reg : ordinate J K p i ∉ extrema (ordinate J K p) := eq ▸ s.value
  have f := nonextreme d.high rfl reg
  have full : Full (level J K p (ordinate J K p i)) j i :=
    ⟨Or.inr f.2.2,Or.inr ((minus_neg _ _).mpr f.2.1)⟩
  apply s.free i mi j mj d (active_of_full full ?_)
  by_contra z
  unfold NonflatGap at z
  push Not at z
  obtain ⟨u,iu,uj⟩ := exists_between ij
  have fix (x) (m : x ∈ Ioo i j) : ordinate J K p x = ordinate J K p i :=
    (s.live x ⟨mi.1.trans m.1.le,m.2.le.trans mj.2⟩).level_iff.mp (z x m)
  exact reg (Or.inl ⟨u,fix u ⟨iu,uj⟩,(show ∀ᶠ x in 𝓝 u, x ∈ Ioo i j from
    Ioo_mem_nhds iu uj).mono fun x w => (fix x w).le⟩)

theorem FreeCut.conflict (s : FreeCut J K p a b c)
    (m : i ∈ conflicts (Chord.image J K p) (Icc a b) (Icc b c)) :
    i < b ∧ ordinate J K p b ≠ ordinate J K p i := by
  obtain ⟨mi,j,mj,z,e⟩ := m
  have d : Bond J K p j i := ⟨s.live _ (s.right mj),s.live _ (s.left mi),e.symm,z⟩
  have n := s.miss mi mj d
  exact ⟨mi.2.lt_of_ne (by rintro rfl; exact n rfl),n⟩

theorem FreeCut.gap (s : FreeCut J K p a b c)
    (m : i ∈ conflicts (Chord.image J K p) (Icc a b) (Icc b c))
    (e : ordinate J K p i = k) : NonflatGap (level J K p k) i b := by
  obtain ⟨lt,ne⟩ := s.conflict m
  have fb := s.live b ⟨s.ab.le,s.bc.le⟩
  have z : level J K p k b ≠ 0 := fun n => ne ((fb.level_iff.mp n).trans e.symm)
  have u := (continuous_signal (layer J k) K p).continuousAt.eventually_ne z
  obtain ⟨x,mx,r⟩ := ((show ∀ᶠ x in 𝓝[<] b, x ∈ Ioo i b from Ioo_mem_nhdsLT lt).and
    (u.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨x,mx,r⟩

def initialChoice (g : ℝ → ℝ) (T : Set ℝ) (b : ℝ) :=
  (∀ i ∈ T, Initial g i b) ∨ (∀ i ∈ T, Initial (-g) i b)

theorem level_initial {T : Set ℝ} (c : IsPreconnected T)
    (z : ∀ i ∈ T, g i = 0) (gap : ∀ i ∈ T, NonflatGap g i b) : initialChoice g T b := by
  rcases T.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · exact Or.inl (by simp)
  have share (i) (mi : i ∈ T) : SameGap g (x,b) (i,b) := by
    intro u n
    constructor
    · intro e
      exact ⟨not_le.mp fun q => n (z u (c.ordConnected.out m mi ⟨e.1.le,q⟩)),e.2⟩
    intro e
    exact ⟨not_le.mp fun q => n (z u (c.ordConnected.out mi m ⟨e.1.le,q⟩)),e.2⟩
  exact (initial_choice (gap x m)).imp
    (fun a i mi => (share i mi).initial a) (fun a i mi => (share i mi).neg.initial a)

theorem FreeCut.choose (s : FreeCut J K p a b c) {T : Set ℝ}
    (sub : T ⊆ conflicts (Chord.image J K p) (Icc a b) (Icc b c))
    (con : IsPreconnected T) (on : ∀ i ∈ T, ordinate J K p i = k) :
    initialChoice (level J K p k) T b :=
  level_initial con (fun i m => (s.live i (s.left (sub m).1)).level_iff.mpr (on i m))
    (fun i m => s.gap (sub m) (on i m))

theorem FreeCut.signs (s : FreeCut J K p a b c) :
    byLevel J K p (Icc a b) (Icc b c) := by
  intro T sub con k on
  have no (i) (u : i ∈ T) (j) (v : j ∈ closure (Icc b c)) (d : Bond J K p j i) :
      ¬ Active (level J K p k) i j := by
    rw [← on i u]
    exact s.free i (sub u).1 j (isClosed_Icc.closure_subset v) d
  rcases s.choose sub con on with l|r
  · left
    intro i u j v d y
    exact no i u j v d (Or.inl ⟨extend_initial (l i u) (isClosed_Icc.closure_subset v).1,y⟩)
  right
  intro i u j v d y
  exact no i u j v d (Or.inr ⟨extend_initial (r i u) (isClosed_Icc.closure_subset v).1,y⟩)

theorem FreeCut.can (s : FreeCut J K p a b c) :
    clearable (Chord.image J K p) (Icc a b) (Icc b c) :=
  s.signs.motion (fun _ m => s.live _ (s.left m))
    (fun _ m => s.live _ (s.right (isClosed_Icc.closure_subset m)))

end
end Tame.Level
end

/-! ## Intrexagon.OffsetSheet -/
section

/-!
# Comparing points in the adjusted right half
-/
namespace Tame.Level
open Set Filter Topology Support Placed Flow Turn Stack Chord
noncomputable section

variable {J : Camera} {K : Knot} {p L t R i j ε k : ℝ} {m : Mode}

theorem OrderedSides.offset_pair (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (mi : i ∈ Icc t R) (mj : j ∈ Icc t R)
    (x : (proj J K p i).1 = (proj J K p j).1)
    (y : ordinate J K p i = ordinate J K p j)
    (z : alt J K p j < alt J K p i) :
    offset J K p t R i ≤ offset J K p t R j := by
  by_cases iz : ordinate J K p i = 0
  · have tail (u) (mu : u ∈ Icc t R) (e : ordinate J K p u = 0) : u ∈ zeroTail J K p t := by
      have h := (s.live _ (Icc_subset_Icc_left s.lt.le mu)).level_iff.mpr e
      rw [level_zero] at h
      exact ⟨mu.1,h⟩
    rcases (offset_nonneg J K p t R i).eq_or_lt with h|pos
    · exact h.ge.trans (offset_nonneg _ _ _ _ _ _)
    exact (s.strict_offset v (tail j mj (y.symm.trans iz)) (tail i mi iz) x.symm z pos).le
  rw [s.off_zero (Icc_subset_Icc_left s.lt.le mi) iz]
  exact offset_nonneg _ _ _ _ _ _

/-- Strict order survives every allowed shift. At a tie only the
zero level can move, with displacement of the chosen sign. -/
theorem OrderedSides.shift_bound (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε)
    (mi : i ∈ Icc t R) (mj : j ∈ Icc t R)
    (x : (proj J K p i).1 = (proj J K p j).1)
    (z : alt J K p j < alt J K p i) {w : ℝ}
    (cmp : w * (ordinate J K p j - ordinate J K p i) ≤ 0 ∧
      (ordinate J K p i = ordinate J K p j → ordinate J K p i = k))
    (sg : k = 0 → 0 ≤ w * ε) :
    w * (shiftedY J K p t R ε j - shiftedY J K p t R ε i) ≤ 0 := by
  have li := Icc_subset_Icc_left s.lt.le mi
  have lj := Icc_subset_Icc_left s.lt.le mj
  rcases lt_trichotomy (ordinate J K p i) (ordinate J K p j) with a|e|a
  · exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_left cmp.1 (sub_pos.mpr a))
      (sub_nonneg.mpr (s.move_le sig li lj a).le)
  · rw [shiftedY,shiftedY,e,sub_sub_sub_cancel_left,← mul_sub,← mul_assoc]
    by_cases zero : k = 0
    · exact mul_nonpos_of_nonneg_of_nonpos (sg zero) (sub_nonpos.mpr (s.offset_pair v mi mj x e z))
    have nz := (cmp.2 e).trans_ne zero
    rw [s.off_zero li nz,s.off_zero lj (e.symm.trans_ne nz),sub_zero,mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (nonneg_of_mul_nonpos_left cmp.1 (sub_neg.mpr a))
    (sub_nonpos.mpr (s.move_le sig lj li a).le)

variable {b : ℝ}

theorem OrderedSides.faults_before (s : OrderedSides J K p m L t R)
    (sig : MoveSign (signal J K p) t ε) (tb : t < b) (br : b < R) :
    conflicts (shifted J K p t R ε) (Icc t b) (Icc b R) ⊆
    conflicts (Chord.image J K p) (Icc t b) (Icc b R) := by
  rintro i ⟨mi,j,mj,z,e⟩
  exact ⟨mi,j,mj,z,s.refines sig (Icc_subset_Icc s.lt.le br.le mi)
    (Icc_subset_Icc_left (s.lt.trans tb).le mj) e⟩

theorem OrderedSides.safe_shift {side : Bool} (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε)
    (cut : FreeCut J K p t b R)
    (mi : i ∈ Icc t b) (e : ordinate J K p i = k)
    (init : Initial (orients side (level J K p k)) i b) :
    safeAgainst (shifted J K p t R ε) (Icc t b) (Icc b R) i (weight side) := by
  intro j m z y
  have mj := isClosed_Icc.closure_subset m
  have u := Icc_subset_Icc_left s.lt.le (cut.left mi)
  have w := Icc_subset_Icc_left s.lt.le (cut.right mj)
  have d : Bond J K p j i := ⟨s.live _ w,s.live _ u,(s.refines sig u w y).symm,z⟩
  have miss : ¬ Far (orients side (level J K p k)) j i := by
    intro far
    apply cut.free i mi j mj d
    rw [e]
    have h := extend_initial init mj.1
    cases side with
    | true => exact Or.inl ⟨h,far⟩
    | false => exact Or.inr ⟨h,far⟩
  have sg : k = 0 → 0 ≤ weight side * ε := by
    intro zero
    obtain ⟨_,⟨l,r⟩,_⟩ := init.1
    obtain ⟨x,hx,q⟩ := init.2 b ⟨l.trans r,le_rfl⟩ init.1
    rw [zero,level_zero] at q
    have h := s.clean_sign sig ⟨u.1.trans hx.1.le,hx.2.le.trans cut.bc.le⟩
    cases side with
    | true => exact (nonneg_of_mul_nonneg_left h q).trans_eq (one_mul ε).symm
    | false =>
      change 0 ≤ -1 * ε
      rw [neg_one_mul,neg_nonneg]
      exact not_lt.mp fun bad => (mul_neg_of_pos_of_neg bad (neg_pos.mp q)).not_ge h
  filter_upwards [d.missing_bound miss] with r o g
  exact s.shift_bound v sig (cut.left g.1) (cut.right g.2.1) g.2.2.2 g.2.2.1 o sg

theorem OrderedSides.shifted_clearable (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (sig : MoveSign (signal J K p) t ε)
    (cut : FreeCut J K p t b R) :
    clearable (shifted J K p t R ε) (Icc t b) (Icc b R) := by
  intro T sub c
  have inc := sub.trans (s.faults_before sig cut.ab cut.bc)
  obtain ⟨k,eq⟩ := cut.signs.constant (fun _ a => cut.live _ (cut.left a))
    (fun _ a => cut.live _ (cut.right a)) inc c
  rcases cut.choose inc c eq with a|a
  · exact Or.inl fun i n => s.safe_shift (side := true) v sig cut (inc n).1 (eq i n) (a i n)
  exact Or.inr fun i n => s.safe_shift (side := false) v sig cut (inc n).1 (eq i n) (a i n)

end
end Tame.Level
end

/-! ## Intrexagon.PartialOrderMove -/
section

/-!
# Clearing just the selected open errors

The resulting comparison records both the original location of a
surviving error and the fact that neither mark moved. Endpoints of
the comparison pieces need not be included. Arbitrary closed sets
in the actual chart can be protected.
-/
namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def reversedTests (f : ℝ → Strip) (P Q : Set ℝ) : Set Times :=
  Prod.swap ⁻¹' tests f P Q

-- The comparison always uses the same two ranks. Only the choice
-- of the moving member and the locked rank changes.
structure Partial (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q S : Set ℝ)
    (F : Set Strip) (δ : ℝ) (low : Bool := false) : Prop where
  appr : Made M
  short : Small M δ
  fixed : EqOn M id F
  lock : EqOn (M ∘ f) f (closure (if low then P else Q))
  horiz : ∀ i ∈ I, (M (f i)).2.1 = (f i).2.1
  moved : ∀ i ∈ S, M (f i) ≠ f i
  remains : ∀ i ∈ P, ∀ j ∈ Q, (M (f j)).1 < (M (f i)).1 →
    (M (f i)).2 = (M (f j)).2 →
      if low then M (f j) = f j ∧ j ∉ S else M (f i) = f i ∧ i ∉ S
  thin : ∀ L R, Icc L R ⊆ I → (∀ u, Thin f (Icc L R) u) →
    ∀ u, Thin (M ∘ f) (Icc L R) u

variable {k f : ℝ → Strip} {I P Q S : Set ℝ} {F : Set Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {L R : ℝ}

theorem thin_on {v : Z} (e : ∀ i ∈ Icc L R, (k i).2 = (f i).2)
    (a : Thin k (Icc L R) v) : Thin f (Icc L R) v := by
  intro i mi j mj lt x y
  obtain ⟨w,m,n⟩ := a _ mi _ mj lt ((e i mi).trans x) ((e j mj).trans y)
  exact ⟨w,m,fun s => n ((e _ (Icc_subset_Icc mi.1 mj.2 (Ioo_subset_Icc_self m))).trans s)⟩

def KeepsOrder (k g : ℝ → Strip) (P Q : Set ℝ) :=
  ∀ i j, (i,j) ∈ tests k P Q →
    ((k i).2.2 < (k j).2.2 → (g i).2.2 < (g j).2.2) ∧
    ((k j).2.2 < (k i).2.2 → (g j).2.2 < (g i).2.2)

theorem Pieces.reversed (h : Pieces f I P Q) : Review f I (reversedTests f P Q) :=
  ⟨h.comp,h.cont,h.inj,fun _ m => ⟨h.last m.2.1,h.first m.1⟩,fun _ m => m.2.2.2.symm⟩

theorem Pieces.strong_motion (h : Pieces k I P Q) (low : Bool)
    (s : LowerBy k f I) (cf : IsClosed F) (p : 0 < δ)
    (sub : S ⊆ I) (out : ∀ i ∈ S, i ∉ closure (if low then P else Q) ∧ f i ∉ F)
    (group : groupSigns k (if low then reversedTests k P Q else tests k P Q) S) :
    ∃ M, Partial M f I P Q S F δ low ∧ KeepsOrder k (M ∘ f) P Q := by
  obtain ⟨G,g,e,b,a⟩ := s.chart
  let B := if low then P else Q
  let E := if low then reversedTests k P Q else tests k P Q
  have rev : Review k I E := by
    cases low
    · exact h.review
    exact h.reversed
  let U := (G ⁻¹' F) ∪ k '' closure B
  have inc : B ⊆ I := by
    unfold B
    split
    · exact h.first
    exact h.last
  have inside : closure B ⊆ I := closure_minimal inc h.comp.isClosed
  have c : IsClosed U := (cf.preimage G.continuous).union
    (((h.comp.of_isClosed_subset isClosed_closure inside).image_of_continuousOn
      (h.cont.mono inside)).isClosed)
  have q (j) (mj : j ∈ closure B) : k j ∈ U := Or.inr (mem_image_of_mem k mj)
  have away (i) (mi : i ∈ S) : k i ∉ U := by
    rintro (m|⟨j,n,eq⟩)
    · have v : G (k i) = f i := e (sub mi)
      exact (out i mi).2 (v ▸ (show G (k i) ∈ F from m))
    exact (out i mi).1 ((h.inj (inside n) (sub mi) eq) ▸ n)
  have op (C : Set Event) : IsOpen {x : Strip | (x,0) ∉ closure C} :=
    isClosed_closure.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨A,C,ca,cc,stop,push⟩ := two_stops (embedded_on h.comp h.cont h.inj sub) c away
    (op (events k E 1)) (op (events k E (-1))) (rev.permit sub group)
  let z := stepY G δ A C (events k E 1) (events k E (-1))
  obtain ⟨r,m,thin⟩ := choose_scale z k
  obtain ⟨M,ap,sm,point⟩ := scaled_slide g p A C (events k E 1) (events k E (-1)) m
  let H := scaled z r
  have fix (x) (hx : x ∈ U) : H x = x := by
    simp [H,scaled,slideY,z,stepY_zero (stop hx).1 (stop hx).2]
  have u (i) (mi : i ∈ I) : M (f i) = G (H (k i)) := by
    rw [← show G (k i) = f i from e mi]
    exact point _
  have same (i) (mi : i ∈ S) : M (f i) ≠ f i := by
    intro eq
    have stay : H (k i) = k i := G.injective (((u _ (sub mi)).symm.trans eq).trans (e (sub mi)).symm)
    have v : (k i).2.2 + r * z (k i) = (k i).2.2 := congrArg (fun x => x.2.2) stay
    rcases push i mi with ⟨ok,l,t⟩|⟨ok,l,t⟩
    · have pos : 0 < z (k i) := stepY_rise G.continuous p (by rwa [ca.closure_eq]) t ok _
      exact (lt_add_of_pos_right _ (mul_pos m.1 pos)).ne' v
    have neg : z (k i) < 0 := stepY_fall G.continuous p l (by rwa [cc.closure_eq]) ok _
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg m.1 neg)).ne v
  have strict (i j : ℝ) (d : (i,j) ∈ E) (hy : k j ∈ U) :
      ((k i).2.2 < (k j).2.2 → (H (k i)).2.2 < (H (k j)).2.2) ∧
      ((k j).2.2 < (k i).2.2 → (H (k j)).2.2 < (H (k i)).2.2) := by
    constructor
    · intro lt
      exact scaled_gap (E := events k E 1) (F := events k E (-1)) m lt
        (.inr (rising_event d lt)) (.inl (stop hy).2) G δ
    intro gt
    exact scaled_gap (E := events k E 1) (F := events k E (-1)) m gt
      (.inl (stop hy).1) (.inr (falling_event d gt)) G δ
  have ko : KeepsOrder k (M ∘ f) P Q := by
    intro i j v
    simp only [Function.comp_apply,u _ (h.first v.1),u _ (h.last v.2.1),b]
    cases low
    · exact strict i j v (q j (subset_closure v.2.1))
    exact (strict j i v (q i (subset_closure v.1))).symm
  refine ⟨M,⟨ap,sm,?_,?_,?_,same,?_,?_⟩,ko⟩
  · intro x r
    obtain ⟨x,rfl⟩ := G.surjective x
    change M (G x) = G x
    exact (point x).trans (congrArg G (fix x (Or.inl r)))
  · intro j mj
    rw [Function.comp_apply,u j (inside mj),fix _ (q j mj)]
    exact e (inside mj)
  · intro i mi
    rw [u i mi,b,s.fixed mi]
    rfl
  · intro i mi j mj lo eq
    have d := congrArg Prod.snd eq
    rw [u i (h.first mi),u j (h.last mj),b,b] at eq
    rw [u i (h.first mi),u j (h.last mj),lt_iff_not_ge,a _ _ eq] at lo
    have hx := congrArg Prod.fst eq
    have y : (i,j) ∈ tests k P Q := ⟨mi,mj,lt_of_not_ge lo,hx⟩
    have ord := ko i j y
    have val : (k i).2.2 = (k j).2.2 := le_antisymm
      (le_of_not_gt fun l => (ord.2 l).ne d.symm) (le_of_not_gt fun l => (ord.1 l).ne d)
    have fixed (t) (ht : t ∈ I) (v : (H (k t)).2.2 = (k t).2.2) :
        M (f t) = f t ∧ t ∉ S := by
      have r : H (k t) = k t := Prod.ext rfl (Prod.ext rfl v)
      have fx : M (f t) = f t := by rw [u _ ht,r]; exact e ht
      exact ⟨fx,fun g => same t g fx⟩
    cases low
    · rw [fix _ (q j (subset_closure mj))] at eq
      exact fixed i (h.first mi) ((congrArg Prod.snd eq).trans val.symm)
    rw [fix _ (q i (subset_closure mi))] at eq
    exact fixed j (h.last mj) ((congrArg Prod.snd eq.symm).trans val)
  intro L R incl t v
  have tk := fun u => thin_on (fun i mi => s.fixed (incl mi)) (t u)
  apply thin_on _ (thin L R tk v)
  intro i mi
  rw [Function.comp_apply,Function.comp_apply,u i (incl mi),b]

theorem Pieces.submotion (h : Pieces k I P Q)
    (s : LowerBy k f I) (cf : IsClosed F) (p : 0 < δ)
    (sub : S ⊆ I) (out : ∀ i ∈ S, i ∉ closure Q ∧ f i ∉ F)
    (group : groupSigns k (tests k P Q) S) :
    ∃ M, Partial M f I P Q S F δ := by
  obtain ⟨M,b,_⟩ := h.strong_motion false s cf p sub out group
  exact ⟨M,b⟩

theorem Pieces.before (h : Pieces k I P Q) (s : LowerBy k f I)
    (cf : IsClosed F) (p : 0 < δ)
    (out : ∀ i ∈ conflicts k P Q, i ∉ closure Q ∧ f i ∉ F) (can : clearable k P Q) :
    ∃ M : Strip ≃ₜ Strip, Made M ∧ Small M δ ∧ EqOn M id F ∧
      EqOn (M ∘ f) f Q ∧ WholeBefore (M ∘ f) P Q := by
  obtain ⟨M,a⟩ := h.submotion (S := conflicts k P Q) s cf p (fun _ m => h.first m.1) out
    (h.signs (fun i m => (out i m).1) can)
  refine ⟨M,a.appr,a.short,a.fixed,a.lock.mono subset_closure,?_⟩
  intro i mi j mj eq
  by_contra! lt
  obtain ⟨si,no⟩ := a.remains i mi j mj lt eq
  have sj : M (f j) = f j := a.lock (subset_closure mj)
  simp only [Function.comp_apply,si,sj] at eq lt
  rw [s.fixed (h.first mi),s.fixed (h.last mj)] at eq
  exact no ⟨mi,j,mj,(s.before (h.last mj) (h.first mi) eq.symm).mp lt,eq⟩

end
end Tame.Flow
end

/-! ## Intrexagon.UseFreeCuts -/
section

/-!
# Using a non-extreme free cut inside either separated half
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord Flow Turn Stack
noncomputable section

def MoveLeft (f : ℝ → Strip) (L l t : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧
    (∀ x : Strip, 0 ≤ x.1 → M x = x) ∧ EitherOrder (M ∘ f) (Icc L l) (Icc l t)

def MoveRight (f : ℝ → Strip) (t r R : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧
    (∀ x : Strip, x.1 ≤ 0 → M x = x) ∧ EitherOrder (M ∘ f) (Icc t r) (Icc r R)

variable {J : Camera} {K : Knot} {p L t R ε b : ℝ} {m : Mode} {f : ℝ → Strip}

theorem OrderedSides.use_left (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (d : Parted J K p L t R ε f)
    (cut : FreeCut J K p L b t) : MoveLeft f L b t := by
  intro δ pos
  have tk := s.track v
  have h : Pieces (Chord.image J K p) (Icc L t) (Icc L b) (Icc b t) :=
    ⟨isCompact_Icc,tk.cont.mono tk.left,tk.inj.mono tk.left,cut.left,cut.right⟩
  have out (i) (m : i ∈ conflicts (Chord.image J K p) (Icc L b) (Icc b t)) :
      i ∉ closure (Icc b t) ∧ f i ∉ {x | 0 ≤ x.1} :=
    ⟨fun a => (cut.conflict m).1.not_ge (isClosed_Icc.closure_subset a).1,
      (d.split.below i ⟨m.1.1,m.1.2.trans_lt cut.bc⟩).not_ge⟩
  obtain ⟨M,ap,sm,fx,_,o⟩ := h.before d.left (isClosed_le continuous_const continuous_fst)
    pos out cut.can
  exact ⟨M,ap,sm,fun _ m => fx m,Or.inl o⟩

theorem OrderedSides.use_right (s : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (d : Parted J K p L t R ε f)
    (cut : FreeCut J K p t b R) : MoveRight f t b R := by
  intro δ pos
  let k := shifted J K p t R ε
  have tk := s.shift_track v d.sign
  have h : Pieces k (Icc t R) (Icc t b) (Icc b R) :=
    ⟨isCompact_Icc,tk.cont.mono tk.right,tk.inj.mono tk.right,cut.left,cut.right⟩
  have out (i) (m : i ∈ conflicts k (Icc t b) (Icc b R)) :
      i ∉ closure (Icc b R) ∧ f i ∉ {x | x.1 ≤ 0} := by
    have a := s.faults_before d.sign cut.ab cut.bc m
    refine ⟨fun q => (cut.conflict a).1.not_ge (isClosed_Icc.closure_subset q).1,?_⟩
    obtain ⟨mi,j,mj,z,e⟩ := m
    have lt := (d.right.before (cut.right mj) (cut.left mi) e.symm).mpr z
    exact ((d.split.above j ⟨cut.ab.trans_le mj.1,mj.2⟩).trans lt).not_ge
  obtain ⟨M,ap,sm,fx,_,o⟩ := h.before d.right (isClosed_le continuous_fst continuous_const)
    pos out (s.shifted_clearable v d.sign cut)
  exact ⟨M,ap,sm,fun _ m => fx m,Or.inl o⟩

end
end Tame.Level
end

/-! ## Intrexagon.QuietHalves -/
section

/-!
# Restricting the two halves and choosing free cuts at regular levels
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord Flow Turn Stack
noncomputable section

def RegularLevels (J : Camera) (K : Knot) (p : ℝ) (f : Filter ℝ) : Prop :=
  ∃ᶠ b in f, ordinate J K p b ∉ extrema (ordinate J K p)

variable {J : Camera} {K : Knot} {p t L R a b c : ℝ} {m : Mode}

theorem OrderedSides.shrink (s : OrderedSides J K p m L t R)
    (l : a ∈ Ico L t) (r : b ∈ Ioc t R) : OrderedSides J K p m a t b := by
  have sub := Icc_subset_Icc l.1 r.2
  exact ⟨⟨l.2,r.1,r.2.trans_lt s.rp,s.pl.trans_le (by gcongr; exact l.1),
    fun i h => s.live _ (sub h)⟩,fun i h => s.share _ (sub h),
    fun i hi j hj => s.noB i ⟨l.1.trans hi.1,hi.2⟩ j ⟨hj.1,hj.2.trans r.2⟩,
    fun i h => s.left i ⟨l.1.trans h.1,h.2⟩,
    fun i h => s.right i ⟨h.1,h.2.trans r.2⟩⟩

theorem FreeCut.of_absence (l : a < b) (r : b < c)
    (live : ∀ i ∈ Icc a c, Chord.front J K p i)
    (e : ordinate J K p b ∉ extrema (ordinate J K p))
    (n : ∀ i ∈ Icc a b, ∀ j ∈ Icc b c, ¬ StraddleB J K p .straight i j) :
    FreeCut J K p a b c :=
  ⟨l,r,live,e,fun i mi j mj d act => n i mi j mj (d.act rfl (Or.inr rfl) act)⟩
end
end Tame.Level
end

/-! ## Intrexagon.EndExclusion -/
section

/-!
# Opposing pairs cannot run from the far part of either half to the center

Flat lower mates on the right require care. An active pair ending in
their flat interval would use both signs in the target, including the
one forced by the initial excursion.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

variable {J : Camera} {K : Knot} {p t L R a i j : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem Active.flat_end (act : Active g i j) (flat : Flat g j) (z : g t = 0)
    (h : ∀ u ∈ Ico i j, Shares g t u) : t ∈ bothSet g := by
  rcases act with ⟨s,d⟩|⟨s,d⟩
  · obtain ⟨x,⟨ix,xj⟩,_⟩ := s.1
    have ij := ix.trans xj
    obtain ⟨u,⟨iu,uj⟩,pos⟩ := s.2 j ⟨ij,le_rfl⟩ s.1
    exact ⟨z,(h u ⟨iu.le,uj⟩).1 (fun e => e.self_of_nhds pos),
      (h i ⟨le_rfl,ij⟩).2 (d.resolve_left (flat_iff.mp flat).1)⟩
  obtain ⟨x,⟨ix,xj⟩,_⟩ := s.1
  have ij := ix.trans xj
  obtain ⟨u,⟨iu,uj⟩,pos⟩ := s.2 j ⟨ij,le_rfl⟩ s.1
  exact ⟨z,(h i ⟨le_rfl,ij⟩).1 ((minus_neg _ _).mp (d.resolve_left (flat_iff.mp flat.neg).1)),
    (h u ⟨iu.le,uj⟩).2 ((plus_neg _ _).mp (fun e => e.self_of_nhds pos))⟩

def NoHigher (J : Camera) (K : Knot) (p L t : ℝ) :=
  ∀ i ∈ Ico L t, ¬ Bond J K p t i

theorem OrderedSides.noHigher (s : OrderedSides J K p m L t R) : NoHigher J K p L t :=
  fun i mi h => (s.left i mi h.same.symm).not_gt h.lt

variable {u : ℝ}

theorem NoHigher.exclude (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (ut : u < t) :
    ∀ᶠ j in 𝓝 t, ∀ i ∈ Icc L u, ¬ Bond J K p j i := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro i mi
  have it := mi.2.trans_lt ut
  apply not_frequently.mp
  intro f
  have sw : Tendsto Prod.swap (𝓝 (t,i)) (𝓝 (i,t)) := continuous_swap.tendsto _
  exact h i ⟨mi.1,it⟩ (bond_limit v.faithful (r.live i ⟨mi.1,it.le.trans r.tr.le⟩)
    (on_front v.mark) it (r.small mi.1 r.tr.le) (sw.frequently f))

theorem NoHigher.exterior (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (ut : u < t) :
    ∃ b < t, ∀ j ∈ Ioc b t, ∀ i ∈ Icc L u, ¬ Bond J K p j i := by
  obtain ⟨b,w,⟨bt,tw⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.exclude r v ut)
  exact ⟨b,bt,fun _ m => sub ⟨m.1,m.2.trans_lt tw⟩⟩

theorem OrderedSides.near_right (s : OrderedSides J K p m L t R) (v : Chosen J K p t)
    (mj : j ∈ Ioc t R) : ∀ᶠ w : ℝ × ℝ in 𝓝 (t,j),
      w.1 ∈ Icc t R → w.2 ∈ Icc t R → ¬ StraddleB J K p m w.1 w.2 := by
  suffices h : ¬ ∃ᶠ w : ℝ × ℝ in 𝓝 (t,j),
      w.1 ∈ Icc t R ∧ w.2 ∈ Icc t R ∧ StraddleB J K p m w.1 w.2 from
    (not_frequently.mp h).mono fun _ n i k a => n ⟨i,k,a⟩
  intro h
  have o := bond_limit v.faithful (on_front v.mark)
    (s.live j ⟨s.lt.le.trans mj.1.le,mj.2⟩) mj.1 (s.small s.lt.le mj.2)
    (h.mono fun _ a => a.2.2.bond)
  obtain ⟨_,flat,miss⟩ := (s.right j mj o.same).resolve_left o.lt.not_gt
  have next : ∀ᶠ w : ℝ × ℝ in 𝓝 (t,j), Flat (signal J K p) w.2 :=
    (continuous_snd.tendsto (t,j)).eventually (Filter.Eventually.eventually_nhds flat)
  obtain ⟨w,⟨u,q,d⟩,fl⟩ := (h.and_eventually next).exists
  have z : ordinate J K p w.1 = 0 := by
    rw [← d.bond.on]
    apply d.bond.low.level_iff.mp
    rw [level_zero]
    unfold Flat at fl
    exact fl.self_of_nhds
  have act := d.act z (Or.inl rfl)
  rw [level_zero] at act
  exact miss (act.flat_end fl v.mark.level (fun _ e =>
    s.share _ ⟨s.lt.le.trans (u.1.trans e.1),e.2.le.trans q.2⟩))

theorem OrderedSides.exclude_right (s : OrderedSides J K p m L t R) (v : Chosen J K p t)
    (ta : t < a) :
    ∀ᶠ i in 𝓝 t, i ∈ Icc t R → ∀ j ∈ Icc a R, ¬ StraddleB J K p m i j := by
  have e : ∀ᶠ i in 𝓝 t, ∀ j ∈ Icc a R, i ∈ Icc t R → j ∈ Icc t R →
      ¬ StraddleB J K p m i j :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun j mj =>
      s.near_right v ⟨ta.trans_le mj.1,mj.2⟩
  exact e.mono fun _ h mi j mj => h _ mj mi ⟨ta.le.trans mj.1,mj.2⟩

end
end Tame.Level
end

/-! ## Intrexagon.ReturnPairs -/
section

/-!
# The alternative to free cuts on a half

If free cuts fail to approach the center, the obstructing active
pairs have both marks in the open half, arbitrarily near the center.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def PairsLeft (D : ℝ → ℝ → Prop) (t : ℝ) : Prop :=
  ∀ a < t, ∃ i ∈ Ioo a t, ∃ j ∈ Ioo i t, D i j

def PairsRight (D : ℝ → ℝ → Prop) (t : ℝ) : Prop :=
  ∀ a > t, ∃ j ∈ Ioo t a, ∃ i ∈ Ioo t j, D i j

variable {J : Camera} {K : Knot} {p t L R a b c i j : ℝ} {m : Mode}

theorem Bond.apart (s : Bond J K p j i) (ij : i ≤ j) : i < j :=
  ij.lt_of_ne (by rintro rfl; exact s.lt.false)

theorem OrderedSides.clear_left (s : OrderedSides J K p m L t R) (v : Chosen J K p t)
    (no : ¬ PairsLeft (StraddleB J K p m) t) :
    ∀ᶠ b in 𝓝[<] t, b ∈ Ioo L t ∧
      ∀ i ∈ Icc L b, ∀ j ∈ Icc b t, ¬ StraddleB J K p m i j := by
  unfold PairsLeft at no
  push Not at no
  obtain ⟨a,at',never⟩ := no
  obtain ⟨u,ut,avoid⟩ := s.noHigher.exterior s.toTarget v at'
  filter_upwards [Ioo_mem_nhdsLT s.lt, Ioo_mem_nhdsLT ut] with b mb ub
  refine ⟨mb,?_⟩
  intro i mi j mj d
  have it := mi.2.trans_lt mb.2
  have ai : a < i := not_le.mp fun e =>
    avoid j ⟨ub.1.trans_le mj.1,mj.2⟩ i ⟨mi.1,e⟩ d.bond
  rcases mj.2.eq_or_lt with rfl|jt
  · exact s.noHigher _ ⟨mi.1,it⟩ d.bond
  exact never i ⟨ai,it⟩ j ⟨d.bond.apart (mi.2.trans mj.1),jt⟩ d

theorem OrderedSides.clear_right (s : OrderedSides J K p m L t R) (v : Chosen J K p t)
    (no : ¬ PairsRight (StraddleB J K p m) t) :
    ∀ᶠ b in 𝓝[>] t, b ∈ Ioo t R ∧
      ∀ i ∈ Icc t b, ∀ j ∈ Icc b R, ¬ StraddleB J K p m i j := by
  unfold PairsRight at no
  push Not at no
  obtain ⟨a,ta,never⟩ := no
  obtain ⟨u,w,⟨ut,tw⟩,avoid⟩ := mem_nhds_iff_exists_Ioo_subset.mp (s.exclude_right v ta)
  filter_upwards [Ioo_mem_nhdsGT s.tr, Ioo_mem_nhdsGT tw] with b mb bw
  refine ⟨mb,?_⟩
  intro i mi j mj d
  have tj := mb.1.trans_le mj.1
  have ja : j < a := not_le.mp fun x =>
    avoid (show i ∈ Ioo u w from ⟨ut.trans_le mi.1,mi.2.trans_lt bw.2⟩)
      ⟨mi.1,mi.2.trans mb.2.le⟩ _ ⟨x,mj.2⟩ d
  rcases mi.1.eq_or_lt with rfl|ti
  · exact (s.exclude_right v tj).self_of_nhds ⟨le_rfl,s.tr.le⟩ _ ⟨le_rfl,mj.2⟩ d
  exact never j ⟨tj,ja⟩ i ⟨ti,d.bond.apart (mi.2.trans mj.1)⟩ d

end
end Tame.Level
end

/-! ## Intrexagon.GenericSeparation -/
section

/-!
# Completing the generic separation argument for plane and line viewers
-/
namespace Tame.Level
open Set Filter Topology Placed Support Chord Flow Turn Graph
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode} {C : Set ℝ}

theorem Setting.dust (s : Setting J K t C m) :
    ∀ᶠ q : C in residual C, Dust J K q m ∧ Dust J K.back (-q.val) m := by
  cases m with
  | straight => exact Eventually.of_forall fun _ => by simp [Dust]
  | plane =>
    have esc : EscapesLines (fun q : C => K.curve q) := escapes_viewers s.2
    have flat (q r : C) : J.Y (K.curve q - K.curve r) = 0 := by
      change signal J K r q = 0
      rw [s.1.plane r.property]
      exact (s.1.level q q.property).self_of_nhds
    have eq : K.back.curve ∘ (fun q : C => -q.val) = fun q : C => K.curve q := by
      funext q
      change K.curve (- -q.val) = _
      rw [neg_neg]
    have e : EscapesLines (K.back.curve ∘ (fun q : C => -q.val)) := by rwa [eq]
    have ff (q r : C) : J.Y (K.back.curve (-q.val) - K.back.curve (-r.val)) = 0 := by
      change J.Y (K.curve (- -q.val) - K.curve (- -r.val)) = 0
      rw [neg_neg,neg_neg]
      exact flat q r
    filter_upwards [clean_plane (K := K) (ξ := (Subtype.val : C → ℝ)) s.1.faithful
      continuous_subtype_val esc flat,clean_plane s.1.faithful continuous_subtype_val.neg e ff]
      with q h k
    exact ⟨fun _ => h,fun _ => k⟩

end
end Tame.Level
end

/-! ## Intrexagon.LayerCatalog -/
section

/-!
# Generic catalogues for translated levels

It is enough to use one test for each fixed signal and anchor.
The camera changes only in its transverse form.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def Similar (J : Camera) (K : Knot) (p r : ℝ) :=
  J.L (K.curve p) = J.L (K.curve r) ∧ J.Y (K.curve p) = J.Y (K.curve r)

variable {J : Camera} {K : Knot} {t p r w k : ℝ} {C : Set ℝ}

theorem faithful_layer (h : Faithful J) (k : ℝ) : Faithful (layer J k) := by
  intro i a b c
  apply h i a b
  change J.L i = 0 at a
  simpa [layer,a] using c

theorem Similar.back (s : Similar J K p r) : Similar J K.back (-p) (-r) := by
  simpa [Similar,Knot.back] using s

theorem Similar.signal (s : Similar J K p r) (k : ℝ) :
    level J K p k = level J K r k := by
  funext i
  simp [level_apply,ray,s.1,s.2]

theorem Similar.ordinate (s : Similar J K p r) :
    Level.ordinate J K p = Level.ordinate J K r := by
  funext i
  simp [Level.ordinate,proj,alt,ray,s.1,s.2]

theorem Similar.front (s : Similar J K p r) (i : ℝ) :
    Chord.front J K p i ↔ Chord.front J K r i := by
  simp [Chord.front,ray,s.1]

theorem Family.layer_clean (h : Family J K t C) (r k w : ℝ) :
    ∀ᶠ q : C in residual C, Similar J K q r → NoTies (layer J k) K q w := by
  filter_upwards [clean_generic (J.X.continuous.comp K.continuous)
    (J.L.continuous.comp K.continuous) (catalog_countable (Chord.level J K r k) w) h.misses] with q a e
  rw [← e.signal] at a
  exact a

theorem Family.layer_clean_both (h : Family J K t C) (r k w : ℝ) :
    ∀ᶠ q : C in residual C, Similar J K q r →
      NoTies (layer J k) K q w ∧ NoTies (layer J k) K.back (-q.val) (backwards w) := by
  let e := (Homeomorph.neg ℝ).image C
  have rev := (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
    (h.back.layer_clean (-r) k (backwards w))
  filter_upwards [h.layer_clean r k w,rev] with q a b s
  exact ⟨a s,b s.back⟩

theorem Family.rational (h : Family J K t C) (par : Parallel J K C) {q : ℝ} (mq : q ∈ C) :
    ∃ r : ℚ, Similar J K q r := by
  have z : Flat (signal J K q) q := by rw [h.plane mq]; exact h.level q mq
  obtain ⟨a,b,⟨aq,qb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((par q mq).and z)
  obtain ⟨r,ar,rb⟩ := exists_rat_btwn (aq.trans qb)
  obtain ⟨d,f⟩ := sub (show (r:ℝ) ∈ Ioo a b from ⟨ar,rb⟩)
  exact ⟨r,by symm; simpa [ray,map_sub,sub_eq_zero] using d,
    by symm; simpa [signal,ray,map_sub,sub_eq_zero] using f⟩

theorem Chosen.translate (v : Chosen J K p t) (s : ∀ᶠ q in 𝓝 p, J.L (ray K p q) = 0)
    (wp : w < p) (pw : p < w+1) (front : Chord.front J K p w)
    (e : ordinate J K p w = k) (tests : NoTies (layer J k) K p w ∧
      NoTies (layer J k) K.back (-p) (backwards w)) : Chosen (layer J k) K p w :=
  ⟨faithful_layer v.faithful k,wp,pw,front,front.level_iff.mpr e,
    ((lateral v s).layer k).flat,v.near,tests.1,tests.2⟩

end
end Tame.Level
end

/-! ## Intrexagon.LayerChoice -/
section

/-!
# Simultaneous generic choices on every distinguished level

A rational viewer with the same denominator and transverse readings
records all the possible extremal levels. A countable dense subset of each
level supplies anchors in every open period.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def LevelChoices (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  ∀ k, Signed m k → k ∈ extrema (ordinate J K p) → ∀ i ∈ Ioo (p-1) p,
    front J K p i → ordinate J K p i = k → ∃ w, Chosen (layer J k) K p w

variable {J : Camera} {K : Knot} {t r w k : ℝ} {C : Set ℝ} {m : Mode}

theorem Family.anchor (h : Family J K t C) (par : Parallel J K C) (r k : ℝ) :
    ∀ᶠ q : C in residual C, Similar J K q r → Chosen J K q t →
      ∀ i ∈ Ioo (q.val-1) q.val, front J K q i → ordinate J K q i = k →
      ∃ w, Chosen (layer J k) K q w := by
  let S := {i | front J K r i ∧ ordinate J K r i = k}
  obtain ⟨D,count,sub,dense⟩ := TopologicalSpace.exists_countable_dense_subset S
  filter_upwards [(eventually_countable_ball count).mpr fun w _ => h.layer_clean_both r k w]
    with q ok s v i m f y
  have mi : i ∈ S := ⟨(s.front _).mp f,by rwa [← s.ordinate]⟩
  obtain ⟨w,⟨u,d⟩,hw⟩ := mem_closure_iff.mp (dense mi) _ isOpen_Ioo m
  obtain ⟨fw,yw⟩ := sub hw
  refine ⟨w,v.translate (par _ q.property) d (sub_lt_iff_lt_add.mp u)
    ((s.front _).mpr fw) ?_ (ok w hw s)⟩
  rwa [s.ordinate]

theorem Family.all_layers (h : Family J K t C) (par : Parallel J K C) :
    ∀ᶠ q : C in residual C, Chosen J K q t → LevelChoices J K q .straight := by
  filter_upwards [eventually_countable_forall.mpr fun r : ℚ =>
    (eventually_countable_ball (extrema_countable (ordinate J K r))).mpr fun k _ =>
      h.anchor par r k] with q u v k _ e
  obtain ⟨r,s⟩ := h.rational par q.property
  rw [s.ordinate] at e
  exact u r k e s v

theorem Parallel.back (h : Parallel J K C) : Parallel J K.back (revSet C) := by
  rintro _ ⟨q,m,rfl⟩
  have e : Tendsto Neg.neg (𝓝 (-q)) (𝓝 q) := by simpa using continuous_neg.tendsto (-q)
  change ∀ᶠ i in 𝓝 (-q), J.L (ray K.back (-q) i) = 0
  filter_upwards [e.eventually (h q m)] with i hi
  simpa [ray,Knot.back] using hi

theorem Setting.all_layers (s : Setting J K t C m) :
    ∀ᶠ q : C in residual C, Chosen J K q t →
      LevelChoices J K q m ∧ LevelChoices J K.back (-q.val) m := by
  cases m with
  | plane =>
    refine Eventually.of_forall fun q v => ⟨?_,?_⟩
    · rintro k (rfl|e) _ _ _ _ _
      · exact ⟨t,by rwa [layer_zero]⟩
      contradiction
    rintro k (rfl|e) _ _ _ _ _
    · exact ⟨backwards t,by rw [layer_zero]; exact v.back⟩
    contradiction
  | straight =>
    let e := (Homeomorph.neg ℝ).image C
    have rev := (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
      (s.1.back.all_layers s.2.1.back)
    filter_upwards [s.1.all_layers s.2.1,rev] with q a b v
    exact ⟨a v,b v.back⟩

end
end Tame.Level
end

/-! ## Intrexagon.BlockOrder -/
section

/-!
# Ordering intervals by the blocks of their endpoints

A block is a constant interval on a signed level, or a singleton.
All tests use just the closed interval between two times.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def BlockLE (f : ℝ → ℝ) (m : Mode) (a b : ℝ) : Prop :=
  a ≤ b ∨ (Signed m (f a) ∧ ∀ i ∈ Icc b a, f i = f a)

variable {a b c i j x y : ℝ} {m : Mode} {f : ℝ → ℝ}

theorem BlockLE.const (h : BlockLE f m a b) (ba : b < a) :
    Signed m (f a) ∧ ∀ i ∈ Icc b a, f i = f a :=
  h.resolve_left ba.not_ge

theorem BlockLE.link (h : BlockLE f m a b) (ba : b ≤ a) : f b = f a := by
  rcases h with u|w
  · rw [u.antisymm ba]
  exact w.2 b ⟨le_rfl,ba⟩

theorem BlockLE.trans (u : BlockLE f m a b) (v : BlockLE f m b c) : BlockLE f m a c := by
  rcases le_or_gt a c with ac|ca
  · exact Or.inl ac
  right
  rcases le_or_gt a b with ab|ba
  · obtain ⟨s,h⟩ := v.const (ca.trans_le ab)
    have eq := h a ⟨ca.le,ab⟩
    rw [eq]
    exact ⟨s,fun _ n => h _ (Icc_subset_Icc_right ab n)⟩
  obtain ⟨s,h⟩ := u.const ba
  refine ⟨s,?_⟩
  intro x q
  rcases le_or_gt b x with bx|xb
  · exact h x ⟨bx,q.2⟩
  exact ((v.const (q.1.trans_lt xb)).2 x ⟨q.1,xb.le⟩).trans (u.link ba.le)

theorem BlockLE.barrier (e : f a = f b) (ab : a < b) (ct : ContinuousOn f (Icc a b))
    (gap : Signed m (f a) → ∃ u ∈ Ioo a b, f u ≠ f a) :
    ∃ x y, x < y ∧ (∀ i, BlockLE f m i a → i ≤ x) ∧
      (∀ j, BlockLE f m b j → y ≤ j) := by
  by_cases h : Signed m (f a)
  · obtain ⟨u,⟨au,ub⟩,ne⟩ := gap h
    have near := (ct u ⟨au.le,ub.le⟩).continuousAt (Icc_mem_nhds au ub)
    have ev := near.eventually_ne ne
    obtain ⟨x,⟨ax,xu⟩,nx⟩ := ((show ∀ᶠ x in 𝓝[<] u, x ∈ Ioo a u from Ioo_mem_nhdsLT au).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨x,u,xu,?_,?_⟩
    · intro i v
      by_contra! xi
      have bad := (v.const (ax.trans xi)).2 x ⟨ax.le,xi.le⟩
      exact nx (bad.trans (v.link (ax.trans xi).le).symm)
    exact fun j v => not_lt.mp fun z =>
      ne (((v.const (z.trans ub)).2 u ⟨z.le,ub.le⟩).trans e.symm)
  refine ⟨a,b,ab,?_,?_⟩
  · exact fun i v => not_lt.mp fun z => h ((v.link z.le) ▸ (v.const z).1)
  intro j v
  exact not_lt.mp fun z => h (by rw [e]; exact (v.const z).1)
end
end Tame.Level
end

/-! ## Intrexagon.ExpansionStep -/
section

/-!
# Oppositely ordered replacements, including an end within the last block

A backward guard can be replaced by a containing forward guard. We
also allow the right mark to retreat inside its block when the left
block strictly recedes and the first mark admits the opposite of
an initial sign. This formulation will not need a separate case
for stabilized blocks.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def Earlier (J : Camera) (K : Knot) (p : ℝ) (m : Mode) :=
  BlockLE (ordinate J K p) m

def TurnsIn (J : Camera) (K : Knot) (p : ℝ) (s : Bool) (b d : ℝ) : Prop :=
  let g := orients s (level J K p (ordinate J K p b))
  Initial g b d ∧ Minus g b

structure Retreat (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d a c : ℝ) : Prop where
  cd : c < d
  same : Earlier J K p m d c
  strict : ¬ Earlier J K p m b a
  side : ∃ s, TurnsIn J K p s b d

structure Outward (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (b d a c : ℝ) : Prop where
  first : a ≤ b
  last : d ≤ c ∨ Retreat J K p m b d a c

structure BPair (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (i j : ℝ) : Prop where
  lt : i < j
  active : StraddleB J K p m i j

def FPair (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (i j : ℝ) :=
  BPair J K.back (-p) m (backwards j) (backwards i)

variable {J : Camera} {K : Knot} {p a b c d i j : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem Earlier.trans (h : Earlier J K p m a b) (u : Earlier J K p m b c) :
    Earlier J K p m a c := BlockLE.trans h u

theorem Earlier.back (h : Earlier J K p m a b) :
    Earlier J K.back (-p) m (backwards b) (backwards a) := by
  rcases le_or_gt a b with ab|ba
  · exact Or.inl (sub_le_sub_left ab _)
  have eq : ordinate J K.back (-p) (backwards b) = ordinate J K p a := by
    simpa only [ordinate,proj,alt,back_ray] using (BlockLE.link h ba.le)
  right
  rw [eq]
  obtain ⟨s,l⟩ := BlockLE.const h ba
  refine ⟨s,?_⟩
  intro x mx
  rw [ordinate,reverse_proj]
  exact l _ (reverse_icc mx)

theorem Earlier.unback (h : Earlier J K.back (-p) m (backwards b) (backwards a)) :
    Earlier J K p m a b := by
  simpa only [back_twice,neg_neg,back_back] using h.back

theorem Outward.more (h : Outward J K p m b d a c) : Earlier J K p m d c :=
  h.last.elim (fun u => Or.inl u) Retreat.same

theorem Outward.other (h : Outward J K.back (-p) m (backwards c) (backwards a)
    (backwards j) (backwards i)) : Earlier J K p m i a ∧ c ≤ j :=
  ⟨h.more.unback,back_order.le_iff_ge.mp h.first⟩

theorem orients_zero (s : Bool) (g : ℝ → ℝ) (u : ℝ) : orients s g u = 0 ↔ g u = 0 := by
  cases s <;> simp [orients]

theorem Active.gap (h : Active g b d) : NonflatGap g b d := by
  rcases h with h|h
  · exact h.1.1
  simpa [NonflatGap] using (show NonflatGap (-g) b d from h.1.1)

theorem BPair.separate (h : BPair J K p m b d)
    (live : ∀ i ∈ Icc b d, front J K p i) :
    ∃ x y, x < y ∧ (∀ i, Earlier J K p m i b → i ≤ x) ∧
      (∀ j, Earlier J K p m d j → y ≤ j) := by
  have ct : ContinuousOn (ordinate J K p) (Icc b d) :=
    fun i m => ((live i m).near tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)).2.2.snd_nhds
  apply BlockLE.barrier h.active.bond.on.symm h.lt ct
  intro s
  obtain ⟨u,m,nz⟩ := (h.active.act rfl s).gap
  exact ⟨u,m,fun e => nz ((live u (Ioo_subset_Icc_self m)).level_iff.mpr e)⟩

theorem FPair.lt (h : FPair J K p m a c) : a < c := by simpa [backwards] using BPair.lt h

theorem FPair.active (h : FPair J K p m a c) : StraddleF J K p m a c :=
  BPair.active h

theorem BPair.reverse (h : BPair J K p m a c) :
    FPair J K.back (-p) m (backwards c) (backwards a) := by
  simpa only [FPair,back_twice,neg_neg,back_back] using h

end
end Tame.Level
end

/-! ## Intrexagon.RetreatTest -/
section

/-!
# A two-sign obstruction to nested retreats

On the common level, one sign of a later forward pair violates
the initial-sign test. The other violates the test with a mark
strictly before the backward pair.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p a b c d i j k t : ℝ} {m : Mode} {s : Bool}

theorem back_far (f : Far (signal J K.back (-p)) (backwards a) (backwards c)) :
    Far (signal J K p) a c := by
  have x := f.imp back_plus back_minus
  simpa only [Far,back_twice,neg_neg,back_back] using x

theorem back_opposite (f : Far (-signal J K.back (-p)) (backwards a) (backwards c)) :
    Far (-signal J K p) a c := by
  rw [← opposite_signal] at f ⊢
  exact back_far f

theorem FPair.available (h : FPair J K p m a c) (e : ordinate J K p c = k)
    (sg : Signed m k) : Far (level J K p k) a c ∨ Far (-level J K p k) a c := by
  have y : ordinate J K.back (-p) (backwards c) = k := by
    simpa only [ordinate,proj,alt,back_ray] using e
  rcases (BPair.active h).act y sg with ⟨_,f⟩|⟨_,f⟩
  · exact Or.inl (back_far f)
  exact Or.inr (back_opposite f)

theorem Bond.link (h : Bond J K p d b) (f : Bond J K p a c)
    (o : Ordered a b c d p) (b0 : ordinate J K p b = k) (c0 : ordinate J K p c = k) :
    Linked (layer J k) K a b c d p := by
  have x := f.low.mark (f.on.trans c0)
  have y := h.low.mark (h.on.trans b0)
  rw [f.same] at x
  rw [h.same] at y
  exact ⟨o,_,_,_,_,_,_,x,h.high.mark b0,f.high.mark c0,y,f.lt,h.lt⟩

theorem Chosen.retreat_pos (v : Chosen J K p t) (o : Linked J K a b c d p)
    (init : Initial (signal J K p) b d) (dep : Minus (signal J K p) b)
    (past : ∃ u ∈ Ioo a b, 0 < signal J K p u)
    (avail : Far (signal J K p) a c ∨ Far (-signal J K p) a c) :
    Minor.HasCertificate K := by
  rcases avail with f|f
  · exact v.rules.guard o init (Or.inr dep) f
  obtain ⟨u,m,h⟩ := past
  apply v.rules _ _ _ _ o
  exact Or.inl ⟨u,h,Or.inr (Or.inl ⟨m.1,m.2,Or.inr ⟨dep,by simpa only
    [Far,plus_neg,minus_neg] using f⟩⟩)⟩

theorem Chosen.retreat_any (v : Chosen J K p t) (o : Linked J K a b c d p)
    (init : Initial (orients s (signal J K p)) b d)
    (dep : Minus (orients s (signal J K p)) b)
    (past : ∃ u ∈ Ioo a b, 0 < orients s (signal J K p) u)
    (avail : Far (signal J K p) a c ∨ Far (-signal J K p) a c) :
    Minor.HasCertificate K := by
  cases s with
  | true => exact v.retreat_pos o init dep past avail
  | false =>
    apply v.flip.retreat_pos o.opposite
    · rwa [opposite_signal]
    · rwa [opposite_signal]
    · rwa [opposite_signal]
    simpa only [opposite_signal,neg_neg] using avail.symm

theorem Earlier.distinguished (h : Earlier J K p m d c) (cd : c < d) :
    Signed m (ordinate J K p d) ∧ ordinate J K p d ∈ extrema (ordinate J K p) := by
  obtain ⟨s,w⟩ := BlockLE.const h cd
  obtain ⟨x,cx,xd⟩ := exists_between cd
  exact ⟨s,Or.inl ⟨x,w _ ⟨cx.le,xd.le⟩,(show ∀ᶠ u in 𝓝 x, u ∈ Ioo c d from
    Ioo_mem_nhds cx xd).mono fun _ m => (w _ (Ioo_subset_Icc_self m)).le⟩⟩

theorem TurnsIn.prohibit (h : TurnsIn J K p s b d) (choice : LevelChoices J K p m)
    (o : Ordered a b c d p) (B : BPair J K p m b d) (F : FPair J K p m a c)
    (same : Earlier J K p m d c)
    (past : ∃ u ∈ Ioo a b, 0 < orients s (level J K p (ordinate J K p b)) u) :
    Minor.HasCertificate K := by
  obtain ⟨sg,ext⟩ := same.distinguished o.kl
  have cd := BlockLE.link same o.kl.le
  rw [B.active.bond.on] at sg ext cd
  obtain ⟨w,v⟩ := choice _ sg ext b
    ⟨(sub_lt_iff_lt_add.mpr o.pi).trans o.ij,o.jk.trans (o.kl.trans o.lp)⟩ B.active.bond.high rfl
  exact v.retreat_any (B.active.bond.link F.active.bond o rfl cd) h.1 h.2 past (F.available cd sg)

theorem gap_blocks (nb : ¬ Earlier J K p m j i)
    (sg : Signed m (ordinate J K p i)) (eq : ordinate J K p j = ordinate J K p i)
    (live : ∀ u ∈ Icc i j, front J K p u) :
    NonflatGap (level J K p (ordinate J K p i)) i j := by
  by_contra no
  apply nb
  right
  rw [eq]
  refine ⟨sg,?_⟩
  intro u m
  rcases m.1.eq_or_lt with rfl|iu
  · rfl
  rcases m.2.eq_or_lt with rfl|uj
  · exact eq
  exact (live _ m).level_iff.mp (by_contra fun nz => no ⟨u,⟨iu,uj⟩,nz⟩)

end
end Tame.Level
end

/-! ## Intrexagon.ExpansionRun -/
section

/-!
# An alternating chain and its fixed internal interval
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

structure Run (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L R : ℝ) where
  b : ℕ → ℝ
  d : ℕ → ℝ
  a : ℕ → ℝ
  c : ℕ → ℝ
  B : ∀ n, BPair J K p m (b n) (d n)
  F : ∀ n, FPair J K p m (a n) (c n)
  lb : ∀ n, L ≤ b n
  dr : ∀ n, d n ≤ R
  la : ∀ n, L ≤ a n
  cr : ∀ n, c n ≤ R
  up : ∀ n, Outward J K p m (b n) (d n) (a n) (c n)
  down : ∀ n, Outward J K.back (-p) m (backwards (c n)) (backwards (a n))
    (backwards (d (n+1))) (backwards (b (n+1)))

variable {J : Camera} {K : Knot} {p L t R i j : ℝ} {m : Mode}

theorem Earlier.eq (a : Earlier J K p m i j) (b : Earlier J K p m j i) :
    ordinate J K p i = ordinate J K p j := by
  rcases le_total i j with e|e
  · exact BlockLE.link b e
  exact (BlockLE.link a e).symm

namespace Run
variable (h : Run J K p m L R) {n k l : ℕ}

def back : Run J K.back (-p) m (backwards R) (backwards L) where
  b n := backwards (h.c n)
  d n := backwards (h.a n)
  a n := backwards (h.d (n+1))
  c n := backwards (h.b (n+1))
  B n := h.F n
  F n := (h.B (n+1)).reverse
  lb n := sub_le_sub_left (h.cr n) _
  dr n := sub_le_sub_left (h.la n) _
  la n := sub_le_sub_left (h.dr (n+1)) _
  cr n := sub_le_sub_left (h.lb (n+1)) _
  up := h.down
  down n := by
    simpa only [back_twice,neg_neg,back_back] using h.up (n+1)

theorem left (nk : n ≤ k) : Earlier J K p m (h.b k) (h.b n) := by
  induction k, nk using Nat.le_induction with
  | base => exact Or.inl le_rfl
  | succ k _ ih => exact ((h.down k).other.1.trans (Or.inl (h.up k).first)).trans ih

theorem right (nk : n ≤ k) : Earlier J K p m (h.d n) (h.d k) := by
  induction k, nk using Nat.le_induction with
  | base => exact Or.inl le_rfl
  | succ k _ ih => exact (ih.trans (h.up k).more).trans (Or.inl (h.down k).other.2)

theorem first (nk : n < k) : Earlier J K p m (h.b k) (h.a n) :=
  (h.left (show n+1 ≤ k from nk)).trans (h.down n).other.1

theorem last (nk : n ≤ k) : Earlier J K p m (h.d n) (h.c k) :=
  (h.right nk).trans (h.up k).more

theorem internal (r : Target J K p L t R) :
    ∃ x y, x < y ∧ (∀ n, h.b n ≤ x) ∧ (∀ n, h.a n ≤ x) ∧
      (∀ n, y ≤ h.d n) ∧ (∀ n, y ≤ h.c n) := by
  obtain ⟨x,y,xy,u,v⟩ := (h.B 0).separate
    (fun _ e => r.live _ (Icc_subset_Icc (h.lb 0) (h.dr 0) e))
  exact ⟨x,y,xy,fun n => u _ (h.left (Nat.zero_le n)),
    fun n => (h.up n).first.trans (u _ (h.left (Nat.zero_le n))),
    fun n => v _ (h.right (Nat.zero_le n)),fun n => v _ (h.last (Nat.zero_le n))⟩

def inward (s : Bool) (n : ℕ) :=
  h.c n < h.d n ∧ TurnsIn J K p s (h.b n) (h.d n)

theorem retreat (x : h.c n < h.d n) : Retreat J K p m (h.b n) (h.d n) (h.a n) (h.c n) :=
  (h.up n).last.resolve_left x.not_ge

theorem strict (x : h.c n < h.d n) (nk : n < k) : ¬ Earlier J K p m (h.b n) (h.b k) :=
  fun e => (h.retreat x).strict (e.trans (h.first nk))

theorem recede (x : h.c n < h.d n) (nk : n < k) : h.b k < h.b n :=
  not_le.mp (fun e => h.strict x nk (Or.inl e))

theorem squeeze (nk : n ≤ k) (kl : k ≤ l) (z : h.c l ≤ h.d n) :
    ordinate J K p (h.b k) = ordinate J K p (h.b n) := by
  rw [← (h.B k).active.bond.on,← (h.B n).active.bond.on]
  exact ((h.last kl).trans (Or.inl z)).eq (h.right nk)

end Run
end
end Tame.Level
end

/-! ## Intrexagon.RetreatSpacing -/
section

/-!
# Three retreats of one sign

There is no need to assume that either extreme block has stabilized.
If the last right end has not passed the first, every intermediate
backward pair has the first level. Its initial excursion can be used
in the two-sign test.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

namespace Run
variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode} {n k l : ℕ} {s : Bool}
  (h : Run J K p m L R)

theorem spacing (r : Target J K p L t R) (choice : LevelChoices J K p m)
    (no : ¬ Minor.HasCertificate K) (nk : n < k) (kl : k < l)
    (x : h.inward s n) (y : h.inward s k) : h.d n ≤ h.c l := by
  by_contra! z
  have same := h.last (nk.trans kl).le
  have sg := (same.distinguished z).1
  rw [(h.B n).active.bond.on] at sg
  have eq := h.squeeze nk.le kl.le z.le
  have sgk : Signed m (ordinate J K p (h.b k)) := eq ▸ sg
  have bk := h.recede x.1 nk
  have ak := (h.up l).first.trans_lt (h.recede y.1 kl)
  obtain ⟨u,v,uv,bx,_,dv,cv⟩ := h.internal r
  have br := (h.B n).lt.le.trans (h.dr n)
  have gap := gap_blocks (h.strict x.1 nk) sgk eq.symm
    (fun _ q => r.live _ (Icc_subset_Icc (h.lb k) br q))
  let g := level J K p (ordinate J K p (h.b k))
  have gap' : NonflatGap (orients s g) (h.b k) (h.b n) := by
    obtain ⟨i,m,w⟩ := gap
    exact ⟨i,m,fun e => w ((orients_zero _ _ _).mp e)⟩
  obtain ⟨i,⟨ki,bi⟩,pos⟩ := y.2.1.2 (h.b n)
    ⟨bk,((bx n).trans (uv.le.trans (dv k)))⟩ gap'
  have o : Ordered (h.a l) (h.b n) (h.c l) (h.d n) p :=
    ⟨ak.trans bk,(bx n).trans_lt (uv.trans_le (cv l)),z,(h.dr n).trans_lt r.rp,
      r.pl.trans_le (add_le_add_left (h.la l) _)⟩
  apply no
  apply x.2.prohibit choice o (h.B n) (h.F l) same
  exact ⟨i,⟨ak.trans ki,bi⟩,by rwa [← eq]⟩

theorem subsequence (bad : ¬ ∀ᶠ n in atTop, h.d n ≤ h.c n) :
    ∃ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, h.inward s (φ n) := by
  have many : ∃ᶠ n in atTop, h.inward true n ∨ h.inward false n := by
    have f : ∃ᶠ n in atTop, h.c n < h.d n := fun e => bad (e.mono fun _ u => not_lt.mp u)
    apply f.mono
    intro n ne
    obtain ⟨s,x⟩ := (h.retreat ne).side
    cases s with
    | false => exact Or.inr ⟨ne,x⟩
    | true => exact Or.inl ⟨ne,x⟩
  rcases frequently_or_distrib.mp many with a|a
  · exact ⟨true,extraction_of_frequently_atTop a⟩
  exact ⟨false,extraction_of_frequently_atTop a⟩

end Run
end
end Tame.Level
end

/-! ## Intrexagon.ExpansionLimits -/
section

/-!
# Opposite height orders cannot have the same separated limiting times
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode}

theorem bounded_squeeze {x y : ℕ → ℝ} {R : ℝ} (b : ∀ n, x n ≤ R)
    (l : ∀ n, x n ≤ y n) (r : ∀ n, y n ≤ x (n+1)) :
    ∃ a, Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 a) := by
  have h := monotone_nat_of_le_succ (fun n => (l n).trans (r n))
  have lim := tendsto_atTop_ciSup h ⟨R,by rintro _ ⟨i,rfl⟩; exact b i⟩
  exact ⟨_,lim,tendsto_of_tendsto_of_tendsto_of_le_of_le lim
    ((tendsto_add_atTop_iff_nat 1).mpr lim) l r⟩

theorem bounded_squeeze_rev {x y : ℕ → ℝ} {L : ℝ} (b : ∀ n, L ≤ x n)
    (l : ∀ n, y n ≤ x n) (r : ∀ n, x (n+1) ≤ y n) :
    ∃ a, Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 a) := by
  have h := antitone_nat_of_succ_le (fun n => (r n).trans (l n))
  have lim := tendsto_atTop_ciInf h ⟨L,by rintro _ ⟨i,rfl⟩; exact b i⟩
  exact ⟨_,lim,tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((tendsto_add_atTop_iff_nat 1).mpr lim) lim r l⟩

namespace Run
variable (h : Run J K p m L R) (r : Target J K p L t R) (faith : Faithful J)

include r faith in
theorem clash (φ : ℕ → ℕ) {i j : ℝ}
    (bi : Tendsto (h.b ∘ φ) atTop (𝓝 i)) (ai : Tendsto (h.a ∘ φ) atTop (𝓝 i))
    (dj : Tendsto (h.d ∘ φ) atTop (𝓝 j)) (cj : Tendsto (h.c ∘ φ) atTop (𝓝 j)) :
    False := by
  obtain ⟨x,y,xy,bx,_,yd,_⟩ := h.internal r
  have li := ge_of_tendsto' bi (fun n => h.lb (φ n))
  have jr := le_of_tendsto' dj (fun n => h.dr (φ n))
  have ij := (le_of_tendsto' bi (fun n => bx (φ n))).trans_lt
    (xy.trans_le (ge_of_tendsto' dj (fun n => yd (φ n))))
  have fi := r.live i ⟨li,ij.le.trans jr⟩
  have fj := r.live j ⟨li.trans ij.le,jr⟩
  have bond := bond_limit faith fi fj ij (r.small li jr)
    ((bi.prodMk_nhds dj).frequently ((Eventually.of_forall fun n =>
      (h.B (φ n)).active.bond).frequently))
  have ac := le_of_tendsto_of_tendsto (fi.near tendsto_const_nhds ai).2.1
    (fj.near tendsto_const_nhds cj).2.1
    (Eventually.of_forall fun n => (h.F (φ n)).active.bond.lt.le)
  exact bond.lt.not_ge ac

include r faith in
theorem nested (φ : ℕ → ℕ)
    (first : ∀ n, h.b (φ (n+1)) ≤ h.a (φ n))
    (last : ∀ n, h.d (φ n) ≤ h.c (φ n))
    (more : ∀ n, h.c (φ n) ≤ h.d (φ (n+1))) : False := by
  obtain ⟨i,b,a⟩ := bounded_squeeze_rev (fun n => h.lb (φ n)) (fun n => (h.up (φ n)).first) first
  obtain ⟨j,d,c⟩ := bounded_squeeze (fun n => h.dr (φ n)) last more
  exact h.clash r faith φ b a d c

include r faith in
theorem turns (φ : ℕ → ℕ)
    (first : ∀ n, h.b (φ (n+1)) ≤ h.a (φ n))
    (last : ∀ n, h.c (φ n) ≤ h.d (φ n))
    (more : ∀ n, h.d (φ n) ≤ h.c (φ (n+1))) : False := by
  obtain ⟨i,b,a⟩ := bounded_squeeze_rev (fun n => h.lb (φ n)) (fun n => (h.up (φ n)).first) first
  obtain ⟨j,c,d⟩ := bounded_squeeze (fun n => h.cr (φ n)) last more
  exact h.clash r faith φ b a d c

include r faith in
theorem eventual (choice : LevelChoices J K p m) (no : ¬ Minor.HasCertificate K) :
    ∀ᶠ n in atTop, h.d n ≤ h.c n := by
  by_contra bad
  obtain ⟨s,φ,inc,a⟩ := h.subsequence bad
  apply h.turns r faith (fun n => φ (2*n))
  · intro n
    have x := inc (show 2*n < 2*n+1 by omega)
    have y := inc (show 2*n+1 < 2*(n+1) by omega)
    apply not_lt.mp
    intro gap
    exact h.strict (a (2*n+1)).1 y ((h.first x).trans (Or.inl gap.le))
  · exact fun n => (a _).1.le
  intro n
  exact h.spacing r choice no (inc (show 2*n < 2*n+1 by omega))
    (inc (show 2*n+1 < 2*(n+1) by omega)) (a _) (a _)

include h r faith in
theorem impossible (choice : LevelChoices J K p m) (rev : LevelChoices J K.back (-p) m)
    (no : ¬ Minor.HasCertificate K) : False := by
  have q := h.back.eventual r.back faith rev (fun u => no u.back)
  obtain ⟨N,w⟩ := eventually_atTop.mp ((h.eventual r faith choice no).and q)
  apply h.nested r faith (fun n => N+n)
  · intro n
    have e : backwards (h.a (N+n)) ≤ backwards (h.b (N+n+1)) :=
      (w _ (Nat.le_add_right N n)).2
    rw [← Nat.add_assoc]
    exact back_order.le_iff_ge.mp e
  · exact fun n => (w _ (Nat.le_add_right N n)).1
  intro n
  rw [← Nat.add_assoc]
  exact (h.down _).other.2

end Run
end
end Tame.Level
end

/-! ## Intrexagon.TerminalPair -/
section

/-!
# A terminal pair in any prescribed subset of the target

In particular the expansion is valid on an open half, without
silently replacing its missing end by the center.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

structure TerminalB (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ)
    (b d : ℝ) : Prop extends BPair J K p m b d where
  stop : ∀ a ∈ D, ∀ c ∈ D, FPair J K p m a c → ¬ Outward J K p m b d a c

structure TerminalF (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ)
    (a c : ℝ) : Prop where
  pair : FPair J K p m a c
  stop : ∀ b ∈ D, ∀ d ∈ D, BPair J K p m b d →
    ¬ Outward J K.back (-p) m (backwards c) (backwards a) (backwards d) (backwards b)

def Encompass (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (x y i j : ℝ) :=
  Earlier J K p m i x ∧ Earlier J K p m y j

def FinishPair (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ) (x y : ℝ) :=
  ∃ i ∈ D, ∃ j ∈ D, Encompass J K p m x y i j ∧
    (TerminalB J K p m D i j ∨ TerminalF J K p m D i j)

def Stage (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (D : Set ℝ) (x y : ℝ)
    (P : ℝ → ℝ → Prop) :=
  {w : ℝ × ℝ // w.1 ∈ D ∧ w.2 ∈ D ∧ Encompass J K p m x y w.1 w.2 ∧ P w.1 w.2}

variable {J : Camera} {K : Knot} {p L t R x y i j : ℝ} {m : Mode} {D : Set ℝ}

theorem TerminalF.back (h : TerminalF J K p m D i j) :
    TerminalB J K.back (-p) m (backwards '' D) (backwards j) (backwards i) := by
  refine ⟨h.pair,?_⟩
  rintro _ ⟨d,md,rfl⟩ _ ⟨b,mb,rfl⟩ u
  exact h.stop _ mb _ md (by simpa only [FPair,back_twice,neg_neg,back_back] using u)

theorem TerminalB.back (h : TerminalB J K p m D i j) :
    TerminalF J K.back (-p) m (backwards '' D) (backwards j) (backwards i) := by
  refine ⟨h.toBPair.reverse,?_⟩
  rintro _ ⟨c,mc,rfl⟩ _ ⟨a,ma,rfl⟩ u
  simpa only [back_twice,neg_neg,back_back] using h.stop _ ma _ mc u

theorem Encompass.copy (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (x y : ℝ) :
    Encompass J K p m x y x y := ⟨Or.inl le_rfl,Or.inl le_rfl⟩

theorem Encompass.next {a c : ℝ} (e : Encompass J K p m x y i j)
    (w : Outward J K p m i j a c) : Encompass J K p m x y a c :=
  ⟨Earlier.trans (Or.inl w.first) e.1,e.2.trans w.more⟩

theorem Encompass.more {a c : ℝ} (e : Encompass J K p m x y i j)
    (w : Outward J K.back (-p) m (backwards j) (backwards i) (backwards c) (backwards a)) :
    Encompass J K p m x y a c := ⟨w.other.1.trans e.1,e.2.trans (Or.inl w.other.2)⟩

theorem nextB (bad : ¬ FinishPair J K p m D x y)
    (w : Stage J K p m D x y (BPair J K p m)) :
    ∃ u : Stage J K p m D x y (FPair J K p m), Outward J K p m w.val.1 w.val.2 u.val.1 u.val.2 := by
  obtain ⟨i,j,e,b⟩ := w.property
  by_contra no
  apply bad
  refine ⟨_,i,_,j,e,Or.inl ⟨b,?_⟩⟩
  intro a ma c mc f o
  exact no ⟨⟨(a,c),ma,mc,e.next o,f⟩,o⟩

theorem nextF (bad : ¬ FinishPair J K p m D x y)
    (u : Stage J K p m D x y (FPair J K p m)) :
    ∃ w : Stage J K p m D x y (BPair J K p m), Outward J K.back (-p) m
      (backwards u.val.2) (backwards u.val.1) (backwards w.val.2) (backwards w.val.1) := by
  obtain ⟨i,j,e,f⟩ := u.property
  by_contra no
  apply bad
  refine ⟨_,i,_,j,e,Or.inr ⟨f,?_⟩⟩
  intro b mb d md g o
  exact no ⟨⟨(b,d),mb,md,e.more o,g⟩,o⟩

/-- The same alternating expansion applies to any set of allowed times.
The geometric input is that there is no infinite run. -/
theorem terminate (stop : Run J K p m L R → False) (sub : D ⊆ Icc L R)
    (mx : x ∈ D) (my : y ∈ D) (pair : BPair J K p m x y ∨ FPair J K p m x y) :
    FinishPair J K p m D x y := by
  by_contra bad
  choose f fw using nextB bad
  choose g gw using nextF bad
  have start : Nonempty (Stage J K p m D x y (BPair J K p m)) := by
    rcases pair with h|h
    · exact ⟨⟨(x,y),mx,my,Encompass.copy _ _ _ _ _ _,h⟩⟩
    exact ⟨g ⟨(x,y),mx,my,Encompass.copy _ _ _ _ _ _,h⟩⟩
  let w : ℕ → Stage J K p m D x y (BPair J K p m) :=
    Nat.rec (Classical.choice start) (fun _ u => g (f u))
  let run : Run J K p m L R := {
    b := fun n => (w n).val.1
    d := fun n => (w n).val.2
    a := fun n => (f (w n)).val.1
    c := fun n => (f (w n)).val.2
    B := fun n => (w n).property.2.2.2
    F := fun n => (f (w n)).property.2.2.2
    lb := fun n => (sub (w n).property.1).1
    dr := fun n => (sub (w n).property.2.1).2
    la := fun n => (sub (f (w n)).property.1).1
    cr := fun n => (sub (f (w n)).property.2.1).2
    up := fun n => fw (w n)
    down := fun n => gw (f (w n)) }
  exact stop run

end
end Tame.Level
end

/-! ## Intrexagon.ExtraReplacement -/
section

/-!
# Scope of the extra replacement

A nonfull active pair whose first point is nonflat starts its
first block. This follows from the initial sign alone. In particular
a terminal pair excludes the extra replacements in the paper.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p a b c d : ℝ} {m : Mode} {D : Set ℝ} {g : ℝ → ℝ}

theorem initial_flat_tail (h : Initial g b d) (no : ¬ Plus g b) :
    ∀ᶠ i in 𝓝[>] b, g i = 0 := by
  obtain ⟨u,⟨bu,ud⟩,_⟩ := h.1
  obtain ⟨l,r,⟨lb,br⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp (not_frequently.mp no)
  have bound := lt_min br (bu.trans ud)
  filter_upwards [Ioo_mem_nhdsGT bound] with i mi
  by_contra nz
  obtain ⟨x,⟨bx,xr⟩,pos⟩ := h.2 _ ⟨bound,min_le_right _ _⟩ ⟨i,mi,nz⟩
  exact w ⟨lb.trans bx,xr.trans_le (min_le_left _ _)⟩ pos

theorem initial_single (h : Initial g b d) (nf : ¬ Flat g b) (no : ¬ Far (-g) d b) :
    Minus g b ∧ ∀ᶠ i in 𝓝[>] b, g i = 0 := by
  have miss : ¬ Plus g b := fun u => no (Or.inr ((minus_neg _ _).mpr u))
  exact ⟨by_contra fun z => nf (flat_iff.mpr ⟨miss,z⟩),initial_flat_tail h miss⟩

theorem Active.nonfull (h : Active g b d) (nf : ¬ Flat g b) (no : ¬ Full g d b) :
    (∃ s, Initial (orients s g) b d ∧ Minus (orients s g) b) ∧
      ∀ᶠ i in 𝓝[>] b, g i = 0 := by
  rcases h with ⟨i,v⟩|⟨i,v⟩
  · obtain ⟨u,w⟩ := initial_single i nf (fun z => no ⟨v,z⟩)
    exact ⟨⟨true,i,u⟩,w⟩
  obtain ⟨u,w⟩ := initial_single i (fun z => nf (by simpa using z.neg))
    (fun z => no ⟨by simpa using z,v⟩)
  exact ⟨⟨false,i,u⟩,by simpa using w⟩

theorem strict_block_start (nf : ¬ Flat g b) (right : ∀ᶠ i in 𝓝[>] b, g i = 0)
    (ab : a < b) : ¬ ∀ i ∈ Icc a b, g i = 0 := by
  intro left
  apply nf
  obtain ⟨u,bu,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp right
  filter_upwards [Ioo_mem_nhds ab bu] with i m
  rcases le_or_gt i b with e|e
  · exact left i ⟨m.1.le,e⟩
  exact h ⟨e,m.2⟩

theorem BPair.extra (h : BPair J K p m b d)
    (ab : a < b) (cd : c < d) (j : Earlier J K p m d c)
    (live : ∀ i ∈ Icc a b, front J K p i)
    (nf : ¬ Flat (level J K p (ordinate J K p b)) b)
    (no : ¬ Full (level J K p (ordinate J K p b)) d b) :
    Outward J K p m b d a c := by
  have sg := (j.distinguished cd).1
  rw [h.active.bond.on] at sg
  obtain ⟨u,w⟩ := (h.active.act rfl sg).nonfull nf no
  refine ⟨ab.le,Or.inr ⟨cd,j,?_,u⟩⟩
  intro e
  exact strict_block_start nf w ab (fun _ m => (live _ m).level_iff.mpr ((BlockLE.const e ab).2 _ m))

theorem TerminalB.containing (h : TerminalB J K p m D b d) (ma : a ∈ D) (mc : c ∈ D)
    (ab : a ≤ b) (dc : d ≤ c) : ¬ StraddleF J K p m a c :=
  fun z => h.stop _ ma _ mc ⟨sub_lt_sub_left (ab.trans_lt (h.lt.trans_le dc)) _,z⟩ ⟨ab,Or.inl dc⟩

theorem TerminalB.extra (h : TerminalB J K p m D b d) (ma : a ∈ D) (mc : c ∈ D)
    (ab : a < b) (bc : b < c) (j : Earlier J K p m d c)
    (live : ∀ i ∈ Icc a b, front J K p i)
    (nf : ¬ Flat (level J K p (ordinate J K p b)) b)
    (no : ¬ Full (level J K p (ordinate J K p b)) d b) : ¬ StraddleF J K p m a c := by
  rcases le_or_gt d c with e|e
  · exact h.containing ma mc ab.le e
  exact fun u => h.stop _ ma _ mc ⟨sub_lt_sub_left (ab.trans bc) _,u⟩
    (h.toBPair.extra ab e j live nf no)

end
end Tame.Level
end

/-! ## Intrexagon.LateBlocks -/
section

/-!
# A block meeting a sufficiently short suffix lies in a prescribed suffix

Regular levels need not be uniformly separated, but the ordinate
cannot be constant on an open half-neighborhood of the center.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j : ℝ} {m : Mode} {f : ℝ → ℝ}

theorem varies {u v : ℝ} (r : ∃ i ∈ Ioo u v, f i ∉ extrema f)
    (k : ℝ) : ∃ i ∈ Ioo u v, f i ≠ k := by
  by_contra! h
  obtain ⟨i,m,e⟩ := r
  exact e (Or.inl ⟨i,rfl,(show ∀ᶠ j in 𝓝 i, j ∈ Ioo u v from
    Ioo_mem_nhds m.1 m.2).mono fun j n => ((h j n).trans (h i m).symm).le⟩)

theorem variable_interval (r : ∃ᶠ i in 𝓝[<] t, f i ∉ extrema f)
    (at' : a < t) (k : ℝ) : ∃ i ∈ Ioo a t, f i ≠ k :=
  varies ((nhdsLT_basis t).frequently_iff.mp r a at') k

theorem RegularLevels.shorten (r : RegularLevels J K p (𝓝[<] t)) (at' : a < t) (m : Mode) :
    ∃ b ∈ Ioo a t, ∀ i ∈ Ioo b t, ∀ j, Earlier J K p m i j → a < j := by
  obtain ⟨x,⟨ax,xt⟩,nx⟩ := variable_interval r at' (ordinate J K p a)
  refine ⟨x,⟨ax,xt⟩,?_⟩
  intro i mi j h
  by_contra! ja
  have w := (BlockLE.const h (ja.trans_lt (ax.trans mi.1))).2
  exact nx ((w x ⟨ja.trans ax.le,mi.1.le⟩).trans (w a ⟨ja,(ax.trans mi.1).le⟩).symm)

theorem RegularLevels.gap_left (r : RegularLevels J K p (𝓝[<] t)) (at' : a < t) :
    NonflatGap (signal J K p) a t := by
  obtain ⟨i,m,nz⟩ := variable_interval r at' 0
  refine ⟨i,m,?_⟩
  intro z
  exact nz (show alt J K p i * signal J K p i = 0 by rw [z,mul_zero])

theorem back_ordinate (J : Camera) (K : Knot) (p t : ℝ) :
    ordinate J K.back (-p) (backwards t) = ordinate J K p t := by
  simp only [ordinate,proj,alt,back_ray]

theorem back_extreme (i0 : ordinate J K p i ∉ extrema (ordinate J K p)) :
    ordinate J K.back (-p) (backwards i) ∉ extrema (ordinate J K.back (-p)) := by
  rw [back_ordinate]
  rintro (⟨j,h,w⟩|⟨j,h,w⟩)
  · have x := (back_tendsto j).eventually w
    simp only [back_ordinate] at x
    exact i0 (Or.inl ⟨backwards j,by rw [← h,← back_ordinate J K p (backwards j),back_back],x⟩)
  have x := (back_tendsto j).eventually w
  simp only [back_ordinate] at x
  exact i0 (Or.inr ⟨backwards j,by rw [← h,← back_ordinate J K p (backwards j),back_back],x⟩)

theorem RegularLevels.back_right (r : RegularLevels J K p (𝓝[>] t)) :
    RegularLevels J K.back (-p) (𝓝[<] (backwards t)) :=
  (back_nhds t).1.frequently ((show ∃ᶠ i in 𝓝[>] t,
    ordinate J K p i ∉ extrema (ordinate J K p) from r).mono fun _ u => back_extreme u)

end
end Tame.Level
end

/-! ## Intrexagon.LowerHalf -/
section

/-!
# Forward guards ending near a center with no higher left mate

Two uniform compactness tests are needed. A backward pair with a
fixed early bound cannot end too near the center, and modifying
that bound by a whole block does not change the conclusion.
-/
namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

def LowerCuts (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ᶠ l in 𝓝[<] t, l ∈ Ioo L t ∧ ∃ a ∈ Ico L l, TerminalF J K p m (Icc L t) a l

def EarlyForward (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L t : ℝ) :=
  ∃ u < t, ∃ᶠ l in 𝓝[<] t, ∃ a ∈ Icc L u, FPair J K p m a l

variable {J : Camera} {K : Knot} {p L t R a b c d u : ℝ} {m : Mode}

theorem RegularLevels.buffer (g : RegularLevels J K p (𝓝[<] t)) (ut : u < t) (m : Mode) :
    ∃ w < t, ∀ a ≤ u, ∀ b ∈ Icc w t, ¬ Earlier J K p m b a := by
  obtain ⟨w,⟨uw,wt⟩,ne⟩ := variable_interval g ut (ordinate J K p u)
  refine ⟨w,wt,?_⟩
  intro a au b mb h
  have e := (BlockLE.const h (au.trans_lt (uw.trans_le mb.1))).2
  exact ne ((e w ⟨au.trans uw.le,mb.1⟩).trans (e _ ⟨au,uw.le.trans mb.1⟩).symm)

theorem NoHigher.far_terminal (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (g : RegularLevels J K p (𝓝[<] t)) (ut : u < t) (m : Mode) :
    ∀ᶠ l in 𝓝[<] t, ∀ a ∈ Icc L u, FPair J K p m a l → TerminalF J K p m (Icc L t) a l := by
  obtain ⟨w,wt,wall⟩ := g.buffer ut m
  obtain ⟨b,bt,avoid⟩ := h.exterior r v wt
  filter_upwards [Ioo_mem_nhdsLT bt] with l ml a ma f
  refine ⟨f,?_⟩
  intro i mi j mj d replace
  obtain ⟨early,late⟩ := replace.other
  have iw := not_le.mp (fun e => wall _ ma.2 i ⟨e,mi.2⟩ early)
  exact avoid j ⟨ml.1.trans_le late,mj.2⟩ i ⟨mi.1,iw.le⟩ d.active.bond

theorem EarlyForward.ready (a : EarlyForward J K p m L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (g : RegularLevels J K p (𝓝[<] t)) (h : NoHigher J K p L t) :
    LowerCuts J K p m L t := by
  obtain ⟨u,ut,d⟩ := a
  apply (d.and_eventually ((h.far_terminal r v g ut m).and
    (show ∀ᶠ i in 𝓝[<] t, i ∈ Ioo L t from Ioo_mem_nhdsLT r.lt))).mono
  rintro i ⟨⟨x,m,f⟩,stop,w⟩
  exact ⟨w,x,⟨m.1,f.lt⟩,stop _ m f⟩

theorem TerminalF.close (s : TerminalF J K p m (Ico L t) a c) (h : NoHigher J K p L t) :
    TerminalF J K p m (Icc L t) a c := by
  refine ⟨s.pair,?_⟩
  intro b mb d md z
  have bt := z.lt.trans_le md.2
  rcases md.2.eq_or_lt with rfl|dt
  · exact (h _ ⟨mb.1,bt⟩ z.active.bond).elim
  exact s.stop _ ⟨mb.1,bt⟩ _ ⟨md.1,dt⟩ z

end
end Tame.Level
end

/-! ## Intrexagon.LastPositive -/
section

/-!
# A late block approached positively with a negative departure

Take the first negative occurrence in the sense of infimum. There
may be a nondegenerate interval of zeros immediately before it.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def MixedLeft (g : ℝ → ℝ) (t : ℝ) :=
  (∃ᶠ i in 𝓝[<] t, 0 < g i) ∧ (∃ᶠ i in 𝓝[<] t, g i < 0)

structure LastPositive (g : ℝ → ℝ) (x l : ℝ) : Prop where
  xl : x < l
  pos : 0 < g x
  nonneg : ∀ i ∈ Ioo x l, 0 ≤ g i
  zero : g l = 0
  leave : Minus g l

variable {J : Camera} {K : Knot} {p a b u x y l t : ℝ} {g : ℝ → ℝ} {m : Mode}

theorem first_negative (c : Continuous g) (xy : x < y) (px : 0 < g x) (ny : g y < 0) :
    ∃ l ≤ y, LastPositive g x l := by
  let S := {i | x ≤ i ∧ g i < 0}
  have n : S.Nonempty := ⟨y,xy.le,ny⟩
  have b : BddBelow S := ⟨x,fun _ e => e.1⟩
  let l := sInf S
  have ly : l ≤ y := csInf_le b ⟨xy.le,ny⟩
  have neg : Minus g l := (mem_closure_iff_frequently.mp (csInf_mem_closure n b)).mono
    fun _ e => e.2
  have lo : g l ≤ 0 := not_lt.mp (fun pos =>
    neg (((c.tendsto l).eventually (lt_mem_nhds pos)).mono fun _ q => q.not_gt))
  have xl : x < l := (le_csInf n (fun _ e => e.1)).lt_of_ne (by
    intro z
    exact px.not_ge ((show x = l from z).symm ▸ lo))
  have hi (i) (mi : i ∈ Ioo x l) : 0 ≤ g i :=
    not_lt.mp fun e => mi.2.not_ge (csInf_le b ⟨mi.1.le,e⟩)
  have gl : 0 ≤ g l := ge_of_tendsto ((c.tendsto l).mono_left
    (nhdsWithin_le_nhds (s := Iio l))) ((show ∀ᶠ i in 𝓝[<] l, i ∈ Ioo x l from
      Ioo_mem_nhdsLT xl).mono hi)
  exact ⟨l,ly,xl,px,hi,lo.antisymm gl,neg⟩

theorem MixedLeft.late (h : MixedLeft g t) (c : Continuous g) (ut : u < t) :
    ∃ᶠ l in 𝓝[<] t, ∃ x > u, LastPositive g x l := by
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨b,bt,w⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  obtain ⟨x,⟨mx,xt⟩,pos⟩ := frequently_iff.mp h.1 (Ioo_mem_nhdsLT (max_lt ut bt))
  obtain ⟨y,⟨xy,yt⟩,neg⟩ := frequently_iff.mp h.2 (Ioo_mem_nhdsLT xt)
  obtain ⟨l,ly,r⟩ := first_negative c xy pos neg
  obtain ⟨ux,bx⟩ := max_lt_iff.mp mx
  exact ⟨l,w ⟨bx.trans r.xl,ly.trans_lt yt⟩,x,ux,r⟩

theorem LastPositive.final (h : LastPositive (signal J K p) x l) (ax : a < x) :
    Initial (signal J K.back (-p)) (backwards l) (backwards a) := by
  have pos : 0 < signal J K.back (-p) (backwards x) := by rw [back_signal]; exact h.pos
  have lx : backwards l < backwards x := sub_lt_sub_left h.xl _
  refine ⟨⟨backwards x,⟨lx,sub_lt_sub_left ax _⟩,pos.ne'⟩,?_⟩
  rintro r _ ⟨i,⟨li,ir⟩,ne⟩
  rcases lt_or_ge (backwards x) r with xr|rx
  · exact ⟨_,⟨lx,xr⟩,pos⟩
  have e : backwards i ∈ Ioo x l := ⟨lt_sub_comm.mp (ir.trans_le rx),sub_lt_comm.mp li⟩
  have v := h.nonneg _ e
  have w : 0 ≤ signal J K.back (-p) i := by
    simpa only [signal,Function.comp_apply,reverse_ray] using v
  exact ⟨_,⟨li,ir⟩,w.lt_of_ne ne.symm⟩

theorem LastPositive.forward (h : LastPositive (signal J K p) x l) (ax : a < x)
    (d : Bond J K p a l) : FPair J K p m a l := by
  have z : ordinate J K.back (-p) (backwards l) = 0 := by
    rw [back_ordinate]
    apply d.high.level_iff.mp
    rw [level_zero]
    exact h.zero
  refine ⟨sub_lt_sub_left (ax.trans h.xl) _,d.back.act z (Or.inl rfl) ?_⟩
  rw [level_zero]
  exact Or.inl ⟨h.final ax,Or.inr (back_minus h.leave)⟩

end
end Tame.Level
end

/-! ## Intrexagon.FlatPartner -/
section

/-!
# Matching a late departure to an earlier flat mate

The horizontal coordinate at the mate is free on both sides
because the center is listed. A uniform strict height gap then
gives a forward pair against every sufficiently late zero.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

variable {J : Camera} {K : Knot} {p L t R x a b : ℝ} {m : Mode}

theorem Chosen.flat_match (v : Chosen J K p t) (ma : a ∈ Ioo L t)
    (mate : Bond J K p a t) (flat : Flat (signal J K p) a) :
    ∃ u < t, ∀ᶠ l in 𝓝 t, signal J K p l = 0 → ∃ i ∈ Icc L u, Bond J K p i l := by
  obtain ⟨u,au,ut⟩ := exists_between ma.2
  obtain ⟨z,az,zt⟩ := exists_between mate.lt
  have on := v.mate mate.low mate.same
  have ne : (planeSites J K p t).2 ≠ alt J K p a := by
    rw [← on_alt v.mark]
    exact mate.lt.ne'
  have f := v.clean.free_here v.mark on ne (mem_insert _ _)
  have cov := f.cover on flat (Icc_mem_nhds ma.1 au) (Iio_mem_nhds az)
  obtain ⟨h,ct,cp⟩ := (on_front v.mark).near tendsto_const_nhds tendsto_id
  have hx : Tendsto (fun i => (proj J K p i).1) (𝓝 t) (𝓝 (planeSites J K p t).1) := by
    rw [on_proj v.mark] at cp
    exact cp.fst_nhds
  refine ⟨u,ut,?_⟩
  filter_upwards [h,ct.eventually (lt_mem_nhds zt),hx.eventually cov] with l fl zl hit eq
  obtain ⟨i,mi,y,yz,m⟩ := hit
  refine ⟨_,mi,on_front m,fl,?_,?_⟩
  · have c : (proj J K p l).2 = 0 := fl.level_iff.mp (by rw [level_zero]; exact eq)
    rw [on_proj m,← c]
  rw [on_alt m]
  exact lt_trans yz zl

theorem Chosen.early_mixed (v : Chosen J K p t) (ma : a ∈ Ioo L t)
    (mate : Bond J K p a t) (flat : Flat (signal J K p) a)
    (mix : MixedLeft (signal J K p) t) (m : Mode) : EarlyForward J K p m L t := by
  obtain ⟨u,ut,e⟩ := v.flat_match ma mate flat
  refine ⟨u,ut,?_⟩
  apply ((mix.late (continuous_signal J K p) ut).and_eventually
    (e.filter_mono nhdsWithin_le_nhds)).mono
  rintro l ⟨⟨x,ux,last⟩,h⟩
  obtain ⟨i,mi,b⟩ := h last.zero
  exact ⟨i,mi,last.forward (mi.2.trans_lt ux) b⟩

theorem NoHigher.cut_mixed (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (reg : RegularLevels J K p (𝓝[<] t))
    (ma : a ∈ Ioo L t) (mate : Bond J K p a t) (flat : Flat (signal J K p) a)
    (mix : MixedLeft (signal J K p) t) (m : Mode) : LowerCuts J K p m L t :=
  (v.early_mixed ma mate flat mix m).ready r v reg h

end
end Tame.Level
end

/-! ## Intrexagon.LivePartner -/
section

/-!
# A common sign at nonflat lower mates

Choose the first member once and then work only with late members.
No hypothesis on how they are distributed along a level is needed.
-/
namespace Tame.Level
open Set Filter Topology Support Placed Chord
noncomputable section

def LiveLower (J : Camera) (K : Knot) (p t : ℝ) :=
  ∃ᶠ i in 𝓝[<] t, Bond J K p i t ∧ ¬ Flat (signal J K p) i

variable {J : Camera} {K : Knot} {p L t R i j a l : ℝ} {m : Mode} {g : ℝ → ℝ}

theorem common_full {s : Bool} (u : Plus (orients s g) i) (v : Plus (orients s g) j) :
    Full g i j := by
  cases s with
  | true => exact full_of_plus u v
  | false =>
    have h : Full (-g) i j := full_of_plus u v
    simpa only [neg_neg] using h.neg

theorem LiveLower.frequent (h : LiveLower J K p t) :
    ∃ s, ∃ᶠ i in 𝓝[<] t, Bond J K p i t ∧ Plus (orients s (signal J K p)) i := by
  unfold LiveLower at h
  simp only [flat_iff,not_and_or,not_not,and_or_left,frequently_or_distrib] at h
  rcases h with u|v
  · exact ⟨true,u⟩
  exact ⟨false,by simpa [orients] using v⟩

theorem full_forward (d : Bond J K p a l) (z : ordinate J K p a = 0)
    (f : Full (signal J K p) a l) (gap : NonflatGap (signal J K p) a l) (m : Mode) :
    FPair J K p m a l := by
  have rev : Full (signal J K.back (-p)) (backwards a) (backwards l) := by
    refine ⟨f.1.imp back_plus back_minus,?_⟩
    have h := f.2
    simp only [Far,plus_neg,minus_neg] at h ⊢
    exact h.imp back_minus back_plus
  have eq := d.on.symm.trans z
  have on : ordinate J K.back (-p) (backwards l) = 0 := by rwa [back_ordinate]
  have back := gap.back
  obtain ⟨x,⟨ax,xl⟩,_⟩ := gap
  refine ⟨sub_lt_sub_left (ax.trans xl) _,d.back.act on (Or.inl rfl) ?_⟩
  rw [level_zero]
  exact active_of_full rev back

theorem LiveLower.early (h : LiveLower J K p t) (lt : L < t) (v : Chosen J K p t)
    (reg : RegularLevels J K p (𝓝[<] t)) (m : Mode) : EarlyForward J K p m L t := by
  obtain ⟨s,w⟩ := h.frequent
  obtain ⟨a,⟨la,at'⟩,d,sa⟩ := frequently_iff.mp w (Ioo_mem_nhdsLT lt)
  obtain ⟨x,⟨ax,xt⟩,nz⟩ := reg.gap_left at'
  have z : ordinate J K p a = 0 := by rw [ordinate,d.same,on_proj v.mark]
  have ht : ∀ᶠ i in 𝓝[<] t, alt J K p a < alt J K p i :=
    ((d.high.near tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).2.1.eventually
      (lt_mem_nhds d.lt))
  refine ⟨a,at',?_⟩
  apply (w.and_eventually (ht.and (show ∀ᶠ l in 𝓝[<] t, l ∈ Ioo x t from Ioo_mem_nhdsLT xt))).mono
  rintro l ⟨⟨o,sl⟩,al,xl,_⟩
  have b : Bond J K p a l := ⟨d.low,o.low,d.same.trans o.same.symm,al⟩
  exact ⟨a,⟨la.le,le_rfl⟩,full_forward b z (common_full sa sl) ⟨x,⟨ax,xl⟩,nz⟩ m⟩

theorem NoHigher.cut_live (h : NoHigher J K p L t) (r : Target J K p L t R)
    (v : Chosen J K p t) (reg : RegularLevels J K p (𝓝[<] t)) (live : LiveLower J K p t)
    (m : Mode) : LowerCuts J K p m L t :=
  (live.early r.lt v reg m).ready r v reg h

end
end Tame.Level
end

end
