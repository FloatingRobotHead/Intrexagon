module

import all Mathlib.Basic.Real.Basic

public import Intrexagon.Foundations
public import Intrexagon.LocalGeometry
public import Intrexagon.TrefoilGeometry
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UrysohnsLemma
public import Intrexagon.Topology.Part04

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Intrexagon.PolyRound -/
section

/-! # Embedded polygonal spheres, independent of the chosen seam -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

structure Param (f : R3 → R3) (S : Set R3) : Prop where
  cont : ContinuousOn f cube
  inj : InjOn f cube
  pl : Form cube f
  eq : f '' cube = S

def Round (S : Set R3) : Prop := ∃ f, Param f S

variable {S V : Set R3} {f : R3 → R3} {d g : Plane → R3}

theorem Param.sub (p : Param f S) : MapsTo f cube S := image_subset_iff.mp p.eq.subset
theorem Param.round (p : Param f S) : Round S := ⟨_,p⟩

theorem Pair.param (p : Pair d g) :
    ∃ f, Param f (d '' slab ∪ g '' slab) ∧ (∀ x ∈ slab, f (up x) = d x) ∧
      (∀ x ∈ slab, f (down x) = g x) := by
  obtain ⟨f,a,b⟩ := hemispheres.map_on p
  have ⟨c,w,i,e⟩ := hemispheres.transport p a b
  rw [← cover_cube] at c w i e
  exact ⟨f,⟨c,i,w,e⟩,a,b⟩

theorem Pair.round (p : Pair d g) : Round (d '' slab ∪ g '' slab) :=
  ⟨_,p.param.choose_spec.1⟩

theorem cube_round : Round cube := ⟨id,continuousOn_id,injOn_id _, Writes.ident _ _,image_id _⟩

theorem Param.pair (p : Param f S) : Pair (f ∘ up) (f ∘ down) := by
  have a {e : ℝ} (h : |e| = 1) : Disk (f ∘ halfShell e) := by
    have m : MapsTo (halfShell e) slab cube := fun _ l => half_mem l h
    have d := half_disk (show e ≠ 0 by intro n; simp [n] at h)
    exact ⟨p.cont.comp d.cont m,p.inj.comp d.inj m,p.pl.comp d.pl m⟩
  refine ⟨a (by norm_num),a (by norm_num),fun x h => congrArg f (hemispheres.eq h),
    disjoint_left.mpr ?_⟩
  rintro _ ⟨x,k,rfl⟩ ⟨y,l,u⟩
  have r : down y = up x := p.inj (half_mem (inner_slab l) (by norm_num : |(-1:ℝ)| = 1))
    (half_mem (inner_slab k) abs_one) u
  exact disjoint_left.mp hemispheres.dis ⟨x,k,rfl⟩ ⟨y,l,r⟩

theorem Param.pair_eq (p : Param f S) : S = (f ∘ up) '' slab ∪ (f ∘ down) '' slab := by
  rw [← p.eq,cover_cube,image_union,image_comp,image_comp]

theorem Round.pair (p : Round S) : ∃ d g, Pair d g ∧ S = d '' slab ∪ g '' slab := by
  obtain ⟨f,h⟩ := p
  exact ⟨_,_,h.pair,h.pair_eq⟩

theorem Round.compact (p : Round S) : IsCompact S := by
  obtain ⟨f,h⟩ := p
  rw [← h.eq]
  exact cube_compact.image_of_continuousOn h.cont

theorem Round.connected (p : Round S) : IsPreconnected S := by
  obtain ⟨f,h⟩ := p
  rw [← h.eq]
  exact cube_connected.image _ h.cont

theorem Round.nonempty (p : Round S) : S.Nonempty := by
  obtain ⟨d,g,t,rfl⟩ := p.pair
  exact ⟨_,Or.inl (mem_image_of_mem d (inner_slab zero_inner))⟩

theorem Round.surface (p : Round S) : Surface S := by
  obtain ⟨f,h⟩ := p
  let g := invFunOn f cube
  have k : LeftInvOn g f cube := h.inj.leftInvOn_invFunOn
  rw [← h.eq]
  refine cube_surface.transport (inverse_cont cube_compact h.cont h.inj k)
    (by rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e; rw [k hx,k hy] at e; rw [e]) ?_
  rintro _ ⟨x,t,rfl⟩
  rwa [k t]

def sectionAt (x : R3) (z : Plane) : R3 :=
  (straighten x).symm (0,z + (straighten x x).2)

theorem section_cont (x : R3) : Continuous (sectionAt x) :=
  (straighten x).symm.continuous.comp
    (continuous_const.prodMk (continuous_id.add continuous_const))

theorem section_form (x : R3) : Form univ (sectionAt x) :=
  (straighten_form x).2.comp ((Writes.const univ id (0:ℝ)).prod
    ((Writes.ident univ id).add (Writes.const univ id _))) (mapsTo_univ _ _)

theorem section_inj (x : R3) : Injective (sectionAt x) :=
  fun _ _ h => add_right_cancel (congrArg Prod.snd ((straighten x).symm.injective h))

theorem section_zero {x : R3} (h : x ∈ cube) : sectionAt x 0 = x := by
  rw [sectionAt,zero_add,← (straighten_at x).self_of_nhds.mp h,Prod.mk.eta,
    Homeomorph.symm_apply_apply]

theorem section_in {x : R3} (h : x ∈ cube) : ∀ᶠ z in 𝓝 0, sectionAt x z ∈ cube := by
  have t := (section_cont x).tendsto 0
  rw [section_zero h] at t
  filter_upwards [t.eventually (straighten_at x)] with z e
  exact e.mpr (by rw [sectionAt,Homeomorph.apply_symm_apply])

theorem Round.open_part (a : Round S) (q : Surface V) (s : S ⊆ V) (y : R3) (m : y ∈ S) :
    S ∈ 𝓝[V] y := by
  obtain ⟨f,p⟩ := a
  rw [← p.eq] at m
  obtain ⟨x,t,rfl⟩ := m
  have b : sectionAt x ⁻¹' cube ∈ 𝓝 0 := section_in t
  have j : MapsTo (sectionAt x) (sectionAt x ⁻¹' cube) cube := fun _ g => g
  have i : MapsTo (f ∘ sectionAt x) (sectionAt x ⁻¹' cube) S := p.sub.comp j
  have k := q.opens (p.cont.comp (section_cont x).continuousOn j)
    (p.inj.comp (section_inj x).injOn j) (fun _ h => s (i h)) b
  rw [comp_apply,section_zero t] at k
  exact mem_of_superset k i.image_subset

theorem Round.eq (a : Round S) (p : Round V) (s : S ⊆ V) : S = V := by
  apply Subset.antisymm s
  obtain ⟨x,h⟩ := a.nonempty
  exact fills p.connected ⟨x,s h,h⟩
    (by rw [a.compact.isClosed.closure_eq]; exact inter_subset_left)
    (fun y m => a.open_part p.surface s _ m.2)

end
end Tame.Poly
end

/-! ## Intrexagon.PolyNest -/
section

/-! # Concentric and moving square boundaries in a punctured square -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

structure Hole where
  u : Plane
  r : ℝ
  pos : 0 < r
  room : ‖u‖ + r < 1

namespace Hole

variable (h : Hole) {s t : ℝ} {x y : Plane}

def size (t : ℝ) := 1 + (h.r - 1)*t
def hoop (t : ℝ) (x : Plane) := t • h.u + h.size t • x

theorem size_diff (s t : ℝ) : h.size s - h.size t = (t-s)*(1-h.r) := by
  rw [size,size,add_sub_add_left_eq_sub,← mul_sub,mul_comm,← neg_sub s t,neg_mul,← mul_neg,neg_sub]

theorem center_inside (b : t ≤ 1) : (1-t)*‖h.u‖ < h.size t := by
  have p : 0 < h.size 1 := by simpa [size] using h.pos
  exact (mul_le_mul_of_nonneg_left (lt_sub_iff_add_lt.mpr h.room).le (sub_nonneg.mpr b)).trans_lt
    ((h.size_diff t 1).symm.trans_lt (sub_lt_self _ p))

theorem size_pos (b : t ≤ 1) : 0 < h.size t :=
  (mul_nonneg (sub_nonneg.mpr b) (norm_nonneg _)).trans_lt (h.center_inside b)

theorem hoop_norm (a : x ∈ edge) (b : t ≤ 1) :
    ‖h.hoop t x - t • h.u‖ = h.size t := by
  rw [hoop,add_sub_cancel_left,norm_smul_of_nonneg (h.size_pos b).le,edge_iff.mp a,mul_one]

theorem hoop_shrinks (a : x ∈ edge) (b : t ≤ 1) (c : s < t) :
    ‖h.hoop t x - s • h.u‖ < h.size s := by
  rw [← sub_add_sub_cancel (h.hoop t x) (t • h.u) (s • h.u)]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [h.hoop_norm a b,← sub_smul,norm_smul_of_nonneg (sub_nonneg.mpr c.le)]
  rw [← lt_sub_iff_add_lt',h.size_diff]
  exact mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr h.room) (sub_pos.mpr c)

theorem hoop_inj (a : x ∈ edge) (b : y ∈ edge) (p : s ≤ 1) (q : t ≤ 1)
    (e : h.hoop s x = h.hoop t y) : s = t ∧ x = y := by
  rcases lt_trichotomy s t with l|rfl|l
  · have j := h.hoop_shrinks b q l
    rw [← e,h.hoop_norm a p] at j
    exact (lt_irrefl _ j).elim
  · exact ⟨rfl,(smul_right_inj (h.size_pos p).ne').mp (add_left_cancel e)⟩
  have j := h.hoop_shrinks a p l
  rw [e,h.hoop_norm b q] at j
  exact (lt_irrefl _ j).elim

theorem hoop_inner (a : x ∈ edge) (b : t ≤ 1) (c : 0 < t) :
    h.hoop t x ∈ inner := inner_iff.mpr (by simpa [size] using h.hoop_shrinks a b c)

theorem hoop_zero (x : Plane) : h.hoop 0 x = x := by simp [hoop,size]

theorem hoop_one (x : Plane) : h.hoop 1 x = h.u + h.r • x := by simp [hoop,size]

abbrev band := {x : Plane | 1/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
def layer (x : Plane) := 2*‖x‖ - 1
def ringMap (x : Plane) := h.hoop (layer x) (annDir x)

theorem ring_cont : Continuous h.ringMap := by
  have c : Continuous layer := by unfold layer; fun_prop
  unfold ringMap hoop size
  exact (c.smul continuous_const).add
    ((continuous_const.add (continuous_const.mul c)).smul annDir_cont)

theorem ring_outer (a : x ∈ edge) : h.ringMap x = h.u + h.r • x := by
  rw [ringMap,annDir_one (edge_iff.mp a),layer,edge_iff.mp a,
    show (2:ℝ)*1-1 = 1 by norm_num,h.hoop_one]

theorem ring_inner (a : ‖x‖ = 1/2) : h.ringMap x = (2:ℝ) • x := by
  rw [ringMap,annDir_half a,layer,a,show (2:ℝ)*(1/2)-1 = 0 by norm_num,h.hoop_zero]

theorem dir_edge (b : x ∈ band) : annDir x ∈ edge := edge_iff.mpr (annDir_norm b.1 b.2)

theorem layer_le (b : x ∈ band) : layer x ≤ 1 := by
  rw [layer,sub_le_iff_le_add,← two_mul]
  exact mul_le_mul_of_nonneg_left b.2 zero_le_two

theorem ring_in (b : x ∈ band) (c : 1/2 < ‖x‖) : h.ringMap x ∈ inner :=
  h.hoop_inner (dir_edge b) (layer_le b) (sub_pos.mpr ((div_lt_iff₀' zero_lt_two).mp c))

theorem ring_into : MapsTo h.ringMap band slab := by
  intro x b
  rcases b.1.eq_or_lt with t|t
  · rw [ringMap,layer,← t,show (2:ℝ)*(1/2)-1 = 0 by norm_num,h.hoop_zero]
    exact rim_subset_slab (dir_edge b)
  exact inner_slab (h.ring_in b t)

theorem ring_inj : InjOn h.ringMap band := by
  intro x a y b e
  obtain ⟨j,k⟩ := h.hoop_inj (dir_edge a) (dir_edge b) (layer_le a) (layer_le b) e
  exact annDir_inj (mul_left_cancel₀ two_ne_zero (sub_left_injective j)) k

theorem ring_miss (a : x ∈ band) : h.ringMap x ≠ h.u := by
  intro e
  have t := h.hoop_norm (dir_edge a) (layer_le a)
  change ‖h.ringMap x - layer x • h.u‖ = h.size (layer x) at t
  rw [e,← one_smul ℝ h.u,smul_smul,mul_one,← sub_smul,
    norm_smul_of_nonneg (sub_nonneg.mpr (layer_le a))] at t
  exact (h.center_inside (layer_le a)).ne t

theorem ring_cover (a : x ∈ slab) (b : h.r ≤ dist x h.u) : x ∈ h.ringMap '' band := by
  let g (s : ℝ) := ‖x - s • h.u‖ - h.size s
  have c : Continuous g := by unfold g size; fun_prop
  have l : g 0 ≤ 0 := by simpa [g,size] using (show ‖x‖ ≤ 1 from a)
  have u : 0 ≤ g 1 := by simpa [g,size,dist_eq_norm] using b
  obtain ⟨s,k,j⟩ := intermediate_value_Icc zero_le_one c.continuousOn ⟨l,u⟩
  have n : ‖x - s • h.u‖ = h.size s := sub_eq_zero.mp j
  let y := (h.size s)⁻¹ • (x - s • h.u)
  have p := h.size_pos k.2
  have w : ‖y‖ = 1 := by unfold y; rw [norm_smul_of_nonneg (inv_pos.mpr p).le,n,inv_mul_cancel₀ p.ne']
  have lo : (1:ℝ)/2 ≤ (s+1)/2 := div_le_div_of_nonneg_right
    (le_add_of_nonneg_left k.1) zero_le_two
  have hi : (s+1)/2 ≤ 1 := (div_le_iff₀ zero_lt_two).mpr (by
    rw [one_mul,← one_add_one_eq_two]; exact add_le_add_left k.2 _)
  obtain ⟨t,e⟩ := Square.radial_spec (y := y) lo hi (edge_iff.mpr w)
  refine ⟨Square.radial ((s+1)/2) y,⟨t.symm ▸ lo,t.symm ▸ hi⟩,?_⟩
  rw [ringMap,layer,t,mul_div_cancel₀ _ two_ne_zero,add_sub_cancel_right,e,hoop]
  unfold y
  rw [smul_inv_smul₀ p.ne',add_sub_cancel]

end Hole
end
end Tame.Poly
end

/-! ## Intrexagon.PolyPuncture -/
section

/-! # Removing an open square from one of two caps -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

namespace Hole

variable {d g : Plane → R3} (h : Hole) {x y : Plane}

def blend (d g : Plane → R3) (x : Plane) :=
  if ‖x‖ ≤ 1/2 then g ((2:ℝ) • x) else d (h.ringMap x)

abbrev core := {x : Plane | ‖x‖ ≤ 1/2}

theorem core_double (a : x ∈ core) : (2:ℝ) • x ∈ slab := by
  change ‖(2:ℝ) • x‖ ≤ 1
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith [show ‖x‖ ≤ 1/2 from a]

theorem core_cover : slab = core ∪ band := by
  ext x
  simp only [slab,mem_ofPred_eq,core,band,mem_union]
  grind

theorem blend_core (d g) (a : x ∈ core) : h.blend d g x = g ((2:ℝ) • x) := ite_eq_left a

theorem blend_ring (p : Pair d g) (a : x ∈ band) : h.blend d g x = d (h.ringMap x) := by
  rcases a.1.eq_or_lt with t|t
  · rw [h.blend_core _ _ t.ge,h.ring_inner t.symm]
    apply p.eq.symm
    rw [← annDir_half t.symm]
    exact dir_edge a
  exact ite_eq_right (not_le.mpr t)

theorem cont (p : Pair d g) : ContinuousOn (h.blend d g) slab := by
  rw [core_cover]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le continuous_norm continuous_const) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  · exact (p.b.cont.comp (continuous_const_smul (2:ℝ)).continuousOn (fun _ m =>
      core_double m)).congr fun _ m => h.blend_core d g m
  exact (p.a.cont.comp h.ring_cont.continuousOn h.ring_into).congr fun _ m => h.blend_ring p m

theorem inj (p : Pair d g) : InjOn (h.blend d g) slab := by
  have apart (x y) (a : x ∈ core) (b : y ∈ slab) (n : 1/2 < ‖y‖) :
      h.blend d g x ≠ h.blend d g y := by
    rw [h.blend_core _ _ a,h.blend_ring p ⟨n.le,b⟩]
    intro e
    exact disjoint_left.mp p.miss ⟨y |> h.ringMap,h.ring_in ⟨n.le,b⟩ n,e.symm⟩
      (mem_image_of_mem g (core_double a))
  intro x a y b e
  rcases le_or_gt ‖x‖ (1/2) with l|l <;> rcases le_or_gt ‖y‖ (1/2) with t|t
  · rw [h.blend_core _ _ l,h.blend_core _ _ t] at e
    exact (smul_right_inj (by norm_num : (2:ℝ) ≠ 0)).mp (p.b.inj (core_double l) (core_double t) e)
  · exact (apart x y l b t e).elim
  · exact (apart y x t a l e.symm).elim
  rw [h.blend_ring p ⟨l.le,a⟩,h.blend_ring p ⟨t.le,b⟩] at e
  exact h.ring_inj ⟨l.le,a⟩ ⟨t.le,b⟩ (p.a.inj
    (h.ring_into ⟨l.le,a⟩) (h.ring_into ⟨t.le,b⟩) e)

theorem inside (p : Pair d g) :
    h.blend d g '' slab ⊆ (d '' slab ∪ g '' slab) \ {d h.u} := by
  have u : h.u ∈ inner := inner_iff.mpr (by linarith [h.pos,h.room])
  nth_rw 1 [core_cover]
  rw [image_union]
  apply union_subset
  · rintro _ ⟨x,a,rfl⟩
    rw [h.blend_core _ _ a]
    have t := mem_image_of_mem g (core_double a)
    exact ⟨Or.inr t,fun e => disjoint_left.mp p.miss (mem_image_of_mem d u)
      (by rw [← show g ((2:ℝ) • x) = d h.u from e]; exact t)⟩
  rintro _ ⟨x,a,rfl⟩
  rw [h.blend_ring p a]
  exact ⟨Or.inl (mem_image_of_mem d (h.ring_into a)),
    fun e => h.ring_miss a (p.a.inj (h.ring_into a) (inner_slab u) e)⟩

theorem large (p : Pair d g) : d '' (slab \ ball h.u h.r) ∪ g '' slab ⊆ h.blend d g '' slab := by
  rintro _ (⟨x,⟨a,m⟩,rfl⟩ | ⟨x,a,rfl⟩)
  · obtain ⟨y,b,e⟩ := h.ring_cover a (le_of_not_gt m)
    exact ⟨y,b.2,by rw [h.blend_ring p b,e]⟩
  have c : (1/2:ℝ) • x ∈ core := by
    change ‖(1/2:ℝ) • x‖ ≤ 1/2
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [show ‖x‖ ≤ 1 from a]
  exact ⟨_,(show ‖(1/2:ℝ) • x‖ ≤ 1/2 from c).trans (by norm_num : (1:ℝ)/2 ≤ 1),
    by rw [h.blend_core _ _ c,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]⟩

theorem boundary (p : Pair d g) : Polygonal (range (h.blend d g ∘ rim)) := by
  refine polygon_edge ?_ ((h.cont p).mono rim_subset_slab)
  let k (x : Plane) := h.u + h.r • x
  have a : Form edge k := (Writes.const edge id h.u).add ((Writes.ident edge id).smul h.r)
  refine (p.a.pl.comp a ?_).congr ?_
  · intro x m
    rw [show k x = h.ringMap x from (h.ring_outer m).symm]
    exact h.ring_into ⟨by rw [edge_iff.mp m]; norm_num,rim_subset_slab m⟩
  intro x m
  rw [h.blend_ring p ⟨by rw [edge_iff.mp m]; norm_num,rim_subset_slab m⟩,h.ring_outer m]

end Hole
end
end Tame.Poly
end

/-! ## Intrexagon.PolyCap -/
section

/-! # A polygon in the punctured sphere bounds a square there -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

variable {L : Set R3} {a : T → R3} {f d g : Plane → R3}

theorem square_span (cf : ContinuousOn f slab) (i : InjOn f slab)
    (lines : Polygonal (range (f ∘ rim))) (planes : FlatCover (f '' slab) 2)
    (e : IsClosedEmbedding a) (b : FiniteHulls (range a) 2) (l : range a ⊆ f '' slab) :
    LooseDisk id (range a) (f '' slab) := by
  obtain ⟨k,r,_⟩ := square_model
  let v : StandardDisk → R3 := f ∘ Subtype.val ∘ k
  have t : range v = f '' slab := by
    rw [show v = f ∘ Subtype.val ∘ k from rfl,range_comp,k.surjective.range_comp,Subtype.range_val]
  have w : v ∘ diskBoundary = f ∘ rim := funext (fun s => congrArg f (r s))
  have j : IsClosedEmbedding v :=
    (cf.comp_continuous k.continuous.subtype_val (fun x => (k x).property)).isClosedEmbedding
      (fun x y h => k.injective (Subtype.ext (i (k x).property (k y).property h)))
  let u := j.isEmbedding.toHomeomorph
  let z (s : T) : range v := ⟨a s,t.symm ▸ l (mem_range_self s)⟩
  let γ := u.symm ∘ z
  have cv : Continuous γ := u.symm.continuous.comp (e.continuous.subtype_mk _)
  have ez (s) : (u (γ s)).val = a s := congrArg Subtype.val (u.apply_symm_apply (z s))
  have iz : Injective γ := by
    intro x y h
    apply e.injective
    rw [← ez x,← ez y,h]
  exact loose_of_marked j (cv.isClosedEmbedding iz) (t.symm ▸ planes)
    (by rw [w]; exact lines.hulls.flat_cover) (funext ez) (fun z _ => by rw [← t]; exact mem_range_self _) b

theorem Disk.misses (p : Disk d) (j : IsClosedEmbedding a) :
    ∃ x ∈ inner, d x ∉ range a := by
  by_contra! k
  let f := rim ∘ invFun a ∘ d
  have t : ContinuousOn (invFun a) (range a) := by
    rw [← image_univ]
    exact inverse_cont isCompact_univ j.continuous.continuousOn j.injective.injOn
      (fun x _ => leftInverse_invFun j.injective x)
  have c : ContinuousOn f inner :=
    rim_cont.comp_continuousOn (t.comp (p.cont.mono inner_slab) (fun _ m => k _ m))
  have i : InjOn f inner := by
    intro x m y n h
    obtain ⟨u,l⟩ := k x m
    obtain ⟨v,r⟩ := k y n
    change rim (invFun a (d x)) = rim (invFun a (d y)) at h
    rw [← l,← r,leftInverse_invFun j.injective u,leftInverse_invFun j.injective v] at h
    rw [rim_inj h] at l
    exact p.inj (inner_slab m) (inner_slab n) (l.symm.trans r)
  have q := plane_interior (isOpen_ball.mem_nhds zero_inner) c i
  have z : Continuous (fun t : ℝ => t • f 0) := continuous_id.smul continuous_const
  obtain ⟨s,r,_,_,e⟩ := ((frequently_gt_nhds (1:ℝ)).and_eventually
    ((z.tendsto 1).eventually (show f '' inner ∈ 𝓝 ((1:ℝ) • f 0) by simpa))).exists
  have h (x) : ‖f x‖ = 1 := rim_norm _
  have b := congrArg norm e
  rw [h,norm_smul_of_nonneg (by linarith : 0 ≤ s),h,mul_one] at b
  exact r.ne b

theorem Pair.hole (p : Pair d g) (c : IsClosed L) {u : Plane} (m : u ∈ inner) (a : d u ∉ L) :
    ∃ h : Hole, h.u = u ∧ ∀ y ∈ slab, d y ∈ L → y ∉ ball u h.r := by
  have z := p.a.cont.continuousAt (slab_nhds m)
  obtain ⟨δ,b,q⟩ := Metric.mem_nhds_iff.mp
    (z.preimage_mem_nhds (c.isOpen_compl.mem_nhds a))
  obtain ⟨r,l,t⟩ := exists_between (lt_min b (sub_pos.mpr (inner_iff.mp m)))
  refine ⟨⟨u,r,l,by linarith [lt_min_iff.mp t |>.2]⟩,rfl,fun y _ n k => ?_⟩
  exact q (ball_subset_ball (lt_min_iff.mp t).1.le k) n

theorem Pair.loose (p : Pair d g) (j : IsClosedEmbedding a) (b : FiniteHulls (range a) 2)
    (l : range a ⊆ d '' slab ∪ g '' slab) {u : Plane} (m : u ∈ inner) (a' : d u ∉ range a) :
    LooseDisk id (range a) ((d '' slab ∪ g '' slab) \ {d u}) := by
  obtain ⟨h,rfl,q⟩ := p.hole j.isClosed_range m a'
  have i := h.inside p
  have s : range a ⊆ h.blend d g '' slab := by
    intro x k
    apply h.large p
    rcases l k with ⟨y,t,rfl⟩|v
    · exact Or.inl ⟨y,⟨t,q y t k⟩,rfl⟩
    exact Or.inr v
  obtain ⟨f,c,e,w,r,t⟩ := square_span (h.cont p) (h.inj p) (h.boundary p)
    (p.planes.mono (i.trans sdiff_subset)) j b s
  exact ⟨f,c,e,w,r,fun y k => i (t y k)⟩

end
end Tame.Poly
end

/-! ## Intrexagon.PolyJordan -/
section

/-! # Two polygonal caps with matching boundary parametrizations -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

variable {a : T → R3} {S L : Set R3} {d g f : Plane → R3}

def Loop (L : Set R3) : Prop := (∃ a : T → R3, IsClosedEmbedding a ∧ range a = L) ∧ FiniteHulls L 2

theorem Disk.loop (p : Disk d) : Loop (range (d ∘ rim)) := ⟨⟨_,p.trace,rfl⟩,p.poly.hulls⟩

theorem disk_subset (d : Plane → R3) (s : range (d ∘ rim) ⊆ S)
    (m : ∀ x, ‖x‖ < 1 → d x ∈ S) : d '' slab ⊆ S := by
  rw [Disk.split]
  exact union_subset (image_subset_iff.mpr fun _ k => m _ (inner_iff.mp k)) s

theorem Round.cap (p : Round S) (j : Loop L) (m : L ⊆ S) :
    ∃ d, Disk d ∧ range (d ∘ rim) = L ∧ d '' slab ⊆ S := by
  obtain ⟨⟨a,h,rfl⟩,b⟩ := j
  obtain ⟨d,g,k,rfl⟩ := p.pair
  obtain ⟨z,t,n⟩ := k.a.misses h
  obtain ⟨f,c,i,w,e,l⟩ := k.loose h b m t n
  exact ⟨f,⟨c,i,w⟩,e,disk_subset _ (e.symm ▸ m) (fun x q => (l x q).1)⟩

theorem Disk.meet (p : Disk d) (m : d '' slab ⊆ S) {U : Set R3} {x : R3}
    (a : x ∈ d '' slab) (b : U ∈ 𝓝[S] x) : ∃ y ∈ inner, d y ∈ U := by
  rw [← p.full] at a
  obtain ⟨V,v,t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp b
  obtain ⟨_,k,y,h,rfl⟩ := mem_closure_iff_nhds.mp a V v
  exact ⟨y,h,t ⟨k,m ⟨y,inner_slab h,rfl⟩⟩⟩

theorem Pair.choose (p : Pair d g) (j : Disk f) (m : f '' slab ⊆ d '' slab ∪ g '' slab) :
    ∃ x ∈ f '' inner, LooseDisk id (range (f ∘ rim)) ((d '' slab ∪ g '' slab) \ {x}) := by
  have y := (show f 0 ∈ f '' inner from mem_image_of_mem f zero_inner)
  have b := p.round.surface.disk j m (f 0) y
  have t : range (f ∘ rim) ⊆ d '' slab ∪ g '' slab := by
    rw [range_comp]
    exact (image_mono rim_subset_slab).trans m
  rcases m (mem_image_of_mem f (inner_slab zero_inner)) with w|w
  · obtain ⟨u,l,r⟩ := p.a.meet subset_union_left w b
    exact ⟨_,r,p.loose j.trace j.poly.hulls t l (disjoint_left.mp j.exclude r)⟩
  obtain ⟨u,l,r⟩ := p.b.meet subset_union_right w b
  rw [union_comm] at t ⊢
  exact ⟨_,r,p.symm.loose j.trace j.poly.hulls t l (disjoint_left.mp j.exclude r)⟩

theorem Round.other (p : Round S) (j : Disk f) (m : f '' slab ⊆ S) :
    ∃ g, Pair f g ∧ S = f '' slab ∪ g '' slab := by
  obtain ⟨d,k,w,rfl⟩ := p.pair
  obtain ⟨x,l,t⟩ := w.choose j m
  obtain ⟨g,c,i,h,b,u⟩ := t.prescribe j.trace.isEmbedding j.trace.injective
    (j.pl.mono rim_subset_slab) (fun _ => rfl)
  have a : Disk g := ⟨c,i,h⟩
  have e : EqOn f g edge := by
    rintro _ ⟨s,rfl⟩
    exact (b s).symm
  have q : f ∘ rim = g ∘ rim := funext fun s => (b s).symm
  have s : g '' slab ⊆ d '' slab ∪ k '' slab := by
    apply disk_subset g _ (fun y z => (u y z).1)
    rw [← q,range_comp]
    exact (image_mono rim_subset_slab).trans m
  have r : Pair f g := by
    refine ⟨j,a,e,disjoint_left.mpr ?_⟩
    intro y z n
    have v := a.whole p.surface s j.connected ((image_mono inner_slab).trans m)
      (by rw [← q]; exact j.exclude) ⟨y,z,n⟩
    obtain ⟨i,h,rfl⟩ := v l
    exact (u i (inner_iff.mp h)).2 rfl
  exact ⟨g,r,(r.round.eq p (union_subset m s)).symm⟩

theorem Round.jordan (p : Round S) (j : Loop L) (m : L ⊆ S) :
    ∃ d g, Pair d g ∧ S = d '' slab ∪ g '' slab ∧ range (d ∘ rim) = L := by
  obtain ⟨d,k,t,w⟩ := p.cap j m
  obtain ⟨g,a,b⟩ := p.other k w
  exact ⟨d,g,a,b,t⟩

theorem Pair.alternative (p : Pair d g) {D : Set R3} (t : IsPreconnected D)
    (m : D ⊆ d '' slab ∪ g '' slab) (b : Disjoint D (range (d ∘ rim))) :
    D ⊆ d '' inner ∨ D ⊆ g '' inner := by
  rcases (D ∩ d '' inner).eq_empty_or_nonempty with n|n
  · right
    intro x a
    have h := b
    rw [p.same_rim] at h
    rcases m a with w|w
    · rw [Disk.split] at w
      exact (notMem_empty x (n ▸ (show x ∈ D ∩ d '' inner from
        ⟨a,w.resolve_right (disjoint_left.mp b a)⟩))).elim
    rw [Disk.split] at w
    exact w.resolve_right (disjoint_left.mp h a)
  exact Or.inl (p.a.whole p.round.surface subset_union_left t m b n)

end
end Tame.Poly
end

/-! ## Intrexagon.PolyProject -/
section

/-! # Radial projection takes polygons off the origin to polygons -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

theorem project_segment {x y : R3} (L : R3 →ₗ[ℝ] ℝ)
    (b : ∀ z ∈ segment ℝ x y, ‖z‖ = L z) (m : 0 ∉ segment ℝ x y) :
    NormedSpace.normalize '' segment ℝ x y = segment ℝ (NormedSpace.normalize x) (NormedSpace.normalize y) := by
  have forward : NormedSpace.normalize '' segment ℝ x y ⊆
      segment ℝ (NormedSpace.normalize x) (NormedSpace.normalize y) := by
    rintro z ⟨w,hw,rfl⟩
    have h : 0 < ‖w‖ := norm_pos_iff.mpr (fun e => m (e ▸ hw))
    have e := b w hw
    obtain ⟨a,c,u,v,t,rfl⟩ := hw
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← b _ (left_mem_segment ℝ x y),
      ← b _ (right_mem_segment ℝ x y)] at e
    let r := ‖a • x + c • y‖
    have j : 0 < r⁻¹ := inv_pos.mpr h
    refine ⟨r⁻¹*(a*‖x‖),r⁻¹*(c*‖y‖),by positivity,by positivity,?_,?_⟩
    · rw [← mul_add,← e]; exact inv_mul_cancel₀ h.ne'
    rw [mul_smul,mul_smul,mul_smul,mul_smul,norm_smul_normalize,norm_smul_normalize,← smul_add]
    rfl
  refine Subset.antisymm forward ?_
  have l := mem_image_of_mem NormedSpace.normalize (left_mem_segment ℝ x y)
  have r := mem_image_of_mem NormedSpace.normalize (right_mem_segment ℝ x y)
  by_cases e : NormedSpace.normalize y = NormedSpace.normalize x
  · rw [e,segment_same]; exact singleton_subset_iff.mpr l
  have ct : ContinuousOn NormedSpace.normalize (segment ℝ x y) :=
    (continuousOn_id.norm.inv₀ (fun z hz => norm_ne_zero_iff.mpr (fun h => m (h ▸ hz)))).smul
      continuousOn_id
  apply segment_of_line_component ((convex_segment _ _).isPreconnected.image _ ct)
    (P := NormedSpace.normalize x) (sub_ne_zero.mpr e) _ l r
  intro w hw
  have u := forward hw
  rw [segment_eq_image'] at u
  obtain ⟨z,_,rfl⟩ := u
  exact Submodule.mem_span_singleton.mpr ⟨z,(add_sub_cancel_left _ _).symm⟩

theorem subsegment {S : Set R3} (p : Convex ℝ S) (c : IsClosed S)
    (x y : R3) (m : (segment ℝ x y ∩ S).Nonempty) :
    ∃ z w, segment ℝ x y ∩ S = segment ℝ z w := by
  let l : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap x y
  let T := Icc 0 1 ∩ l ⁻¹' S
  have cv : Convex ℝ T := (convex_Icc 0 1).inter (p.affine_preimage l)
  have cp : IsCompact T := isCompact_Icc.inter_right (c.preimage l.continuous_of_finiteDimensional)
  have eq : segment ℝ x y ∩ S = l '' T := by
    rw [segment_eq_image_lineMap]
    exact (image_inter_preimage l _ _).symm
  rw [eq] at m ⊢
  have ne := m.of_image
  obtain ⟨s,lo⟩ := cp.exists_isLeast ne
  obtain ⟨t,hi⟩ := cp.exists_isGreatest ne
  have int : T = segment ℝ s t := by
    refine Subset.antisymm ?_ (cv.segment_subset lo.1 hi.1)
    rw [segment_eq_Icc (lo.2 hi.1)]
    exact fun _ h => ⟨lo.2 h,hi.2 h⟩
  rw [int,image_segment]
  exact ⟨_,_,rfl⟩

def normFace (L : R3 →ₗ[ℝ] ℝ) := {x | ‖x‖ ≤ L x}

theorem face_project {x y : R3} (L : R3 →ₗ[ℝ] ℝ) (h : ∀ z, L z ≤ ‖z‖)
    (m : 0 ∉ segment ℝ x y) : Polygonal (NormedSpace.normalize '' (segment ℝ x y ∩ normFace L)) := by
  have c : IsClosed (normFace L) := isClosed_le continuous_norm L.continuous_of_finiteDimensional
  have p : Convex ℝ (normFace L) := by
    intro v hv w hw a b ha hb _
    change ‖a • v + b • w‖ ≤ L _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
  rcases (segment ℝ x y ∩ normFace L).eq_empty_or_nonempty with e|e
  · rw [e,image_empty]; exact Polygonal.empty
  obtain ⟨z,w,r⟩ := subsegment p c x y e
  rw [r,project_segment L (fun t k => le_antisymm (show t ∈ segment ℝ x y ∩ normFace L
    from r.symm ▸ k).2 (h t)) (fun u => m (show 0 ∈ segment ℝ x y ∩ normFace L from r.symm ▸ u).1)]
  exact Polygonal.segment _ _

end
end Tame.Poly
end

/-! ## Intrexagon.PolyFaces -/
section

/-! # The faces of a maximum-norm ball give a finite cover of directions -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

def FaceList (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ∃ A : Set (X →ₗ[ℝ] ℝ), A.Finite ∧ (∀ a ∈ A, ∀ x, a x ≤ ‖x‖) ∧
    ∀ x, ∃ a ∈ A, a x = ‖x‖

theorem real_faces : FaceList ℝ := by
  refine ⟨{LinearMap.id,-LinearMap.id},by simp,?_,?_⟩
  · rintro _ (rfl|h) x
    · exact le_abs_self x
    rw [Set.mem_singleton_iff] at h
    subst_vars
    exact neg_le_abs _
  intro x
  rcases abs_choice x with h|h
  · exact ⟨_,mem_insert _ _,h.symm⟩
  exact ⟨_,mem_insert_of_mem _ (mem_singleton _),h.symm⟩

theorem FaceList.prod {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : FaceList X) (q : FaceList Y) :
    FaceList (X × Y) := by
  obtain ⟨A,a,h,k⟩ := p
  obtain ⟨B,b,j,l⟩ := q
  let F (f : X →ₗ[ℝ] ℝ) := f.comp (LinearMap.fst ℝ X Y)
  let G (f : Y →ₗ[ℝ] ℝ) := f.comp (LinearMap.snd ℝ X Y)
  refine ⟨F '' A ∪ G '' B,(a.image _).union (b.image _),?_,?_⟩
  · rintro _ (⟨f,t,rfl⟩|⟨g,t,rfl⟩) x
    · exact (h f t x.1).trans (norm_fst_le x)
    exact (j g t x.2).trans (norm_snd_le x)
  intro x
  rw [Prod.norm_def]
  rcases max_choice ‖x.1‖ ‖x.2‖ with e|e
  · obtain ⟨f,t,v⟩ := k x.1
    exact ⟨F f,Or.inl (mem_image_of_mem F t),v.trans e.symm⟩
  obtain ⟨g,t,v⟩ := l x.2
  exact ⟨G g,Or.inr (mem_image_of_mem G t),v.trans e.symm⟩

theorem cube_faces : FaceList R3 := real_faces.prod (real_faces.prod real_faces)

theorem project_polygon {S : Set R3} (p : Polygonal S) (m : 0 ∉ S) :
    Polygonal (NormedSpace.normalize '' S) := by
  obtain ⟨A,a,b,w⟩ := cube_faces
  have := a.fintype
  obtain ⟨ι,fin,x,y,rfl⟩ := p
  rw [image_iUnion]
  apply Polygonal.iUnion
  intro i
  have e : segment ℝ (x i) (y i) = ⋃ j : A, segment ℝ (x i) (y i) ∩ normFace j.val := by
    apply Subset.antisymm _ (iUnion_subset fun _ => inter_subset_left)
    intro z t
    obtain ⟨L,k,l⟩ := w z
    exact mem_iUnion.mpr ⟨⟨L,k⟩,t,l.ge⟩
  rw [e,image_iUnion]
  exact Polygonal.iUnion _ fun j => face_project j.val (b _ j.property)
    (fun h => m (mem_iUnion.mpr ⟨i,h⟩))

end
end Tame.Poly
end

/-! ## Intrexagon.PolyCone -/
section

/-! # PL extension of a cubical sphere map along rays -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

abbrev dir (x : R3) := NormedSpace.normalize x
def extend (f : R3 → R3) (x : R3) := ‖x‖ • f (dir x)

variable {f g : R3 → R3} {x : R3}

theorem dir_mem (h : x ≠ 0) : dir x ∈ cube := cube_iff.mpr (norm_normalize h)

theorem extend_zero (f : R3 → R3) : extend f 0 = 0 := by simp [extend]

theorem extend_norm (p : MapsTo f cube cube) (x : R3) : ‖extend f x‖ = ‖x‖ := by
  by_cases e : x = 0
  · rw [e,extend_zero]
  rw [extend,norm_smul_of_nonneg (norm_nonneg x),cube_iff.mp (p (dir_mem e)),mul_one]

theorem extend_dir (p : MapsTo f cube cube) (h : x ≠ 0) : dir (extend f x) = f (dir x) := by
  rw [dir,extend,normalize_smul_of_pos (norm_pos_iff.mpr h)]
  exact normalize_eq_self_of_norm_eq_one (cube_iff.mp (p (dir_mem h)))

theorem extend_left (p : MapsTo f cube cube) (l : LeftInvOn g f cube) :
    LeftInverse (extend g) (extend f) := by
  intro x
  by_cases e : x = 0
  · rw [e,extend_zero,extend_zero]
  rw [extend,extend_norm p,extend_dir p e,l (dir_mem e)]
  exact norm_smul_normalize x

theorem dir_cont (e : x ≠ 0) : ContinuousAt dir x :=
  (continuousAt_id.norm.inv₀ (norm_pos_iff.mpr e).ne').smul continuousAt_id

theorem extend_cont (c : ContinuousOn f cube)
    (h : ∀ x, ‖extend f x‖ ≤ ‖x‖) : Continuous (extend f) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases e : y = 0
  · subst y
    apply Metric.continuousAt_iff.mpr
    intro ε a
    refine ⟨ε,a,fun z m => ?_⟩
    rw [extend_zero,dist_zero_right]
    exact (h z).trans_lt (by simpa using m)
  have lim : Tendsto dir (𝓝 y) (𝓝[cube] (dir y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨dir_cont e,(eventually_ne_nhds e).mono fun z h => dir_mem h⟩
  exact continuousAt_id.norm.smul (show ContinuousAt (f ∘ dir) y from
    (c _ (dir_mem e)).tendsto.comp lim)

theorem extend_form (p : Form cube f) : Form univ (extend f) := by
  obtain ⟨A,t,k⟩ := p
  have := t.fintype
  let F (a : A) (x : R3) := a.val.linear x + ‖x‖ • a.val 0
  have i := Writes.ident (univ : Set R3) id
  have h (a : A) : Form univ (F a) :=
    (i.post a.val.linear.toAffineMap).add (i.norm3.act (a.val 0))
  refine Writes.select F h ?_
  intro y _
  by_cases e : y = 0
  · obtain ⟨a,m,_⟩ := k (up (rim 0)) (half_mem (rim_norm _).le abs_one)
    exact ⟨⟨a,m⟩,by simp [F,e,extend_zero]⟩
  obtain ⟨a,m,l⟩ := k _ (dir_mem e)
  refine ⟨⟨a,m⟩,?_⟩
  change extend f y = a.linear y + ‖y‖ • a 0
  rw [extend,l,id_eq,show a (dir y) = a.linear (dir y) + a 0 from congrFun a.decomp _,
    smul_add,← map_smul,dir,norm_smul_normalize]

theorem cone_map (p : Param f cube) (q : Param g cube) (a : LeftInvOn g f cube)
    (b : LeftInvOn f g cube) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ ∀ y, E y = extend f y := by
  let E : R3 ≃ₜ R3 := ⟨⟨extend f,extend g,extend_left p.sub a,extend_left q.sub b⟩,
    extend_cont p.cont (fun x => (extend_norm p.sub x).le),
    extend_cont q.cont (fun x => (extend_norm q.sub x).le)⟩
  exact ⟨E,⟨fun D _ => (extend_form p.pl).mono (subset_univ D),
    fun D _ => (extend_form q.pl).mono (subset_univ D)⟩,fun _ => rfl⟩

theorem Param.inverse {S : Set R3} (p : Param f S) :
    ∃ g, ContinuousOn g S ∧ Form S g ∧ InjOn g S ∧ g '' S = cube ∧
      LeftInvOn g f cube ∧ LeftInvOn f g S := by
  obtain ⟨g,a,b⟩ := p.pair.map_on hemispheres
  obtain ⟨c,w,i,t⟩ := p.pair.transport hemispheres a b
  rw [← p.pair_eq] at c w i t
  rw [← cover_cube] at t
  have l : LeftInvOn g f cube := by
    rw [cover_cube]
    rintro _ (⟨x,m,rfl⟩|⟨x,m,rfl⟩)
    · exact a x m
    exact b x m
  refine ⟨g,c,w,i,t,l,?_⟩
  rw [← p.eq]
  rintro _ ⟨x,m,rfl⟩
  rw [l m]

theorem equator {f : R3 → R3} {d : Plane → R3} (p : Param f cube)
    (h : ∀ z ∈ slab, f (up z) = d z) (a : x ∈ cube) :
    f x ∈ range (d ∘ rim) ↔ x.1 = 0 := by
  have v (s : T) : f (0,rim s) = d (rim s) := by
    rw [← h _ (rim_norm _).le,show up (rim s) = _ from half_eq (mem_range_self _)]
  constructor
  · rintro ⟨s,l⟩
    have m : ((0,rim s) : R3) ∈ cube := by rw [cube_iff,Prod.norm_mk,norm_zero,rim_norm,max_eq_right zero_le_one]
    rw [← p.inj m a ((v s).trans l)]
  intro e
  have k : x.2 ∈ edge := by
    rw [cube_iff,Prod.norm_def,e,norm_zero,max_eq_right (norm_nonneg _)] at a
    exact edge_iff.mpr a
  obtain ⟨s,r⟩ := k
  exact ⟨s,(v s).symm.trans (congrArg f (Prod.ext e.symm r))⟩

theorem Loop.level {L : Set R3} (j : Loop L) (m : L ⊆ cube) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E 0 = 0 ∧
      ∀ y ≠ 0, dir y ∈ L ↔ (E y).1 = 0 := by
  obtain ⟨d,g,t,i,rfl⟩ := cube_round.jordan j m
  obtain ⟨f,p,h,_⟩ := t.param
  rw [← i] at p
  obtain ⟨k,c,w,u,v,l,r⟩ := p.inverse
  have q : Param k cube := ⟨c,u,w,v⟩
  obtain ⟨E,b,e⟩ := cone_map q p r l
  refine ⟨E,b,(e _).trans (extend_zero _),fun y n => ?_⟩
  have z := dir_mem n
  have a := equator p h (q.sub z)
  rw [r z] at a
  rw [a,e,extend,Prod.smul_fst,smul_eq_mul,mul_eq_zero,or_iff_right (norm_ne_zero_iff.mpr n)]

end
end Tame.Poly
end

/-! ## Intrexagon.PolyFan -/
section

/-! # The link of a piecewise affine embedded surface patch -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

theorem finite_connected {X : Type} [TopologicalSpace X] [T1Space X]
    {S : Set X} (p : IsPreconnected S) (q : S.Finite) : S.Subsingleton := by
  intro x h y k
  by_contra n
  have d : S ⊆ {x} ∪ (S \ {x}) := by intro z m; by_cases e : z=x <;> simp [e,m]
  obtain ⟨z,_,e,_,a⟩ := isPreconnected_closed_iff.mp p _ _ isClosed_singleton
    q.sdiff.isClosed d ⟨x,h,rfl⟩ ⟨y,k,k,Ne.symm n⟩
  exact a e

structure Fan (d : Plane → R3) : Prop extends Disk d where
  zero : d 0 = 0
  ray : ∀ x ∈ slab, ∀ t ∈ Icc (0:ℝ) 1, d (t • x) = t • d x

variable {d : Plane → R3} {x y : Plane} {t : ℝ} {z : R3}

theorem scaled_slab (h : x ∈ slab) (a : t ∈ Icc (0:ℝ) 1) : t • x ∈ slab := by
  change ‖t • x‖ ≤ 1
  rw [norm_smul_of_nonneg a.1]
  exact (mul_le_of_le_one_right a.1 h).trans a.2

theorem linear_fan (p : Disk d) {S : Set (Plane →ₗ[ℝ] R3)}
    (b : S.Finite) (m : ∀ x ∈ slab, ∃ L ∈ S, d x = L x) : Fan d := by
  obtain ⟨L,_,e⟩ := m 0 (inner_slab zero_inner)
  have h : d 0 = 0 := e.trans (map_zero L)
  refine ⟨p,h,fun x k t a => ?_⟩
  rcases a.1.eq_or_lt with w|w
  · rw [← w,zero_smul,h,zero_smul]
  let B := Ioc (0:ℝ) 1
  let f (t : ℝ) := t⁻¹ • d (t • x)
  have u : MapsTo (fun t : ℝ => t • x) B slab :=
    fun _ v => scaled_slab k ⟨v.1.le,v.2⟩
  have c : ContinuousOn f B := ((show ContinuousOn (id : ℝ → ℝ) B from continuousOn_id).inv₀ (fun _ y => y.1.ne')).smul
    (p.cont.comp (continuous_id.smul continuous_const).continuousOn u)
  have l : f '' B ⊆ (fun g : Plane →ₗ[ℝ] R3 => g x) '' S := by
    rintro _ ⟨v,i,rfl⟩
    obtain ⟨g,j,r⟩ := m _ (u i)
    refine ⟨g,j,?_⟩
    unfold f
    rw [r,map_smul,inv_smul_smul₀ i.1.ne']
  have g : f t = f 1 := finite_connected (isPreconnected_Ioc.image f c)
    ((b.image _).subset l) (mem_image_of_mem f ⟨w,a.2⟩) (mem_image_of_mem f ⟨one_pos,le_rfl⟩)
  have eq := congrArg (fun z : R3 => t • z) g
  simpa only [f,inv_one,one_smul,smul_inv_smul₀ w.ne'] using eq

def link (d : Plane → R3) := dir ∘ d ∘ rim

theorem Fan.nz (p : Fan d) (a : x ∈ edge) : d x ≠ 0 := by
  intro e
  have z := p.inj (rim_subset_slab a) (inner_slab zero_inner) (e.trans p.zero.symm)
  have := edge_iff.mp a
  simp [z] at this

theorem Fan.lift (p : Fan d) (a : x ∈ edge) (l : ‖z‖ ≤ ‖d x‖) (e : dir (d x) = dir z) :
    ∃ t ∈ Icc (0:ℝ) 1, d (t • x) = z := by
  have h := norm_pos_iff.mpr (p.nz a)
  have k : ‖z‖ / ‖d x‖ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) h.le,(div_le_one h).mpr l⟩
  refine ⟨_,k,?_⟩
  rw [p.ray _ (rim_subset_slab a) _ k,div_eq_mul_inv,mul_smul]
  change ‖z‖ • dir (d x) = z
  rw [e,dir,norm_smul_normalize]

theorem Fan.unique (p : Fan d) (a : x ∈ edge) (b : y ∈ edge) (l : ‖d y‖ ≤ ‖d x‖)
    (e : dir (d x) = dir (d y)) : x = y := by
  obtain ⟨t,h,w⟩ := p.lift a l e
  have k := p.inj (scaled_slab (rim_subset_slab a) h) (rim_subset_slab b) w
  have t1 := congrArg norm k
  rw [norm_smul_of_nonneg h.1,edge_iff.mp a,edge_iff.mp b,mul_one] at t1
  rwa [t1,one_smul] at k

theorem Fan.loop (p : Fan d) : Loop (range (link d)) := by
  have a (s : T) : d (rim s) ≠ 0 := p.nz (mem_range_self _)
  have c : Continuous (link d) := continuous_iff_continuousAt.mpr fun s =>
    (dir_cont (a s)).comp (f := d ∘ rim) p.toDisk.trace.continuous.continuousAt
  have i : Injective (link d) := by
    intro s t h
    rcases le_total ‖d (rim t)‖ ‖d (rim s)‖ with w|w
    · exact rim_inj (p.unique (mem_range_self _) (mem_range_self _) w h)
    exact rim_inj (p.unique (mem_range_self _) (mem_range_self _) w h.symm).symm
  refine ⟨⟨_,c.isClosedEmbedding i,rfl⟩,?_⟩
  rw [link,range_comp]
  exact (project_polygon p.toDisk.poly (by rintro ⟨s,h⟩; exact a s h)).hulls

theorem Fan.link_cube (p : Fan d) : range (link d) ⊆ cube := by
  rintro _ ⟨s,rfl⟩
  exact dir_mem (p.nz (mem_range_self _))

theorem Fan.in_link (p : Fan d) (m : z ∈ d '' slab) (a : z ≠ 0) : dir z ∈ range (link d) := by
  obtain ⟨x,h,rfl⟩ := m
  have b : x ≠ 0 := fun e => a ((congrArg d e).trans p.zero)
  have k : NormedSpace.normalize x ∈ edge := edge_iff.mpr (norm_normalize b)
  obtain ⟨s,e⟩ := k
  refine ⟨s,?_⟩
  change dir (d (rim s)) = dir (d x)
  have r := p.ray (rim s) (rim_norm _).le ‖x‖ ⟨norm_nonneg _,h⟩
  rw [e,norm_smul_normalize] at r
  exact (congrArg dir (congrArg d e)).trans
    ((normalize_smul_of_pos (norm_pos_iff.mpr b) _).symm.trans (congrArg dir r.symm))

theorem Fan.near (p : Fan d) :
    ∀ᶠ y in 𝓝 (0:R3), y ≠ 0 → (y ∈ d '' slab ↔ dir y ∈ range (link d)) := by
  have c : IsCompact edge := isCompact_range rim_cont
  obtain ⟨x,h,k⟩ := c.exists_isMinOn (range_nonempty _) (p.cont.mono rim_subset_slab).norm
  filter_upwards [ball_mem_nhds (0:R3) (norm_pos_iff.mpr (p.nz h))] with y m n
  refine ⟨fun a => p.in_link a n,?_⟩
  rintro ⟨s,e⟩
  rw [mem_ball,dist_zero_right] at m
  obtain ⟨t,l,u⟩ := p.lift (mem_range_self s) (m.le.trans (k (mem_range_self s))) e
  exact ⟨_,scaled_slab (rim_norm _).le l,u⟩

end
end Tame.Poly
end

/-! ## Intrexagon.PolyFlat -/
section

/-! # Local ambient PL charts for embedded polyhedral spheres -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

variable {d : Plane → R3} {D : Set Plane} {S : Set R3} {x : R3}

theorem fan_at_zero (p : Form D d) (c : ContinuousOn d D)
    (i : InjOn d D) (b : D ∈ 𝓝 0) :
    ∃ v, Fan v ∧ ∃ f : Plane → R3, ContinuousOn f slab ∧ InjOn f slab ∧ f 0 = d 0 ∧
      f '' slab ⊆ d '' D ∧ ∀ z, v z = f z - d 0 := by
  obtain ⟨A,a,j⟩ := p
  obtain ⟨r,t,w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem b (active c (mem_of_mem_nhds b) a))
  let f (z : Plane) := d (r • z)
  let v (z : Plane) := f z - d 0
  have u (z : Plane) (l : z ∈ slab) : r • z ∈ closedBall (0:Plane) r := by
    rw [mem_closedBall,dist_zero_right,norm_smul_of_nonneg t.le]
    exact mul_le_of_le_one_right t.le l
  have m : MapsTo (fun z => r • z) slab D := fun _ h => (w (u _ h)).1
  have cf : ContinuousOn f slab := c.comp (continuous_const_smul r).continuousOn m
  have jf : InjOn f slab := i.comp (smul_right_injective _ t.ne').injOn m
  refine ⟨v,?_,f,cf,jf,by simp [f],?_,fun _ => rfl⟩
  · have hd : Form slab f := Form.comp (D := D) (f := d) ⟨A,a,j⟩ ((Writes.ident slab id).smul r) m
    have l : Disk v := ⟨cf.sub continuousOn_const,fun z hz y hy e =>
      jf hz hy (sub_left_inj.mp e),hd.sub (Writes.const slab id _)⟩
    refine linear_fan l (a.image (fun g : Plane →ᵃ[ℝ] R3 => r • g.linear)) ?_
    intro z h
    obtain ⟨g,s,e⟩ := j _ (m h)
    have k : d 0 = g 0 := (w (u _ h)).2 g s (m h) e
    refine ⟨_,mem_image_of_mem _ s,?_⟩
    change d (r • z) - d 0 = r • g.linear z
    rw [e,id_eq,k,show g (r • z) = g.linear (r • z) + g 0 from congrFun g.decomp _,
      map_smul,add_sub_cancel_right]
  rintro _ ⟨z,h,rfl⟩
  exact mem_image_of_mem d (m h)

theorem shift_pl (x : R3) : PL.Both (Homeomorph.subRight x) := by
  constructor
  · exact fun D _ => (Writes.ident D id).sub (Writes.const D id x)
  exact fun D _ => (Writes.ident D id).add (Writes.const D id x)

/-- A single PL parametrized patch in a surface supplies an ambient chart.
Invariance of domain makes its small fan a relative neighborhood. -/
theorem Surface.pl_chart (o : Surface S) (p : Form D d) (c : ContinuousOn d D)
    (i : InjOn d D) (b : D ∈ 𝓝 0) (l : MapsTo d D S) (e : d 0 = x) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ Sides.LocalPlane S E x := by
  have m : x ∈ S := e ▸ l (mem_of_mem_nhds b)
  obtain ⟨v,h,g,a,j,q,w,r⟩ := fan_at_zero p c i b
  rw [e] at q r
  have s : MapsTo g slab S := image_subset_iff.mp (w.trans (image_subset_iff.mpr l))
  have n := o.opens a j s (slab_nhds zero_inner)
  rw [q] at n
  have u : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y-x ∈ v '' slab := by
    filter_upwards [eventually_nhdsWithin_iff.mp n] with y a
    constructor
    · intro k
      obtain ⟨z,t,rfl⟩ := a k
      exact ⟨z,t,r z⟩
    rintro ⟨z,t,b⟩
    rw [r,sub_left_inj] at b
    exact b ▸ s t
  obtain ⟨E,b,z,k⟩ := h.loop.level h.link_cube
  have t : Tendsto (fun y => y-x) (𝓝 x) (𝓝 (0:R3)) := by
    have r : Continuous (fun y => y-x) := continuous_id.sub continuous_const
    simpa only [sub_self] using r.tendsto x
  refine ⟨(Homeomorph.subRight x).trans E,(shift_pl x).trans b,
    by change E (x-x) = 0; rwa [sub_self],?_⟩
  filter_upwards [u,t.eventually h.near] with y a l
  change y ∈ S ↔ (E (y-x)).1 = 0
  by_cases e : y-x = 0
  · rw [e,z,sub_eq_zero.mp e]
    exact iff_of_true m rfl
  exact (a.trans (l e)).trans (k _ e)

theorem Round.chart (p : Round S) (m : x ∈ S) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ Sides.LocalPlane S E x := by
  have o := p.surface
  obtain ⟨f,a⟩ := p
  rw [← a.eq] at m
  obtain ⟨z,h,rfl⟩ := m
  let D := sectionAt z ⁻¹' cube
  have b : D ∈ 𝓝 0 := section_in h
  have k : MapsTo (sectionAt z) D cube := fun _ l => l
  exact o.pl_chart (a.pl.comp ((section_form z).mono (subset_univ _)) k)
    (a.cont.comp (section_cont z).continuousOn k) (a.inj.comp (section_inj z).injOn k)
    b (fun _ l => a.sub (k l)) (congrArg f (section_zero h))

theorem Round.flat (p : Round S) : Sides.Flat S Plane := by
  intro x m
  obtain ⟨E,_,_,k⟩ := p.chart m
  exact ⟨E,k⟩

open Sides
variable {f : R3 → ℝ}

def LevelAt (S : Set R3) (f : R3 → ℝ) (x : R3) :=
  ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ LocalPlane S E x ∧ Coat.Oriented f E x

theorem LevelAt.zero (p : LevelAt S f x) : f x = 0 := by
  obtain ⟨E,_,e,_,m⟩ := p
  have h := Filter.Eventually.self_of_nhds m
  rwa [e,show (0:R3).1 = 0 from rfl,dir_zero] at h

theorem level_of_chart (n : Nearby S f x)
    (c : ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ LocalPlane S E x) :
    LevelAt S f x := by
  obtain ⟨E,b,e,q⟩ := c
  rcases n.unique (fun _ => q.two) q.nearby with j|j
  · exact ⟨E,b,e,q,j⟩
  have g : PL.Both (Homeomorph.neg R3) :=
    ⟨fun D _ => (Writes.ident D id).neg,fun D _ => (Writes.ident D id).neg⟩
  refine ⟨E.trans _,b.trans g,by change -E (x) = 0; rw [e,neg_zero],?_,?_⟩
  · filter_upwards [q] with y i
    change y ∈ S ↔ -(E y).1 = 0
    rw [neg_eq_zero,i]
  filter_upwards [j] with y t
  change f y = Sides.dir (-(E y).1)
  rw [dir_flip]; exact t

theorem Round.level_at (p : Round S) (a : ∀ y, Signed S f y) (m : x ∈ S) :
    LevelAt S f x := level_of_chart (Eventually.of_forall a) (p.chart m)

end
end Tame.Poly
end

/-! ## Intrexagon.PolyBall -/
section

/-! # Relative Schoenflies for a PL sphere in three-space -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section
open scoped OnePoint
variable {S : Set R3} {f : R3 → R3} {x : Plane}

theorem affine_match (a : Plane →ᵃ[ℝ] Plane) (i : Injective a) :
    ∃ E : Plane ≃ₜ Plane, ∀ x, E (a x) = x := by
  have inj := a.linear_injective_iff.mpr i
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj
  let U := (LinearEquiv.ofBijective a.linear ⟨inj,sur⟩).toContinuousLinearEquiv.toHomeomorph
  refine ⟨(Homeomorph.subRight (a 0)).trans U.symm,fun z => ?_⟩
  change U.symm (a z - a 0) = z
  rw [show a z = a.linear z + a 0 from congrFun a.decomp z,add_sub_cancel_right]
  exact U.symm_apply_apply _

theorem top_mem (h : x ∈ slab) : ((1,x) : R3) ∈ cube := by
  rw [cube_iff,Prod.norm_mk,Real.norm_eq_abs,abs_one,max_eq_left h]

theorem top_patch (z : Shell) (a : z.val.1 = 1) (b : z.val.2 ∈ inner) :
    ∀ᶠ y in 𝓝 z, y.val.1 = 1 := by
  have p : 0 < z.val.1 := a.symm ▸ one_pos
  filter_upwards [(continuous_subtype_val.fst.tendsto z).eventually (lt_mem_nhds p),
    (continuous_subtype_val.snd.tendsto z).eventually (isOpen_ball.mem_nhds b)] with y m n
  have j := Brown.unit y
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos m] at j
  exact ((max_choice y.val.1 ‖y.val.2‖).resolve_right
    (fun e => (inner_iff.mp n).ne (e.symm.trans j))).symm.trans j

theorem Param.top (p : Param f S) :
    ∃ (B : Set Plane) (H : R3 ≃ₜ R3), IsOpen B ∧ B.Nonempty ∧ B ⊆ inner ∧
      ∀ y ∈ B, H (f (1,y)) = (0,y) ∧ Sides.LocalPlane S H (f (1,y)) := by
  let d (y : Plane) := f (1,y)
  have t : MapsTo (fun y : Plane => ((1,y):R3)) slab cube := fun _ l => top_mem l
  have w : Disk d :=
    ⟨p.cont.comp (continuous_const.prodMk continuous_id).continuousOn t,
      p.inj.comp (fun _ _ _ _ e => congrArg Prod.snd e) t,
      p.pl.comp ((Writes.const slab id _).prod (Writes.ident slab id)) t⟩
  obtain ⟨E,b,_,q⟩ := p.round.chart (p.sub (top_mem (inner_slab zero_inner)))
  have c := w.cont.continuousAt (slab_nhds zero_inner)
  have s : ∀ᶠ y in 𝓝 (0:Plane), y ∈ inner ∧ Sides.LocalPlane S E (d y) := by
    exact (isOpen_ball.eventually_mem zero_inner).and (c.tendsto.eventually
      (eventually_eventually_nhds.mpr q))
  obtain ⟨D,g,o,m⟩ := _root_.mem_nhds_iff.mp s
  have l : D ⊆ slab := fun _ h => inner_slab (g h).1
  let G (x : Plane) := (E (d x)).2
  have k : Form slab G :=
    (Form.comp (show Form S E from b.1 S p.round.compact) w.pl (p.sub.comp t)).snd
  have z : ContinuousOn G slab := (E.continuous.comp_continuousOn w.cont).snd
  obtain ⟨a,B,j,u,⟨x,h⟩,e⟩ := Form.branch k z o ⟨_,m⟩ l
  have Z (y) (r : y ∈ B) : (E (d y)).1 = 0 :=
    (g (j r)).2.self_of_nhds.mp (p.sub (t (l (j r))))
  have i : Injective a := by
    refine affine_inj (D := B) ?_ (u.mem_nhds h)
    intro y r v n eq
    exact w.inj (l (j r)) (l (j n)) (E.injective
      (Prod.ext ((Z y r).trans (Z v n).symm) ((e r).trans (eq.trans (e n).symm))))
  obtain ⟨F,v⟩ := affine_match a i
  let H := E.trans ((Homeomorph.refl ℝ).prodCongr F)
  refine ⟨B,H,u,⟨x,h⟩,fun _ a => (g (j a)).1,fun y r => ⟨?_,(g (j r)).2⟩⟩
  exact Prod.ext (Z y r) ((congrArg F (e r)).trans (v y))

theorem Param.standard (p : Param f S) : Coat.StandardFace (cube.domRestrict f) := by
  have e : range (cube.domRestrict f) = S := (range_domRestrict _ _).trans p.eq
  have i := (continuousOn_iff_continuous_domRestrict.mp p.cont).isClosedEmbedding
    (fun x y h => Subtype.ext (p.inj x.property y.property h))
  obtain ⟨B,H,u,⟨x,h⟩,s,b⟩ := p.top
  let z : Shell := ⟨(1,x),top_mem (inner_slab (s h))⟩
  refine ⟨i.isEmbedding,by rw [e]; exact p.round.flat,z,H,?_,by rw [e]; exact (b x h).2⟩
  filter_upwards [top_patch z rfl (s h),
    (continuous_subtype_val.snd.tendsto z).eventually (u.mem_nhds h)] with y t a
  refine ⟨t,?_⟩
  change H (f y.val) = _
  exact (congrArg (fun w => H (f w)) (show y.val = (1,y.val.2) from Prod.ext t rfl)).trans (b _ a).1

abbrev World := OnePoint R3

theorem Param.ball (p : Param f S) :
    ∃ H : World ≃ₜ World, ∀ x ∈ cube, H ↑(f x) = ↑x := by
  have r : 1 < Module.finrank ℝ R3 := lt_of_lt_of_le (by decide : 1 < 3) r3_dim
  obtain ⟨H,d⟩ := Coat.schoenflies p.standard r r
  exact ⟨H,fun x h => d ⟨x,h⟩⟩

end
end Tame.Poly
end

/-! ## Intrexagon.BankModel -/
section

/-! # Both sides of the unit sphere in compactified affine space -/
namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}
open WeakSakuma WeakSakuma.Puncture Poly
open scoped OnePoint

theorem LocalSide.image {f : X → Y} (h : LocalSide U x) (e : IsOpenEmbedding f) :
    LocalSide (f '' U) (f x) := by
  intro W m
  obtain ⟨D,b,c,k⟩ := h _ (show f ⁻¹' W ∈ 𝓝 x from e.continuous.tendsto x m)
  obtain ⟨L,i,q⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp k
  refine ⟨f '' D,subset_inter (image_subset_iff.mpr (b.trans inter_subset_left))
    (image_mono (b.trans inter_subset_right)),c.image _ e.continuous.continuousOn,
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_,e.isOpenMap.image_mem_nhds i,?_⟩⟩
  rw [← image_inter e.injective]
  exact image_mono q

theorem Bank.image (p : Bank S U) (e : X ≃ₜ Y) : Bank (e '' S) (e '' U) := by
  refine ⟨e.isOpenMap _ p.opened,p.connected.image _ e.continuous.continuousOn,?_,?_⟩
  · rw [← e.image_closure,p.edge,image_union]
  rintro _ ⟨z,m,rfl⟩
  exact (p.near z m).image e.isOpenEmbedding

theorem Split.image (p : Split S U V) (e : X ≃ₜ Y) : Split (e '' S) (e '' U) (e '' V) :=
  ⟨p.left.image e,p.right.image e,disjoint_image_of_injective e.injective p.sep,
    by rw [← e.image_compl,p.cover,image_union]⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
abbrev rimAt (x : E) (r : ℝ) := OnePoint.some '' sphere x r
abbrev capAt (x : E) (r : ℝ) := OnePoint.some '' ball x r
abbrev farAt (x : E) (r : ℝ) := (OnePoint.some '' closedBall x r)ᶜ

theorem bank_ball (x : E) {r : ℝ} (i : 0 < r) : Bank (rimAt x r) (capAt x r) := by
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball,
    (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn,?_,?_⟩
  · have h : ball x r ∪ sphere x r = closedBall x r := by
      ext y
      simp only [mem_union,mem_ball,mem_sphere,mem_closedBall,le_iff_lt_or_eq]
    rw [capAt,rimAt,← image_union,h]
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed) ?_
    rintro _ ⟨z,k,rfl⟩
    rw [← closure_ball x i.ne'] at k
    exact mem_closure_image OnePoint.continuous_coe.continuousAt k
  rintro _ ⟨z,_,rfl⟩
  apply LocalSide.image (f := OnePoint.some) _ OnePoint.isOpenEmbedding_coe
  intro W k
  obtain ⟨δ,t,w⟩ := Metric.mem_nhds_iff.mp k
  exact ⟨_,inter_subset_inter_left _ w,((convex_ball z δ).inter (convex_ball x r)).isPreconnected,
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z t)) self_mem_nhdsWithin⟩

theorem compact_ball (x : E) {r : ℝ} (i : 0 < r) :
    closure (capAt x r) = OnePoint.some '' closedBall x r := by
  rw [(bank_ball x i).edge,capAt,rimAt,← image_union]
  congr 1

variable [FiniteDimensional ℝ E]

omit [ProperSpace E] in
theorem inversion_fixes (x : E) : EqOn (involution x) id (rimAt x 1) := by
  rintro _ ⟨z,h,rfl⟩
  rw [mem_sphere] at h
  have n : z ≠ x := dist_pos.mp (by rw [h]; exact one_pos)
  change swap x z = ↑z
  rw [swap_of_ne n,invAt,h,inv_one,one_pow,one_smul,sub_add_cancel]

omit [ProperSpace E] in
theorem inversion_swaps (x : E) : involution x '' capAt x 1 = farAt x 1 := by
  ext z
  rw [show involution x '' capAt x 1 = (involution x).symm ⁻¹' capAt x 1 from congrFun (involution x).symm.image_symm _]
  change swap x z ∈ capAt x 1 ↔ z ∈ farAt x 1
  induction z using OnePoint.rec with
  | infty =>
    change (↑x : OnePoint E) ∈ capAt x 1 ↔ _
    simp [capAt,farAt]
  | coe z =>
    rcases eq_or_ne z x with rfl|n
    · simp [capAt,farAt,swap_self]
    rw [swap_of_ne n,capAt,OnePoint.coe_injective.mem_set_image,mem_ball,dist_invAt,
      inv_lt_one₀ (dist_pos.mpr n),farAt,mem_compl_iff,OnePoint.coe_injective.mem_set_image,
      mem_closedBall,not_le]

theorem model (x : E) : Split (rimAt x 1) (capAt x 1) (farAt x 1) := by
  have g := bank_ball x zero_lt_one
  have h := g.image (involution x)
  rw [(inversion_fixes x).image_eq,image_id,inversion_swaps] at h
  refine ⟨g,h,disjoint_left.mpr fun _ m q => q (image_mono ball_subset_closedBall m),?_⟩
  ext z
  induction z using OnePoint.rec with
  | infty => simp [rimAt,capAt,farAt]
  | coe z =>
    simp only [mem_compl_iff,mem_union,rimAt,capAt,farAt,OnePoint.coe_injective.mem_set_image,
      mem_sphere,mem_ball,mem_closedBall,not_le,ne_iff_lt_or_gt]

end
end
end Tame.Banks
end

/-! ## Intrexagon.BankChart -/
section

/-! # Choosing the oriented side of a parametrized sphere -/
namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}
open WeakSakuma WeakSakuma.Puncture Poly
open scoped OnePoint

abbrev box := closedBall (0:R3) 1
abbrev core := ball (0:R3) 1
abbrev base := capAt (0:R3) 1
abbrev equator := rimAt (0:R3) 1
def Standard (S : Set X) : Prop := ∃ H : World ≃ₜ X, H '' equator = S

theorem Split.unique (p : Split S U V) (q : Split S I O) (m : (U ∩ I).Nonempty) :
    U = I ∧ V = O := by
  have e := (q.fills p.left.connected p.miss m).antisymm
    (p.fills q.left.connected q.miss (inter_comm _ _ ▸ m))
  exact ⟨e,compl_injective (p.opposite.symm.trans (by rw [e,q.opposite]))⟩

theorem Standard.split (p : Standard S) : ∃ U V, Split S U V := by
  obtain ⟨H,rfl⟩ := p
  exact ⟨_,_,(model (0:R3)).image H⟩

theorem Standard.at_point (p : Standard S) (m : x ∉ S) : ∃ U V, Split S U V ∧ x ∈ U := by
  obtain ⟨U,V,h⟩ := p.split
  rcases h.out m with i|i
  · exact ⟨U,V,h,i⟩
  exact ⟨V,U,h.swap,i⟩

theorem Standard.orient (p : Standard S) (q : Split S U V) :
    ∃ H : World ≃ₜ X, H '' equator = S ∧ H '' base = U := by
  obtain ⟨H,rfl⟩ := p
  have h := (model (0:R3)).image H
  have a := h.miss
  have b : H ↑(0:R3) ∈ H '' base :=
    mem_image_of_mem H (mem_image_of_mem OnePoint.some (mem_ball_self one_pos))
  rcases q.out (disjoint_left.mp a b) with i|i
  · exact ⟨H,rfl,(h.unique q ⟨_,b,i⟩).1⟩
  refine ⟨(involution (0:R3)).trans H,?_,?_⟩
  · change (H ∘ involution (0:R3)) '' _ = _
    rw [image_comp,(inversion_fixes _).image_eq,image_id]
  change (H ∘ involution (0:R3)) '' _ = _
  rw [image_comp,inversion_swaps]
  exact (h.unique q.swap ⟨_,b,i⟩).2

theorem Standard.map (p : Standard S) (H : X ≃ₜ Y) : Standard (H '' S) := by
  obtain ⟨F,rfl⟩ := p
  exact ⟨F.trans H,image_comp H F equator⟩

theorem standard_round {M : Set R3} (p : Round M) : Standard (OnePoint.some '' M) := by
  obtain ⟨f,k⟩ := p
  obtain ⟨H,t⟩ := k.ball
  have eq : H '' (OnePoint.some '' M) = equator := by
    rw [← k.eq,image_image,image_image]
    exact image_congr t
  exact ⟨H.symm,by rw [← eq,image_image]; simp only [H.symm_apply_apply,image_id']⟩

theorem Standard.chart (p : Standard S) (q : Split S U V) :
    ∃ f : R3 → X, Fit f box (closure U) ∧ Fit f cube S ∧ Fit f core U := by
  obtain ⟨H,m,n⟩ := p.orient q
  let f := H ∘ (OnePoint.some : R3 → World)
  have a := H.continuous.comp OnePoint.continuous_coe
  have b := H.injective.comp OnePoint.coe_injective
  have k : f '' box = closure U := by
    rw [← n,← H.image_closure,compact_ball _ zero_lt_one]
    exact image_comp _ _ _
  have t (D : Set R3) : Fit f D (f '' D) := Fit.inclusion a.continuousOn b.injOn
  exact ⟨f,k ▸ t _,(show f '' cube = S from (image_comp _ _ _).trans m) ▸ t _,
    (show f '' core = U from (image_comp _ _ _).trans n) ▸ t _⟩

theorem solid_complement {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) {r : ℝ} (p : 0 < r) :
    IsPreconnected (capAt x r)ᶜ := by
  have h : (capAt x r)ᶜ = (involution x) '' (OnePoint.some '' closedBall x r⁻¹) := by
    ext z
    rw [show involution x '' (OnePoint.some '' closedBall x r⁻¹) =
      (involution x).symm ⁻¹' (OnePoint.some '' closedBall x r⁻¹)
      from congrFun (involution x).symm.image_symm _]
    change z ∉ capAt x r ↔ swap x z ∈ OnePoint.some '' closedBall x r⁻¹
    induction z using OnePoint.rec with
    | infty =>
      change _ ↔ (↑x : OnePoint E) ∈ _
      simp [capAt,p.le]
    | coe z =>
      rcases eq_or_ne z x with rfl|n
      · simp [capAt,p,swap_self]
      rw [capAt,OnePoint.coe_injective.mem_set_image,mem_ball,not_lt,swap_of_ne n,
        OnePoint.coe_injective.mem_set_image,mem_closedBall,dist_invAt,
        inv_le_inv₀ (dist_pos.mpr n) p]
  rw [h]
  exact ((convex_closedBall _ _).isPreconnected.image _
    OnePoint.continuous_coe.continuousOn).image _ (involution x).continuous.continuousOn

end
end Tame.Banks
end

/-! ## Intrexagon.BankSign -/
section

/-! # Reading complementary sides by a sign in an open chart -/
namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}
open Sides

theorem Split.sign (p : Split S U V) :
    ∃ f : X → ℝ, (∀ x, Signed S f x) ∧ (∀ x ∈ U, f x = 1) ∧ (∀ x ∈ V, f x = -1) := by
  classical
  let f (x : X) := if x ∈ U then (1:ℝ) else if x ∈ V then -1 else 0
  have a (x) (m : x ∈ U) : f x = 1 := ite_eq_left m
  have b (x) (m : x ∈ V) : f x = -1 := by simp [f,disjoint_right.mp p.sep m,m]
  refine ⟨f,fun x => ⟨?_,?_⟩,a,b⟩
  · intro m
    refine ⟨by simp [f,disjoint_right.mp p.miss m,disjoint_right.mp p.swap.miss m],?_,?_⟩
    · intro n
      obtain ⟨y,t,w⟩ := p.left.meet m n
      exact t (a _ w)
    intro n
    obtain ⟨y,t,w⟩ := p.right.meet m n
    exact t (b _ w)
  intro n
  rcases p.out n with m|m
  · exact ⟨Or.inl (a _ m),(p.left.opened.eventually_mem m).mono fun y h => (a y h).trans (a x m).symm⟩
  exact ⟨Or.inr (b _ m),(p.right.opened.eventually_mem m).mono fun y h => (b y h).trans (b x m).symm⟩

theorem open_sign {g : Y → X} (e : IsOpenEmbedding g) {f : X → ℝ} (p : ∀ x, Signed S f x)
    (y : Y) : Signed (g ⁻¹' S) (f ∘ g) y := by
  constructor
  · intro h
    obtain ⟨z,a,b⟩ := (p _).1 h
    refine ⟨z,?_,?_⟩
    · intro n
      obtain ⟨_,k,w⟩ := (a.and_eventually
        (eventually_mem_set.mpr (e.isOpenMap.image_mem_nhds n))).exists
      obtain ⟨t,l,rfl⟩ := w
      exact l k
    intro n
    obtain ⟨_,k,w⟩ := (b.and_eventually
      (eventually_mem_set.mpr (e.isOpenMap.image_mem_nhds n))).exists
    obtain ⟨t,l,rfl⟩ := w
    exact l k
  intro h
  obtain ⟨a,b⟩ := (p (g y)).2 h
  exact ⟨a,(e.continuous.tendsto y).eventually b⟩

end
end Tame.Banks
end

/-! ## Intrexagon.TransTangent -/
section

/-! # Common translation directions of active affine pieces -/
namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

abbrev Piece := R3 →ᵃ[ℝ] R3
abbrev Sub := Submodule ℝ R3
abbrev Code := Piece × Set Piece

def level (a : Piece) : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ Plane).comp a.linear

def locus (k : Code) := {x : R3 | ∀ b ∈ k.2, b x = k.1 x ∧ (b x).1 = 0}

def tangent (k : Code) : Sub where
  carrier := {v | ∀ b ∈ k.2, b.linear v = k.1.linear v ∧ level b v = 0}
  add_mem' := by
    intro v w a b f l
    rw [map_add,map_add,map_add,(a f l).1,(a f l).2,(b f l).1,(b f l).2,zero_add]
    exact ⟨rfl,rfl⟩
  zero_mem' := by intro f l; simp
  smul_mem' := by
    intro r v a f l
    rw [map_smul,map_smul,map_smul,(a f l).1,(a f l).2,smul_zero]
    exact ⟨rfl,rfl⟩

variable {x y z v : R3} {k : Code} {a : Piece} {E : R3 ≃ₜ R3} {S : Set R3}

theorem affine_sub (a : Piece) (x y : R3) : a.linear (x-y) = a x - a y := by
  rw [map_sub,show a x = a.linear x + a 0 from congrFun a.decomp _,
    show a y = a.linear y + a 0 from congrFun a.decomp _,add_sub_add_right_eq_sub]

theorem difference (h : x ∈ locus k) (p : y ∈ locus k) : x-y ∈ tangent k := by
  intro b t
  change b.linear (x-y) = k.1.linear (x-y) ∧ (b.linear (x-y)).1 = 0
  rw [affine_sub,affine_sub,Prod.fst_sub,(h b t).2,(p b t).2,(h b t).1,(p b t).1,sub_zero]
  exact ⟨rfl,rfl⟩

theorem level_dim (h : Injective a) : Module.finrank ℝ (LinearMap.ker (level a)) ≤ 2 := by
  have s := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    (a.linear_injective_iff.mpr h)
  obtain ⟨v,r⟩ := s (1,0)
  have i : LinearMap.ker (level a) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    have l : v ∈ LinearMap.ker (level a) := by rw [e]; exact Submodule.mem_top
    have t : (a.linear v).1 = 0 := l
    rw [r] at t
    exact one_ne_zero t
  have := Submodule.finrank_lt_finrank_of_lt i
  have d : Module.finrank ℝ (⊤ : Sub) = 3 := by rw [finrank_top]; norm_num [R3]
  omega

theorem tangent_le (m : a ∈ k.2) : tangent k ≤ LinearMap.ker (level a) :=
  fun _ h => (h a m).2

structure Fits (S : Set R3) (x : R3) (k : Code) (E : R3 ≃ₜ R3) : Prop where
  pl : PL.Both E
  flat : Sides.LocalPlane S E x
  here : x ∈ locus k
  base : k.1 ∈ k.2
  fin : k.2.Finite
  nice : ∀ a ∈ k.2, Injective a
  near : ∀ᶠ y in 𝓝 x, ∃ b ∈ k.2, E y = b y

theorem Fits.planar (p : Fits S x k E) (d : 2 ≤ Module.finrank ℝ (tangent k)) :
    ∃ L : R3 →ₗ[ℝ] ℝ, tangent k = LinearMap.ker L ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ L (y-x) = 0 := by
  have e (b) (m : b ∈ k.2) : tangent k = LinearMap.ker (level b) :=
    Submodule.eq_of_le_of_finrank_le (tangent_le m) ((level_dim (p.nice _ m)).trans d)
  refine ⟨level k.1,e _ p.base,?_⟩
  filter_upwards [p.flat,p.near] with y t w
  obtain ⟨b,m,r⟩ := w
  rw [t,r,← LinearMap.mem_ker,← e _ p.base,e _ m,LinearMap.mem_ker]
  change (b y).1 = 0 ↔ (b.linear (y-x)).1 = 0
  rw [affine_sub,Prod.fst_sub,(p.here b m).2,sub_zero]

theorem Fits.along (p : Fits S x k E) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, y-z ∈ tangent k → E y - E z = k.1.linear (y-z) := by
  obtain ⟨r,b,t⟩ := Metric.mem_nhds_iff.mp p.near
  refine ⟨_,ball_mem_nhds x b,fun y h z m l => ?_⟩
  let F (w : R3) := E w - k.1.linear (w-z)
  have c : Continuous F := E.continuous.sub
    (k.1.linear.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have g : F '' segment ℝ z y ⊆ (fun a : Piece => a z) '' k.2 := by
    rintro _ ⟨u,q,rfl⟩
    obtain ⟨a,j,e⟩ := t ((convex_ball x r).segment_subset m h q)
    have v : u-z ∈ tangent k := by
      rw [segment_eq_image'] at q
      obtain ⟨s,_,rfl⟩ := q
      rw [add_sub_cancel_left]
      exact (tangent k).smul_mem s l
    exact ⟨a,j,by unfold F; rw [e,← (v a j).1,affine_sub,sub_sub_cancel]⟩
  have w : F y = F z := finite_connected ((convex_segment z y).isPreconnected.image _ c.continuousOn)
    ((p.fin.image _).subset g) (mem_image_of_mem _ (right_mem_segment _ _ _))
      (mem_image_of_mem _ (left_mem_segment _ _ _))
  unfold F at w
  rw [sub_self,map_zero,sub_zero] at w
  rw [← w,sub_sub_cancel]

end
end Tame.Transverse
end

/-! ## Intrexagon.TransFinite -/
section

/-! # Finite tangent data for polygonal spheres -/
namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {S : Set R3} {x : R3} {E : R3 ≃ₜ R3}

theorem fits_near (p : PL.Both E) (m : Sides.LocalPlane S E x) :
    ∃ A : Set Code, A.Finite ∧ ∀ᶠ y in 𝓝 x, y ∈ S → ∃ k ∈ A, Fits S y k E := by
  let D := closedBall x 1
  obtain ⟨F,f,h⟩ := p.1 D (isCompact_closedBall _ _)
  have u : D ⊆ closure (interior D) := by
    rw [show D = closedBall x 1 from rfl,interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero]
  let B := {a ∈ F | Injective a}
  have b : B.Finite := f.sep _
  have w (z) (t : z ∈ D) : ∃ a ∈ B, E z = a z := by
    obtain ⟨a,l,i,r⟩ := invertible_at E.continuous.continuousOn E.injective.injOn u f h z t
    exact ⟨a,⟨l,i⟩,r⟩
  refine ⟨B ×ˢ (𝒫 B),b.prod b.powerset,?_⟩
  filter_upwards [ball_mem_nhds x one_pos,eventually_eventually_nhds.mpr m] with y j q s
  have l : D ∈ 𝓝 y := closedBall_mem_nhds_of_mem j
  have t := mem_of_mem_nhds l
  obtain ⟨a,g,e⟩ := w _ t
  let C := {r ∈ B | E y = r y}
  have k : C ⊆ B := fun _ h => h.1
  refine ⟨(a,C),⟨g,k⟩,p,q,?_,⟨g,e⟩,b.subset k,fun _ r => r.1.2,?_⟩
  · intro r l
    exact ⟨l.2.symm.trans e,by rw [← l.2]; exact q.self_of_nhds.mp s⟩
  filter_upwards [active E.continuous.continuousOn t b,l] with z v i
  obtain ⟨r,j,u⟩ := w _ i
  exact ⟨r,⟨j,v _ j i u⟩,u⟩

def Family (S : Set R3) (A : Set Code) := ∀ x ∈ S, ∃ k ∈ A, ∃ E, Fits S x k E

theorem finite_tangents (p : Round S) : ∃ A : Set Code, A.Finite ∧ Family S A := by
  have t (x : S) : ∃ (A : Set Code) (U : Set R3), A.Finite ∧ IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ U, y ∈ S → ∃ k ∈ A, ∃ E, Fits S y k E := by
    obtain ⟨E,b,_,q⟩ := p.chart x.property
    obtain ⟨A,a,r⟩ := fits_near b q
    obtain ⟨U,s,o,m⟩ := _root_.mem_nhds_iff.mp r
    refine ⟨A,U,a,o,m,fun y h l => ?_⟩
    obtain ⟨k,i,j⟩ := s h l
    exact ⟨k,i,E,j⟩
  choose A U a o m r using t
  obtain ⟨s,q⟩ := p.compact.elim_finite_subcover U o
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,m _⟩)
  refine ⟨⋃ i ∈ (s : Set S), A i,s.finite_toSet.biUnion (fun i _ => a i),?_⟩
  intro x h
  obtain ⟨i,j,u⟩ := mem_iUnion₂.mp (q h)
  obtain ⟨k,b,e⟩ := r i _ u h
  exact ⟨k,mem_iUnion₂.mpr ⟨i,j,b⟩,e⟩

end
end Tame.Transverse
end

/-! ## Intrexagon.TransGeneric -/
section

/-! # Generic displacements and tangent sums -/
namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {S T : Set R3} {x y : R3} {k l : Code}

theorem hyperplane_avoid (L : R3 →ₗ[ℝ] ℝ) (h : L ≠ 0) (c : ℝ) :
    Dense {x | L x ≠ c} := by
  rw [dense_iff_inter_open]
  intro U o m
  obtain ⟨x,t⟩ := m
  by_cases e : L x = c
  · have a : ∃ v, L v ≠ 0 := by
      by_contra! p
      exact h (LinearMap.ext p)
    obtain ⟨v,n⟩ := a
    have w : Continuous (fun r : ℝ => r • v + x) :=
      (continuous_id.smul continuous_const).add continuous_const
    obtain ⟨s,j,p⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually ((w.tendsto 0).eventually
      (show U ∈ 𝓝 ((0:ℝ) • v + x) by simpa using o.mem_nhds t))).exists
    refine ⟨_,p,?_⟩
    change L (s • v + x) ≠ c
    rw [map_add,map_smul,smul_eq_mul,e]
    exact fun l => mul_ne_zero j.ne' n (by linarith)
  exact ⟨x,t,e⟩

def Good (k l : Code) (v : R3) :=
  ∀ x ∈ locus k, ∀ y ∈ locus l, x-y = v → tangent k ⊔ tangent l = ⊤

theorem avoid_pair (k l : Code) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ v ∈ U, Good k l v := by
  by_cases t : tangent k ⊔ tangent l = ⊤
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ _ _ _ _ => t⟩
  rcases (locus k).eq_empty_or_nonempty with a|⟨x,m⟩
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ z h => (notMem_empty z (a ▸ h)).elim⟩
  rcases (locus l).eq_empty_or_nonempty with a|⟨y,n⟩
  · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ _ z h => (notMem_empty z (a ▸ h)).elim⟩
  obtain ⟨L,h,p⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr t)
  refine ⟨{v | L v ≠ L (x-y)},isOpen_ne_fun L.continuous_of_finiteDimensional continuous_const,
    hyperplane_avoid L h _,?_⟩
  intro v b z r w s e
  have a : z-x ∈ tangent k ⊔ tangent l := Submodule.mem_sup_left (difference r m)
  have q : w-y ∈ tangent k ⊔ tangent l := Submodule.mem_sup_right (difference s n)
  have u : L ((z-x)-(w-y)) = 0 := p ((tangent k ⊔ tangent l).sub_mem a q)
  rw [show z-x-(w-y) = (z-w)-(x-y) by abel,map_sub,e,sub_eq_zero] at u
  exact (b u).elim

theorem generic {K B : Set Code} (p : K.Finite) (q : B.Finite) :
    Dense {v | ∀ k ∈ K, ∀ b ∈ B, Good k b v} := by
  have h (M : Set (Code × Code)) (f : M.Finite) :
      Dense {v | ∀ i ∈ M, Good i.1 i.2 v} := by
    induction M,f using Set.Finite.induction_on with
    | empty => simp
    | @insert i M _ _ ih =>
      obtain ⟨U,o,d,s⟩ := avoid_pair i.1 i.2
      refine (d.inter_of_isOpen_left ih o).mono ?_
      rintro v ⟨a,b⟩ j (e|t)
      · subst j; exact s _ a
      exact b _ t
  refine (h (K ×ˢ B) (p.prod q)).mono ?_
  intro v w k a b c
  exact w (k,b) ⟨a,c⟩

theorem generic_fit (p : Round S) (q : Round T) :
    Dense {v | ∀ x ∈ S, ∀ y ∈ T, x-y = v → ∃ k l E F,
      Fits S x k E ∧ Fits T y l F ∧ tangent k ⊔ tangent l = ⊤} := by
  obtain ⟨K,k,w⟩ := finite_tangents p
  obtain ⟨B,b,t⟩ := finite_tangents q
  refine (generic k b).mono ?_
  intro v h x u y j e
  obtain ⟨i,r,E,g⟩ := w _ u
  obtain ⟨l,a,F,f⟩ := t _ j
  exact ⟨i,l,E,F,g,f,h i r l a x g.here y f.here e⟩

theorem one_planar (t : tangent k ⊔ tangent l = ⊤) :
    2 ≤ Module.finrank ℝ (tangent k) ∨ 2 ≤ Module.finrank ℝ (tangent l) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (tangent k) (tangent l)
  rw [t,finrank_top] at h
  have := r3_dim
  omega

theorem unit_along {L : R3 →ₗ[ℝ] ℝ} (p : tangent k = LinearMap.ker L)
    (t : tangent k ⊔ tangent l = ⊤) {a : Piece} (h : a ∈ k.2) (i : Injective a) :
    ∃ v ∈ tangent l, L v = 1 := by
  have n : ¬ tangent l ≤ tangent k := by
    intro u
    rw [sup_eq_left.mpr u] at t
    have e := Submodule.finrank_mono (tangent_le h)
    rw [t,finrank_top] at e
    have := level_dim i
    have := r3_dim
    omega
  obtain ⟨v,b,m⟩ := Set.not_subset.mp (show ¬ (tangent l : Set R3) ⊆ tangent k from n)
  have z : L v ≠ 0 := by rw [p] at m; exact m
  exact ⟨_,(tangent l).smul_mem (L v)⁻¹ b,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ z]⟩

end
end Tame.Transverse
end

/-! ## Intrexagon.TransAlign -/
section

/-! # Aligning a common tangent direction with the second axis -/
namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {x y v : R3} {S : Set R3} {k : Code} {E : R3 ≃ₜ R3}

theorem put_axis {w : Plane} (n : w ≠ 0) :
    ∃ H : Plane ≃L[ℝ] Plane, H w = (1,0) := by
  let a := LinearEquiv.toSpanNonzeroSingleton ℝ Plane w n
  let b := LinearEquiv.toSpanNonzeroSingleton ℝ Plane (1,0) (by simp)
  obtain ⟨L,h⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have f := h (a 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at f
  exact ⟨L.toContinuousLinearEquiv,by simpa [a,b] using f.symm⟩

def second : R3 := (0,1,0)

theorem put_second (a : v.1 = 0) (b : v ≠ 0) :
    ∃ H : R3 ≃L[ℝ] R3, H v = second ∧ ∀ x, (H x).1 = x.1 := by
  have h : v.2 ≠ 0 := fun e => b (Prod.ext a e)
  obtain ⟨A,t⟩ := put_axis h
  exact ⟨(ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A,Prod.ext a t,fun _ => rfl⟩

def Axial (S : Set R3) (x v : R3) (G : R3 ≃ₜ R3) : Prop :=
  PL.Both G ∧ G 0 = 0 ∧ (∀ᶠ z in 𝓝 0, z+x ∈ S ↔ (G z).1 = 0) ∧
    ∃ U ∈ 𝓝 0, ∀ z ∈ U, ∀ w ∈ U, ∀ t : ℝ, z-w = t • v → G z - G w = t • second

theorem Fits.axis (p : Fits S x k E) (m : x ∈ S) (h : v ∈ tangent k) (n : v ≠ 0) :
    ∃ G, Axial S x v G := by
  have a : (k.1.linear v).1 = 0 := (h _ p.base).2
  have j := k.1.linear_injective_iff.mpr (p.nice _ p.base)
  have b : k.1.linear v ≠ 0 := fun e => n (j (e.trans (map_zero _).symm))
  obtain ⟨H,c,w⟩ := put_second a b
  let G := (((Homeomorph.subRight x).symm.trans E).trans
    (Homeomorph.subRight (E x))).trans H.toHomeomorph
  have q (z) : G z = H (E (z+x)-E x) := rfl
  have u : Tendsto (fun z => z+x) (𝓝 0) (𝓝 x) := by
    have t : Continuous (fun z => z+x) := continuous_id.add continuous_const
    simpa only [zero_add] using t.tendsto 0
  refine ⟨G,(((shift_pl x).symm.trans p.pl).trans (shift_pl (E x))).trans (PL.linear H),
    by rw [q,zero_add,sub_self,map_zero],?_,?_⟩
  · filter_upwards [u.eventually p.flat] with z e
    rw [q,w,Prod.fst_sub,p.flat.self_of_nhds.mp m,sub_zero,e]
  obtain ⟨V,l,t⟩ := p.along
  refine ⟨_,u l,fun z r y s d e => ?_⟩
  have i : z+x-(y+x) = d • v := by rw [add_sub_add_right_eq_sub,e]
  have f := t _ r _ s (i.symm ▸ (tangent k).smul_mem d h)
  rw [q,q,← map_sub,sub_sub_sub_cancel_right,f,i,map_smul,map_smul,c]

def shear (f : R3 → ℝ) (x : R3) := (x.1,x.2.1 + f (x.1,0,x.2.2),x.2.2)

theorem shear_pieces {f : R3 → ℝ} (p : PL.Pieces f) : PL.Pieces (shear f) := by
  intro D k
  let y (x : R3) := (x.1,(0:ℝ),x.2.2)
  have a := Writes.ident D id
  have w : Form D y := a.fst.prod ((Writes.const D id _).prod a.snd.snd)
  have c : Continuous y := by unfold y; fun_prop
  have t : Form (y '' D) f := p _ (k.image c)
  exact a.fst.prod ((a.snd.fst.add (t.comp w (mapsTo_image y D))).prod a.snd.snd)

theorem shear_map {f : R3 → ℝ} (c : Continuous f) (p : PL.Pieces f) :
    ∃ H : R3 ≃ₜ R3, PL.Both H ∧ ∀ x, H x = shear f x := by
  have t : PL.Pieces (-f) := fun D k => (show Form D f from p _ k).neg
  let H : R3 ≃ₜ R3 :=
    { toFun := shear f
      invFun := shear (-f)
      left_inv := fun x => by simp [shear]
      right_inv := fun x => by simp [shear]
      continuous_toFun := by unfold shear; fun_prop
      continuous_invFun := by unfold shear; fun_prop }
  exact ⟨H,⟨shear_pieces p,shear_pieces t⟩,fun _ => rfl⟩

end
end Tame.Transverse
end

/-! ## Intrexagon.TransCross -/
section

/-! # Simultaneous straightening at generic intersections -/
namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {x y v : R3} {S T : Set R3} {k l : Code} {E F G : R3 ≃ₜ R3}

theorem Axial.cut (p : Axial S x v G) {L : R3 →ₗ[ℝ] ℝ} (h : L v = 1) :
    ∃ H : R3 ≃ₜ R3, PL.Both H ∧ H 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, (z+x ∈ S ↔ (H z).1 = 0) ∧ (H z).2.1 = L z := by
  obtain ⟨a,b,t,U,q,w⟩ := p
  have c : Continuous (L ∘ G.symm) := L.continuous_of_finiteDimensional.comp G.symm.continuous
  have r : PL.Pieces (L ∘ G.symm) :=
    (PL.Pieces.single L.toAffineMap).comp a.2 G.symm.continuous
  obtain ⟨A,d,e⟩ := shear_map c r
  have j : G.symm 0 = 0 := G.symm_apply_eq.mpr b.symm
  let u (z : R3) := z - (G z).2.1 • v
  have n : Tendsto u (𝓝 0) (𝓝 0) := by
    have i : Continuous u := continuous_id.sub (G.continuous.snd.fst.smul continuous_const)
    simpa [u,b] using i.tendsto 0
  refine ⟨G.trans A,a.trans d,by rw [Homeomorph.trans_apply,b,e]; simp [shear,show G.symm (0,0,0) = 0 from j],?_⟩
  filter_upwards [q,n q,t] with z m l k
  have g := w _ m _ l (G z).2.1 (sub_sub_cancel z _)
  have f : G (z-(G z).2.1 • v) = ((G z).1,0,(G z).2.2) := by
    have eq : G (u z) = G z - (G z).2.1 • second := by rw [← g,sub_sub_cancel]
    refine eq.trans ?_
    ext <;> simp [second]
  rw [Homeomorph.trans_apply,e,shear]
  refine ⟨k,?_⟩
  change (G z).2.1 + L (G.symm ((G z).1,0,(G z).2.2)) = L z
  rw [← f,G.symm_apply_apply,map_sub,map_smul,h,smul_eq_mul,mul_one,add_sub_cancel]

def At (S T : Set R3) (x y : R3) : Prop :=
  ∃ H : R3 ≃ₜ R3, PL.Both H ∧ H 0 = 0 ∧ ∀ᶠ z in 𝓝 (0:R3),
    (z+x ∈ S ↔ (H z).1 = 0) ∧ (z+y ∈ T ↔ (H z).2.1 = 0)

def swap : R3 ≃ₜ R3 :=
  { toFun := fun x => (x.2.1,x.1,x.2.2)
    invFun := fun x => (x.2.1,x.1,x.2.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem swap_pl : PL.Both swap := by
  have t : PL.Pieces swap := by
    intro D _
    have h := Writes.ident D id
    exact h.snd.fst.prod (h.fst.prod h.snd.snd)
  exact ⟨t,t⟩

theorem At.symm (p : At S T x y) : At T S y x := by
  obtain ⟨E,h,e,q⟩ := p
  exact ⟨E.trans swap,h.trans swap_pl,by rw [Homeomorph.trans_apply,e]; rfl,
    q.mono fun _ a => ⟨a.2,a.1⟩⟩

theorem transverse_plane (p : Fits S x k E) (q : Fits T y l F) (b : x ∈ S)
    (t : tangent k ⊔ tangent l = ⊤) (d : 2 ≤ Module.finrank ℝ (tangent l)) : At S T x y := by
  obtain ⟨L,m,n⟩ := q.planar d
  obtain ⟨v,h,r⟩ := unit_along m ((sup_comm _ _).trans t) q.base (q.nice _ q.base)
  have u : v ≠ 0 := fun e => by simp [e] at r
  obtain ⟨G,g⟩ := p.axis b h u
  obtain ⟨H,a,e,w⟩ := g.cut r
  have j : Tendsto (fun z => z+y) (𝓝 0) (𝓝 y) := by
    have c : Continuous (fun z => z+y) := continuous_id.add continuous_const
    simpa only [zero_add] using c.tendsto 0
  refine ⟨H,a,e,?_⟩
  filter_upwards [w,j.eventually n] with z c f
  exact ⟨c.1,by rw [c.2,f,add_sub_cancel_right]⟩

theorem generic_at (p : Round S) (q : Round T) :
    Dense {v | ∀ x ∈ S, ∀ y ∈ T, x-y = v → At S T x y} := by
  refine (generic_fit p q).mono ?_
  intro v h x a y b e
  obtain ⟨k,l,E,F,u,w,r⟩ := h _ a _ b e
  rcases one_planar r with d|d
  · exact (transverse_plane w u b ((sup_comm _ _).trans r) d).symm
  exact transverse_plane u w a r d

end
end Tame.Transverse
end

/-! ## Intrexagon.TransMove -/
section

/-! # Compactly supported PL displacements -/
namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

theorem inverse_both {E : R3 ≃ₜ R3} (h : Form univ E) : PL.Both E := by
  have t := Poly.inverse h E.continuous.continuousOn E.injective.injOn (by simp)
  have u := inverse_map (k := E.symm) t (fun i _ => E.symm_apply_apply i)
  rw [image_univ,E.surjective.range_eq] at u
  exact ⟨fun D _ => h.mono (subset_univ D),fun D _ => u.mono (subset_univ D)⟩

theorem move {f : R3 → ℝ} (p : Form univ f)
    (l : ∀ x y, |f x - f y| ≤ dist x y) {r : ℝ} (t : 0 < r) (a : ∀ x, f x ∈ Icc 0 r)
    (v : R3) (b : ‖v‖ < r) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ ∀ x, E x = x + (f x / r) • v := by
  obtain ⟨E,_,u⟩ := PL.move_along l t a v b
  refine ⟨E,inverse_both ?_,u⟩
  have s : Form univ (fun x => f x / r) :=
    (p.mul r⁻¹).congr (fun x _ => by rw [div_eq_mul_inv,mul_comm])
  exact ((Writes.ident univ id).add (s.act v)).congr fun x _ => (u x).symm

end
end Tame.Transverse
end

/-! ## Intrexagon.TransShield -/
section

/-! # PL cutoffs equal to one constant on a neighborhood of a compact set -/
namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

structure Shield (U : Set R3) (r : ℝ) (f : R3 → ℝ) : Prop where
  pl : Form univ f
  lip : ∀ x y, |f x - f y| ≤ dist x y
  bound : ∀ x, f x ∈ Icc 0 r
  off : ∀ x ∉ U, f x = 0

variable {K U V : Set R3} {d r : ℝ} {f g : R3 → ℝ}

theorem Shield.join (a : Shield U r f) (b : Shield U r g) :
    Shield U r (fun x => max (f x) (g x)) := by
  refine ⟨a.pl.mx b.pl,fun x y => ?_,fun x => ?_,fun x m => ?_⟩
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (a.lip x y) (b.lip x y))
  · exact ⟨le_max_of_le_left (a.bound x).1,max_le (a.bound x).2 (b.bound x).2⟩
  simp [a.off _ m,b.off _ m]

theorem tent (t : 0 < r) (z : R3) (m : ball z (2*r) ⊆ U) :
    ∃ f, Shield U r f ∧ ∀ y ∈ ball z r, f y = r := by
  let f (x) := min r (max 0 (2*r - dist x z))
  have h : Form univ (fun x => dist x z) := by
    simp only [dist_eq_norm]
    exact ((Writes.ident univ id).sub (Writes.const univ id z)).norm3
  refine ⟨f,⟨(Writes.const univ id r).mn ((Writes.const univ id 0).mx
    ((Writes.const univ id (2*r)).sub h)),?_,?_,?_⟩,?_⟩
  · intro x y
    unfold f
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [sub_sub_sub_cancel_left]
    exact (abs_dist_sub_le _ _ _).trans_eq (dist_comm _ _)
  · exact fun x => ⟨le_min t.le (le_max_left _ _),min_le_left _ _⟩
  · intro x b
    have k : 2*r ≤ dist x z := le_of_not_gt (fun i => b (m i))
    exact (congrArg (min r) (max_eq_left (sub_nonpos.mpr k))).trans (min_eq_right t.le)
  intro y a
  exact min_eq_left (le_max_of_le_right (by linarith [mem_ball.mp a]))

theorem tents (p : 0 < r) {A : Set R3} (h : A.Finite) (m : ∀ x ∈ A, ball x (2*r) ⊆ U) :
    ∃ f, Shield U r f ∧ ∀ y ∈ ⋃ x ∈ A, ball x r, f y = r := by
  induction A,h using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => 0,⟨Writes.const _ _ _,by simp,
      fun _ => ⟨le_rfl,p.le⟩,fun _ _ => rfl⟩,by simp⟩
  | @insert z A _ _ ih =>
    obtain ⟨f,a,q⟩ := ih (fun x i => m x (mem_insert_of_mem _ i))
    obtain ⟨g,b,t⟩ := tent p z (m z (mem_insert _ _))
    refine ⟨_,a.join b,fun y i => ?_⟩
    rw [biUnion_insert] at i
    rcases i with i|i
    · exact (congrArg (max (f y)) (t _ i)).trans (max_eq_right (a.bound _).2)
    rw [q _ i,max_eq_left (b.bound _).2]

theorem shield (k : IsCompact K) (o : IsOpen U) (m : K ⊆ U) :
    ∃ r > 0, ∃ V f, IsOpen V ∧ K ⊆ V ∧ Shield U r f ∧ ∀ y ∈ V, f y = r := by
  obtain ⟨d,t,s⟩ := k.exists_thickening_subset_open o m
  let r := d/2
  have p : 0 < r := half_pos t
  obtain ⟨A,sub,h,cover⟩ := k.elim_finite_subcover_image (b := K) (c := fun x => ball x r)
    (fun _ _ => isOpen_ball) (fun x l => mem_iUnion₂.mpr ⟨x,l,mem_ball_self p⟩)
  obtain ⟨f,b,c⟩ := tents p h fun x hx y hy => s (mem_thickening_iff.mpr
    ⟨x,sub hx,(mem_ball.mp hy).trans_eq (by unfold r; ring)⟩)
  exact ⟨r,p,_,f,isOpen_biUnion fun _ _ => isOpen_ball,cover,b,c⟩

theorem Shield.translate (q : Shield U r f) (a : ∀ x ∈ V, f x = r) (t : 0 < r)
    {v : R3} (h : ‖v‖ < r) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ EqOn E id Uᶜ ∧ (∀ x ∈ V, E x = x+v) ∧
      (∀ x, dist (E x) x ≤ ‖v‖) ∧ (∀ x, ∃ u ∈ Icc (0:ℝ) 1, E x = x + u • v) := by
  obtain ⟨E,p,e⟩ := move q.pl q.lip t q.bound v h
  have b (x) : f x / r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (q.bound x).1 t.le,(div_le_one t).mpr (q.bound x).2⟩
  refine ⟨E,p,fun x m => ?_,fun x m => ?_,fun x => ?_,fun x => ⟨_,b x,e x⟩⟩
  · simp [e,q.off x m]
  · rw [e,a _ m,div_self t.ne',one_smul]
  rw [e,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (b x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (b x).2

end
end Tame.Transverse
end

/-! ## Intrexagon.TransPosition -/
section

/-! # Transverse position, relative to any closed set missing the intersection -/
namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {U V S T A B : Set R3} {x y v : R3} {E : R3 ≃ₜ R3}

def Cross (S T : Set R3) := ∀ x ∈ S ∩ T, At S T x x

theorem At.chart (q : At S T x x) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧
      ∀ᶠ z in 𝓝 x, (z ∈ S ↔ (E z).1 = 0) ∧ (z ∈ T ↔ (E z).2.1 = 0) := by
  obtain ⟨G,p,t,k⟩ := q
  have u : Tendsto (fun z => z-x) (𝓝 x) (𝓝 0) := by
    have c : Continuous (fun z => z-x) := continuous_id.sub continuous_const
    simpa only [sub_self] using c.tendsto x
  refine ⟨(Homeomorph.subRight x).trans G,(shift_pl x).trans p,
    (congrArg G (sub_self _)).trans t,?_⟩
  filter_upwards [u.eventually k] with z m
  rw [sub_add_cancel] at m
  exact m

theorem At.change (q : At S T x x)
    (a : ∀ᶠ z in 𝓝 x, z ∈ S ↔ z ∈ A) (b : ∀ᶠ z in 𝓝 x, z ∈ T ↔ z ∈ B) :
    At A B x x := by
  obtain ⟨G,p,t,k⟩ := q
  have u : Tendsto (fun z => z+x) (𝓝 0) (𝓝 x) := by
    have c : Continuous (fun z => z+x) := continuous_id.add continuous_const
    simpa only [zero_add] using c.tendsto 0
  refine ⟨G,p,t,?_⟩
  filter_upwards [u.eventually a,u.eventually b,k] with z j i m
  exact ⟨j.symm.trans m.1,i.symm.trans m.2⟩

theorem At.shift (q : At S T x y) (a : V ∈ 𝓝 y)
    (h : ∀ z ∈ V, E z = z+v) (r : x = y+v) : At S (E '' T) x x := by
  have u : Tendsto (fun z => z+y) (𝓝 0) (𝓝 y) := by
    have c : Continuous (fun z => z+y) := continuous_id.add continuous_const
    simpa only [zero_add] using c.tendsto 0
  obtain ⟨G,p,t,k⟩ := q
  refine ⟨G,p,t,?_⟩
  filter_upwards [u a,k] with z i m
  refine ⟨m.1,?_⟩
  rw [← m.2,show z+x = E (z+y) by rw [h _ i,add_assoc,r]]
  exact E.injective.mem_set_image

theorem position (p : Round S) (q : Round T) (o : IsOpen U) (l : S ∩ T ⊆ U) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ EqOn E id Uᶜ ∧ Cross S (E '' T) := by
  obtain ⟨r,t,V,f,a,m,w,h⟩ := shield (p.compact.inter_right q.compact.isClosed) o l
  have b : T \ V ⊆ Sᶜ := fun _ e n => e.2 (m ⟨n,e.1⟩)
  obtain ⟨δ,j,k⟩ := (q.compact.diff a).exists_thickening_subset_open p.compact.isClosed.isOpen_compl b
  obtain ⟨v,g,i⟩ := (generic_at p q).exists_mem_open isOpen_ball
    ⟨0,mem_ball_self (lt_min t j)⟩
  rw [mem_ball,dist_zero_right,lt_min_iff] at i
  obtain ⟨E,u,e,d,z,_⟩ := w.translate h t i.1
  refine ⟨E,u,e,?_⟩
  rintro _ ⟨s,y,c,rfl⟩
  have yv : y ∈ V := by
    by_contra n
    exact k (mem_thickening_iff.mpr ⟨y,⟨c,n⟩,(z _).trans_lt i.2⟩) s
  exact (g _ s y c (by rw [d _ yv,add_sub_cancel_left])).shift (a.mem_nhds yv) d (d _ yv)

theorem fixed_germ (h : EqOn E id Uᶜ) (m : x ∉ closure U) (S : Set R3) :
    ∀ᶠ z in 𝓝 x, z ∈ E '' S ↔ z ∈ S := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds m] with z n
  have e : E z = z := h (show z ∉ U from fun k => n (subset_closure k))
  exact ⟨by rintro ⟨y,l,t⟩; rwa [← E.injective (t.trans e.symm)],fun b => ⟨z,b,e⟩⟩

end
end Tame.Transverse

namespace Tame.Poly
open Set WeakSakuma

theorem Round.image {S : Set R3} {E : R3 ≃ₜ R3} (p : Round S) (h : PL.Both E) : Round (E '' S) := by
  have w : Form S E := h.1 _ p.compact
  obtain ⟨f,a⟩ := p
  exact ⟨E ∘ f,E.continuous.comp_continuousOn a.cont,E.injective.injOn.comp a.inj (mapsTo_univ _ _),
    w.comp a.pl a.sub,by rw [image_comp,a.eq]⟩

end Tame.Poly
end

/-! ## Intrexagon.EdgeDirections -/
section

/-! # Rays and local degree in a polygonal set -/
namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K : Set R3} {x y z u v a b p : R3}

def ray (x y : R3) := Poly.dir (y-x)
def ways (K : Set R3) (x : R3) := {u | ∃ y ≠ x, segment ℝ x y ⊆ K ∧ ray x y = u}

theorem ray_point (h : x ∈ segment ℝ a b) (n : x ≠ a) :
    ∃ t ∈ Ioc (0:ℝ) 1, x = a + t • (b-a) := by
  rw [segment_eq_image'] at h
  obtain ⟨t,⟨m,k⟩,rfl⟩ := h
  exact ⟨t,⟨m.lt_of_ne (by intro e; simp [← e] at n),k⟩,rfl⟩

theorem ray_eq (h : x ∈ segment ℝ a b) (n : x ≠ a) : ray a x = ray a b := by
  obtain ⟨t,m,rfl⟩ := ray_point h n
  rw [ray,add_sub_cancel_left,Poly.dir,normalize_smul_of_pos m.1]
  rfl

theorem ray_opp (a b : R3) : ray b a = -ray a b := by
  rw [ray,← neg_sub,Poly.dir,normalize_neg]
  rfl

theorem ray_back (h : x ∈ segment ℝ a b) (n : x ≠ a) : ray x a = ray b a := by
  rw [ray_opp,ray_eq h n,ray_opp a b]

theorem ray_distinct (k : x ∈ segment ℝ a b) (m : x ≠ a) (n : x ≠ b) :
    ray x a ≠ ray x b := by
  rw [ray_back k m,ray_back (show x ∈ segment ℝ b a by rwa [segment_symm]) n,ray_opp a b]
  intro e
  have z := neg_eq_self.mp e
  have j : b-a = 0 := (normalize_eq_zero_iff _).mp z
  rw [sub_eq_zero.mp j,segment_same,mem_singleton_iff] at k
  exact m k

theorem closer (n : y ≠ x) (h : ray x y = ray x z) (l : ‖y-x‖ < ‖z-x‖) :
    y ∈ openSegment ℝ x z := by
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr n)
  have q := p.trans l
  rw [openSegment_eq_image']
  refine ⟨‖y-x‖ / ‖z-x‖,⟨div_pos p q,(div_lt_one q).mpr l⟩,?_⟩
  dsimp only
  rw [div_eq_mul_inv,mul_smul]
  change x + ‖y-x‖ • ray x z = _
  rw [← h,ray,Poly.dir,norm_smul_normalize,add_sub_cancel]

theorem same_endpoint (a : y ≠ x) (b : z ≠ x) (h : ray x y = ray x z)
    (m : y ∉ openSegment ℝ x z) (n : z ∉ openSegment ℝ x y) : y = z := by
  rcases lt_trichotomy ‖y-x‖ ‖z-x‖ with t|t|t
  · exact (m (closer a h t)).elim
  · have w := congrArg (fun v : R3 => ‖y-x‖ • v) h
    change ‖y-x‖ • NormedSpace.normalize (y-x) = ‖y-x‖ • NormedSpace.normalize (z-x) at w
    rw [norm_smul_normalize,t,norm_smul_normalize] at w
    exact sub_left_inj.mp w
  exact (n (closer b h.symm t)).elim

theorem initial (h : x ∈ segment ℝ a b) (n : x ≠ a) :
    openSegment ℝ x a ⊆ openSegment ℝ a b := by
  obtain ⟨t,m,rfl⟩ := ray_point h n
  rw [openSegment_symm,openSegment_eq_image',openSegment_eq_image']
  rintro _ ⟨s,k,rfl⟩
  refine ⟨s*t,⟨mul_pos k.1 m.1,(mul_le_of_le_one_right k.1.le m.2).trans_lt k.2⟩,?_⟩
  dsimp only
  rw [add_sub_cancel_left,smul_smul]

theorem point_near (h : y ≠ x) {U : Set R3} (k : U ∈ 𝓝 x) :
    ∃ z ∈ segment ℝ x y, z ∈ U ∧ z ≠ x := by
  have c : Continuous (fun s : ℝ => x + s • (y-x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨s,t,a,m⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((eventually_lt_nhds one_pos).and ((c.tendsto 0).eventually (show U ∈ 𝓝 (x + (0:ℝ) • (y-x)) by simpa)))).exists
  rw [segment_eq_image']
  exact ⟨_,⟨s,⟨t.le,a.le⟩,rfl⟩,m,by simpa using (smul_ne_zero t.ne' (sub_ne_zero.mpr h))⟩

end
end Tame.Edges
end

/-! ## Intrexagon.EdgeElbow -/
section

/-! # Exactly two directions at an intersection, including a bend -/
namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K : Set R3} {x y z u v a b p : R3}

structure Elbow (K : Set R3) (x a b : R3) : Prop where
  left : a ≠ x
  right : b ≠ x
  apart : ray x a ≠ ray x b
  l : segment ℝ x a ⊆ K
  r : segment ℝ x b ⊆ K
  cover : segment ℝ x a ∪ segment ℝ x b ∈ 𝓝[K] x

theorem Elbow.two (e : Elbow K x a b) : ways K x = {ray x a,ray x b} := by
  apply Subset.antisymm
  · rintro _ ⟨y,h,l,rfl⟩
    obtain ⟨U,m,t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e.cover
    obtain ⟨z,i,j,n⟩ := point_near h m
    rw [← ray_eq i n]
    exact (t ⟨j,l i⟩).imp (fun k => ray_eq k n) (fun k => ray_eq k n)
  rintro v (rfl|k)
  · exact ⟨a,e.left,e.l,rfl⟩
  exact ⟨b,e.right,e.r,(show v = ray x b from k).symm⟩

variable {f : ℝ → R3}

theorem straight_side (c : Continuous f) (w : PL.Pieces f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, f (t*r) = f 0 + t • (f r - f 0) := by
  let U := closedBall (0:ℝ) 1
  obtain ⟨A,a,k⟩ := w U (isCompact_closedBall _ _)
  have z : U ∈ 𝓝 (0:ℝ) := closedBall_mem_nhds _ one_pos
  obtain ⟨δ,d,p⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem z (Poly.active c.continuousOn (mem_of_mem_nhds z) a))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds d)] with r m j t i
  have h : 0 < r := m
  have b : r < δ := j
  rcases i.1.eq_or_lt with l|l
  · rw [← l,zero_mul,zero_smul,add_zero]
  let F (s : ℝ) := s⁻¹ • (f (s*r)-f 0)
  let B := Ioc (0:ℝ) 1
  have o : ContinuousOn F B :=
    ((show ContinuousOn (id : ℝ → ℝ) B from continuousOn_id).inv₀ (fun _ x => x.1.ne')).smul
      ((c.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn
  have q : F '' B ⊆ (fun a : ℝ →ᵃ[ℝ] R3 => a.linear r) '' A := by
    rintro _ ⟨s,u,rfl⟩
    have g : s*r ∈ closedBall (0:ℝ) δ := by
      rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg (mul_nonneg u.1.le h.le)]
      exact (mul_le_of_le_one_left h.le u.2).trans b.le
    obtain ⟨a,v,t⟩ := k _ (p g).1
    have e : f 0 = a 0 := (p g).2 a v (p g).1 t
    have y : a (s*r) = s • a.linear r + a 0 := by
      rw [show a (s*r) = a.linear (s*r) + a 0 from congrFun a.decomp _,← smul_eq_mul,map_smul]
    exact ⟨a,v,by unfold F; rw [t,y,e,add_sub_cancel_right,inv_smul_smul₀ u.1.ne']⟩
  have e : F t = F 1 := finite_connected (isPreconnected_Ioc.image F o) ((a.image _).subset q)
    (mem_image_of_mem F ⟨l,i.2⟩) (mem_image_of_mem F ⟨one_pos,le_rfl⟩)
  have r := congrArg (fun z : R3 => t • z) e
  simp only [F,inv_one,one_mul,one_smul,smul_inv_smul₀ l.ne'] at r
  exact eq_add_of_sub_eq' r

theorem straight_image {r : ℝ} (p : 0 < r)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f (t*r) = f 0 + t • (f r - f 0)) :
    f '' Icc 0 r = segment ℝ (f 0) (f r) := by
  rw [segment_eq_image']
  apply Subset.antisymm
  · rintro _ ⟨s,m,rfl⟩
    refine ⟨s/r,⟨div_nonneg m.1 p.le,(div_le_one p).mpr m.2⟩,?_⟩
    dsimp only
    rw [← h _ ⟨div_nonneg m.1 p.le,(div_le_one p).mpr m.2⟩,div_mul_cancel₀ _ p.ne']
  rintro _ ⟨s,m,rfl⟩
  exact ⟨s*r,⟨mul_nonneg m.1 p.le,mul_le_of_le_one_left p.le m.2⟩,h s m⟩

theorem elbow_of_param (c : Continuous f) (i : Injective f) (w : PL.Pieces f) (m : f 0 = x)
    (l : ∀ᶠ s in 𝓝 0, f s ∈ K)
    (g : ∀ U ∈ 𝓝 (0:ℝ), f '' U ∈ 𝓝[K] x) : ∃ a b, Elbow K x a b := by
  have k : PL.Pieces (fun t : ℝ => f (-t)) :=
    w.comp (PL.Pieces.single (-(AffineMap.id ℝ ℝ))) continuous_neg
  obtain ⟨δ,d,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp l
  have j0 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have j1 : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Iio δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds d)
  obtain ⟨r,h,j,a,b⟩ := (j0.and (j1.and
      ((straight_side c w).and (straight_side (c.comp continuous_neg) k)))).exists
  have p : 0 < r := h
  have t : r < δ := j
  let B := Icc (-r) r
  have sub : f '' B ⊆ K := by
    rintro _ ⟨z,m,rfl⟩
    exact u (by rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]; constructor <;> linarith [m.1,m.2])
  have q := straight_image p a
  have s := straight_image (f := fun t => f (-t)) p b
  simp only [neg_zero] at s
  have eq : f '' B = segment ℝ x (f r) ∪ segment ℝ x (f (-r)) := by
    rw [← m,← q,← s]
    ext z
    simp only [mem_union,mem_image,B,mem_Icc]
    constructor
    · rintro ⟨v,⟨y,b⟩,rfl⟩
      rcases le_total 0 v with e|e
      · exact Or.inl ⟨v,⟨e,b⟩,rfl⟩
      exact Or.inr ⟨-v,⟨by linarith,by linarith⟩,by rw [neg_neg]⟩
    rintro (⟨v,⟨y,b⟩,rfl⟩|⟨v,⟨y,b⟩,rfl⟩)
    · exact ⟨v,⟨by linarith,b⟩,rfl⟩
    exact ⟨-v,⟨by linarith,by linarith⟩,rfl⟩
  rw [eq] at sub
  have n : f r ≠ x := m ▸ i.ne p.ne'
  have z : f (-r) ≠ x := m ▸ i.ne (neg_ne_zero.mpr p.ne')
  refine ⟨_,_,n,z,?_,subset_union_left.trans sub,subset_union_right.trans sub,
    eq ▸ g B (Icc_mem_nhds (by linarith) p)⟩
  intro e
  apply (show r ≠ -r by linarith)
  apply i
  apply same_endpoint n z e
  · intro v
    rw [← m] at v
    obtain ⟨l,k,w⟩ := s.symm ▸ (openSegment_subset_segment ℝ _ _ v)
    have t : -l = r := i w
    linarith [k.1]
  intro v
  rw [← m] at v
  obtain ⟨l,k,w⟩ := q.symm ▸ (openSegment_subset_segment ℝ _ _ v)
  have t := i w
  linarith [k.1]

end
end Tame.Edges
end

/-! ## Intrexagon.EdgeWire -/
section

/-! # A compact transverse intersection has a finite cover by straight edges -/
namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K M : Set R3} {x y z u v a b p : R3}

def Wire (K : Set R3) := ∀ x ∈ K, ∃ a b, Elbow K x a b

def line (t : ℝ) : R3 := (0,0,t)

theorem wire {S D : Set R3} (h : Cross S D) : Wire (S ∩ D) := by
  intro x m
  obtain ⟨E,p,z,q⟩ := (h x m).chart
  have c : Continuous line := by unfold line; fun_prop
  have w : PL.Pieces line := by
    intro A _
    have t := Writes.const A (id : ℝ → ℝ) (0:ℝ)
    exact t.prod (t.prod (Writes.ident A id))
  have e : (E.symm ∘ line) 0 = x := E.symm_apply_eq.mpr z.symm
  have t := E.symm.continuous.comp c
  refine elbow_of_param t (E.symm.injective.comp (fun a b k => congrArg (fun z : R3 => z.2.2) k))
    (p.2.comp w c) e ?_ ?_
  · have a := t.tendsto 0
    rw [e] at a
    filter_upwards [a.eventually q] with y k
    rw [mem_inter_iff,k.1,k.2,comp_apply,E.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  intro U r
  have a : Tendsto (fun y => (E y).2.2) (𝓝 x) (𝓝 0) := by
    have j := E.continuous.snd.snd.tendsto x
    rw [z] at j
    exact j
  filter_upwards [self_mem_nhdsWithin,q.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (a r)] with y b k i
  have e : line (E y).2.2 = E y := Prod.ext (k.1.mp b.1).symm (Prod.ext (k.2.mp b.2).symm rfl)
  exact ⟨_,i,by rw [comp_apply,e,E.symm_apply_apply]⟩

structure Marked (K M : Set R3) : Prop where
  finite : M.Finite
  wire : Wire K
  cover : ∀ x ∈ K, ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ segment ℝ a b ⊆ K ∧ x ∈ segment ℝ a b

theorem Wire.marked (h : Wire K) (c : IsCompact K) : ∃ M, Marked K M := by
  have g (x : K) : ∃ a b U, Elbow K x.val a b ∧ IsOpen U ∧ x.val ∈ U ∧
      U ∩ K ⊆ segment ℝ x.val a ∪ segment ℝ x.val b := by
    obtain ⟨a,b,q⟩ := h x.val x.property
    obtain ⟨V,v,r⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp q.cover
    obtain ⟨U,t,o,m⟩ := _root_.mem_nhds_iff.mp v
    exact ⟨a,b,U,q,o,m,fun y l => r ⟨t l.1,l.2⟩⟩
  choose f g U l o t w using g
  obtain ⟨s,v⟩ := c.elim_finite_subcover U o
    (fun x k => mem_iUnion.mpr ⟨⟨x,k⟩,t _⟩)
  let A := (s : Set K)
  have b : A.Finite := s.finite_toSet
  refine ⟨Subtype.val '' A ∪ (f '' A ∪ g '' A),⟨(b.image _).union ((b.image _).union (b.image _)),h,?_⟩⟩
  intro x k
  obtain ⟨i,j,u⟩ := mem_iUnion₂.mp (v k)
  have a : i ∈ A := j
  refine ⟨i.val,Or.inl (mem_image_of_mem _ a),?_⟩
  rcases w _ ⟨u,k⟩ with m|m
  · exact ⟨f i,Or.inr (Or.inl (mem_image_of_mem _ a)),(l _).left.symm,(l _).l,m⟩
  exact ⟨g i,Or.inr (Or.inr (mem_image_of_mem _ a)),(l _).right.symm,(l _).r,m⟩

end
end Tame.Edges
end

/-! ## Intrexagon.EdgeSplit -/
section

/-! # Dividing straight intervals at a finite list of marked points -/
namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K M : Set R3} {x y z u v a b p : R3}

structure Clear (K M : Set R3) (a b : R3) : Prop where
  left : a ∈ M
  right : b ∈ M
  ne : a ≠ b
  sub : segment ℝ a b ⊆ K
  free : Disjoint (openSegment ℝ a b) M

theorem Clear.symm (w : Clear K M a b) : Clear K M b a :=
  ⟨w.right,w.left,w.ne.symm,by rw [segment_symm]; exact w.sub,
    by rw [openSegment_symm]; exact w.free⟩

theorem gap {C : Set ℝ} (f : C.Finite) (a : 0 ∈ C) (b : 1 ∈ C) {t : ℝ}
    (m : t ∈ Icc (0:ℝ) 1) : ∃ s ∈ C, ∃ u ∈ C, s < u ∧ t ∈ Icc s u ∧ Disjoint (Ioo s u) C := by
  rcases m.2.eq_or_lt with l|l
  · obtain ⟨s,k⟩ := (f.inter_of_left (Iio 1)).isCompact.exists_isGreatest ⟨0,a,show (0:ℝ) < 1 from zero_lt_one⟩
    refine ⟨s,k.1.1,1,b,k.1.2,l.symm ▸ right_mem_Icc.mpr (le_of_lt k.1.2),?_⟩
    exact disjoint_left.mpr (fun _ p q => (k.2 ⟨q,p.2⟩).not_gt p.1)
  obtain ⟨s,k⟩ := (f.inter_of_left (Iic t)).isCompact.exists_isGreatest ⟨0,a,m.1⟩
  obtain ⟨u,j⟩ := (f.inter_of_left (Ioi t)).isCompact.exists_isLeast ⟨1,b,l⟩
  have e : s ≤ t := k.1.2
  have d : t < u := j.1.2
  refine ⟨s,k.1.1,u,j.1.1,e.trans_lt d,⟨e,d.le⟩,disjoint_left.mpr ?_⟩
  intro v h r
  rcases le_or_gt v t with p|p
  · exact h.1.not_ge (k.2 ⟨r,p⟩)
  exact h.2.not_ge (j.2 ⟨r,p⟩)

theorem Marked.clear (p : Marked K M) (h : x ∈ K) :
    ∃ a b, Clear K M a b ∧ x ∈ segment ℝ a b := by
  obtain ⟨a,i,b,j,n,s,l⟩ := p.cover _ h
  let g : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap a b
  have e : Injective g := AffineMap.lineMap_injective _ n
  rw [segment_eq_image_lineMap] at l s
  obtain ⟨t,k,rfl⟩ := l
  let C := g ⁻¹' M ∩ Icc 0 1
  have f : C.Finite := (p.finite.preimage e.injOn).inter_of_left _
  obtain ⟨v,r,w,q,u,y,m⟩ := gap f
    ⟨by simpa [g],left_mem_Icc.mpr zero_le_one⟩ ⟨by simpa [g],right_mem_Icc.mpr zero_le_one⟩ k
  refine ⟨g v,g w,⟨r.1,q.1,e.ne u.ne,?_,?_⟩,?_⟩
  · rw [← image_segment,segment_eq_Icc u.le]
    exact (image_mono (Icc_subset_Icc r.2.1 q.2.2)).trans s
  · rw [← image_openSegment,openSegment_eq_Ioo u]
    apply disjoint_left.mpr
    rintro _ ⟨z,d,rfl⟩ zM
    exact disjoint_left.mp m d ⟨zM,r.2.1.trans d.1.le,d.2.le.trans q.2.2⟩
  rw [← image_segment,segment_eq_Icc u.le]
  exact mem_image_of_mem g y

theorem Clear.no_mark (h : Clear K M a b) (r : x ∈ segment ℝ a b) (m : x ∈ M) :
    x = a ∨ x = b := by
  by_contra! k
  exact disjoint_left.mp h.free (mem_openSegment_of_ne_left_right k.1.symm k.2.symm r) m

theorem Clear.unmarked (h : Clear K M a b) (r : x ∈ segment ℝ a b) (k : x ≠ a) :
    Disjoint (openSegment ℝ x a) M := h.free.mono_left (initial r k)

theorem Clear.equal (h : Clear K M a b) (m : Clear K M u v)
    (r : x ∈ segment ℝ a b) (k : x ≠ a) (j : x ∈ segment ℝ u v) (z : x ≠ u)
    (l : ray x a = ray x u) : a = u :=
  same_endpoint k.symm z.symm l
    (fun t => disjoint_left.mp (m.unmarked j z) t h.left)
    (fun t => disjoint_left.mp (h.unmarked r k) t m.left)

end
end Tame.Edges
end

/-! ## Intrexagon.EdgeDegree -/
section

/-! # Non-overlap and degree two of the unmarked edge intervals -/
namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K M : Set R3} {x y z u v a b p : R3}

theorem Clear.way (h : Clear K M a b) (r : x ∈ segment ℝ a b) (k : x ≠ a) :
    ray x a ∈ ways K x :=
  ⟨a,k.symm,((convex_segment a b).segment_subset r (left_mem_segment _ _ _)).trans h.sub,rfl⟩

theorem rev (h : x ∈ segment ℝ a b) : x ∈ segment ℝ b a := by rwa [segment_symm]

theorem Clear.two (h : Clear K M a b) (p : Wire K)
    (r : x ∈ segment ℝ a b) (k : x ≠ a) (l : x ≠ b) :
    ways K x = {ray x a,ray x b} := by
  obtain ⟨u,v,e⟩ := p x (h.sub r)
  have s := h.way r k
  have t := h.symm.way (rev r) l
  have n := ray_distinct r k l
  rw [e.two] at s t ⊢
  simp only [mem_insert_iff,mem_singleton_iff] at s t
  ext y
  simp only [mem_insert_iff,mem_singleton_iff]
  grind

theorem Clear.meet (p : Wire K) (h : Clear K M a b) (m : Clear K M u v)
    (r : x ∈ segment ℝ a b) (j : x ∈ segment ℝ u v)
    (n : (a,b) ≠ (u,v)) (s : (a,b) ≠ (v,u)) : x = a ∨ x = b := by
  by_contra! k
  have l : x ∉ M := fun e => (h.no_mark r e).elim k.1 k.2
  have c : x ≠ u := fun e => l (e.symm ▸ m.left)
  have d : x ≠ v := fun e => l (e.symm ▸ m.right)
  have eq := (h.two p r k.1 k.2).symm.trans (m.two p j c d)
  rcases pair_eq_pair_iff.mp eq with ⟨f,g⟩|⟨f,g⟩
  · exact n (Prod.ext (h.equal m r k.1 j c f)
      (h.symm.equal m.symm (rev r) k.2 (rev j) d g))
  exact s (Prod.ext (h.equal m.symm r k.1 (rev j) d f)
    (h.symm.equal m (rev r) k.2 j c g))

theorem Marked.next (p : Marked K M) (m : x ∈ M) (r : u ∈ ways K x) :
    ∃ a, Clear K M x a ∧ ray x a = u := by
  obtain ⟨y,h,k,rfl⟩ := r
  let A := {s ∈ image2 (segment ℝ) M M | x ∉ s}
  have w : A.Finite := (p.finite.image2 (segment ℝ) p.finite).sep _
  let B := ⋃ s ∈ A, s
  have c : IsClosed B := w.isClosed_biUnion (by
    rintro s ⟨⟨a,_,b,_,rfl⟩,_⟩
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional).isClosed)
  have b : x ∉ B := fun e => by
    obtain ⟨s,t,l⟩ := mem_iUnion₂.mp e
    exact t.2 l
  obtain ⟨z,l,t,n⟩ := point_near h (c.isOpen_compl.mem_nhds b)
  obtain ⟨a,b,g,j⟩ := p.clear (k l)
  have e : x ∈ segment ℝ a b := by
    by_contra i
    exact t (mem_iUnion₂.mpr ⟨_,⟨⟨a,g.left,b,g.right,rfl⟩,i⟩,j⟩)
  rcases g.no_mark e m with rfl|rfl
  · exact ⟨_,g,(ray_eq j n).symm.trans (ray_eq l n)⟩
  exact ⟨_,g.symm,(ray_eq (rev j) n).symm.trans (ray_eq l n)⟩

theorem Clear.same (p : Clear K M x a) (q : Clear K M x b) (t : ray x a = ray x b) :
    a = b := by
  apply p.symm.equal q.symm (right_mem_segment _ _ _) p.ne (right_mem_segment _ _ _) q.ne t

/-- Each marked edge has exactly one other edge leaving its initial point. -/
theorem Marked.partner (p : Marked K M) (h : Clear K M x a) :
    ∃ b, Clear K M x b ∧ b ≠ a ∧ ∀ y, Clear K M x y → y = a ∨ y = b := by
  obtain ⟨u,v,t⟩ := p.wire x (h.sub (left_mem_segment ..))
  have w : ray x a ∈ ways K x := ⟨a,h.ne.symm,h.sub,rfl⟩
  have other : ∃ r, r ≠ ray x a ∧ ways K x = {ray x a, r} := by
    rw [t.two] at w ⊢
    rcases w with e|e
    · rw [e]
      exact ⟨_,t.apart.symm,rfl⟩
    rw [show ray x a = ray x v from e]
    exact ⟨_,t.apart,pair_comm _ _⟩
  obtain ⟨r,ne,eq⟩ := other
  obtain ⟨b,g,k⟩ := p.next h.left (show r ∈ ways K x by rw [eq]; simp)
  refine ⟨b,g,fun e => ne (k.symm.trans (congrArg (ray x) e)),fun y m => ?_⟩
  have l : ray x y ∈ ways K x := ⟨y,m.ne.symm,m.sub,rfl⟩
  rw [eq,← k] at l
  exact l.imp (m.same h) (m.same g)

end
end Tame.Edges
end

/-! ## Intrexagon.EdgeLoops -/
section

/-! # A transverse intersection is a finite disjoint union of polygonal circles -/
namespace Tame.Edges
open Set Function Filter Topology Metric WeakSakuma NormedSpace Poly Transverse
noncomputable section
variable {K M : Set R3} {x y z v a b p : R3}

structure Rings (K : Set R3) (C : Set (Set R3)) : Prop where
  finite : C.Finite
  loops : ∀ L ∈ C, Loop L
  sep : ∀ L ∈ C, ∀ B ∈ C, L ≠ B → Disjoint L B
  union : K = ⋃₀ C

theorem Marked.rings (p : Marked K M) : ∃ C, Rings K C := by
  -- Directed edges are just ordered pairs of consecutive marks.
  let D := {d : R3 × R3 | Clear K M d.1 d.2}
  have fin : D.Finite := (p.finite.prod p.finite).subset fun d h => ⟨h.left,h.right⟩
  letI : Finite D := fin.to_subtype
  let a (d : D) := d.val.1
  let b (d : D) := d.val.2
  let r (d : D) : D := ⟨d.val.swap,d.property.symm⟩
  choose z next diff unique using fun i : D => p.partner i.property
  let s (d : D) : D := ⟨(a d,z d),next d⟩
  have sn (d) : s d ≠ d := fun e => diff d (congrArg b e)
  have only (i j : D) (eq : a i = a j) : i = j ∨ i = s j := by
    have h : Clear K M (a j) (b i) := eq ▸ (show Clear K M (a i) (b i) from i.property)
    exact (unique j _ h).imp (fun e => Subtype.ext (Prod.ext eq e))
      (fun e => Subtype.ext (Prod.ext eq e))
  have inv : Involutive s := fun d => (only (s (s d)) d rfl).resolve_right (sn _)
  obtain ⟨P,L,inst,γ,pick,_,_,_,g,hulls,sep,im⟩ :=
    SegmentCycle.realize r s (fun _ => rfl) inv
      (fun d e => d.property.ne (congrArg b e)) sn a b (fun _ => rfl) only
      (fun i => i.property.ne) (fun i j n m x u v => Clear.meet p.wire i.property j.property
        u v (fun e => n (Subtype.ext e)) (fun e => m (Subtype.ext e)))
  let B (i) := range (γ i)
  refine ⟨range B,finite_range B,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,(g i).continuous.isClosedEmbedding (g i).injective,rfl⟩,(hulls i).hulls⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ n
    exact sep i j (fun h => n (congrArg B h))
  rw [sUnion_range,← im]
  refine Subset.antisymm ?_ (iUnion₂_subset fun i _ => i.property.sub)
  intro y m
  obtain ⟨v,w,t,i⟩ := p.clear m
  rcases pick ⟨(v,w),t⟩ with h|h
  · exact mem_iUnion₂.mpr ⟨_,h,i⟩
  exact mem_iUnion₂.mpr ⟨_,h,rev i⟩

theorem crossing {S D : Set R3} (p : Round S) (q : Round D) (t : Cross S D) :
    ∃ C, Rings (S ∩ D) C := by
  obtain ⟨M,m⟩ := (wire t).marked (p.compact.inter_right q.compact.isClosed)
  exact m.rings

variable {C : Set (Set R3)} {L : Set R3}

theorem Rings.sub (h : Rings K C) (m : L ∈ C) : L ⊆ K := by
  rw [h.union]
  exact subset_sUnion_of_mem m

theorem loop_closed (h : Loop L) : IsClosed L := by
  obtain ⟨⟨a,t,rfl⟩,_⟩ := h
  exact t.isClosed_range

theorem loop_nonempty (h : Loop L) : L.Nonempty := by
  obtain ⟨⟨a,t,rfl⟩,_⟩ := h
  exact range_nonempty _

theorem loop_connected (h : Loop L) : IsPreconnected L := by
  obtain ⟨⟨a,t,rfl⟩,_⟩ := h
  exact isPreconnected_range t.continuous

end
end Tame.Edges
end

/-! ## Intrexagon.CutRaise -/
section

/-! # Raising a compact part of a surface to one side, fixing a closed obstacle -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S U D K : Set R3} {x y : R3} {E F : R3 ≃ₜ R3} {f : R3 → ℝ} {a b d e : Plane → R3}

structure Raise (U : Set R3) (f : R3 → ℝ) (E : R3 ≃ₜ R3) : Prop where
  pl : PL.Both E
  off : EqOn E id Uᶜ
  grows : ∀ y, f y ≤ f (E y)
  zero : ∀ y, f y = 0 → f (E y) = 0 → E y = y

theorem Raise.trans (a : Raise U f E) (b : Raise U f F) : Raise U f (E.trans F) := by
  refine ⟨a.pl.trans b.pl,fun x h => (congrArg F (a.off h)).trans (b.off h),
    fun x => (a.grows x).trans (b.grows _),?_⟩
  intro x h e
  have m := a.grows x
  have n := b.grows (E x)
  rw [Homeomorph.trans_apply] at e ⊢
  have k : f (E x) = 0 := le_antisymm (n.trans_eq e) (h.symm.trans_le m)
  rw [b.zero _ k e,a.zero _ h k]

structure Weight (S D : Set R3) (f : R3 → ℝ) : Prop where
  cont : ContinuousOn f S
  pl : Form S f
  nn : ∀ x ∈ S, 0 ≤ f x
  zero : ∀ x ∈ S, f x = 0 ↔ x ∈ D

end
end Tame.Cut
end

/-! ## Intrexagon.CutBand -/
section

/-! # The retained part of a cap has a single sign close to the rim -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T D : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

def strip (r : ℝ) := {z : Plane | r < ‖z‖ ∧ ‖z‖ < 1}
variable {r : ℝ}

theorem strip_connected (h : 0 ≤ r) : IsPreconnected (strip r) := by
  let f (p : ℝ × WeakSakuma.T) := p.1 • rim p.2
  have c : Continuous f := continuous_fst.smul (rim_cont.comp continuous_snd)
  have t : strip r = f '' (Ioo r 1 ×ˢ univ) := by
    apply Subset.antisymm
    · rintro x ⟨a,b⟩
      have n : 0 < ‖x‖ := h.trans_lt a
      refine ⟨(‖x‖,angle x n),⟨⟨a,b⟩,mem_univ _⟩,?_⟩
      exact (congrArg (fun z => ‖x‖ • z) (rim_angle _ n)).trans (smul_inv_smul₀ n.ne' x)
    rintro _ ⟨⟨s,y⟩,⟨⟨i,j⟩,_⟩,rfl⟩
    change r < ‖s • rim y‖ ∧ ‖s • rim y‖ < 1
    rw [norm_smul_of_nonneg (h.trans i.le),rim_norm,mul_one]
    exact ⟨i,j⟩
  rw [t]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ c.continuousOn

theorem strip_slab (r : ℝ) : strip r ⊆ slab := fun _ h => h.2.le

theorem strip_inside (r : ℝ) : strip r ⊆ inner := fun _ h => inner_iff.mpr h.2

theorem compact_core (p : Disk d) (q : IsClosed D) (s : D ⊆ d '' inner) :
    ∃ r ∈ Ico (0:ℝ) 1, D ⊆ d '' closedBall 0 r ∧ Disjoint (d '' strip r) D := by
  let M := slab ∩ d ⁻¹' D
  have a : IsCompact M := slab_compact.of_isClosed_subset
    (p.cont.preimage_isClosed_of_isClosed slab_compact.isClosed q) inter_subset_left
  have b : M ⊆ inner := by
    rintro x ⟨v,g⟩
    obtain ⟨y,k,e⟩ := s g
    exact (p.inj (inner_slab k) v e) ▸ k
  have t : ∃ r ∈ Ico (0:ℝ) 1, ∀ x ∈ M, ‖x‖ ≤ r := by
    rcases M.eq_empty_or_nonempty with h|h
    · rw [h]
      exact ⟨0,⟨le_rfl,one_pos⟩,by simp⟩
    obtain ⟨x,h,m⟩ := a.exists_isMaxOn h continuous_norm.continuousOn
    exact ⟨_,⟨norm_nonneg x,inner_iff.mp (b h)⟩,fun _ i => m i⟩
  obtain ⟨r,m,h⟩ := t
  refine ⟨r,m,?_,disjoint_left.mpr ?_⟩
  · intro x j
    obtain ⟨z,v,rfl⟩ := s j
    exact ⟨z,by rw [mem_closedBall,dist_zero_right]; exact h z ⟨inner_slab v,j⟩,rfl⟩
  rintro _ ⟨z,l,rfl⟩ w
  exact l.1.not_ge (h z ⟨(strip_slab r) l,w⟩)

theorem sign_exists (p : Round S) (c : IsPreconnected D) (m : Disjoint D S) :
    ∃ f, (∀ x, Signed S f x) ∧ ∀ x ∈ D, 0 < f x := by
  obtain ⟨f,h⟩ := (p.flat.separating p.compact.isClosed).global
  rcases D.eq_empty_or_nonempty with e|⟨x,l⟩
  · exact ⟨f,h,by simp [e]⟩
  have u (y) (k : y ∈ D) : f y = f x :=
    Signed.constant c (fun _ a => ⟨mem_univ _,disjoint_left.mp m a⟩) (fun z _ => h z) k l
  rcases ((h x).2 (disjoint_left.mp m l)).1 with a|a
  · exact ⟨f,h,fun y k => by rw [u _ k,a]; exact one_pos⟩
  exact ⟨-f,fun z => (h z).neg,fun y k => by rw [Pi.neg_apply,u _ k,a,neg_neg]; exact one_pos⟩

theorem side_band (p : Round S) (q : Pair d a) (s : IsClosed (S ∩ a '' inner)) :
    ∃ D f, IsClosed D ∧ Disjoint (d '' slab) D ∧ S ∩ a '' inner ⊆ D ∧
      (∀ x, Signed S f x) ∧ ∀ y ∈ a '' inner, y ∉ D → 0 < f y := by
  obtain ⟨r,h,i,m⟩ := compact_core q.b s inter_subset_right
  have n : Disjoint (a '' strip r) S := by
    apply disjoint_left.mpr
    intro y b t
    exact disjoint_left.mp m b ⟨t,image_mono (strip_inside _) b⟩
  obtain ⟨f,u,w⟩ := sign_exists p ((strip_connected h.1).image _
    (q.b.cont.mono (strip_slab r))) n
  have t : closedBall (0:Plane) r ⊆ inner := fun z e =>
    inner_iff.mpr (by rw [mem_closedBall,dist_zero_right] at e; exact e.trans_lt h.2)
  refine ⟨_,f,((isCompact_closedBall _ _).image_of_continuousOn
    (q.b.cont.mono (t.trans inner_slab))).isClosed,q.symm.miss.symm.mono_right (image_mono t),
      i,u,?_⟩
  rintro _ ⟨x,k,rfl⟩ e
  apply w
  refine ⟨x,⟨?_,inner_iff.mp k⟩,rfl⟩
  exact lt_of_not_ge fun b => e ⟨x,by rw [mem_closedBall,dist_zero_right]; exact b,rfl⟩

end
end Tame.Cut
end

/-! ## Intrexagon.ShaveTent -/
section

/-! # Capping a pyramid by a PL function in the base plane -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {x y : R3} {g : R3 → ℝ} {a e : Plane → R3}
open Coat
variable {r : ℝ}

theorem capped_tent (p : 0 < r) (c : ContinuousOn g (closedBall 0 r))
    (w : Form (closedBall 0 r) g) 
    (m : ∀ x y : R3, x.2 = y.2 → g x = g y) :
    ∃ G : R3 ≃ₜ R3, PL.Both G ∧ (∀ y, (G y).2 = y.2) ∧
      (∀ y, y.1 ≤ (G y).1) ∧ (∀ y, y.1 < (G y).1 ↔ y ∈ ball 0 r ∧ 0 < g y) := by
  let h (x : R3) := min (tent 0 r x) (max 0 (g x))
  have nn (x) : 0 ≤ h x := le_min (le_max_left _ _) (le_max_left _ _)
  have ub (x) : h x ≤ tent 0 r x := min_le_left _ _
  have off : EqOn h (fun _ => 0) (ball (0:R3) r)ᶜ := by
    intro y t
    have a : r ≤ dist y ((0:ℝ),(0:Plane)) := not_lt.mp t
    exact le_antisymm ((ub _).trans (not_lt.mp (mt Flow.halfMargin_pos.mp a.not_gt))) (nn y)
  have un : (univ : Set R3) = closedBall 0 r ∪ (ball 0 r)ᶜ :=
    by
      symm; exact eq_univ_of_forall fun y => or_iff_not_imp_left.mpr fun m => mt (@ball_subset_closedBall _ _ _ _ y) m
  have v := tent_cont (0:Plane) r
  have ch : Continuous h := by
    rw [← continuousOn_univ,un]
    exact (show ContinuousOn h (closedBall 0 r) from by unfold h; fun_prop).union_of_isClosed
      (continuousOn_const.congr off) isClosed_closedBall isOpen_ball.isClosed_compl
  have q := Writes.ident (univ : Set R3) id
  have s := (Writes.const univ (id : R3 → R3) r).sub q.norm3
  have a : Form univ (tent (0:Plane) r) :=
    ((Writes.const univ id 0).mx (s.mul (1/2))).congr (fun y _ => by
      change max 0 ((1/2)*(r-‖y‖)) = _
      rw [Coat.tent,Flow.halfMargin,show ((0:ℝ),(0:Plane)) = (0:R3) from rfl,dist_zero_right,one_div,
        div_eq_mul_inv,mul_comm])
  have ph : Form univ h := by
    rw [un]
    exact ((a.mono (subset_univ _)).mn ((Writes.const _ id 0).mx w)).join
      ((Writes.const _ id 0).congr off.symm)
  have bound (x) : |h x| ≤ r := by
    rw [abs_of_nonneg (nn x)]
    exact (ub x).trans (Flow.halfMargin_le p.le dist_nonneg)
  have rise (x y : R3) (e : x.2 = y.2) (t : x.1 < y.1) : x.1 + h x < y.1 + h y := by
    unfold h
    rw [m x y e,add_min,add_min]
    exact min_lt_min (tent_rise 0 r x y e t) (add_lt_add_left t _)
  obtain ⟨G,_,j⟩ := Flow.rising_product ch bound rise
  refine ⟨G,inverse_both (((q.fst.add ph).prod q.snd).congr
    (fun y _ => (j _).symm)),fun y => by rw [j],fun y => ?_,fun y => ?_⟩
  · rw [j]
    exact le_add_of_nonneg_right (nn _)
  simp only [j,lt_add_iff_pos_right,h,lt_min_iff,Coat.tent,Flow.halfMargin_pos,
    lt_max_iff,lt_self_iff_false,false_or,show ((0:ℝ),(0:Plane)) = (0:R3) from rfl,mem_ball]

end
end Tame.Cut
end

/-! ## Intrexagon.ShaveLocal -/
section

/-! # Raising a patch while keeping a specified zero set fixed -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S U D L : Set R3} {x y : R3} {E F : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

theorem Weight.raise_at (w : Weight S D g) (ds : D ⊆ S) (p : LevelAt S f x) (t : U ∈ 𝓝 x) :
    ∃ G, Raise U f G ∧ EqOn G id D ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ∉ D → 0 < f (G y) := by
  obtain ⟨E,h,e,l,k⟩ := p
  have j : Tendsto E.symm (𝓝 0) (𝓝 x) := by
    rw [← e]; simpa using E.symm.continuous.tendsto (E x)
  obtain ⟨r,u,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (j (inter_mem t (inter_mem l k)))
  let project (y : R3) : R3 := (0,y.2)
  have a : Continuous project := continuous_const.prodMk continuous_snd
  let v := E.symm ∘ project
  have c : Continuous v := E.symm.continuous.comp a
  have g₀ : Form (closedBall 0 r) v := by
    have t : Form (project '' closedBall 0 r) E.symm :=
      h.2 _ ((isCompact_closedBall _ _).image a)
    exact Form.comp (y := project) t
      ((Writes.const _ id _).prod (Writes.ident _ id).snd) (mapsTo_image _ _)
  have sub : MapsTo v (closedBall 0 r) S := by
    intro y n
    have i : project y ∈ closedBall 0 r := by
      simp only [mem_closedBall,dist_zero_right,show ‖y‖ = max ‖y.1‖ ‖y.2‖ from Prod.norm_def _,max_le_iff] at n
      simp only [mem_closedBall,dist_zero_right,project,Prod.norm_mk,norm_zero,max_le_iff]
      exact ⟨u.le,n.2⟩
    exact (b i).2.1.mpr (by simp [project])
  have z : Form (closedBall 0 r) (g ∘ v) := Form.comp (y := v) w.pl g₀ sub
  obtain ⟨F,q,r₀,r₁,r₂⟩ := capped_tent u (w.cont.comp c.continuousOn sub) z
    (fun y z i => congrArg (g ∘ E.symm) (Prod.ext (rfl : (0:ℝ) = 0) i))
  let G := (E.trans F).trans E.symm
  have eq (y) : E (G y) = F (E y) := E.apply_symm_apply _
  have fixed (y) (d : ¬ (E y ∈ ball 0 r ∧ 0 < g (v (E y)))) : G y = y := by
    apply E.injective
    rw [eq]
    exact Prod.ext (le_antisymm (not_lt.mp (mt (r₂ _).mp d)) (r₁ _)) (r₀ _)
  have sign (y) (d : E y ∈ ball 0 r) :
      y ∈ U ∧ (y ∈ S ↔ (E y).1 = 0) ∧ f y = Sides.dir (E y).1 := by
    have a := b (ball_subset_closedBall d)
    simpa only [mem_preimage,mem_inter_iff,mem_ofPred_eq,E.symm_apply_apply] using a
  have go (y) (d : E y ∈ ball 0 r) : E (G y) ∈ ball 0 r := by
    by_contra o
    exact o ((G.injective (fixed (G y) (fun a => o a.1))).symm ▸ d)
  have up (y) (d : E y ∈ ball 0 r) (l : 0 < g (v (E y))) (i : f y = 0) : 0 < f (G y) := by
    have n : (E y).1 = 0 := by_contra fun n => (dir_ne.mpr n) ((sign y d).2.2.symm.trans i)
    rw [(sign _ (go y d)).2.2,eq,dir_pos (n.symm.trans_lt ((r₂ _).mpr ⟨d,l⟩))]
    exact one_pos
  have vt (y) (d : E y ∈ ball 0 r) (i : y ∈ S) : v (E y) = y :=
    E.symm_apply_eq.mpr (Prod.ext ((sign y d).2.1.mp i).symm rfl)
  refine ⟨G,⟨(h.trans q).trans h.symm,fun y n => fixed _ (fun d => n (sign y d.1).1),?_,?_⟩,?_,?_⟩
  · intro y
    by_cases n : E y ∈ ball 0 r
    · rw [(sign _ n).2.2,(sign _ (go y n)).2.2,eq]
      exact Coat.dir_le (r₁ _)
    rw [fixed _ (fun d => n d.1)]
  · intro y i j
    exact fixed _ (fun d => (up _ d.1 d.2 i).ne' j)
  · intro y n
    refine fixed _ ?_
    rintro ⟨d,i⟩
    have hy : y ∈ S := ds n
    rw [vt _ d hy,(w.zero y hy).mpr n] at i
    exact lt_irrefl _ i
  filter_upwards [(E.continuous.tendsto _).eventually (show ball (0:R3) r ∈ 𝓝 (E x) by rw [e]; exact ball_mem_nhds 0 u)] with y d i n
  apply up y d _ (by rw [(sign y d).2.2,(sign y d).2.1.mp i,dir_zero])
  rw [vt y d i]
  exact lt_of_le_of_ne (w.nn y i) (Ne.symm (mt (w.zero y i).mp n))

theorem Weight.raise_region (w : Weight S D g) (ds : D ⊆ S) (p : ∀ x ∈ L, LevelAt S f x) (k : IsCompact L) (m : L ⊆ S) (o : IsOpen U) (t : L ⊆ U) :
    ∃ G, Raise U f G ∧ EqOn G id D ∧ ∀ x ∈ L, x ∉ D → 0 < f (G x) := by
  suffices h : ∃ G, Raise U f G ∧ EqOn G id D ∧ ∀ x ∈ L, x ∉ D → 0 < f (G x) ∧ f x = 0 by
    obtain ⟨G,a,b,c⟩ := h
    exact ⟨G,a,b,fun x i j => (c x i j).1⟩
  apply k.induction_on (p := fun A => ∃ G, Raise U f G ∧ EqOn G id D ∧
    ∀ x ∈ A, x ∉ D → 0 < f (G x) ∧ f x = 0)
  · exact ⟨Homeomorph.refl _,⟨PL.linear (ContinuousLinearEquiv.refl ℝ _),
      fun _ _ => rfl,fun _ => le_rfl,fun _ _ _ => rfl⟩,fun _ _ => rfl,by simp⟩
  · rintro _ _ h ⟨G,a,b,c⟩
    exact ⟨_,a,b,fun x u => c x (h u)⟩
  · rintro _ _ ⟨G,a,b,c⟩ ⟨H,d,e,j⟩
    refine ⟨_,a.trans d,fun x u => (congrArg H (b u)).trans (e u),?_⟩
    rintro x (l|l) n
    · exact ⟨(c _ l n).1.trans_le (d.grows _),(c _ l n).2⟩
    obtain ⟨pos,m⟩ := j x l n
    refine ⟨?_,m⟩
    have v := m
    rcases (v.symm.trans_le (a.grows x)).eq_or_lt with r|r
    · rw [Homeomorph.trans_apply,a.zero x v r.symm]
      exact pos
    exact r.trans_le (d.grows _)
  intro x i
  obtain ⟨G,a,b,c⟩ := w.raise_at ds (p _ i) (o.mem_nhds (t i))
  exact ⟨_,inter_mem (mem_nhdsWithin_of_mem_nhds c) self_mem_nhdsWithin,G,a,b,
    fun _ u n => ⟨u.1 (m u.2) n,(p _ u.2).zero⟩⟩

theorem Weight.raise_set (w : Weight S D g) (ds : D ⊆ S) (p : Round S)
    (s : ∀ x, Signed S f x) (k : IsCompact L) (m : L ⊆ S) (o : IsOpen U) (t : L ⊆ U) :
    ∃ G, Raise U f G ∧ EqOn G id D ∧ ∀ x ∈ L, x ∉ D → 0 < f (G x) :=
  w.raise_region ds (fun _ i => p.level_at s (m i)) k m o t

end
end Tame.Cut
end

/-! ## Intrexagon.CutLift -/
section

/-! # Removing a shared disk without changing the remaining intersections -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f : R3 → ℝ} {a b d e : Plane → R3}

def SameAt (A B : Set R3) (x : R3) := ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B

theorem SameAt.symm (h : SameAt S T x) : SameAt T S x := Filter.Eventually.mono h fun _ e => e.symm
theorem SameAt.trans (h : SameAt S T x) (k : SameAt T V x) : SameAt S V x :=
  (Filter.Eventually.and h k).mono fun _ r => r.1.trans r.2
theorem SameAt.self (h : SameAt S T x) : x ∈ S ↔ x ∈ T := by
  unfold SameAt at h
  exact h.self_of_nhds
theorem SameAt.refl (S : Set R3) (x : R3) : SameAt S S x := Eventually.of_forall fun _ => Iff.rfl

theorem remove_disk (p : Round S) (q : Pair d a) (m : d '' slab ⊆ S)
    (s : IsClosed (S ∩ a '' inner)) (o : IsOpen U) (l : d '' slab ⊆ U) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ EqOn E id Uᶜ ∧
      S ∩ E '' (d '' slab ∪ a '' slab) = S ∩ a '' inner ∧
      ∀ y ∈ S ∩ a '' inner, SameAt (E '' (d '' slab ∪ a '' slab)) (a '' slab) y := by
  obtain ⟨D,f,k,e,w,t,r⟩ := side_band p q s
  obtain ⟨V,v,i,c⟩ := normal_exists_closure_subset q.a.compact.isClosed
    (o.inter k.isOpen_compl) (show d '' slab ⊆ U ∩ Dᶜ from fun _ h => ⟨l h,disjoint_left.mp e h⟩)
  have one : Weight S ∅ (fun _ => 1) :=
    ⟨continuousOn_const,Writes.const _ id 1,fun _ _ => zero_le_one,by simp⟩
  obtain ⟨E,b,_,pos⟩ := one.raise_set (empty_subset _) p t q.a.compact m v i
  have z := fun y n => pos y n (notMem_empty y)
  have sub : V ⊆ U ∩ Dᶜ := subset_closure.trans c
  have fixed (y) (u : y ∈ S ∩ a '' inner) : y ∉ closure V := fun n => (c n).2 (w u)
  have keep (y) (u : y ∈ S ∩ a '' inner) : E y = y :=
    b.off (show y ∉ V from fun n => fixed y u (subset_closure n))
  refine ⟨E,b.pl,b.off.mono (compl_subset_compl.mpr (sub.trans inter_subset_left)),?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨h,y,j,rfl⟩
      have n := ((t _).1 h).1
      have a0 : y ∉ d '' slab := fun u => (z y u).ne' n
      have a1 : y ∈ a '' inner := by
        have y0 := j.resolve_left a0
        rw [Disk.split,← q.same_rim] at y0
        apply y0.resolve_right
        rw [range_comp]
        exact fun u => a0 (image_mono rim_subset_slab u)
      have d0 : y ∈ D := by
        by_contra nc
        exact (lt_of_lt_of_le (r y a1 nc) (b.grows y)).ne' n
      have ey : E y = y := b.off (show y ∉ V from fun l => (sub l).2 d0)
      exact ⟨h,ey.symm ▸ a1⟩
    exact fun y j => ⟨j.1,y,Or.inr (image_mono inner_slab j.2),keep _ j⟩
  intro y u
  refine SameAt.trans (fixed_germ b.off (fixed _ u) _) ?_
  filter_upwards [q.a.compact.isClosed.isOpen_compl.mem_nhds
    (show y ∉ d '' slab from disjoint_left.mp q.symm.miss u.2)] with z h
  exact or_iff_right h

theorem glued_near (q : Pair d a) (h : x ∈ a '' inner) :
    SameAt (d '' slab ∪ a '' slab) (a '' slab) x := by
  filter_upwards [q.a.compact.isClosed.isOpen_compl.mem_nhds
    (show x ∉ d '' slab from disjoint_left.mp q.symm.miss h)] with z t
  exact or_iff_right t

theorem disk_near (q : Pair d a) (h : x ∈ d '' inner) :
    SameAt (d '' slab ∪ a '' slab) (d '' slab) x := by
  rw [union_comm]
  exact glued_near q.symm h

end
end Tame.Cut
end

/-! ## Intrexagon.CutPanels -/
section

/-! # Marked caps of a sphere -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S D L : Set R3} {x : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

abbrev panel (d : Plane → R3) := d '' slab
abbrev face (d : Plane → R3) := d '' inner
abbrev seam (d : Plane → R3) := range (d ∘ rim)

structure Divide (S : Set R3) (d e : Plane → R3) : Prop extends Pair d e where
  union : S = panel d ∪ panel e

theorem Divide.symm (q : Divide S d e) : Divide S e d :=
  ⟨q.toPair.symm,q.union.trans (union_comm _ _)⟩

theorem Divide.round (q : Divide S d e) : Round S := q.union.symm ▸ q.toPair.round

theorem Divide.left (q : Divide S d e) : panel d ⊆ S := q.union.symm ▸ subset_union_left
theorem Divide.right (q : Divide S d e) : panel e ⊆ S := q.symm.left
theorem face_sub (d : Plane → R3) : face d ⊆ panel d := image_mono inner_slab
theorem seam_sub (d : Plane → R3) : seam d ⊆ panel d := by
  rw [seam,range_comp]
  exact image_mono rim_subset_slab

theorem Divide.trace (q : Divide S d e) : seam d = seam e := congrArg range q.same_rim

theorem Divide.in_face (_q : Divide S d e) (m : x ∈ panel d) (n : x ∉ seam d) : x ∈ face d :=
  ((Disk.split d).subset m).resolve_right n

theorem Divide.out (q : Divide S d e) (m : x ∈ S) (n : x ∉ panel e) : x ∈ face d :=
  q.in_face ((q.union.subset m).resolve_right n) fun h => n (seam_sub e (q.trace ▸ h))

theorem Divide.cases (q : Divide S d e) (m : x ∈ S) (n : x ∉ seam d) : x ∈ face d ∨ x ∈ face e :=
  (q.union.subset m).imp (fun k => q.in_face k n) (fun k => q.symm.in_face k (q.trace ▸ n))

theorem Divide.near (q : Divide S d e) (m : x ∈ face d) : SameAt S (panel d) x := by
  rw [q.union]; exact disk_near q.toPair m

theorem Divide.only (q : Divide S d e) (h : IsPreconnected D) (m : D ⊆ S)
    (i : Disjoint D (seam d)) : D ⊆ face d ∨ D ⊆ face e :=
  q.toPair.alternative h (m.trans q.union.subset) i

theorem divide_off (p : Round S) (l : Loop L) (s : L ⊆ S) (i : x ∈ S) (t : x ∉ L) :
    ∃ d e, Divide S d e ∧ seam d = L ∧ x ∈ face e := by
  obtain ⟨d,e,r,u,z⟩ := p.jordan l s
  change seam d = L at z
  have q : Divide S d e := ⟨r,u⟩
  rcases q.cases i (show x ∉ seam d from z.symm ▸ t) with a|a
  · exact ⟨e,d,q.symm,q.trace.symm.trans z,a⟩
  exact ⟨d,e,q,z,a⟩

theorem panel_connected (p : Disk d) : IsPreconnected (panel d) :=
  slab_convex.isPreconnected.image _ p.cont

theorem Divide.smaller (p : Divide S d e) (q : Divide S a b)
    (m : seam a ⊆ face d) (i : x ∈ face e) (j : x ∈ face b) :
    panel a ⊆ face d := by
  have w : Disjoint (panel e) (seam a) := p.miss.symm.mono_right m
  have k := (q.only (panel_connected p.b) p.right w).resolve_left
    (fun u => disjoint_left.mp q.dis (u (face_sub _ i)) j)
  exact fun _ h => p.out (q.left h) (fun t => disjoint_left.mp q.symm.miss (k t) h)

theorem Divide.boundary (q : Divide S d e) : panel d ∩ panel e = seam d := by
  refine Subset.antisymm ?_ (subset_inter (seam_sub d) (q.trace.symm ▸ seam_sub e))
  rintro x ⟨i,j⟩
  exact ((Disk.split d).subset i).resolve_left (fun m => disjoint_left.mp q.miss m j)

theorem Divide.rechart (q : Divide S a b) (p : Disk d) (h : seam d = seam a) :
    ∃ g, panel g = panel a ∧ seam g = seam d ∧ Disk g ∧ EqOn d g Poly.edge := by
  have u : LooseDisk id (range (d ∘ rim)) (face a) :=
    ⟨a,q.a.cont,q.a.inj,q.a.pl,h.symm,fun x t => ⟨x,inner_iff.mpr t,rfl⟩⟩
  obtain ⟨g,c,i,w,k,z⟩ := u.prescribe p.trace.isEmbedding p.trace.injective
    (p.pl.mono rim_subset_slab) (fun _ => rfl)
  have m : Disk g := ⟨c,i,w⟩
  have e : seam g = seam d := congrArg range (funext k)
  have t : face g ⊆ face a := by
    rintro _ ⟨x,f,rfl⟩
    exact z x (inner_iff.mp f)
  have r : panel g ⊆ panel a := by
    rw [panel,← m.full,panel,← q.a.full]
    exact closure_mono t
  have v : face a ⊆ face g := by
    exact m.whole q.round.surface (r.trans q.left) q.a.connected ((face_sub _).trans q.left)
      (show Disjoint (face a) (seam g) by rw [e,h]; exact q.a.exclude)
      ⟨_,t (mem_image_of_mem g zero_inner),mem_image_of_mem g zero_inner⟩
  refine ⟨g,r.antisymm ?_,e,m,?_⟩
  · rw [panel,← q.a.full,panel,← m.full]
    exact closure_mono v
  rintro _ ⟨s,rfl⟩
  exact (k s).symm

end
end Tame.Cut
end

/-! ## Intrexagon.CutFirst -/
section

/-! # An innermost cap avoiding a specified point -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T V D K L : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}

theorem matched_division (p : Round T) (q : Disk d) (s : seam d ⊆ T)
    (i : y ∈ T) (t : y ∉ seam d) :
    ∃ a b, Divide T a b ∧ EqOn d a Poly.edge ∧ seam a = seam d ∧ y ∈ face a := by
  obtain ⟨u,v,f,l,k⟩ := divide_off p q.loop s i t
  obtain ⟨a,w,j,r,g⟩ := f.symm.rechart q (l.symm.trans f.trace)
  obtain ⟨b,h,e⟩ := p.other r (w.subset.trans f.right)
  have z : Divide T a b := ⟨h,e⟩
  exact ⟨a,b,z,g,j,z.in_face (w.symm.subset (face_sub _ k)) (j.symm ▸ t)⟩

theorem seam_match (h : EqOn d a Poly.edge) : seam d = seam a :=
  congrArg range (funext fun _ => h (mem_range_self _))

theorem Rings_restrict (h : Rings K C) (k : ∀ L ∈ C, L ⊆ D ∨ Disjoint L D) :
    Rings (K ∩ D) {L ∈ C | L ⊆ D} := by
  refine ⟨h.finite.sep _,fun L m => h.loops L m.1,
    fun L m B n => h.sep _ m.1 _ n.1,?_⟩
  rw [h.union]
  apply Subset.antisymm
  · rintro x ⟨⟨L,m,t⟩,i⟩
    exact ⟨L,⟨m,(k L m).resolve_right (fun q => disjoint_left.mp q t i)⟩,t⟩
  rintro x ⟨L,⟨m,t⟩,i⟩
  exact ⟨⟨L,m,i⟩,t i⟩

theorem restrict_face (h : Rings K C) (m : K ⊆ S) (p : Divide S d e) (l : seam d ∈ C) :
    Rings (K ∩ face d) {L ∈ C | L ⊆ face d} := by
  apply Rings_restrict h
  intro L i
  by_cases t : L = seam d
  · exact Or.inr (t.symm ▸ p.a.exclude.symm)
  rcases p.only (loop_connected (h.loops _ i)) ((h.sub i).trans m) (h.sep _ i _ l t) with r|r
  · exact Or.inl r
  exact Or.inr (p.dis.symm.mono_left r)

theorem rings_closed (h : Rings K C) : IsClosed K := by
  rw [h.union]
  exact h.finite.isClosed_sUnion fun _ m => loop_closed (h.loops _ m)

theorem rings_smaller (h : Rings K C) (p : Divide S d e) (l : seam d ∈ C) :
    {L ∈ C | L ⊆ face d}.ncard < C.ncard := by
  refine Set.ncard_lt_ncard ⟨fun _ k => k.1,?_⟩ h.finite
  intro r
  obtain ⟨x,m⟩ := loop_nonempty (h.loops _ l)
  exact disjoint_left.mp p.a.exclude ((r l).2 m) m

theorem innermost (p : Round S) (h : Rings K C) (m : K ⊆ S)
    (a : x ∈ S) (b : x ∉ K) (k : K.Nonempty) :
    ∃ d e, Divide S d e ∧ seam d ∈ C ∧ x ∈ face e ∧ Disjoint (face d) K := by
  have div (i : C) : ∃ d e, Divide S d e ∧ seam d = i.val ∧ x ∈ face e :=
    divide_off p (h.loops _ i.property) ((h.sub i.property).trans m) a
      (fun j => b (h.sub i.property j))
  choose d e q w t using div
  let N (i : C) := {L ∈ C | L ⊆ face (d i)}
  obtain ⟨y,u⟩ := k
  rw [h.union] at u
  obtain ⟨V,v,_⟩ := u
  have := h.finite.fintype
  obtain ⟨i,_,r⟩ := Set.exists_min_image (univ : Set C) (fun i => (N i).ncard)
    finite_univ ⟨⟨V,v⟩,mem_univ _⟩
  have l : seam (d i) ∈ C := (w i).symm ▸ i.property
  refine ⟨d i,e i,q i,l,t i,disjoint_left.mpr ?_⟩
  intro z f g
  have j := restrict_face h m (q i) l
  obtain ⟨B,u,n⟩ := j.union.subset ⟨g,f⟩
  let o : C := ⟨B,u.1⟩
  have z0 : seam (d o) ⊆ face (d i) := (w o).subset.trans u.2
  have sub := (q i).smaller (q o) z0 (t i) (t o)
  have lt : N o ⊂ N i := by
    refine ⟨fun _ k => ⟨k.1,k.2.trans ((face_sub _).trans sub)⟩,fun v => ?_⟩
    have e : seam (d o) ∈ N i := ⟨(w o).symm ▸ o.property,z0⟩
    have m : z ∈ seam (d o) := (w o).symm.subset n
    exact disjoint_left.mp (q o).a.exclude ((v e).2 m) m
  exact (Set.ncard_lt_ncard lt (h.finite.sep _)).not_ge (r o (mem_univ _))

end
end Tame.Cut
end

/-! ## Intrexagon.CutPass -/
section

/-! # Two passages and the obstruction to a single passage -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T D K : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {u v z w : R3}

def BothSides (K : Set R3) (f : R3 → ℝ) (x : R3) :=
  (∃ᶠ y in 𝓝 x, y ∈ K ∧ f y = 1) ∧ (∃ᶠ y in 𝓝 x, y ∈ K ∧ f y = -1)

structure Passage (K S : Set R3) (x : R3) : Prop where
  knot : x ∈ K
  sheet : x ∈ S
  change : ∃ f, Nearby S f x ∧ BothSides K f x

structure Through (K S : Set R3) (x y : R3) : Prop where
  round : Round S
  ne : x ≠ y
  first : Passage K S x
  last : Passage K S y
  only : ∀ z ∈ S, z ∈ K → z = x ∨ z = y

def Cyclic (K : Set R3) := ∀ x ∈ K, IsPreconnected (K \ {x})

def Apart (S : Set R3) (x y : R3) := ∃ f, (∀ x, Signed S f x) ∧ f x ≠ f y

theorem Passage.transfer (p : Passage K S x) (e : SameAt S T x) : Passage K T x := by
  obtain ⟨f,q,k⟩ := p.change
  refine ⟨p.knot,e.self.mp p.sheet,f,?_,k⟩
  filter_upwards [q,e] with y a b
  unfold Signed at *
  rwa [← b]

theorem Passage.signs (p : Passage K S x) (q : Round S) (s : ∀ x, Signed S f x) :
    BothSides K f x := by
  obtain ⟨g,t,a,b⟩ := p.change
  have h := q.flat.separating q.compact.isClosed
  rcases t.unique (h.two x) (show Nearby S f x from Eventually.of_forall s) with e|e
  · exact ⟨(a.and_eventually e).mono (fun _ j => ⟨j.1.1,j.2.symm.trans j.1.2⟩),
      (b.and_eventually e).mono (fun _ j => ⟨j.1.1,j.2.symm.trans j.1.2⟩)⟩
  constructor
  · refine (b.and_eventually e).mono ?_
    rintro y ⟨⟨v,k⟩,u⟩
    rw [Pi.neg_apply] at u
    exact ⟨v,by linarith⟩
  refine (a.and_eventually e).mono ?_
  rintro y ⟨⟨v,k⟩,u⟩
  rw [Pi.neg_apply] at u
  exact ⟨v,by linarith⟩

theorem constant_away (s : ∀ x, Signed S f x) (a : IsPreconnected D)
    (m : Disjoint D S) (b : x ∈ D) (c : y ∈ D) : f x = f y :=
  Signed.constant a (fun _ t => ⟨mem_univ _,disjoint_left.mp m t⟩) (fun z _ => s z) b c

theorem Cyclic.another (c : Cyclic K) (q : Round S) (p : Passage K S x) :
    ∃ z ∈ S, z ∈ K ∧ z ≠ x := by
  obtain ⟨f,s⟩ := (q.flat.separating q.compact.isClosed).global
  obtain ⟨a,b⟩ := p.signs q s
  obtain ⟨y,t,h⟩ := a.exists
  obtain ⟨z,m,i⟩ := b.exists
  have e := ((s x).1 p.sheet).1
  have u : y ≠ x := fun j => by rw [j,e] at h; norm_num at h
  have v : z ≠ x := fun j => by rw [j,e] at i; norm_num at i
  by_contra! n
  have d : Disjoint (K \ {x}) S := disjoint_left.mpr fun _ k l => k.2 (n _ l k.1)
  have r := constant_away s (c x p.knot) d (x := y) (y := z) ⟨t,u⟩ ⟨m,v⟩
  linarith

theorem Apart.inter (h : Apart S x y) (p : IsPreconnected D) (m : x ∈ D) (n : y ∈ D) :
    (S ∩ D).Nonempty := by
  obtain ⟨f,s,i⟩ := h
  by_contra b
  exact i (constant_away s p (disjoint_left.mpr fun z j k => b ⟨z,k,j⟩) m n)

theorem Through.symm (p : Through K S x y) : Through K S y x :=
  ⟨p.round,p.ne.symm,p.last,p.first,fun z h t => (p.only z h t).symm⟩

theorem Through.preserve (p : Through K S x y) (b : PL.Both E)
    (t : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, E z = z) : Through K (E '' S) x y := by
  have k (x) (m : x ∈ K) : SameAt S (E '' S) x := by
    filter_upwards [t x m] with z e
    exact ⟨fun n => ⟨z,n,e⟩,by rintro ⟨u,h,w⟩; rwa [← E.injective (w.trans e.symm)]⟩
  exact ⟨p.round.image b,p.ne,p.first.transfer (k x p.first.knot),p.last.transfer (k y p.last.knot),
    fun z h m => p.only z ((k z m).self.mpr h) m⟩

theorem Through.missing (p : Through K S x y) (t : x ∉ D) (u : y ∉ D) :
    Disjoint (S ∩ D) K := disjoint_left.mpr fun z h m =>
  (p.only z h.1 m).elim (fun e => t (e ▸ h.2)) (fun e => u (e ▸ h.2))

end
end Tame.Cut
end

/-! ## Intrexagon.CutExchange -/
section

/-! # Passage counts for gluing an innermost disk -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T K : Set R3} {x y : R3} {a b d e : Plane → R3}
variable {u v z w : R3}

structure First (K S T : Set R3) (x y u v : R3) (d e a b : Plane → R3) : Prop where
  s : Through K S x y
  t : Through K T u v
  clean : Disjoint (S ∩ T) K
  fixed : Divide S d e
  other : Divide T a b
  match_rim : EqOn d a Poly.edge
  free : Disjoint (face d) T
  end_s : y ∈ face e
  end_t : v ∈ face a

variable (h : First K S T x y u v d e a b)

namespace First

include h
theorem seam_eq : seam d = seam a := seam_match h.match_rim

theorem sub : seam d ⊆ S ∩ T := subset_inter ((seam_sub _).trans h.fixed.left)
  (h.seam_eq.subset.trans ((seam_sub _).trans h.other.left))

theorem clear : Disjoint (seam d) K := h.clean.mono_left h.sub

theorem left_side : x ∈ face d ∨ x ∈ face e :=
  h.fixed.cases h.s.first.sheet (disjoint_right.mp h.clear h.s.first.knot)

theorem right_side : u ∈ face a ∨ u ∈ face b :=
  h.other.cases h.t.first.sheet (h.seam_eq ▸ disjoint_right.mp h.clear h.t.first.knot)

theorem front : Divide (panel d ∪ panel a) d a :=
  ⟨⟨h.fixed.a,h.other.a,h.match_rim,h.free.mono_right ((face_sub _).trans h.other.left)⟩,rfl⟩

theorem rear : Divide (panel d ∪ panel b) d b :=
  ⟨⟨h.fixed.a,h.other.b,h.match_rim.trans h.other.eq,
    h.free.mono_right ((face_sub _).trans h.other.right)⟩,rfl⟩

theorem hit_fixed (p : z ∈ panel d) (k : z ∈ K) : z = x :=
  (h.s.only _ (h.fixed.left p) k).resolve_right (fun l =>
    disjoint_left.mp h.fixed.symm.miss h.end_s (l ▸ p))

theorem back_excludes (p : z ∈ panel b) (k : z ∈ K) : z = u :=
  (h.t.only _ (h.other.right p) k).resolve_right (fun l =>
    disjoint_left.mp h.other.miss h.end_t (l ▸ p))

theorem left_pass (m : x ∈ face d) : Passage K (panel d ∪ panel a) x :=
  h.s.first.transfer ((h.fixed.near m).trans (h.front.near m).symm)

theorem end_pass : Passage K (panel d ∪ panel a) v :=
  h.t.last.transfer ((h.other.near h.end_t).trans (h.front.symm.near h.end_t).symm)

theorem opposite (p : Cyclic K) (i : x ∈ face d) : u ∈ face b := by
  refine h.right_side.resolve_left fun k => ?_
  have pass : Passage K (panel d ∪ panel b) x :=
    h.s.first.transfer ((h.fixed.near i).trans (h.rear.near i).symm)
  obtain ⟨z,l,m,n⟩ := p.another h.rear.round pass
  have j := l.resolve_left (fun w => n (h.hit_fixed w m))
  exact disjoint_left.mp h.other.miss k ((h.back_excludes j m) ▸ j)

theorem together (p : Cyclic K) (i : x ∈ face e) : u ∈ face a := by
  obtain ⟨z,l,m,n⟩ := p.another h.front.round h.end_pass
  have j := l.resolve_left fun w => disjoint_left.mp h.fixed.symm.miss i ((h.hit_fixed w m) ▸ w)
  have k := (h.t.only _ (h.other.left j) m).resolve_right n
  exact h.other.in_face (k ▸ j) (h.seam_eq ▸ disjoint_right.mp h.clear h.t.first.knot)

theorem merged (p : Cyclic K) (i : x ∈ face d) :
    Through K (panel d ∪ panel a) x v := by
  have n : x ≠ v := fun e => disjoint_left.mp h.free i (e.symm ▸ h.t.last.sheet)
  refine ⟨h.front.round,n,h.left_pass i,h.end_pass,?_⟩
  rintro z (w|w) k
  · exact Or.inl (h.hit_fixed w k)
  exact Or.inr ((h.t.only _ (h.other.left w) k).resolve_left fun l =>
    disjoint_left.mp h.other.symm.miss (h.opposite p i) (l ▸ w))

theorem retained (p : Cyclic K) (i : x ∈ face e) :
    Through K (panel d ∪ panel a) u v := by
  have m := h.together p i
  refine ⟨h.front.round,h.t.ne,
    h.t.first.transfer ((h.other.near m).trans (h.front.symm.near m).symm),h.end_pass,?_⟩
  rintro z (w|w) k
  · exact (disjoint_left.mp h.fixed.symm.miss i ((h.hit_fixed w k) ▸ w)).elim
  exact h.t.only _ (h.other.left w) k

theorem free_disk (i : x ∈ face e) : Disjoint (panel d) K :=
  disjoint_left.mpr fun _ w k => disjoint_left.mp h.fixed.symm.miss i ((h.hit_fixed w k) ▸ w)

end First
end
end Tame.Cut
end

/-! ## Intrexagon.CutErase -/
section

/-! # Removing an inessential innermost circle decreases the number of circles -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

theorem eq_off (p : EqOn E id Uᶜ) (h : x ∉ closure U) : ∀ᶠ y in 𝓝 x, E y = y := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z t
  exact p (show z ∉ U from fun j => t (subset_closure j))

theorem stays (p : EqOn E id Uᶜ) (m : x ∈ U) : E x ∈ U := by
  by_contra n
  have e : E x = x := E.injective (p n)
  exact n (e.symm ▸ m)

theorem support_image (p : EqOn E id Uᶜ) (m : S ⊆ V) (t : U ⊆ V) : E '' S ⊆ V := by
  rintro _ ⟨y,h,rfl⟩
  by_cases e : y ∈ U
  · exact t (stays p e)
  exact (show E y = y from p e).symm ▸ m h

theorem erasing (p : Cyclic K) (c : IsClosed K) (z : Cross S T)
    (h : First K S T x y u v d e a b) (i : x ∈ face e) (w : Rings (S ∩ T) C)
    (l : seam d ∈ C) (o : IsOpen U) (s : panel d ⊆ U) :
    ∃ B J, Through K B u v ∧ B ⊆ U ∪ T ∧ Cross S B ∧ S ∩ B = S ∩ face a ∧
      Rings (S ∩ B) J ∧ J.ncard < C.ncard ∧
      (∀ y ∈ S ∩ B, SameAt B T y) ∧ SameAt B T u ∧ SameAt B T v := by
  have j : seam a ∈ C := h.seam_eq ▸ l
  have q := restrict_face w inter_subset_right h.other j
  have r : (S ∩ T) ∩ face a = S ∩ face a := by
    rw [inter_assoc,inter_eq_self_of_subset_right ((face_sub _).trans h.other.left)]
  rw [r] at q
  obtain ⟨D,f,m,g⟩ := normal_exists_closure_subset h.fixed.a.compact.isClosed
    (o.inter c.isOpen_compl) (show panel d ⊆ U ∩ Kᶜ from fun _ k => ⟨s k,disjoint_left.mp (h.free_disk i) k⟩)
  obtain ⟨H,k,t,eq,near⟩ := remove_disk h.s.round h.front.toPair h.fixed.left (rings_closed q) f m
  let B := H '' (panel d ∪ panel a)
  have n (x) (a : x ∈ K) : x ∉ closure D := fun u => (g u).2 a
  have b : Through K B u v := (h.retained p i).preserve k (fun x a => eq_off t (n x a))
  have sub : S ∩ B ⊆ S ∩ T := eq.subset.trans
    (fun _ w => ⟨w.1,h.other.left (face_sub _ w.2)⟩)
  have v0 (x) (a : x ∈ S ∩ B) : SameAt B T x :=
    (near x (eq.subset a)).trans (h.other.near (eq.subset a).2).symm
  have v1 (x) (k0 : x ∈ K) (a0 : x ∈ face a) : SameAt B T x :=
    SameAt.trans (fixed_germ t (n x k0) _)
      ((h.front.symm.near a0).trans (h.other.near a0).symm)
  refine ⟨B,_,b,support_image t (union_subset_union s h.other.left)
    ((subset_closure.trans g).trans (inter_subset_left.trans subset_union_left)),
    fun x a => (z x (sub a)).change (SameAt.refl _ _) (v0 _ a).symm,eq,?_,
    rings_smaller w h.other j,v0,v1 _ h.t.first.knot (h.together p i),v1 _ h.t.last.knot h.end_t⟩
  exact eq.symm ▸ q

theorem first_cap (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (w : Rings (S ∩ T) C) (a : (S ∩ T).Nonempty) :
    ∃ d e b g, First K S T x y u v d e b g ∧ seam d ∈ C := by
  obtain ⟨d,e,p,j,m,n⟩ := innermost s.round w inter_subset_left s.last.sheet
    (disjoint_right.mp k s.last.knot) a
  have l := w.sub j
  obtain ⟨b,g,r,f,_,z⟩ := matched_division t.round p.a (l.trans inter_subset_right) t.last.sheet
    (disjoint_right.mp (k.mono_left l) t.last.knot)
  have u : Disjoint (face d) T := disjoint_left.mpr fun _ i v =>
    disjoint_left.mp n i ⟨p.left (face_sub _ i),v⟩
  exact ⟨d,e,b,g,⟨s,t,k,p,r,f,u,m,z⟩,j⟩

end
end Tame.Cut
end

/-! ## Intrexagon.CutMerge -/
section

/-! # Merging two interlaced pairs of passages -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U D K : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

theorem first_essential (p : Cyclic K) (c : IsClosed K) (s : Through K S x y)
    (t : Through K T u v) (k : Disjoint (S ∩ T) K) (z : Cross S T) (j : Apart S u v)
    (o : IsOpen U) (i : S ⊆ U) (l : T ⊆ U) :
    ∃ B d e a b, First K S B x y u v d e a b ∧ x ∈ face d ∧ B ⊆ U ∧
      SameAt B T u ∧ SameAt B T v ∧ S ∩ B ⊆ S ∩ T := by
  classical
  let P (n : ℕ) := ∃ B C, Through K B u v ∧ Cross S B ∧ Rings (S ∩ B) C ∧ C.ncard = n ∧
      B ⊆ U ∧ SameAt B T u ∧ SameAt B T v ∧ S ∩ B ⊆ S ∩ T
  obtain ⟨C,w⟩ := crossing s.round t.round z
  have h : ∃ n, P n :=
    ⟨_,T,C,t,z,w,rfl,l,SameAt.refl _ _,SameAt.refl _ _,Subset.rfl⟩
  obtain ⟨B,J,t',z',q,r,a0,b0,b1,g⟩ := Nat.find_spec h
  have m := j.inter t'.round.connected t'.first.sheet t'.last.sheet
  obtain ⟨d,e,a,b,f,y0⟩ := first_cap s t' (k.mono_left g) q m
  refine ⟨B,d,e,a,b,f,?_,a0,b0,b1,g⟩
  refine f.left_side.resolve_right fun n => ?_
  obtain ⟨B',M,t0,sub,z0,eq,w0,lt,_,gu,gv⟩ :=
    erasing p c z' f n q y0 o (f.fixed.left.trans i)
  have s0 : S ∩ B' ⊆ S ∩ B := eq.subset.trans
    (fun _ k => ⟨k.1,f.other.left (face_sub _ k.2)⟩)
  have small : P M.ncard := ⟨B',M,t0,z0,w0,rfl,sub.trans (union_subset Subset.rfl a0),
    gu.trans b0,gv.trans b1,s0.trans g⟩
  exact lt.not_ge (r.symm ▸ Nat.find_min' h small)

theorem position_away (c : IsClosed K) (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (o : IsOpen U) (l : T ⊆ U) :
    ∃ B, Through K B u v ∧ Cross S B ∧ B ⊆ U ∧ ∀ z ∈ K, SameAt B T z := by
  obtain ⟨D,f,m,g⟩ := normal_exists_closure_subset
    (s.round.compact.isClosed.inter t.round.compact.isClosed)
    (o.inter c.isOpen_compl) (show S ∩ T ⊆ U ∩ Kᶜ from fun _ h => ⟨l h.2,disjoint_left.mp k h⟩)
  obtain ⟨E,b,e,q⟩ := position s.round t.round f m
  have n (y) (a : y ∈ K) : y ∉ closure D := fun w => (g w).2 a
  exact ⟨_,t.preserve b (fun x a => eq_off e (n x a)),q,
    support_image e l ((subset_closure.trans g).trans inter_subset_left),
    fun z a => fixed_germ e (n z a) T⟩

/-- The portions at the two surviving points are unchanged on ambient neighborhoods. -/
theorem merge (p : Cyclic K) (c : IsClosed K) (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (j : Apart S u v) (o : IsOpen U) (i : S ⊆ U) (l : T ⊆ U) :
    ∃ B, Through K B x v ∧ B ⊆ U ∧ SameAt B S x ∧ SameAt B T v := by
  obtain ⟨D,t0,z,a0,w⟩ := position_away c s t k o l
  have n : Disjoint (S ∩ D) K := disjoint_left.mpr fun z h a =>
    disjoint_left.mp k ⟨h.1,(w z a).self.mp h.2⟩ a
  obtain ⟨B,d,e,a,b,h,m,r,_,q,_⟩ := first_essential p c s t0 n z j o i a0
  exact ⟨_,h.merged p m,union_subset (h.fixed.left.trans i) (h.other.left.trans r),
    (h.front.near m).trans (h.fixed.near m).symm,
    ((h.front.symm.near h.end_t).trans (h.other.near h.end_t).symm).trans
      (q.trans (w v t.last.knot))⟩

end
end Tame.Cut
end

/-! ## Intrexagon.RingCut -/
section

/-! # Reducing to circles separating both pairs of marked points -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)} {b' d' e' : Plane → R3}
variable {u v z w : R3}

/-- Every circle cuts off at most one of the two marked points on either side. -/
def Essential (S : Set R3) (C : Set (Set R3)) (x y : R3) :=
  ∀ ⦃d e⦄, Divide S d e → seam d ∈ C → x ∈ face e → y ∈ face e → False

theorem Essential.flip (h : Essential S C x y) : Essential S C y x :=
  fun _ _ p j k m => h p j m k

theorem Essential.sides (h : Essential S C x y) (s : Through K S x y)
    (q : Divide S d e) (l : seam d ∈ C) (c : Disjoint (seam d) K) (j : y ∈ face e) :
    x ∈ face d :=
  (q.cases s.first.sheet (disjoint_right.mp c s.first.knot)).resolve_right (fun k => h q l k j)

theorem inner_missing (s : Through K S x y) (w : Rings (S ∩ T) C)
    (n : ¬ Essential S C x y) :
    ∃ d e, Divide S d e ∧ seam d ∈ C ∧ x ∈ face e ∧ y ∈ face e ∧ Disjoint (face d) T := by
  unfold Essential at n
  push Not at n
  obtain ⟨d,e,q,j,i,k,_⟩ := n
  by_cases a : ((S ∩ T) ∩ face d).Nonempty
  · have h := restrict_face w inter_subset_left q j
    obtain ⟨d',e',p,l,m,t⟩ := innermost s.round h (inter_subset_left.trans inter_subset_left)
      s.last.sheet (fun r => disjoint_left.mp q.dis r.2 k) a
    have b := q.smaller p l.2 k m
    refine ⟨_,_,p,l.1,p.symm.out s.first.sheet (fun r => disjoint_left.mp q.dis (b r) i),m,
      disjoint_left.mpr ?_⟩
    exact fun _ u v => disjoint_left.mp t u ⟨⟨p.left (face_sub _ u),v⟩,b (face_sub _ u)⟩
  exact ⟨d,e,q,j,i,k,disjoint_left.mpr fun z u v => a ⟨z,⟨q.left (face_sub _ u),v⟩,u⟩⟩

theorem first_missing (s : Through K S x y) (t : Through K T u v) (z : Disjoint (S ∩ T) K)
    (w : Rings (S ∩ T) C) (n : ¬ Essential S C x y) :
    ∃ d e a b, First K S T x y u v d e a b ∧ seam d ∈ C ∧ x ∈ face e := by
  obtain ⟨d,e,p,l,i,j,f⟩ := inner_missing s w n
  have k := w.sub l
  obtain ⟨a,b,q,m,_,r⟩ := matched_division t.round p.a (k.trans inter_subset_right) t.last.sheet
    (disjoint_right.mp (z.mono_left k) t.last.knot)
  exact ⟨d,e,a,b,⟨s,t,z,p,q,m,f,j,r⟩,l,i⟩

theorem Essential.other (h : Essential S C x y) (p : Cyclic K)
    (s : Through K S x y) (t : Through K T u v) (z : Disjoint (S ∩ T) K)
    (w : Rings (S ∩ T) C) : Essential T C u v := by
  by_contra n
  rw [inter_comm] at w z
  obtain ⟨d,e,a,b,m,l,i⟩ := first_missing t s z w n
  exact h m.other.symm ((m.seam_eq.trans m.other.trace) ▸ l) (m.together p i) m.end_t

/-- A prescribed neighborhood contains any cap that might have to be exchanged. -/
def Room (S A V : Set R3) (x y : R3) :=
  ∀ ⦃d e⦄, Divide S d e → seam d ⊆ A → x ∈ face e → y ∈ face e → panel d ⊆ V

theorem clean_rings (p : Cyclic K) (c : IsClosed K) (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (o : IsOpen U) (l : T ⊆ U)
    (g : IsOpen V) (a0 : U ⊆ V) (room : Room S (S ∩ U) V x y) :
    ∃ B C, Through K B u v ∧ B ⊆ V ∧ S ∩ B ⊆ S ∩ U ∧ Disjoint (S ∩ B) K ∧
      Rings (S ∩ B) C ∧ Essential S C x y ∧ Essential B C u v := by
  classical
  let P (n : ℕ) := ∃ B C, Through K B u v ∧ Cross S B ∧ Rings (S ∩ B) C ∧
    C.ncard = n ∧ B ⊆ V ∧ S ∩ B ⊆ S ∩ U ∧ Disjoint (S ∩ B) K
  obtain ⟨D,b,z,i,q⟩ := position_away c s t k o l
  obtain ⟨C,w⟩ := crossing s.round b.round z
  have h : ∃ n, P n := ⟨_,D,C,b,z,w,rfl,i.trans a0,inter_subset_inter_right S i,
    disjoint_left.mpr fun y m j => disjoint_left.mp k ⟨m.1,(q _ j).self.mp m.2⟩ j⟩
  obtain ⟨B,J,t',z',w',e,m,i',j⟩ := Nat.find_spec h
  have r : Essential S J x y := by
    by_contra n
    obtain ⟨d,e',a,b',u0,d0,f⟩ := first_missing s t' j w' n
    have sub := room u0.fixed ((w'.sub d0).trans i') f u0.end_s
    obtain ⟨B',M,t0,sub,z0,eq,w0,lt,_⟩ := erasing p c z' u0 f w' d0 g sub
    have v0 : S ∩ B' ⊆ S ∩ B := eq.subset.trans
      (fun _ k => ⟨k.1,u0.other.left (face_sub _ k.2)⟩)
    have small : P M.ncard := ⟨B',M,t0,z0,w0,rfl,sub.trans (union_subset Subset.rfl m),
      v0.trans i',j.mono_left v0⟩
    exact lt.not_ge (e.symm ▸ Nat.find_min' h small)
  exact ⟨B,J,t',m,i',j,w',r,r.other p s t' j w'⟩

end
end Tame.Cut
end

/-! ## Intrexagon.RingOrder -/
section

/-! # Linearly ordering the circles between two marks -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S K L : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

def rankAt (C : Set (Set R3)) (d : Plane → R3) :=
  {L ∈ C | L ⊆ face d}.ncard

theorem rank_lt (w : Rings K C) (q : Divide S d e) (l : seam d ∈ C)
    (m : panel d ⊆ face a) : rankAt C d < rankAt C a := by
  refine Set.ncard_lt_ncard ⟨fun _ h => ⟨h.1,h.2.trans ((face_sub d).trans m)⟩,?_⟩ (w.finite.sep _)
  intro n
  obtain ⟨x,h⟩ := loop_nonempty (w.loops _ l)
  exact disjoint_left.mp q.a.exclude ((n ⟨l,(seam_sub d).trans m⟩).2 h) h

structure Level (S : Set R3) (C : Set (Set R3)) (x y : R3) (d e : Plane → R3) : Prop where
  split : Divide S d e
  loop : seam d ∈ C
  first : x ∈ face d
  last : y ∈ face e

theorem Level.swap (h : Level S C x y d e) : Level S C y x e d :=
  ⟨h.split.symm,h.split.trace ▸ h.loop,h.last,h.first⟩

theorem Level.compare (h : Level S C x y d e) (g : Level S C x y a b) (w : Rings K C)
    (n : seam d ≠ seam a) :
    (panel d ⊆ face a ∧ panel b ⊆ face e) ∨ (panel a ⊆ face d ∧ panel e ⊆ face b) := by
  have comp (p : Level S C x y d e) (q : Level S C x y a b) (i : panel d ⊆ face a) :
      panel b ⊆ face e := by
    intro z m
    exact p.split.symm.out (q.split.right m) (fun t => disjoint_left.mp q.split.miss (i t) m)
  rcases g.split.only (loop_connected (w.loops _ h.loop)) ((seam_sub _).trans h.split.left)
    (w.sep _ h.loop _ g.loop n) with k|k
  · have m := g.split.smaller h.split k g.last h.last
    exact Or.inl ⟨m,comp h g m⟩
  rw [h.split.trace] at k
  have m := g.split.symm.smaller h.split.symm k g.first h.first
  refine Or.inr ⟨?_,m⟩
  intro z v
  exact h.split.out (g.split.left v) (fun t => disjoint_left.mp g.split.symm.miss (m t) v)

theorem Level.lt (h : Level S C x y d e) (g : Level S C x y a b) (w : Rings K C)
    (n : seam d ≠ seam a) (l : rankAt C d ≤ rankAt C a) :
    panel d ⊆ face a ∧ panel b ⊆ face e :=
  (h.compare g w n).resolve_right fun i => l.not_gt (rank_lt w g.split g.loop i.1)

theorem Level.le (h : Level S C x y d e) (g : Level S C x y a b) (w : Rings K C)
    (n : seam d ≠ seam a) : rankAt C d ≠ rankAt C a :=
  fun e => (rank_lt w h.split h.loop (h.lt g w n e.le).1).ne e

def distance (a b : ℕ) := a - b + (b - a)

theorem adjacent_values {α : Type*} (f : α → ℕ) (X Y : Set α) (m : X.Nonempty) (n : Y.Nonempty)
    (d : Disjoint X Y) (c : X ∪ Y = univ) (i : Injective f) :
    ∃ x ∈ X, ∃ y ∈ Y, ∀ z, z ≠ x → z ≠ y →
      (f z < f x ∧ f z < f y) ∨ (f x < f z ∧ f y < f z) := by
  classical
  let P := fun a => ∃ x ∈ X, ∃ y ∈ Y, distance (f x) (f y) = a
  obtain ⟨u,h⟩ := m
  obtain ⟨v,k⟩ := n
  have a : ∃ a, P a := ⟨_,u,h,v,k,rfl⟩
  obtain ⟨x,r,y,s,e⟩ := Nat.find_spec a
  have xy := i.ne (show x ≠ y from fun h => disjoint_left.mp d (h ▸ r) s)
  refine ⟨x,r,y,s,fun z b g => ?_⟩
  have zx := i.ne b
  have zy := i.ne g
  rcases (c.symm.subset (mem_univ z)) with l|l
  · have t := Nat.find_min' a (show P (distance (f z) (f y)) from ⟨z,l,y,s,rfl⟩)
    unfold distance at e t
    omega
  have t := Nat.find_min' a (show P (distance (f x) (f z)) from ⟨x,r,z,l,rfl⟩)
  unfold distance at e t
  omega

end
end Tame.Cut
end

/-! ## Intrexagon.RingGap -/
section

/-! # Two consecutive circles with rims in opposite patches -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K L : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ}
  {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

structure Gap (S T U V : Set R3) (d e a b : Plane → R3) : Prop where
  left : Divide S d e
  right : Divide S a b
  sep : Disjoint (panel d) (panel a)
  start : seam d ⊆ T ∩ U
  finish : seam a ⊆ T ∩ V
  clear : Disjoint (face e ∩ face b) T

theorem Gap.swap (h : Gap S T U V d e a b) : Gap S T V U a b d e :=
  ⟨h.right,h.left,h.sep.symm,h.finish,h.start,by rw [inter_comm]; exact h.clear⟩

theorem gap_away {ι : Type*} {l r : ι} {D E : ι → Plane → R3} {f : ι → ℕ}
    (w : Rings (S ∩ T) C)
    (h : ∀ i, Level S C x y (D i) (E i)) (le : f l ≤ f r)
    (i : ∀ j k, j ≠ k → seam (D j) ≠ seam (D k))
    (j : ∀ L ∈ C, ∃ k, seam (D k) = L)
    (k : ∀ a, f a = rankAt C (D a)) (n : l ≠ r)
    (p : ∀ a, a ≠ l → a ≠ r → (f a < f l ∧ f a < f r) ∨ (f l < f a ∧ f r < f a)) :
    Disjoint (panel (D l)) (panel (E r)) ∧ Disjoint (face (E l) ∩ face (D r)) T := by
  have ord {a b : ι} (v : a ≠ b) (t : f a ≤ f b) :=
    (h a).lt (h b) w (i a b v) (by rwa [← k,← k])
  refine ⟨(h r).split.miss.mono_left (ord n le).1,disjoint_left.mpr ?_⟩
  intro z m g
  obtain ⟨L,b,q⟩ := w.union.subset ⟨(h l).split.right (face_sub _ m.1),g⟩
  obtain ⟨a,rfl⟩ := j _ b
  have l0 : a ≠ l := by
    rintro rfl
    exact disjoint_left.mp (h a).split.symm.miss m.1 (seam_sub _ q)
  have r0 : a ≠ r := by
    rintro rfl
    exact disjoint_left.mp (h a).split.a.exclude m.2 q
  rcases p a l0 r0 with c|c
  · exact disjoint_left.mp (h l).split.dis ((ord l0 c.1.le).1 (seam_sub _ q)) m.1
  exact disjoint_left.mp (h a).split.a.exclude ((ord r0.symm c.2.le).1 (face_sub _ m.2)) q

theorem choose_gap (w : Rings (S ∩ T) C) (h : Essential S C x y)
    (s : Through K S x y) (z : Disjoint (S ∩ T) K) (m : ∀ L ∈ C, L ⊆ U ∨ L ⊆ V)
    (n : Disjoint U V) (p : (S ∩ T ∩ U).Nonempty) (q : (S ∩ T ∩ V).Nonempty) :
    ∃ d e a b, Gap S T U V d e a b ∧ seam d ∈ C ∧ seam a ∈ C := by
  have r (i : C) : ∃ d e, Level S C x y d e ∧ seam d = i.val := by
    obtain ⟨d,e,g,t,f⟩ := divide_off s.round (w.loops _ i.property)
      ((w.sub i.property).trans inter_subset_left) s.last.sheet
      (disjoint_right.mp (z.mono_left (w.sub i.property)) s.last.knot)
    have k : seam d ∈ C := t.symm ▸ i.property
    exact ⟨d,e,⟨g,k,h.sides s g k (z.mono_left (w.sub k)) f,f⟩,t⟩
  choose D E r j using r
  let f := fun i => rankAt C (D i)
  let X : Set C := {i | i.val ⊆ U}
  let Y : Set C := {i | i.val ⊆ V}
  have a0 : X.Nonempty := by
    obtain ⟨z,t,d⟩ := p
    obtain ⟨L,i,b⟩ := w.union.subset t
    exact ⟨⟨L,i⟩,(m _ i).resolve_right (fun g => disjoint_left.mp n d (g b))⟩
  have b0 : Y.Nonempty := by
    obtain ⟨z,t,d⟩ := q
    obtain ⟨L,i,b⟩ := w.union.subset t
    exact ⟨⟨L,i⟩,(m _ i).resolve_left (fun g => disjoint_left.mp n (g b) d)⟩
  have d0 : Disjoint X Y := by
    rw [disjoint_left]
    intro i b c
    obtain ⟨x,g⟩ := loop_nonempty (w.loops _ i.property)
    exact disjoint_left.mp n (b g) (c g)
  have inj (i k : C) (l : i ≠ k) : seam (D i) ≠ seam (D k) :=
    fun e => l (Subtype.ext ((j i).symm.trans (e.trans (j k))))
  have c0 : X ∪ Y = univ := eq_univ_of_forall fun i => m _ i.property
  have all (L) (i : L ∈ C) : ∃ k, seam (D k) = L := ⟨⟨L,i⟩,j _⟩
  obtain ⟨a,t,b,u,k⟩ := adjacent_values f X Y a0 b0 d0 c0
    (fun i k e => Classical.byContradiction (fun n => (r i).le (r k) w (inj i k n) e))
  have l : a ≠ b := fun i => disjoint_left.mp d0 (i ▸ t) u
  have left : seam (D a) ⊆ T ∩ U :=
    (j a).subset.trans (subset_inter ((w.sub a.property).trans inter_subset_right) t)
  have right : seam (D b) ⊆ T ∩ V :=
    (j b).subset.trans (subset_inter ((w.sub b.property).trans inter_subset_right) u)
  rcases le_total (f a) (f b) with le|le
  · obtain ⟨i,y⟩ := gap_away w r le inj all (fun _ => rfl) l k
    exact ⟨_,_,_,_,⟨(r a).split,(r b).split.symm,i,left,(r b).split.trace ▸ right,y⟩,(r a).loop,(r b).swap.loop⟩
  obtain ⟨i,y⟩ := gap_away w r le inj all (fun _ => rfl) l.symm
    (fun z w t => (k z t w).imp And.symm And.symm)
  exact ⟨_,_,_,_,Gap.swap ⟨(r b).split,(r a).split.symm,i,right,(r a).split.trace ▸ left,y⟩,(r a).swap.loop,(r b).loop⟩

end
end Tame.Cut
end

/-! ## Intrexagon.RingBelt -/
section

/-! # The annulus left after two disjoint caps are removed -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {u v z w : R3}

structure Ends (S : Set R3) (d e a b : Plane → R3) : Prop where
  left : Divide S d e
  right : Divide S a b
  sep : Disjoint (panel d) (panel a)

abbrev belt (e b : Plane → R3) := panel e ∩ panel b
abbrev between (e b : Plane → R3) := face e ∩ face b

theorem Gap.ends (g : Gap S T U V d e a b) : Ends S d e a b := ⟨g.left,g.right,g.sep⟩

namespace Ends
variable (p : Ends S d e a b)
include p

theorem swap : Ends S a b d e := ⟨p.right,p.left,p.sep.symm⟩

theorem near : panel d ⊆ face b :=
  fun _ t => p.right.symm.out (p.left.left t) (disjoint_left.mp p.sep t)

theorem rim : seam d ⊆ belt e b :=
  subset_inter (p.left.trace.symm ▸ seam_sub e)
    ((seam_sub _).trans (p.near.trans (face_sub _)))

theorem outer : panel d ∩ belt e b = seam d :=
  Subset.antisymm (fun _ h => p.left.boundary.subset ⟨h.1,h.2.1⟩)
    (subset_inter (seam_sub d) p.rim)

theorem cover : panel e = panel a ∪ belt e b := by
  refine Subset.antisymm ?_ (union_subset (p.swap.near.trans (face_sub _)) inter_subset_left)
  intro z t
  exact (p.right.union.subset (p.left.right t)).imp id fun k => ⟨t,k⟩

theorem front : seam d ⊆ closure (between e b) := by
  intro z t
  have i : z ∈ closure (face e) := p.left.b.full.symm.subset (p.rim t).1
  have n : z ∉ panel a := disjoint_left.mp p.sep (seam_sub _ t)
  apply mem_closure_iff_nhds.mpr
  intro W w
  obtain ⟨v,⟨m,k⟩,l⟩ := mem_closure_iff_nhds.mp i _
    (inter_mem w (p.right.a.compact.isClosed.isOpen_compl.mem_nhds n))
  exact ⟨v,m,l,p.right.symm.out (p.left.right (face_sub _ l)) k⟩

theorem sides : belt e b = seam d ∪ seam a ∪ between e b := by
  have m : seam a ⊆ belt e b := by rw [belt,inter_comm]; exact p.swap.rim
  refine Subset.antisymm ?_ (union_subset (union_subset p.rim m)
    (inter_subset_inter (face_sub _) (face_sub _)))
  rintro z ⟨u,v⟩
  by_cases n : z ∈ seam d ∪ seam a
  · exact Or.inl n
  exact Or.inr ⟨p.left.symm.in_face u (fun t => n (Or.inl (p.left.trace.symm ▸ t))),
    p.right.symm.in_face v (fun t => n (Or.inr (p.right.trace.symm ▸ t)))⟩

theorem full : closure (between e b) = belt e b := by
  refine Subset.antisymm (closure_minimal (inter_subset_inter (face_sub _) (face_sub _))
    (p.left.b.compact.isClosed.inter p.right.b.compact.isClosed)) ?_
  rw [p.sides]
  exact union_subset (union_subset p.front (by rw [between,inter_comm]; exact p.swap.front)) subset_closure

theorem connected : IsPreconnected (between e b) := by
  obtain ⟨r,h,_,i⟩ := compact_core p.right.b p.left.a.compact.isClosed p.near
  let Z := b '' closedBall (0:Plane) r
  have t : closedBall (0:Plane) r ⊆ inner := fun z m =>
    inner_iff.mpr (by rw [mem_closedBall,dist_zero_right] at m; exact m.trans_lt h.2)
  have z : IsClosed Z := ((isCompact_closedBall _ _).image_of_continuousOn
    (p.right.b.cont.mono (t.trans inner_slab))).isClosed
  have span : b '' strip r ⊆ between e b := by
    intro x m
    have n := image_mono (f := b) (strip_inside r) m
    exact ⟨p.left.symm.out (p.right.right (face_sub _ n)) (disjoint_left.mp i m),n⟩
  have big : face b ∩ Zᶜ ⊆ b '' strip r := by
    rintro _ ⟨⟨y,m,rfl⟩,k⟩
    exact ⟨y,⟨lt_of_not_ge fun n => k ⟨y,by rwa [mem_closedBall,dist_zero_right],rfl⟩,
      inner_iff.mp m⟩,rfl⟩
  have con := (strip_connected h.1).image _ (p.right.b.cont.mono (strip_slab r))
  have miss : between e b ⊆ (panel a)ᶜ := fun _ l => disjoint_left.mp p.right.symm.miss l.2
  have step (U V : Set R3) (o : IsOpen U) (q : IsOpen V) (k : between e b ⊆ U ∪ V)
      (m : (between e b ∩ U).Nonempty) (n : (between e b ∩ V).Nonempty)
      (w : b '' strip r ⊆ U) : (between e b ∩ (U ∩ V)).Nonempty := by
    obtain ⟨x,j,l⟩ := m
    obtain ⟨y,f,g⟩ := n
    have a0 := p.right.a.compact.isClosed.isOpen_compl
    obtain ⟨v,d,s,h'⟩ := p.left.b.connected _ _ ((o.inter a0).union z.isOpen_compl)
      (q.inter a0) (by
        intro u v
        by_cases m : u ∈ panel a
        · exact Or.inl (Or.inr (fun e => disjoint_left.mp p.right.symm.miss
            (image_mono t e) m))
        have j : u ∈ between e b := ⟨v,p.right.symm.out (p.left.right (face_sub _ v)) m⟩
        exact (k j).imp (fun l => Or.inl ⟨l,m⟩) (fun l => ⟨l,m⟩))
      ⟨x,j.1,Or.inl ⟨l,miss j⟩⟩ ⟨y,f.1,g,miss f⟩
    have e0 := p.right.symm.out (p.left.right (face_sub _ d)) h'.2
    exact ⟨v,⟨d,e0⟩,s.elim And.left (fun b => w (big ⟨e0,b⟩)),h'.1⟩
  intro U V o q k m n
  by_cases j : (b '' strip r ∩ U).Nonempty
  · by_cases l : (b '' strip r ∩ V).Nonempty
    · obtain ⟨x,a,s⟩ := con _ _ o q (span.trans k) j l
      exact ⟨x,span a,s⟩
    exact step U V o q k m n (fun _ a => (k (span a)).resolve_right (fun b => l ⟨_,a,b⟩))
  rw [inter_comm U V]
  exact step V U q o (by rwa [union_comm]) n m
    (fun _ a => (k (span a)).resolve_left (fun b => j ⟨_,a,b⟩))

end Ends

end
end Tame.Cut
end

/-! ## Intrexagon.RingCapped -/
section

/-! # Replacing both end disks of a polygonal annulus -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S : Set R3} {x y : R3} {a b d e : Plane → R3}
variable {z : R3}

variable {W : Set R3}

structure Capped (S W : Set R3) (d a : Plane → R3) : Prop where
  round : Round S
  left : Disk d
  right : Disk a
  sep : Disjoint (panel d) (panel a)
  front : panel d ∩ W = seam d
  rear : panel a ∩ W = seam a
  union : S = panel d ∪ panel a ∪ W

theorem Ends.capped (p : Ends S d e a b) : Capped S (belt e b) d a :=
  ⟨p.left.round,p.left.a,p.right.a,p.sep,p.outer,by rw [belt,inter_comm (panel e)]; exact p.swap.outer,
    by rw [p.left.union,p.cover,union_assoc]⟩

theorem Capped.swap (p : Capped S W d a) : Capped S W a d :=
  ⟨p.round,p.right,p.left,p.sep.symm,p.rear,p.front,p.union.trans (by rw [union_comm (panel d)])⟩

theorem Capped.sub (p : Capped S W d a) : panel d ⊆ S :=
  (subset_union_left.trans subset_union_left).trans p.union.symm.subset

theorem Capped.wall (p : Capped S W d a) : W ⊆ S :=
  subset_union_right.trans p.union.symm.subset

theorem Capped.miss (p : Capped S W d a) : Disjoint (face d) W :=
  disjoint_left.mpr fun _ i j => disjoint_left.mp p.left.exclude i (p.front.subset ⟨face_sub _ i,j⟩)

theorem Capped.cut (p : Capped S W d a) :
    ∃ e, Divide S d e ∧ panel e = panel a ∪ W := by
  obtain ⟨e,q,t⟩ := p.round.other p.left p.sub
  have s : Divide S d e := ⟨q,t⟩
  refine ⟨e,s,Subset.antisymm ?_ ?_⟩
  · intro z h
    rcases p.union.subset (s.right h) with (k|k)|k
    · exact Or.inr (p.front.symm.subset (s.boundary.subset ⟨k,h⟩)).2
    · exact Or.inl k
    exact Or.inr k
  intro z h
  have n : z ∉ face d := by
    intro b
    exact h.elim (disjoint_left.mp p.sep (face_sub _ b)) (disjoint_left.mp p.miss b)
  exact of_not_not fun y => n (s.out (h.elim (fun i => p.swap.sub i) (fun i => p.wall i)) y)

theorem Capped.at_mark (p : Capped S W d a) (m : x ∈ face d) : SameAt S (panel d) x := by
  obtain ⟨e,q,_⟩ := p.cut
  exact q.near m

end
end Tame.Cut
end

/-! ## Intrexagon.RingChange -/
section

/-! # Simultaneous capping of an annulus

The two discarded caps may meet the new caps. Matching on the original
abstract sphere avoids any requirement on those intersections. -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V L : Set R3} {x : R3} {F : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {a' d' : Plane → R3}
variable {u z w : R3}
variable {W : Set R3}

theorem fit_round (p : Round S) {F : R3 → R3} (q : Fit F S T) (l : Form S F) : Round T := by
  obtain ⟨f,g⟩ := p
  exact ⟨F ∘ f,q.cont.comp g.cont g.sub,q.inj.comp g.inj g.sub,l.comp g.pl g.sub,
    by rw [image_comp,g.eq,q.image]⟩

theorem fit_disk (p : Disk d) : Fit d slab (panel d) := Fit.inclusion p.cont p.inj

theorem form_inverse (p : Disk d) : Form (panel d) (invFunOn d slab) := by
  have i := fit_disk p
  have j := i.inverse slab_compact
  exact (p.inverse.reparam j.maps).move fun _ m => i.right m

theorem disk_match (p : Disk d) (q : Disk a) (s : Round T) (l : panel a ⊆ T)
    (h : seam d = seam a) :
    ∃ F : R3 → R3, Fit F (panel d) (panel a) ∧ Form (panel d) F ∧ EqOn F id (seam d) := by
  obtain ⟨b,q',e⟩ := s.other q l
  obtain ⟨g,w,_,i,j⟩ := (show Divide T a b from ⟨q',e⟩).rechart p h
  have k := (fit_disk p).inverse slab_compact
  have m := (fit_disk i).comp k
  rw [w] at m
  refine ⟨_,m,i.pl.comp (form_inverse p) k.maps,?_⟩
  rintro _ ⟨t,rfl⟩
  change g (invFunOn d slab (d (rim t))) = d (rim t)
  rw [(fit_disk p).left (rim_norm t).le]
  exact (j (mem_range_self _)).symm

theorem Capped.both (p : Capped S W d a) (k : IsClosed W)
    (t : Round T) (m : Disk d') (n : Disk a') (i : panel d' ⊆ T) (j : panel a' ⊆ T)
    (r : seam d' = seam d) (s : seam a' = seam a) (z : Disjoint (panel d') (panel a'))
    (l : Disjoint (face d') W) (h : Disjoint (face a') W) :
    Capped (panel d' ∪ panel a' ∪ W) W d' a' := by
  have first : panel d' ∩ W = seam d' :=
    Subset.antisymm (fun _ a => ((Disk.split _).subset a.1).resolve_left (disjoint_right.mp l a.2))
      (subset_inter (seam_sub _) (r.subset.trans (p.front.symm.subset.trans inter_subset_right)))
  have last : panel a' ∩ W = seam a' :=
    Subset.antisymm (fun _ a => ((Disk.split _).subset a.1).resolve_left (disjoint_right.mp h a.2))
      (subset_inter (seam_sub _) (s.subset.trans (p.rear.symm.subset.trans inter_subset_right)))
  obtain ⟨f,ff,fp,fe⟩ := disk_match p.left m t i r.symm
  obtain ⟨g,gf,gp,ge⟩ := disk_match p.right n t j s.symm
  obtain ⟨L,lf,fa,fb⟩ := ff.glue gf p.left.compact.isClosed p.right.compact.isClosed
    (fun _ a => (disjoint_left.mp p.sep a.1 a.2).elim)
    (fun _ a => (disjoint_left.mp z a.1 a.2).elim)
  have e : EqOn L id ((panel d ∪ panel a) ∩ W) := by
    rintro x ⟨b|b,c⟩
    · exact (fa b).trans (fe (p.front.subset ⟨b,c⟩))
    exact (fb b).trans (ge (p.rear.subset ⟨b,c⟩))
  have u : (panel d' ∪ panel a') ∩ W = (panel d ∪ panel a) ∩ W := by
    rw [union_inter_distrib_right,first,last,r,s,union_inter_distrib_right,p.front,p.rear]
  obtain ⟨M,mf,ma,mb⟩ := lf.glue (Fit.refl W)
    (p.left.compact.isClosed.union p.right.compact.isClosed) k e
      (by rw [e.image_eq,image_id,u])
  have f0 : Form (panel d ∪ panel a) M :=
    ((fp.congr fa.symm).join (gp.congr fb.symm)).congr ma.symm
  refine ⟨fit_round p.round (F := M) ?_ ?_,m,n,z,first,last,rfl⟩
  · rwa [p.union]
  rw [p.union]
  exact f0.join ((Writes.ident _ _).congr mb.symm)

theorem Gap.close (q : Gap S T U V d e a b) (t : Round T)
    (p : Disk d') (g : Disk a') (k : seam d' = seam d) (l : seam a' = seam a)
    (i : panel d' ⊆ U ∩ T) (j : panel a' ⊆ V ∩ T) (n : Disjoint U V) :
    Capped (panel d' ∪ panel a' ∪ belt e b) (belt e b) d' a' := by
  apply q.ends.capped.both (q.left.b.compact.isClosed.inter q.right.b.compact.isClosed)
    t p g (i.trans inter_subset_right) (j.trans inter_subset_right) k l
    (n.mono (i.trans inter_subset_left) (j.trans inter_subset_left))
  · rw [q.ends.sides]
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨k ▸ p.exclude,
      n.mono ((face_sub _).trans (i.trans inter_subset_left)) (q.finish.trans inter_subset_right)⟩,
      q.clear.symm.mono_left ((face_sub _).trans (i.trans inter_subset_right))⟩
  rw [q.ends.sides]
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨n.symm.mono
    ((face_sub _).trans (j.trans inter_subset_left)) (q.start.trans inter_subset_right),l ▸ g.exclude⟩,
    q.clear.symm.mono_left ((face_sub _).trans (j.trans inter_subset_right))⟩

end
end Tame.Cut
end

/-! ## Intrexagon.RingWindows -/
section

/-! # Localizing contacts of a comparison sphere to two patches -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K L : Set R3} {x y : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}
variable {O X Y B : Set R3}

structure Side (S O : Set R3) : Prop where
  closed : IsClosed O
  sub : S ⊆ O
  near : ∀ x ∈ O, x ∉ S → O ∈ 𝓝 x

structure Windows (S O V X Y : Set R3) : Prop where
  side : Side S O
  left : IsOpen X
  right : IsOpen Y
  sep : Disjoint X Y
  cover : V ∩ O ⊆ X ∪ Y

theorem Windows.swap (w : Windows S O V X Y) : Windows S O V Y X :=
  ⟨w.side,w.right,w.left,w.sep.symm,by rw [union_comm]; exact w.cover⟩

theorem Windows.cross (w : Windows S O V X Y) (c : IsPreconnected T)
    (i : T ⊆ V) (h : u ∈ T) (p : u ∈ X ∩ O) (k : v ∈ T) (q : v ∈ Y) :
    (T ∩ S ∩ X).Nonempty := by
  obtain ⟨z,b,⟨e,f⟩,m|m⟩ := isPreconnected_closed_iff.mp c _ _
    (w.side.closed.inter w.right.isClosed_compl) (isClosed_closure.union w.left.isClosed_compl)
    (show T ⊆ (O ∩ Yᶜ) ∪ (closure Oᶜ ∪ Xᶜ) by
      intro z _
      by_cases h : z ∈ X
      · by_cases j : z ∈ O
        · exact Or.inl ⟨j,disjoint_left.mp w.sep h⟩
        exact Or.inr (Or.inl (subset_closure j))
      exact Or.inr (Or.inr h))
    ⟨u,h,p.2,disjoint_left.mp w.sep p.1⟩ ⟨v,k,Or.inr (disjoint_right.mp w.sep q)⟩
  · refine ⟨z,⟨b,?_⟩,(w.cover ⟨i b,e⟩).resolve_right f⟩
    by_contra n
    obtain ⟨_,s,t⟩ := mem_closure_iff_nhds.mp m O (w.side.near z e n)
    exact t s
  exact (m ((w.cover ⟨i b,e⟩).resolve_right f)).elim

theorem Side.whole (w : Side S O) (c : IsPreconnected D) (n : Disjoint D S)
    (m : (D ∩ O).Nonempty) : D ⊆ O := by
  refine fills c m (inter_subset_left.trans w.closed.closure_eq.subset) ?_
  exact fun z k => mem_nhdsWithin_of_mem_nhds (w.near z k.2 (disjoint_left.mp n k.1))

theorem Windows.inside (w : Windows S O V X Y) (i : T ⊆ V) (q : Gap T S X Y d e a b) :
    Disjoint (between e b) O := by
  rw [disjoint_left]
  intro z m k
  have p := q.ends
  have g : belt e b ⊆ O := by
    rw [← p.full]
    exact closure_minimal (w.side.whole p.connected q.clear ⟨z,m,k⟩) w.side.closed
  have c : IsPreconnected (belt e b) := p.full ▸ p.connected.closure
  have l := (subset_inter ((inter_subset_left.trans q.left.right).trans i) g).trans w.cover
  obtain ⟨x,h⟩ := loop_nonempty q.left.a.loop
  obtain ⟨y,j⟩ := loop_nonempty q.right.a.loop
  rcases c.subset_or_subset w.left w.right w.sep l with f|f
  · exact disjoint_left.mp w.sep (f (And.symm (p.swap.rim j))) (q.finish j).2
  exact disjoint_left.mp w.sep (q.start h).2 (f (p.rim h))

theorem Windows.ring (w : Windows S O V X Y) (i : T ⊆ V) (j : L ⊆ S ∩ T)
    (l : Loop L) : L ⊆ X ∨ L ⊆ Y :=
  (loop_connected l).subset_or_subset w.left w.right w.sep
    (fun _ m => w.cover ⟨i (j m).2,w.side.sub (j m).1⟩)

theorem Windows.gap (w : Windows S O V X Y) (p : Cyclic K) (c : IsClosed K)
    (s : Through K S x y) (t : Through K T u v) (k : Disjoint (S ∩ T) K)
    (o : IsOpen U) (l : T ⊆ U) (g : IsOpen V) (a0 : U ⊆ V) (r : Room S (S ∩ U) V x y)
    (h : u ∈ X ∩ O) (m : v ∈ Y ∩ O) :
    ∃ B C d e a b, Through K B u v ∧ B ⊆ V ∧ S ∩ B ⊆ S ∩ U ∧ Disjoint (S ∩ B) K ∧
      Rings (S ∩ B) C ∧ Essential S C x y ∧ Gap B S X Y d e a b ∧
      seam d ∈ C ∧ seam a ∈ C := by
  obtain ⟨B,C,q,i,j,n,f,r',t'⟩ := clean_rings p c s t k o l g a0 r
  have x0 := w.cross q.round.connected i q.first.sheet h q.last.sheet m.1
  have y0 := w.swap.cross q.round.connected i q.last.sheet m q.first.sheet h.1
  have al (L) (m : L ∈ C) := w.ring i (f.sub m) (f.loops _ m)
  rw [inter_comm] at f n
  obtain ⟨d,e,a,b,v0,lh,rh⟩ := choose_gap f t' q n al w.sep x0 y0
  rw [inter_comm] at f n
  exact ⟨B,C,d,e,a,b,q,i,j,n,f,r',v0,lh,rh⟩

end
end Tame.Cut
end

/-! ## Intrexagon.RingPorts -/
section

/-! # Small PL caps around the two original marks -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V K L : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}
variable {O X Y : Set R3}

def Patch (S X : Set R3) (x : R3) (d e : Plane → R3) :=
  Divide S d e ∧ x ∈ face d ∧ panel d ⊆ X

theorem patch (p : Round S) (m : x ∈ S) (n : X ∈ 𝓝 x) : ∃ d e, Patch S X x d e := by
  obtain ⟨E,k,j,l⟩ := p.chart m
  let G (z : Plane) := E.symm (0,z)
  have cg : Continuous G := E.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have z0 : G 0 = x := E.symm_apply_eq.mpr j.symm
  have lift : Tendsto G (𝓝 0) (𝓝 x) := z0 ▸ cg.tendsto 0
  have near : ∀ᶠ w in 𝓝 (0:Plane), G w ∈ S ∩ X := by
    filter_upwards [lift.eventually l,lift n] with z i t
    exact ⟨i.mpr (by simp only [G,E.apply_symm_apply]),t⟩
  obtain ⟨r,h,t⟩ := Metric.mem_nhds_iff.mp near
  let M (z : Plane) : R3 := (0,(r/2) • z)
  let d := E.symm ∘ M
  have a : MapsTo d slab (S ∩ X) := by
    intro z i
    refine t (show (r/2) • z ∈ ball (0:Plane) r from ?_)
    rw [mem_ball,dist_zero_right,norm_smul_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ r/2) i).trans_lt (half_lt_self h)
  have c : Continuous M := continuous_const.prodMk (continuous_const_smul _)
  have r0 : r/2 ≠ 0 := by positivity
  have m0 : Form slab M := (Writes.const _ _ _).prod ((Writes.ident _ _).smul _)
  have q : Disk d :=
    ⟨(E.symm.continuous.comp c).continuousOn,fun _ _ _ _ e =>
      (smul_right_inj r0).mp (congrArg Prod.snd (E.symm.injective e)),
      Form.comp (f := E.symm) (y := M) (show Form (M '' slab) E.symm from k.2 _ (slab_compact.image c)) m0
        (mapsTo_image M slab)⟩
  obtain ⟨e,b,y⟩ := p.other q ((a.image_subset).trans inter_subset_left)
  exact ⟨d,e,⟨b,y⟩,⟨0,zero_inner,by simpa only [d,M,comp_apply,smul_zero] using z0⟩,
    a.image_subset.trans inter_subset_right⟩

structure Port (S V X : Set R3) (x y : R3) (d e : Plane → R3) : Prop where
  div : Divide S d e
  left : x ∈ face d
  right : y ∈ face e
  inside : panel d ⊆ X ∩ V

theorem Port.keep (p : Port S V X x y d e) (q : Divide S a b) (k : seam a ⊆ face d)
    (m : y ∈ face b) : panel a ⊆ X ∩ V := (p.div.smaller q k p.right m).trans ((face_sub _).trans p.inside)

theorem Port.close (p : Port S V X x y d e) (h : Essential S C x y) (s : Through K S x y)
    (g : Rings (S ∩ T) C) (z : Disjoint (S ∩ T) K) (l : L ∈ C) (k : L ⊆ face d) :
    ∃ a, Disk a ∧ seam a = L ∧ panel a ⊆ X ∩ V ∧ panel a ⊆ S ∧ x ∈ face a := by
  obtain ⟨a,b,q,m,n⟩ := divide_off s.round (g.loops _ l) ((g.sub l).trans inter_subset_left)
    s.last.sheet (fun i => disjoint_left.mp p.div.dis (k i) p.right)
  refine ⟨a,q.a,m,p.keep q (m.subset.trans k) n,q.left,?_⟩
  exact h.sides s q (m.symm ▸ l) (z.mono_left (m.subset.trans (g.sub l))) n

theorem Windows.ports (w : Windows S O V X Y) (s : Through K S x y)
    (z : IsOpen V) (p : x ∈ X ∩ V) (q : y ∈ Y ∩ V) :
    ∃ d e a b, Port S V X x y d e ∧ Port S V Y y x a b := by
  obtain ⟨d,e,f,r,i⟩ := patch s.round s.first.sheet ((w.left.inter z).mem_nhds p)
  obtain ⟨a,b,g,t,j⟩ := patch s.round s.last.sheet ((w.right.inter z).mem_nhds q)
  exact ⟨d,e,a,b,⟨f,r,f.symm.out s.last.sheet (fun n => disjoint_left.mp w.sep (i n).1 q.1),i⟩,
    ⟨g,t,g.symm.out s.first.sheet (fun n => disjoint_left.mp w.sep p.1 (j n).1),j⟩⟩

theorem Windows.room (w : Windows S O V X Y) (p : Port S V X x y d e) (q : Port S V Y y x a b)
    (m : S ∩ U ⊆ face d ∪ face a) : Room S (S ∩ U) V x y := by
  intro u v f h i j
  have s := h.trans m
  have t := s.trans (union_subset_union
    ((face_sub _).trans (p.inside.trans inter_subset_left))
    ((face_sub _).trans (q.inside.trans inter_subset_left)))
  rcases (loop_connected f.a.loop).subset_or_subset w.left w.right w.sep t with b|b
  · exact (p.keep f (fun _ z => (s z).resolve_right fun y =>
      disjoint_left.mp w.sep (b z) (q.inside (face_sub _ y)).1) j).trans inter_subset_right
  exact (q.keep f (fun _ z => (s z).resolve_left fun y =>
    disjoint_left.mp w.sep (p.inside (face_sub _ y)).1 (b z)) i).trans inter_subset_right

end
end Tame.Cut
end

/-! ## Intrexagon.RingSleeve -/
section

/-! # A new sphere touching the old one only on two end disks -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V D K : Set R3} {x y : R3} {E F : R3 ≃ₜ R3} {f g : R3 → ℝ}
  {a b d e : Plane → R3}
variable {C : Set (Set R3)} {a' d' : Plane → R3}
variable {u v z w : R3}
variable {W O X Y A B : Set R3}

abbrev shell (d a : Plane → R3) (W : Set R3) := panel d ∪ panel a ∪ W

structure Sleeve (K S O : Set R3) (x y : R3) (d a : Plane → R3) (W : Set R3) : Prop where
  old : Through K S x y
  side : Side S O
  front : panel d ⊆ S
  back : panel a ⊆ S
  start : x ∈ face d
  finish : y ∈ face a
  closed : IsClosed W
  new : Capped (shell d a W) W d a
  rim : W ∩ O ⊆ seam d ∪ seam a
  free : Disjoint W K

theorem Sleeve.swap (p : Sleeve K S O x y d a W) : Sleeve K S O y x a d W :=
  ⟨p.old.symm,p.side,p.back,p.front,p.finish,p.start,p.closed,
    (by rw [shell,union_comm (panel a)]; exact p.new.swap),
    by rw [union_comm]; exact p.rim,p.free⟩

theorem Sleeve.outer (p : Sleeve K S O x y d a W) :
    ∃ A, Capped S A d a ∧ IsClosed A := by
  obtain ⟨e,q,t⟩ := p.old.round.other p.new.left p.front
  obtain ⟨b,f,g⟩ := p.old.round.other p.new.right p.back
  exact ⟨_,(show Ends S d e a b from ⟨⟨q,t⟩,⟨f,g⟩,p.new.sep⟩).capped,
    q.b.compact.isClosed.inter f.b.compact.isClosed⟩

theorem Sleeve.same (p : Sleeve K S O x y d a W) : SameAt S (shell d a W) x := by
  obtain ⟨A,q,_⟩ := p.outer
  exact (q.at_mark p.start).trans (p.new.at_mark p.start).symm

theorem Sleeve.meet (p : Sleeve K S O x y d a W) : shell d a W ∩ O = panel d ∪ panel a := by
  refine Subset.antisymm ?_ (subset_inter subset_union_left ((union_subset p.front p.back).trans p.side.sub))
  rintro z ⟨k|k,i⟩
  · exact k
  exact (p.rim ⟨k,i⟩).imp (fun r => seam_sub _ r) (fun r => seam_sub _ r)

theorem Sleeve.through (p : Sleeve K S O x y d a W) : Through K (shell d a W) x y := by
  have q := p.swap.same
  rw [shell,union_comm (panel a)] at q
  refine ⟨p.new.round,p.old.ne,p.old.first.transfer p.same,p.old.last.transfer q,?_⟩
  rintro z (k|k) i
  · exact p.old.only z ((union_subset p.front p.back) k) i
  exact (disjoint_left.mp p.free k i).elim

theorem Windows.build (w : Windows S O V X Y) (p : Cyclic K) (c : IsClosed K)
    (s : Through K S x y) (t : Through K T u v) (k : Disjoint (S ∩ T) K)
    (o : IsOpen U) (l : T ⊆ U) (g : IsOpen V) (a0 : U ⊆ V)
    (P : Port S V X x y d e) (Q : Port S V Y y x a b)
    (m : S ∩ U ⊆ face d ∪ face a) (i : u ∈ X ∩ O) (j : v ∈ Y ∩ O) :
    ∃ d' a' W, Sleeve K S O x y d' a' W ∧ panel d' ⊆ X ∧ panel a' ⊆ Y ∧
      shell d' a' W ⊆ V := by
  obtain ⟨B,C,D,E,A,F,q,r,h,n,f,ess,ga,ld,la⟩ :=
    w.gap p c s t k o l g a0 (w.room P Q m) i j
  have left : seam D ⊆ face d := fun z u => (m (h (f.sub ld u))).resolve_right
    fun l => disjoint_left.mp w.sep (ga.start u).2 (Q.inside (face_sub _ l)).1
  have right : seam A ⊆ face a := fun z u => (m (h (f.sub la u))).resolve_left
    fun l => disjoint_left.mp w.sep (P.inside (face_sub _ l)).1 (ga.finish u).2
  obtain ⟨d',hd,sd,vd,td,xd⟩ := P.close ess s f n ld left
  obtain ⟨a',ha,sa,va,ta,ya⟩ := Q.close ess.flip s.symm f n la right
  have cp := ga.close s.round hd ha sd sa (subset_inter (vd.trans inter_subset_left) td)
    (subset_inter (va.trans inter_subset_left) ta) w.sep
  have inB : belt E F ⊆ B := inter_subset_left.trans ga.left.right
  have out := w.inside r ga
  refine ⟨d',a',belt E F,⟨s,w.side,td,ta,xd,ya,
    ga.left.b.compact.isClosed.inter ga.right.b.compact.isClosed,cp,?_,?_⟩,
    vd.trans inter_subset_left,va.trans inter_subset_left,union_subset
      (union_subset (vd.trans inter_subset_right) (va.trans inter_subset_right)) (inB.trans r)⟩
  · rw [sd,sa]
    exact fun _ u => (ga.ends.sides.subset u.1).resolve_right (disjoint_right.mp out u.2)
  apply disjoint_left.mpr
  intro z u v
  have no : z ∉ O := disjoint_left.mp out ((ga.ends.sides.subset u).resolve_left
    (fun t => disjoint_left.mp n (t.elim (fun t => f.sub ld t) (fun t => f.sub la t)) v))
  exact (q.only z (inB u) v).elim (fun e => no (e.symm ▸ i.2)) (fun e => no (e.symm ▸ j.2))

end
end Tame.Cut
end

/-! ## Intrexagon.PassImage -/
section

/-! # Passage data under a change of ambient charts -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S K : Set R3} {x y : R3} {E : R3 ≃ₜ R3} {f : R3 → ℝ} {a b e : Plane → R3}
variable {z w : R3}

theorem send_sign (E : R3 ≃ₜ R3) (h : Signed S f x) :
    Signed (E '' S) (f ∘ E.symm) (E x) := by
  have m := E.continuous.tendsto x
  constructor
  · rintro ⟨z,j,e⟩
    have n := E.injective e
    subst z
    obtain ⟨a,b,c⟩ := h.1 j
    exact ⟨by simpa only [comp_apply,E.symm_apply_apply] using a,
      m.frequently (by simpa only [comp_apply,E.symm_apply_apply] using b),
      m.frequently (by simpa only [comp_apply,E.symm_apply_apply] using c)⟩
  intro n
  obtain ⟨a,b⟩ := h.2 (fun j => n ⟨_,j,rfl⟩)
  simp only [comp_apply,E.symm_apply_apply]
  have t : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by simpa using E.symm.continuous.tendsto (E x)
  exact ⟨a,t.eventually b⟩

theorem send_near (E : R3 ≃ₜ R3) (h : Nearby S f x) :
    Nearby (E '' S) (f ∘ E.symm) (E x) := by
  have t : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by simpa using E.symm.continuous.tendsto (E x)
  filter_upwards [t.eventually h] with y i
  simpa only [E.apply_symm_apply] using send_sign E i

theorem Passage.image (p : Passage K S x) (E : R3 ≃ₜ R3) :
    Passage (E '' K) (E '' S) (E x) := by
  obtain ⟨f,h,a,b⟩ := p.change
  have m := E.continuous.tendsto x
  refine ⟨mem_image_of_mem E p.knot,mem_image_of_mem E p.sheet,f ∘ E.symm,send_near E h,
    m.frequently (a.mono ?_),m.frequently (b.mono ?_)⟩
  all_goals
    rintro y ⟨i,j⟩
    exact ⟨mem_image_of_mem E i,by simpa only [comp_apply,E.symm_apply_apply] using j⟩

theorem Through.image (p : Through K S x y) (E : R3 ≃ₜ R3) (r : Round (E '' S)) :
    Through (E '' K) (E '' S) (E x) (E y) := by
  refine ⟨r,E.injective.ne p.ne,p.first.image E,p.last.image E,?_⟩
  rintro _ ⟨z,h,rfl⟩ ⟨w,t,e⟩
  have m := E.injective e
  subst w
  exact (p.only z h t).imp (congrArg E) (congrArg E)

theorem norm_sign (x : R3) : Signed cube (fun y => dir (‖y‖ - 1)) x := by
  have m : x ∈ cube ↔ ‖x‖ = 1 := by rw [mem_sphere,dist_zero_right]
  constructor
  · intro n
    have e := m.mp n
    have t : Tendsto (fun r : ℝ => r • x) (𝓝 1) (𝓝 x) := by
      have c : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
      simpa only [one_smul] using c.tendsto (1:ℝ)
    refine ⟨by simp only [e,sub_self,dir_zero],t.frequently ?_,t.frequently ?_⟩
    · refine (frequently_gt_nhds _).mono ?_
      intro r h
      simp only [norm_smul,e,mul_one,Real.norm_of_nonneg (show 0 ≤ r by linarith)]
      exact dir_pos (by linarith)
    refine ((frequently_lt_nhds _).and_eventually (lt_mem_nhds zero_lt_one)).mono ?_
    rintro r ⟨h,l⟩
    simp only [norm_smul,e,mul_one,Real.norm_of_nonneg l.le]
    exact dir_neg (by linarith)
  intro n
  rcases lt_or_gt_of_ne (mt m.mpr n) with l|l
  · have h := dir_neg (sub_neg.mpr l)
    refine ⟨Or.inr h,?_⟩
    filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds l)] with y k
    exact (dir_neg (sub_neg.mpr k)).trans h.symm
  have h := dir_pos (sub_pos.mpr l)
  refine ⟨Or.inl h,?_⟩
  filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds l)] with y k
  exact (dir_pos (sub_pos.mpr k)).trans h.symm

end
end Tame.Cut
end

/-! ## Intrexagon.MarkedTopology -/
section

/-! # Controlling both directions of a homeomorphism
We use the topology induced by the two compact-open mapping spaces. -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section

scoped instance homeomorphTopology {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace (X ≃ₜ Y) :=
  TopologicalSpace.induced (fun h : X ≃ₜ Y =>
    ((⟨h,h.continuous⟩ : C(X,Y)),(⟨h.symm,h.symm.continuous⟩ : C(Y,X)))) inferInstance

variable {U V W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {ι : Type*} {l : Filter ι} {F : ι → U ≃ₜ V} {G : ι → V ≃ₜ W}

theorem pair_inducing : IsInducing (@pair U V _ _) := ⟨rfl⟩

theorem pair_conv : Tendsto F l (𝓝 f) ↔ Tendsto (fun n => pair (F n)) l (𝓝 (pair f)) :=
  pair_inducing.tendsto_nhds_iff

theorem hsymm (h : Tendsto F l (𝓝 f)) : Tendsto (fun i => (F i).symm) l (𝓝 f.symm) :=
  pair_conv.mpr ((pair_conv.mp h).snd_nhds.prodMk_nhds (pair_conv.mp h).fst_nhds)

theorem hcomp [LocallyCompactSpace V] (h : Tendsto F l (𝓝 f)) (k : Tendsto G l (𝓝 g)) :
    Tendsto (fun i => (F i).trans (G i)) l (𝓝 (f.trans g)) := by
  have a := pair_conv.mp h
  have b := pair_conv.mp k
  exact pair_conv.mpr ((b.fst_nhds.compCM a.fst_nhds).prodMk_nhds
    (a.snd_nhds.compCM b.snd_nhds))

theorem hconst (g : U ≃ₜ V) : Tendsto (fun _ : ι => g) l (𝓝 g) := tendsto_const_nhds

theorem hclose (h : Tendsto F l (𝓝 f)) {K : Set U} (k : IsCompact K) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, dist (f x) (F i x) < ε :=
  Metric.tendstoUniformlyOn_iff.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (pair_conv.mp h).fst_nhds K k) _ e

theorem hmaps (h : Tendsto F l (𝓝 f)) {K : Set U} (k : IsCompact K) {D : Set V}
    (op : IsOpen D) (sub : MapsTo f K D) : ∀ᶠ i in l, MapsTo (F i) K D := by
  exact (pair_conv.mp h).fst_nhds.eventually (ContinuousMap.eventually_mapsTo k op sub)

end
end Tame.PL
end

/-! ## Intrexagon.MarkedControl -/
section

/-! # Keeping the graph in a prescribed open set off the marks
This allows the tolerance to approach zero at every marked point. -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable {A B : Set U} {K : Set U} {O : Set (U × V)}

def CheckGraph (f : U ≃ₜ V) (K A : Set U) (O : Set (U × V)) :=
  ∀ x ∈ K, x ∉ A → (x,f x) ∈ O

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem CheckGraph.replace (h : CheckGraph f K A O)
    (k : IsCompact K) (o : IsOpen O) (c : Tendsto (fun n => (pair (F n)).1) atTop (𝓝 (pair f).1))
    (a : A.Finite)
    (s : ∀ x ∈ A, ∃ E ∈ 𝓝 x, ∀ᶠ n in atTop, EqOn (F n) f E) :
    ∀ᶠ n in atTop, CheckGraph (F n) K A O ∧ EqOn (F n) f A := by
  choose E e t using s
  let D := ⋃ x : A, interior (E x x.property)
  have od : IsOpen D := isOpen_iUnion fun _ => isOpen_interior
  have sub : A ⊆ D := fun x m => mem_iUnion.mpr
    ⟨⟨x,m⟩,mem_interior_iff_mem_nhds.mpr (e x m)⟩
  have g : ∀ᶠ n in atTop, EqOn (F n) f D := by
    have := a.fintype
    filter_upwards [eventually_all.mpr (fun x : A => t x x.property)] with n u z d
    obtain ⟨x,m⟩ := mem_iUnion.mp d
    exact u x (interior_subset m)
  let I := ContinuousMap.id U
  have i : MapsTo (I.prodMk (pair f).1) (K \ D) O :=
    fun _ m => h _ m.1 (fun u => m.2 (sub u))
  have p := (ContinuousMap.continuous_prodMk.tendsto (I,(pair f).1)).comp
    ((tendsto_const_nhds (x := I)).prodMk_nhds c)
  filter_upwards [g,p.eventually (ContinuousMap.eventually_mapsTo (k.diff od) o i)] with n w u
  refine ⟨?_,w.mono sub⟩
  intro x m d
  by_cases j : x ∈ D
  · rw [w j]
    exact h x m d
  exact u ⟨m,j⟩

omit [NormedSpace ℝ U] [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem check_pull {T : U ≃ₜ V} {S : Set (U × W)} :
    CheckGraph g (T '' K) (T '' A) ((fun p => (T.symm p.1,p.2)) ⁻¹' S) ↔
      CheckGraph (T.trans g) K A S := by
  constructor
  · intro h x m d
    have e := h _ (mem_image_of_mem T m) (mt T.injective.mem_set_image.mp d)
    rwa [mem_preimage,T.symm_apply_apply] at e
  rintro h _ ⟨x,m,rfl⟩ b
  rw [mem_preimage,T.symm_apply_apply]
  exact h x m (fun n => b (mem_image_of_mem T n))

end
end Tame.PL
end

/-! ## Intrexagon.MarkedGerm -/
section

/-! # Approximation at finitely many marked points with localized changes of coordinates
The chart P is PL in both directions. The correction E fixes the complement
of a prescribed open neighborhood and P after E is the original chart
at every marked point. -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}

def Marked (f : U ≃ₜ V) : Prop :=
  ∀ A : Set U, A.Finite → A.Nonempty → ∀ D : Set U, IsOpen D → A ⊆ D →
    ∀ K : Set U, IsCompact K → ∀ O, IsOpen O → CheckGraph f K A O →
    ∀ Q ∈ 𝓝 f,
      ∃ (P : U ≃ₜ V) (E : U ≃ₜ U), Both P ∧ Made E ∧ P ∈ Q ∧
        EqOn E id Dᶜ ∧ CheckGraph (E.trans P) K A O ∧ EqOn (E.trans P) f A

theorem Both.marked (h : Both f) : Marked f := by
  intro A _ _ D _ _ K _ O _ s Q q
  exact ⟨f,Homeomorph.refl _,h,made_refl _,mem_of_mem_nhds q,
    fun _ _ => rfl,s,fun _ _ => rfl⟩

omit [NormedSpace ℝ U] in
theorem fixed_outside {E : U ≃ₜ U} {D : Set U} (z : EqOn E id Dᶜ) : MapsTo E D D := by
  intro x m
  by_contra t
  have h : E x = x := E.injective (show E (E x) = E x from z t)
  exact t (h.symm ▸ m)

variable [ProperSpace U] [ProperSpace V]

theorem Marked.trans (h : Marked f) (k : Marked g) : Marked (f.trans g) := by
  intro A m ne D o i K ck O op check Q q
  have a : Tendsto (fun p => Homeomorph.trans p g) (𝓝 f) (𝓝 (f.trans g)) :=
    hcomp tendsto_id (hconst g)
  let O' := (fun p : U × V => (p.1,g p.2)) ⁻¹' O
  have o' : IsOpen O' := op.preimage (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  have c' : CheckGraph f K A O' := check
  obtain ⟨P,E,b,c,p,z,eq,l⟩ := h A m ne D o i K ck _ o' c' _
    (a (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr q)))
  let J := E.trans P
  have ins : J '' A ⊆ P '' D :=
    image_subset_iff.mpr fun _ h => mem_image_of_mem P (fixed_outside z (i h))
  have t : Tendsto (fun u => P.trans u) (𝓝 g) (𝓝 (P.trans g)) := hcomp (hconst P) tendsto_id
  let O'' := (fun p : V × W => (J.symm p.1,p.2)) ⁻¹' O
  have o'' : IsOpen O'' := op.preimage ((J.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨S,T,d,j,w,y,jj,bg⟩ := k _ (m.image J) (ne.image J) _ (P.isOpenMap D o) ins
    _ (ck.image J.continuous) _ o'' (check_pull.mpr eq) _ (t (mem_interior_iff_mem_nhds.mp p))
  have cancel : (E.trans ((P.trans T).trans P.symm)).trans (P.trans S) = J.trans (T.trans S) := by
    ext x
    exact congrArg S (P.apply_symm_apply (T (J x)))
  refine ⟨P.trans S,E.trans ((P.trans T).trans P.symm),b.trans d,
    c.trans ((b.made.trans j).trans b.made.symm),w,?_,?_,?_⟩
  · intro x xD
    have m : P x ∈ (P '' D)ᶜ := fun h => xD (P.injective.mem_set_image.mp h)
    change P.symm (T (P (E x))) = x
    rw [show E x = x from z xD,show T (P x) = P x from y m,P.symm_apply_apply]
  · rw [cancel]
    exact check_pull.mp jj
  rw [cancel]
  intro x hx
  exact (bg (mem_image_of_mem J hx)).trans (congrArg g (l hx))

end
end Tame.PL
end

/-! ## Intrexagon.MarkedShift -/
section

/-! # Moving finitely many marks onto patches of eventual agreement -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable [ProperSpace U] {D A : Set U}

omit [NormedSpace ℝ U] [NormedSpace ℝ V] [ProperSpace U] in
def StableAt (F : ℕ → U ≃ₜ V) (f : U ≃ₜ V) (x : U) : Prop :=
  ∃ E ∈ 𝓝 x, ∀ᶠ n in atTop, EqOn (F n) f E

omit [NormedSpace ℝ V] in
theorem Settles.shift (s : Settles F f) (a : A.Finite) (o : IsOpen D) (i : A ⊆ D) :
    ∃ (L : U ≃ₜ U) (K : Set U), Made L ∧ IsCompact K ∧ K ⊆ D ∧ EqOn L id Kᶜ ∧
      ∀ x ∈ A, StableAt F f (L x) := by
  induction A, a using Set.Finite.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl _,∅,made_refl _,isCompact_empty,empty_subset _,fun _ _ => rfl,
      fun _ b => (notMem_empty _ b).elim⟩
  | @insert x A n a ih =>
    obtain ⟨H,K,m,k,b,v,q⟩ := ih (subset_trans (subset_insert x A) i)
    have z : H x ∈ D ∩ (H '' A)ᶜ :=
      ⟨fixed_outside (v.mono (compl_subset_compl.mpr b)) (i (mem_insert _ _)),
       fun h => n (H.injective.mem_set_image.mp h)⟩
    obtain ⟨r,p,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((o.inter (a.image H).isClosed.isOpen_compl).mem_nhds z)
    obtain ⟨W,j,w,⟨y,h⟩,t⟩ := s _ isOpen_ball (nonempty_ball.mpr p)
    obtain ⟨G,g,l,fixed⟩ := bump (mem_ball.mp (j h))
    refine ⟨H.trans G,K ∪ closedBall (H x) r,m.trans g,k.union (isCompact_closedBall _ _),
      union_subset b (u.trans inter_subset_left),?_,?_⟩
    · intro y hy
      rw [Homeomorph.trans_apply,show H y = y from v (fun e => hy (.inl e))]
      exact fixed _ fun d => hy (.inr (ball_subset_closedBall d))
    intro d hd
    rcases hd with rfl|dA
    · rw [Homeomorph.trans_apply,l]
      exact ⟨W,w.mem_nhds h,t⟩
    rw [Homeomorph.trans_apply, fixed _ (show H d ∉ ball (H x) r from
      fun e => (u (ball_subset_closedBall e)).2 (mem_image_of_mem _ dA))]
    exact q d dA

end
end Tame.PL
end

/-! ## Intrexagon.MarkedLimit -/
section

/-! # Exact approximation survives limits with dense stable patches
Take T to be the discrepancy between the limit and a finite stage. Moving
the marks with L makes T the identity near their images. The commutator
T L⁻¹ T⁻¹ L therefore equals T near the original marks. It tends to the
identity, with its support contained in the union of K and T(K). -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable [ProperSpace U] [ProperSpace V]

def correction (L T : U ≃ₜ U) := ((L.trans T.symm).trans L.symm).trans T

omit [NormedSpace ℝ U] [ProperSpace U] in
theorem correction_support {K D : Set U} {L T : U ≃ₜ U} (u : EqOn L id Kᶜ)
    (k : K ⊆ D) (b : MapsTo T K D) : EqOn (correction L T) id Dᶜ := by
  intro x m
  have n : T.symm x ∉ K := fun q => m (by simpa using b q)
  have y : L.symm (T.symm x) = T.symm x := L.symm_apply_eq.mpr (u n).symm
  change T (L.symm (T.symm (L x))) = x
  rw [show L x = x from u (fun e => m (k e)),y,T.apply_symm_apply]

omit [NormedSpace ℝ U] in
theorem correction_tendsto (L : U ≃ₜ U) {T : ℕ → U ≃ₜ U}
    (h : Tendsto T atTop (𝓝 (Homeomorph.refl U))) :
    Tendsto (fun n => correction L (T n)) atTop (𝓝 (Homeomorph.refl U)) := by
  have t := hcomp (hcomp (hcomp (hconst L) (hsymm h)) (hconst L.symm)) h
  change Tendsto _ _ (𝓝 (L.trans L.symm)) at t
  rwa [L.self_trans_symm] at t

theorem Marked.limit (s : Settles F f)
    (ct : Tendsto (fun n => pair (F n)) atTop (𝓝 (pair f)))
    (m : ∀ n, Made (F n)) (all : ∀ n, Marked (F n)) : Marked f := by
  intro A a ne D o i S cp O op check Q q
  obtain ⟨L,K,l,k,b,v,p⟩ := s.shift a o i
  let T n := f.trans (F n).symm
  have t : Tendsto F atTop (𝓝 f) := pair_conv.mpr ct
  have u : Tendsto T atTop (𝓝 (Homeomorph.refl _)) := by
    rw [← f.self_trans_symm]
    exact hcomp (hconst f) (hsymm t)
  let G := fun n => (correction L (T n)).trans (F n)
  have cg : Tendsto G atTop (𝓝 f) := hcomp (correction_tendsto L u) t
  have graph : ∀ᶠ n in atTop, CheckGraph (G n) S A O ∧ EqOn (G n) f A := by
    apply check.replace cp op (pair_conv.mp cg).fst_nhds a
    intro x hx
    obtain ⟨E,e,r⟩ := p x hx
    refine ⟨L ⁻¹' E,L.continuous.continuousAt.preimage_mem_nhds e,?_⟩
    filter_upwards [r] with n hn y hy
    change F n ((F n).symm (f (L.symm (f.symm (F n (L y)))))) = f y
    rw [hn (show L y ∈ E from hy),f.symm_apply_apply,L.symm_apply_apply,(F n).apply_symm_apply]
  have xn : ∀ᶠ n in atTop, F n ∈ interior Q :=
    t.eventually (isOpen_interior.eventually_mem (mem_interior_iff_mem_nhds.mpr q))
  obtain ⟨n,bn,x,gg,j⟩ := ((hmaps u k o (show MapsTo (Homeomorph.refl U) K D from b)).and
    (xn.and graph)).exists
  let B := correction L (T n)
  have z : EqOn B id Dᶜ := correction_support v b bn
  have qT : Made (T n) := (Made.limit m ct s).trans (m n).symm
  have qB : Made B := ((l.trans qT.symm).trans l.symm).trans qT
  let O' := (fun p : U × V => (B.symm p.1,p.2)) ⁻¹' O
  have o' : IsOpen O' := op.preimage ((B.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨P,C,w,g,rp,z',gg',l'⟩ := all n _ (a.image B) (ne.image B) D o (image_subset_iff.mpr
    fun _ t => fixed_outside z (i t)) _ (cp.image B.continuous) _ o' (check_pull.mpr gg)
    Q (mem_interior_iff_mem_nhds.mp x)
  refine ⟨P,B.trans C,w,qB.trans g,rp,fun x hx => ?_,(check_pull (T := B) (g := C.trans P)).mp gg',fun x hx => ?_⟩
  · rw [Homeomorph.trans_apply,show B x = x from z hx]
    exact z' hx
  exact (l' (mem_image_of_mem B hx)).trans (j hx)

end
end Tame.PL
end

/-! ## Intrexagon.MarkedLine -/
section

/-! # Clipping a vertical correction to a neighborhood of the marks -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable [ProperSpace V] {H P : (ℝ × V) ≃ₜ (ℝ × V)} {A D : Set (ℝ × V)} {r : ℝ}

theorem Rising.sequence (h : Rising H) :
    ∃ G : ℕ → (ℝ × V) ≃ₜ (ℝ × V), (∀ n, Rising (G n) ∧ Both (G n)) ∧
      Tendsto G atTop (𝓝 H) := by
  have one (n : ℕ) : 0 < 1 / ((n : ℝ)+1) := by positivity
  choose G u p e using fun n : ℕ => h.on_compact (isCompact_closedBall 0 n) (one n)
  have both (K : Set (ℝ × V)) (c : IsCompact K) (ε : ℝ) (pe : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ K, dist (H x) (G n x) < ε ∧
        dist (H.symm x) ((G n).symm x) < ε := by
    obtain ⟨r,b⟩ := c.isBounded.subset_closedBall 0
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds pe)] with n n₁ n₂ x hx
    obtain ⟨a,d⟩ := e n x (closedBall_subset_closedBall n₁ (b hx))
    exact ⟨a.trans n₂,d.trans n₂⟩
  have a : Tendsto (fun n => (pair (G n)).1) atTop (𝓝 (pair H).1) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K c =>
      Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
        (both K c ε pe).mono fun _ a x e => (a x e).1
  have b : Tendsto (fun n => (pair (G n)).2) atTop (𝓝 (pair H).2) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K c =>
      Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
        (both K c ε pe).mono fun _ a x e => (a x e).2
  exact ⟨G,fun n => ⟨u n,p n⟩,pair_conv.mpr (a.prodMk_nhds b)⟩

theorem Rising.clamp (h : Rising H) (ne : A.Nonempty) (p : 0 < r)
    :
    ∃ E : (ℝ × V) ≃ₜ (ℝ × V), Made E ∧ (∀ x, dist (E x) x ≤ dist x (H x)) ∧
      EqOn E id (thickening r A)ᶜ ∧ ∀ y ∈ thickening (r/2) A, dist y (H y) < r/4 → E y = H y := by
  let w (x : ℝ × V) := Flow.halfMargin r (infDist x A)
  have wc : Continuous w := continuous_const.max
    ((continuous_const.sub (continuous_infDist_pt A)).div_const _)
  have bd (x) : w x ∈ Icc 0 r := ⟨le_max_left ..,Flow.halfMargin_le p.le infDist_nonneg⟩
  have lip (x y : ℝ × V) (e : x.2 = y.2) (l : x.1 < y.1) :
      |w x - w y| < y.1 - x.1 := by
    have d := (lipschitz_infDist_pt A).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at d
    exact Flow.halfMargin_lip r e l d
  obtain ⟨E,g,eq⟩ := Flow.clipped_product wc bd lip H.continuous.fst h.lt
  refine ⟨E,g,fun x => ?_,fun x hx => ?_,fun y hy m => ?_⟩
  · rw [dist_comm x]
    simp only [eq,Prod.dist_eq,Real.dist_eq,add_sub_cancel_left,h.base]
    exact max_le_max (Flow.clip_bounds (bd x).1 _).2 le_rfl
  · have v : r ≤ infDist x A := le_of_not_gt fun h => hx ((mem_thickening_iff_infDist_lt ne).mpr h)
    have e : w x = 0 := le_antisymm (not_lt.mp (mt Flow.halfMargin_pos.mp v.not_gt)) (bd x).1
    rw [eq,e,Flow.clip_at_zero,add_zero]
    rfl
  have d : dist y (H y) < w y := m.trans_le (by
    apply le_max_of_le_right
    linarith only [(mem_thickening_iff_infDist_lt ne).mp hy])
  rw [dist_comm,Prod.dist_eq,Real.dist_eq] at d
  rw [eq,Flow.clip_of_small (max_lt_iff.mp d).1.le,add_sub_cancel]
  exact Prod.ext rfl (h.base y).symm

end
end Tame.PL
end

/-! ## Intrexagon.MarkedMaps -/
section

/-! # Controlled PL charts at finitely many marks for every constructed map -/
namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section
universe u
variable {U V W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {F : ℕ → U ≃ₜ V}
variable [ProperSpace V] {H P : (ℝ × V) ≃ₜ (ℝ × V)} {A D : Set (ℝ × V)} {r : ℝ}

theorem Rising.marked (h : Rising H) : Marked H := by
  intro A a ne D op i K cp O o check Q q
  obtain ⟨G,g,t⟩ := h.sequence
  have qn : ∀ᶠ n in atTop, G n ∈ Q := t.eventually (eventually_mem_set.mpr q)
  obtain ⟨δ,p,u⟩ := a.isCompact.exists_thickening_subset_open op i
  let T (n) := H.trans (G n).symm
  have cv : Tendsto T atTop (𝓝 (Homeomorph.refl _)) := by
    rw [← H.self_trans_symm]
    exact hcomp (hconst H) (hsymm t)
  have b (n) : Rising (T n) := by
    have y := (g n).1.symm
    exact ⟨fun x => (y.base _).trans (h.base x),fun x z e l => y.lt _ _
      ((h.base x).trans (e.trans (h.base z).symm)) (h.lt _ _ e l)⟩
  choose E m d z v using fun n => (b n).clamp ne p
  have ck : IsCompact (cthickening δ A) := a.isCompact.cthickening
  have et : Tendsto (fun n => (pair (E n)).1) atTop (𝓝 (ContinuousMap.id _)) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro S k
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pe
    filter_upwards [hclose cv k pe] with n y x hx
    rw [dist_comm]
    exact (d n x).trans_lt (y x hx)
  have exact_near : ∀ᶠ n in atTop, EqOn ((E n).trans (G n)) H (thickening (δ/2) A) := by
    filter_upwards [hclose cv ck (show 0 < δ/4 by positivity)] with n y x hx
    have j := thickening_subset_cthickening _ _ (thickening_mono (half_le_self p.le) _ hx)
    change G n (E n x) = H x
    rw [v n x hx (y x j)]
    exact (G n).apply_symm_apply _
  have sn (x) (hx : x ∈ A) : thickening (δ/2) A ∈ 𝓝 x :=
    isOpen_thickening.mem_nhds (self_subset_thickening (half_pos p) _ hx)
  have graph := check.replace (F := fun n => (E n).trans (G n)) cp o ((pair_conv.mp t).fst_nhds.compCM et) a
    (fun x hx => ⟨_,sn x hx,exact_near⟩)
  obtain ⟨n,gn,cn,en⟩ := (qn.and graph).exists
  exact ⟨G n,E n,(g n).2,m n,gn,(z n).mono (compl_subset_compl.mpr u),cn,en⟩

omit [ProperSpace V] in
theorem Made.both_marked (p : Made f) :
    ∀ [ProperSpace U] [ProperSpace V], Marked f ∧ Marked f.symm := by
  induction p with
  | flat p => intros; exact ⟨p.marked,p.symm.marked⟩
  | line p => intros; exact ⟨p.marked,p.symm.marked⟩
  | symm _ ih => intros; exact ⟨ih.2,ih.1⟩
  | trans _ _ ih ig => intros; exact ⟨ih.1.trans ig.1,ig.2.trans ih.2⟩
  | limit m t s ih =>
    intros
    refine ⟨Marked.limit s t m (fun n => (ih n).1),?_⟩
    exact Marked.limit s.symm (pair_conv.mp (hsymm (pair_conv.mpr t)))
      (fun n => (m n).symm) (fun n => (ih n).2)

theorem Made.marked [ProperSpace U] (p : Made f) : Marked f := p.both_marked.1

end
end Tame.PL
end

/-! ## Intrexagon.ExactBox -/
section

/-! # Two exact passages in PL coordinates
The correction is an ambient homeomorphism supported in any chosen
neighborhood of the two crossings. The graph condition prevents new
crossings even along arcs which approach a face tangentially. -/
namespace Tame.View
open Set Metric Topology Filter Function Turn PL
noncomputable section
variable {K : Knot} {a b t : ℝ} {G : Space ≃ₜ Strip} {D W : Set Space}

structure Shell (K : Knot) (G : Space ≃ₜ Strip) (a b : ℝ) : Prop where
  lt : a < b
  short : b < a+1
  sides : ∀ u ∈ Ico a (a+1),
    (‖G (K.curve u)‖ < 1 ↔ a < u ∧ u < b) ∧ (‖G (K.curve u)‖ ≤ 1 ↔ u ≤ b)

def cube (G : Space ≃ₜ Strip) : Set Space := {x | ‖G x‖ ≤ 1}

def marks (K : Knot) (a b : ℝ) : Set Space := {K.curve a,K.curve b}

theorem Shell.rim (s : Shell K G a b) {x : Space} (m : x ∈ range K.curve) :
    ‖G x‖ = 1 ↔ x ∈ marks K a b := by
  constructor
  · rintro e
    obtain ⟨t,rfl⟩ := m
    obtain ⟨u,d,f⟩ := represent K a t
    rw [← f] at e ⊢
    obtain ⟨l,r⟩ := s.sides u d
    rcases d.1.eq_or_lt with eq|lt
    · rw [eq]; exact Or.inl rfl
    rcases (r.mp e.le).eq_or_lt with eq|lt'
    · rw [eq]; exact Or.inr rfl
    exact (e.not_lt (l.mpr ⟨lt,lt'⟩)).elim
  rintro (rfl|h)
  · obtain ⟨l,r⟩ := s.sides a ⟨le_rfl,by linarith⟩
    exact le_antisymm (r.mpr s.lt.le) (le_of_not_gt fun q => (lt_irrefl a) (l.mp q).1)
  rw [show x = K.curve b from h]
  obtain ⟨l,r⟩ := s.sides b ⟨s.lt.le,s.short⟩
  exact le_antisymm (r.mpr le_rfl) (le_of_not_gt fun q => (lt_irrefl b) (l.mp q).2)

theorem cube_control (op : IsOpen W) (sub : cube G ⊆ W) :
    ∀ᶠ P in 𝓝 G, cube P ⊆ W := by
  have a : MapsTo G.symm (closedBall 0 1) W := by
    intro x h
    apply sub
    change ‖G (G.symm x)‖ ≤ 1
    simpa only [Homeomorph.apply_symm_apply,mem_closedBall,dist_zero_right] using h
  filter_upwards [hmaps (hsymm (show Tendsto id (𝓝 G) (𝓝 G) from tendsto_id))
    (isCompact_closedBall _ _) op a] with P t x m
  have b : P x ∈ closedBall 0 1 := by rwa [mem_closedBall,dist_zero_right]
  simpa only [id_eq,Homeomorph.symm_apply_apply] using t b

theorem Shell.adjust (s : Shell K G a b) (g : Made G)
    (od : IsOpen D) (md : marks K a b ⊆ D)
    {Q : Set (Space ≃ₜ Strip)} (q : Q ∈ 𝓝 G) :
    ∃ (P : Space ≃ₜ Strip) (E : Space ≃ₜ Space), Both P ∧ Made E ∧ P ∈ Q ∧
      EqOn E id Dᶜ ∧ Shell K (E.trans P) a b := by
  let O : Set (Space × Strip) := {p | (‖G p.1‖ < 1 ∧ ‖p.2‖ < 1) ∨ (1 < ‖G p.1‖ ∧ 1 < ‖p.2‖)}
  have c := (G.continuous.comp (continuous_fst (Y := Strip))).norm
  have d := (continuous_snd (X := Space) (Y := Strip)).norm
  have t : Continuous (fun _ : Space × Strip => (1 : ℝ)) := continuous_const
  have o : IsOpen O := ((isOpen_lt c t).inter
    (isOpen_lt d t)).union
      ((isOpen_lt t c).inter (isOpen_lt t d))
  have graph : CheckGraph G (range K.curve) (marks K a b) O := by
    intro x m n
    exact (lt_or_gt_of_ne (mt (s.rim m).mp n)).imp (fun l => ⟨l,l⟩) fun l => ⟨l,l⟩
  obtain ⟨P,E,i,j,k,z,sg,ns⟩ := g.marked _ ((finite_singleton _).insert _) ⟨_,Or.inl rfl⟩ D od md
    _ (Ray.knot_compact K) _ o graph _ q
  refine ⟨P,E,i,j,k,z,s.lt,s.short,?_⟩
  intro u h
  obtain ⟨v,w⟩ := s.sides u h
  by_cases t : K.curve u ∈ marks K a b
  · rw [ns t]
    exact ⟨v,w⟩
  rcases sg _ (mem_range_self u) t with ⟨p,f⟩|⟨p,f⟩
  · exact ⟨iff_of_true f (v.mp p),iff_of_true f.le (w.mp p.le)⟩
  exact ⟨iff_of_false (not_lt.mpr f.le) (mt v.mpr (not_lt.mpr p.le)),
    iff_of_false f.not_ge (mt w.mpr p.not_ge)⟩

end
end Tame.View
end

/-! ## Intrexagon.PassShell -/
section

/-! # A box gives two genuine changes of side -/
namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S : Set Space} {a b t : ℝ}

abbrev Links (K : Knot) (H : Space ≃ₜ R3) (S : Set Space) (a b : ℝ) :=
  Through (H '' range K.curve) (H '' S) (H (K.curve a)) (H (K.curve b))

theorem Links.rechart (p : Links K H S a b) (q : Poly.Round (J '' S)) :
    Links K J S a b := by
  let E := H.symm.trans J
  have id (z : Space) : E (H z) = J z := by simp only [E,Homeomorph.trans_apply,H.symm_apply_apply]
  have im (X : Set Space) : E '' (H '' X) = J '' X := by rw [image_image]; exact image_congr fun z _ => id z
  simpa only [im,id] using Through.image p E (by rwa [im])

theorem Links.agree (p : Links K H S a b) (q : EqOn J H S) :
    Links K J S a b := Links.rechart p (by rw [q.image_eq]; exact p.round)

theorem Links.compact (p : Links K H S a b) : IsCompact S := by
  simpa using (p.round.compact.image H.symm.continuous)

theorem Links.hit (p : Links K H S a b) {z : Space} (m : z ∈ S) (n : z ∈ range K.curve) :
    z = K.curve a ∨ z = K.curve b :=
  (p.only _ (mem_image_of_mem H m) (mem_image_of_mem H n)).imp (fun e => H.injective e) (fun e => H.injective e)

theorem Links.first (p : Links K H S a b) : K.curve a ∈ S :=
  (H.injective.mem_set_image).mp (Through.first p).sheet

theorem Links.last (p : Links K H S a b) : K.curve b ∈ S := Links.first (Through.symm p)

theorem arc_ends {P : R3 → Prop} (i : a < b) (h : ∀ t ∈ Ioo a b, P (G (K.curve t))) :
    (∃ᶠ y in 𝓝 (G (K.curve a)), y ∈ G '' range K.curve ∧ P y) ∧
    (∃ᶠ y in 𝓝 (G (K.curve b)), y ∈ G '' range K.curve ∧ P y) := by
  have c (x) : Tendsto (fun t => G (K.curve t)) (𝓝 x) (𝓝 (G (K.curve x))) :=
    (G.continuous.comp K.continuous).tendsto _
  exact ⟨(c _).frequently (((frequently_gt_nhds _).and_eventually (gt_mem_nhds i)).mono
    (fun t e => ⟨mem_image_of_mem G (mem_range_self t),h t e⟩)),
    (c _).frequently (((frequently_lt_nhds _).and_eventually (lt_mem_nhds i)).mono
    (fun t e => ⟨mem_image_of_mem G (mem_range_self t),h t ⟨e.2,e.1⟩⟩))⟩

theorem Shell.through (p : Shell K G a b) :
    Through (G '' range K.curve) Poly.cube (G (K.curve a)) (G (K.curve b)) := by
  let f (x : R3) := Sides.dir (‖x‖ - 1)
  have h := arc_ends (K := K) (G := G) (P := fun x => f x = -1) p.lt (fun t m =>
    dir_neg (sub_neg.mpr ((p.sides t ⟨m.1.le,m.2.trans p.short⟩).1.mpr m)))
  have j := arc_ends (K := K) (G := G) (P := fun x => f x = 1) p.short (fun t m =>
    dir_pos (sub_pos.mpr (lt_of_not_ge (mt
      (p.sides t ⟨(p.lt.trans m.1).le,m.2⟩).2.mp m.1.not_ge))))
  rw [K.periodic a] at j
  have q {x} (m : x ∈ range K.curve) : G x ∈ Poly.cube ↔ x ∈ marks K a b :=
    Poly.cube_iff.trans (p.rim m)
  refine ⟨Poly.cube_round,G.injective.ne (Ray.knot_distinct K p.lt p.short),
    ⟨mem_image_of_mem G (mem_range_self _),(q (mem_range_self _)).mpr (Or.inl rfl),
      f,Eventually.of_forall norm_sign,j.2,h.1⟩,
    ⟨mem_image_of_mem G (mem_range_self _),(q (mem_range_self _)).mpr (Or.inr rfl),
      f,Eventually.of_forall norm_sign,j.1,h.2⟩,?_⟩
  rintro _ n ⟨x,m,rfl⟩
  exact Or.imp (congrArg G) (congrArg G) ((q m).mp n)

def skin (G : Space ≃ₜ R3) : Set Space := G ⁻¹' Poly.cube

theorem Shell.links (p : Shell K G a b) : Links K G (skin G) a b := by
  unfold Links skin
  rw [image_preimage_eq _ G.surjective]
  exact p.through

end
end Tame.View
end

/-! ## Intrexagon.PassArc -/
section

/-! # Alternation of sides on the two open arcs -/
namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S T W : Set Space} {a b u v t l r : ℝ}

theorem cyclic (K : Knot) (H : Space ≃ₜ R3) : Cyclic (H '' range K.curve) := by
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  have eq : H '' range K.curve \ {H (K.curve t)} = (H ∘ K.curve) '' Ioo t (t+1) := by
    ext x
    constructor
    · rintro ⟨⟨_,⟨u,rfl⟩,rfl⟩,n⟩
      obtain ⟨s,d,e⟩ := represent K t u
      refine ⟨s,⟨d.1.lt_of_ne ?_,d.2⟩,congrArg H e⟩
      rintro rfl
      exact n (congrArg H e.symm)
    rintro ⟨u,h,rfl⟩
    exact ⟨mem_image_of_mem H (mem_range_self u),(H.injective.ne (Ray.knot_distinct K h.1 h.2)).symm⟩
  rw [eq]
  exact isPreconnected_Ioo.image _ (H.continuous.comp K.continuous).continuousOn

theorem Links.avoid (p : Links K H S a b) (i : a < t) (j : t < a+1) (n : t ≠ b)
    (l : a < b) (s : b < a+1) : K.curve t ∉ S := by
  intro m
  rcases Links.hit p m (mem_range_self _) with e|e
  · exact Ray.knot_distinct K i j e.symm
  exact n (self_inj K a ⟨i,j⟩ ⟨l,s⟩ e)

theorem Links.ordered (p : Links K H S a b) (i : a < u) (j : u < b) (k : b < v)
    (l : v < a+1) {f : R3 → ℝ} (h : ∀ x, Signed (H '' S) f x) :
    f (H (K.curve u)) ≠ f (H (K.curve v)) := by
  have m (t : ℝ) (z : t ∈ Ioo a (a+1)) (n : t ≠ b) : H (K.curve t) ∉ H '' S :=
    mt H.injective.mem_set_image.mp (Links.avoid p z.1 z.2 n (i.trans j) (k.trans l))
  have g (x y : ℝ) (d : Ioo x y ⊆ Ioo a (a+1)) (n : b ∉ Ioo x y)
      (a' b' : ℝ) (r : a' ∈ Ioo x y) (s : b' ∈ Ioo x y) :
      f (H (K.curve a')) = f (H (K.curve b')) := by
    apply constant_away h (isPreconnected_Ioo.image (H ∘ K.curve)
      (H.continuous.comp K.continuous).continuousOn) _ ⟨_,r,rfl⟩ ⟨_,s,rfl⟩
    rw [disjoint_left]
    rintro _ ⟨t,q,rfl⟩
    exact m t (d q) (fun e => n (e ▸ q))
  intro eq
  have all (x) (hx : x ∈ H '' range K.curve) (nz : f x ≠ 0) :
      f x = f (H (K.curve u)) := by
    obtain ⟨_,⟨t,rfl⟩,rfl⟩ := hx
    obtain ⟨w,d,e⟩ := represent K a t
    rw [← e] at nz ⊢
    rcases d.1.eq_or_lt with rfl|a0
    · exact (nz ((h _).1 (Through.first p).sheet).1).elim
    rcases lt_trichotomy w b with a1|e|a1
    · exact g a b (Ioo_subset_Ioo le_rfl (k.trans l).le) right_notMem_Ioo w u ⟨a0,a1⟩ ⟨i,j⟩
    · rw [e] at nz
      exact (nz ((h _).1 (Through.last p).sheet).1).elim
    exact (g b (a+1) (Ioo_subset_Ioo (i.trans j).le le_rfl) left_notMem_Ioo w v ⟨a1,d.2⟩
      ⟨k,l⟩).trans eq.symm
  obtain ⟨a0,b0⟩ := (Through.first p).signs p.round h
  obtain ⟨x,s,t⟩ := a0.exists
  obtain ⟨y,w,z⟩ := b0.exists
  have hx := all x s (t ▸ one_ne_zero)
  have hy := all y w (z ▸ neg_ne_zero.mpr one_ne_zero)
  exact (neg_lt_self zero_lt_one).ne (z.symm.trans (hy.trans (hx.symm.trans t)))

theorem Links.interlace (p : Links K H S a b) (q : Links K H T u v)
    (i : a < u) (j : u < b) (k : b < v) (l : v < a+1) :
    Disjoint (H '' S ∩ H '' T) (H '' range K.curve) ∧
      Apart (H '' S) (H (K.curve u)) (H (K.curve v)) := by
  obtain ⟨f,h⟩ := (p.round.flat.separating p.round.compact.isClosed).global
  refine ⟨?_, f,h,Links.ordered p i j k l h⟩
  rw [inter_comm]
  exact q.missing
    (mt H.injective.mem_set_image.mp (Links.avoid p i (j.trans (k.trans l)) j.ne (i.trans j) (k.trans l)))
    (mt H.injective.mem_set_image.mp (Links.avoid p ((i.trans j).trans k) l k.ne' (i.trans j) (k.trans l)))

theorem Links.merge (p : Links K H S a b) (q : Links K H T u v)
    (i : a < u) (j : u < b) (k : b < v) (l : v < a+1)
    (o : IsOpen W) (s : S ⊆ W) (d : T ⊆ W) :
    ∃ B ⊆ W, Links K H B a v := by
  obtain ⟨m,n⟩ := Links.interlace p q i j k l
  obtain ⟨B,w,y,_⟩ := Cut.merge (cyclic K H) ((Ray.knot_compact K).image H.continuous).isClosed
    p q m n (H.isOpenMap _ o) (image_mono s) (image_mono d)
  exact ⟨H ⁻¹' B,fun _ e => H.injective.mem_set_image.mp (y e),
    by unfold Links; rwa [image_preimage_eq _ H.surjective]⟩

end
end Tame.View
end

/-! ## Intrexagon.PassFixed -/
section

/-! # Adding a new passage sphere while keeping a prescribed closed set fixed -/
namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {T D W : Set Space} {a b t : ℝ}

def remap (K : Knot) (M : Space ≃ₜ Space) : Knot where
  curve := M ∘ K.curve
  periodic := fun t => congrArg M (K.periodic t)
  continuous := M.continuous.comp K.continuous
  embedded := fun _ x _ y h => K.embedded x y (M.injective h)

theorem Shell.polish (p : Shell K G a b) (g : PL.Made G) (h : PL.Made H)
    (o : IsOpen W) (m : cube G ⊆ W) (d : IsOpen D) (i : marks K a b ⊆ D) :
    ∃ (J : Space ≃ₜ R3) (P : R3 ≃ₜ R3), PL.Made J ∧ PL.Both P ∧ EqOn J H Dᶜ ∧
      Shell K (J.trans P) a b ∧ cube (J.trans P) ⊆ W := by
  let M := H.trans toR3.symm
  have j := PL.linear toR3L
  have hM := h.trans j.symm.made
  have p' : Shell (remap K M) (M.symm.trans G) a b := by
    refine ⟨p.lt,p.short,?_⟩
    intro t n
    simpa only [remap,comp_apply,Homeomorph.trans_apply,M.symm_apply_apply] using p.sides t n
  have i' : marks (remap K M) a b ⊆ M '' (D ∩ W) := by
    have s {t} (e : K.curve t ∈ marks K a b) : M (K.curve t) ∈ M '' (D ∩ W) :=
      mem_image_of_mem _ ⟨i e,m ((p.rim (mem_range_self _)).mpr e).le⟩
    rintro x (rfl|n)
    · exact s (Or.inl rfl)
    rw [show x = _ from mem_singleton_iff.mp n]
    exact s (Or.inr rfl)
  have m' : cube (M.symm.trans G) ⊆ M '' W := fun x e =>
    ⟨M.symm x,m e,M.apply_symm_apply x⟩
  obtain ⟨P,E,bP,bE,small,fix,box⟩ := p'.adjust
    (PL.Made.trans (PL.Made.symm hM) g) (M.isOpenMap _ (d.inter o)) i'
    (Q := {P | cube P ⊆ M '' W}) (cube_control (M.isOpenMap _ o) m')
  let J := (M.trans E).trans toR3
  let F := toR3.symm.trans P
  have a0 (x : Space) : (J.trans F) x = P (E (M x)) := by
    simp only [J,F,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  have same {x : Space} (n : x ∉ D ∩ W) : E (M x) = M x :=
    fix (mt M.injective.mem_set_image.mp n)
  refine ⟨J,F,(hM.trans bE).trans j.made,j.symm.trans bP,?_,⟨p.lt,p.short,?_⟩,?_⟩
  · intro x n
    change toR3 (E (M x)) = H x
    rw [same (fun k => n k.1)]
    exact toR3.apply_symm_apply _
  · intro t k
    rw [a0]
    exact box.sides t k
  intro x k
  change ‖(J.trans F) x‖ ≤ 1 at k
  rw [a0] at k
  by_contra n
  rw [same (fun h => n h.2)] at k
  exact n (M.injective.mem_set_image.mp (small k))

theorem Shell.add (p : Shell K G a b) (g : PL.Made G) (h : PL.Made H)
    (o : IsOpen W) (m : cube G ⊆ W) (d : IsOpen D) (i : marks K a b ⊆ D) :
    ∃ (J : Space ≃ₜ R3) (T : Set Space), PL.Made J ∧ EqOn J H Dᶜ ∧
      T ⊆ W ∧ Links K J T a b := by
  obtain ⟨J,P,hj,hp,fix,q,sub⟩ := p.polish g h o m d i
  have eq : J '' skin (J.trans P) = P.symm '' Poly.cube := by
    rw [P.image_symm]
    exact image_preimage_eq (P ⁻¹' Poly.cube) J.surjective
  exact ⟨J,_,hj,fix,fun _ e => sub (Poly.cube_iff.mp e).le,
    Links.rechart q.links (by rw [eq]; exact Poly.cube_round.image hp.symm)⟩

end
end Tame.View
end

/-! ## Intrexagon.PassAdvance -/
section

/-! # Choosing the two new passages and extending a sphere across them -/
namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S T D W : Set Space} {a b u v t l r : ℝ}

theorem BoxAt.between (p : BoxAt K t) (i : l < t) (j : t < r) (k : r < l+1)
    (o : IsOpen W) (m : K.curve t ∈ W) (f : (K.curve '' Icc l r \ D).Finite) :
    ∃ (G : Space ≃ₜ R3) (a b : ℝ), PL.Made G ∧ Shell K G a b ∧
      l < a ∧ a < t ∧ t < b ∧ b < r ∧ cube G ⊆ W ∧ marks K a b ⊆ D := by
  let E := (K.curve '' Icc l r \ D) \ {K.curve t}
  let F := insert (K.curve l) (insert (K.curve r) E)
  have c : IsClosed F := ((f.sdiff.insert _).insert _).isClosed
  have n : K.curve t ∉ F := by
    rintro (e|e|e)
    · exact Ray.knot_distinct K i (j.trans k) e.symm
    · exact Ray.knot_distinct K j (k.trans (add_lt_add_left i 1)) e
    exact e.2 rfl
  obtain ⟨ε,z,d⟩ := Metric.isOpen_iff.mp (o.sdiff c) (K.curve t) ⟨m,n⟩
  obtain ⟨G,a,b,g,x,y,h,near,s⟩ := p ε z
  have sub : cube G ⊆ W \ F := fun w e => d (near w e)
  have hit {u} (e : u ∈ Icc a b) : K.curve u ∉ F :=
    (sub ((s u ⟨e.1,e.2.trans_lt h⟩).2.mpr e.2)).2
  have A : l < a := lt_of_not_ge (fun q => hit ⟨q,(i.trans y).le⟩ (Or.inl rfl))
  have B : b < r := lt_of_not_ge (fun q => hit ⟨(x.trans j).le,q⟩ (Or.inr (Or.inl rfl)))
  have mark {w : ℝ} (e : w ∈ Icc a b) (ne : K.curve w ≠ K.curve t) : K.curve w ∈ D := by
    by_contra q
    exact hit e (Or.inr (Or.inr ⟨⟨⟨w,⟨A.le.trans e.1,e.2.trans B.le⟩,rfl⟩,q⟩,ne⟩))
  refine ⟨G,a,b,g,⟨x.trans y,h,s⟩,A,x,y,B,sub.trans sdiff_subset,?_⟩
  rintro w (rfl|e)
  · exact mark ⟨le_rfl,(x.trans y).le⟩ (Ray.knot_distinct K x (y.trans h))
  rw [mem_singleton_iff.mp e]
  exact mark ⟨(x.trans y).le,le_rfl⟩ (Ray.knot_distinct K y (h.trans (add_lt_add_left x 1))).symm

theorem Links.advance (p : Links K H S a b) (q : Shell K G u v)
    (i : a < u) (j : u < b) (k : b < v) (l : v < a+1)
    (g : PL.Made G) (h : PL.Made H) (o : IsOpen W) (s : S ⊆ W)
    (d : cube G ⊆ W) (op : IsOpen D) (e : marks K u v ⊆ D) :
    ∃ (J : Space ≃ₜ R3) (B : Set Space), PL.Made J ∧ EqOn J H Dᶜ ∧ B ⊆ W ∧ Links K J B a v := by
  have n : marks K u v ⊆ D \ S := by
    intro z m
    refine ⟨e m,?_⟩
    rcases m with rfl|eq
    · exact Links.avoid p i (j.trans (k.trans l)) j.ne (i.trans j) (k.trans l)
    rw [mem_singleton_iff.mp eq]
    exact Links.avoid p ((i.trans j).trans k) l k.ne' (i.trans j) (k.trans l)
  obtain ⟨F,T,f,eq,b0,t⟩ := q.add g h o d (op.sdiff (Links.compact p).isClosed) n
  have a0 : EqOn F H S := fun _ z => eq (fun y => y.2 z)
  obtain ⟨B,b1,w⟩ := Links.merge (Links.agree p a0) t i j k l o s b0
  exact ⟨F,B,f,fun _ z => eq (fun y => z y.1),b1,w⟩

end
end Tame.View
end

/-! ## Intrexagon.PassFollow -/
section

/-! # Following a proper arc by a single sphere

The supremum of reachable right endpoints is extendable whenever
it lies in the closed arc. This avoids any finiteness hypothesis on
how long the boxes persist. The ambient correction fixes every point
of a specified closed set meeting the extended arc in finitely many points.
-/
namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S D W : Set Space} {a b u v t l r : ℝ}

/-- The surface is PL in the new ambient coordinates. It meets the knot
exactly at two passages, one in each of the chosen end intervals. -/
theorem following (p : ∀ t, BoxAt K t) (h : PL.Made H)
    (la : l < a) (ab : a ≤ b) (br : b < r) (rl : r < l+1)
    (o : IsOpen W) (m : K.curve '' Icc a b ⊆ W)
    (d : IsOpen D) (f : (K.curve '' Icc l r \ D).Finite) :
    ∃ u ∈ Ioo l a, ∃ v ∈ Ioo b r, ∃ (J : Space ≃ₜ R3) (S : Set Space),
      PL.Made J ∧ EqOn J H Dᶜ ∧ S ⊆ W ∧ Links K J S u v := by
  let R : Set ℝ := {v | v ∈ Ioo a r ∧ ∃ u ∈ Ioo l a, ∃ (J : Space ≃ₜ R3) (S : Set Space),
      PL.Made J ∧ EqOn J H Dᶜ ∧ S ⊆ W ∧ Links K J S u v}
  have start : R.Nonempty := by
    obtain ⟨G,x,y,g,q,i,j,k,z,w,n⟩ := (p a).between la (ab.trans_lt br) rl o
      (m ⟨_,left_mem_Icc.mpr ab,rfl⟩) f
    obtain ⟨J,S,t,e,s,l⟩ := q.add g h o w d n
    exact ⟨y,⟨k,z⟩,x,⟨i,j⟩,J,S,t,e,s,l⟩
  suffices ∃ v ∈ R, b < v by
    obtain ⟨v,⟨i,u,j,J,S,t,e,s,w⟩,z⟩ := this
    exact ⟨u,j,v,⟨z,i.2⟩,J,S,t,e,s,w⟩
  by_contra! n
  have bd : BddAbove R := ⟨b,n⟩
  have left : a < sSup R := by
    obtain ⟨v,i⟩ := start
    exact i.1.1.trans_le (le_csSup bd i)
  have right := csSup_le start n
  have sub : (K.curve '' Icc a r \ D).Finite :=
    f.subset (sdiff_subset_sdiff_left (image_mono (Icc_subset_Icc la.le le_rfl)))
  obtain ⟨G,x,y,g,q,i,j,k,z,w,e⟩ := (p _).between left (right.trans_lt br) (rl.trans (add_lt_add_left la 1)) o
    (m ⟨_,⟨left.le,right⟩,rfl⟩) sub
  obtain ⟨v,t,vx⟩ := exists_lt_of_lt_csSup start j
  have vy := (le_csSup bd t).trans_lt k
  obtain ⟨b0,u,ul,J,S,hj,c,s,L⟩ := t
  obtain ⟨M,B,y0,y1,y2,y3⟩ := Links.advance L q (ul.2.trans i) vx vy
    (z.trans (rl.trans (add_lt_add_left ul.1 1))) g hj o s w d e
  exact k.not_ge (le_csSup bd (show y ∈ R from
    ⟨⟨left.trans k,z⟩,u,ul,M,B,y0,y1.trans c,y2,y3⟩))

end
end Tame.View
end

/-! ## Intrexagon.RingSplit -/
section

/-! # A single separating disk in the old ball with one new passage -/
namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T D K : Set R3} {x y : R3} {F : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {C : Set (Set R3)}
variable {u v z w : R3}

structure Slice (K S : Set R3) (x y z : R3) (a b d : Plane → R3) : Prop where
  old : Through K S x y
  cap : Divide S a b
  mark : x ∈ face a
  next : y ∈ face b
  disk : Disk d
  middle : z ∈ face d
  border : EqOn d a Poly.edge
  free : Disjoint (face d) S
  left : Through K (panel d ∪ panel a) x z
  right : Through K (panel d ∪ panel b) z y

theorem Slice.swap (q : Slice K S x y z a b d) : Slice K S y x z b a d :=
  ⟨q.old.symm,q.cap.symm,q.next,q.mark,q.disk,q.middle,q.border.trans q.cap.eq,q.free,
    q.right.symm,q.left.symm⟩

theorem Slice.front (q : Slice K S x y z a b d) : Divide (panel d ∪ panel a) d a :=
  ⟨⟨q.disk,q.cap.a,q.border,q.free.mono_right ((face_sub _).trans q.cap.left)⟩,rfl⟩

theorem slice (p : Cyclic K) (c : IsClosed K) (s : Through K S x y) (t : Through K T u v)
    (k : Disjoint (S ∩ T) K) (j : Apart S u v) : ∃ a b d, Slice K S x y v a b d := by
  obtain ⟨B,C,q,_,_,n,w,_,e⟩ := clean_rings p c s t k isOpen_univ (subset_univ _) isOpen_univ
    Subset.rfl (fun _ _ _ _ _ _ => subset_univ _)
  have m := j.inter q.round.connected q.first.sheet q.last.sheet
  rw [inter_comm] at w n m
  obtain ⟨d,g,b,a,f,l⟩ := first_cap q.symm s n w m
  have h := e.flip.sides q.symm f.fixed l f.clear f.end_s
  have h' := f.opposite p h
  have r : First K B S v u y x d g a b :=
    ⟨q.symm,s.symm,n,f.fixed,f.other.symm,f.match_rim.trans f.other.eq,f.free,f.end_s,h'⟩
  exact ⟨a,b,d,s,f.other.symm,h',f.end_t,f.fixed.a,h,r.match_rim,f.free,(r.merged p h).symm,
    f.merged p h⟩

end
end Tame.Cut
end

/-! ## Intrexagon.SleeveArc -/
section

/-! # Comparison with the sphere of a slightly longer arc -/
namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T U : Set Space} {a b u v t l r : ℝ}
variable {O V X Y : Set Space} {d e : Plane → R3}

/-- O is the closed side complementary to the chosen open arc. -/
structure Sector (K : Knot) (H : Space ≃ₜ R3) (S O : Set Space) (a b : ℝ) : Prop where
  made : PL.Made H
  link : Links K H S a b
  lt : a < b
  short : b < a+1
  closed : IsClosed O
  sub : S ⊆ O
  near : ∀ x ∈ O, x ∉ S → O ∈ 𝓝 x
  inside : MapsTo K.curve (Ioo a b) Oᶜ
  outside : MapsTo K.curve (Icc b (a+1)) O

theorem Sector.side (s : Sector K H S O a b) (J : Space ≃ₜ R3) : Side (J '' S) (J '' O) := by
  refine ⟨J.isClosedMap _ s.closed,image_mono s.sub,?_⟩
  rintro _ ⟨x,t,rfl⟩ n
  exact J.isOpenMap.image_mem_nhds (s.near x t (mt J.injective.mem_set_image.mpr n))

theorem Sector.windows (s : Sector K H S O a b) (J : Space ≃ₜ R3)
    (i : IsOpen X) (j : IsOpen Y) (n : Disjoint X Y) (c : V ∩ O ⊆ X ∪ Y) :
    Windows (J '' S) (J '' O) (J '' V) (J '' X) (J '' Y) := by
  refine ⟨s.side J,J.isOpenMap _ i,J.isOpenMap _ j,disjoint_image_of_injective J.injective n,?_⟩
  rw [← image_inter J.injective,← image_union]
  exact image_mono c

theorem Port.rechart (p : Port (H '' S) (H '' V) (H '' X) (H (K.curve a)) (H (K.curve b)) d e)
    (s : Links K H S a b) (q : EqOn J H S) :
    Port (J '' S) (J '' V) (J '' X) (J (K.curve a)) (J (K.curve b)) d e := by
  rw [q.image_eq,q (Links.first s),q (Links.last s)]
  refine ⟨p.div,p.left,p.right,?_⟩
  intro z t
  obtain ⟨y,r,rfl⟩ := p.div.left t
  have m := p.inside t
  exact ⟨⟨y,H.injective.mem_set_image.mp m.1,q r⟩,⟨y,H.injective.mem_set_image.mp m.2,q r⟩⟩

end
end Tame.View
end

/-! ## Intrexagon.SleeveSmall -/
section

/-! # A sleeve wall in any prescribed neighborhood of the closed arc -/
namespace Tame.View
open Set Function Filter Topology Metric WeakSakuma Sides Cut Turn
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S T U D W : Set Space} {a b u v t l r : ℝ}
variable {O V X Y Z : Set Space} {d e f g : Plane → R3}

theorem Sector.ports (s : Sector K H S O a b)
    (i : IsOpen X) (j : IsOpen Y) (n : Disjoint X Y) (c : V ∩ O ⊆ X ∪ Y)
    (o : IsOpen V) (m : K.curve '' Icc a b ⊆ V)
    (x : K.curve a ∈ X) (y : K.curve b ∈ Y) :
    ∃ U d e f g, IsOpen U ∧ U ⊆ V ∧ K.curve '' Icc a b ⊆ U ∧
      Port (H '' S) (H '' V) (H '' X) (H (K.curve a)) (H (K.curve b)) d e ∧
      Port (H '' S) (H '' V) (H '' Y) (H (K.curve b)) (H (K.curve a)) f g ∧
      H '' S ∩ H '' U ⊆ face d ∪ face f := by
  have w := s.windows H i j n c
  obtain ⟨d,e,f,g,P,Q⟩ := w.ports s.link (H.isOpenMap _ o)
    ⟨mem_image_of_mem H x,mem_image_of_mem H (m ⟨a,left_mem_Icc.mpr s.lt.le,rfl⟩)⟩
    ⟨mem_image_of_mem H y,mem_image_of_mem H (m ⟨b,right_mem_Icc.mpr s.lt.le,rfl⟩)⟩
  let U := V ∩ H ⁻¹' (panel e ∩ panel g)ᶜ
  have k : IsOpen U := o.inter ((P.div.b.compact.isClosed.inter
    Q.div.b.compact.isClosed).isOpen_compl.preimage H.continuous)
  refine ⟨U,d,e,f,g,k,inter_subset_left,?_,P,Q,?_⟩
  · rintro _ ⟨t,h,rfl⟩
    refine ⟨m ⟨_,h,rfl⟩,?_⟩
    rintro ⟨r,l⟩
    rcases h.1.eq_or_lt with rfl|u
    · exact disjoint_left.mp P.div.miss P.left r
    rcases h.2.eq_or_lt with rfl|v
    · exact disjoint_left.mp Q.div.miss Q.left l
    exact s.inside (show t ∈ Ioo a b from ⟨u,v⟩)
      (s.sub (H.injective.mem_set_image.mp (P.div.right r)))
  rintro _ ⟨q,z,⟨_,t⟩,rfl⟩
  by_cases u : H z ∈ panel e
  · exact Or.inr (Q.div.out q (fun h => t ⟨u,h⟩))
  exact Or.inl (P.div.out q u)

end
end Tame.View
end

/-! ## Intrexagon.ArcCell -/
section

/-! # A closed arc determines one side in the compact double -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ} {I O : Set Sphere}
  {M : Set R3} {d e f g : Plane → R3}

abbrev onK (K : Knot) (t : ℝ) : Sphere := ↑(K.curve t)
abbrev surface (S : Set Space) : Set Sphere := OnePoint.some '' S
def place (H : Space ≃ₜ R3) (x : R3) : Sphere := ↑(H.symm x)
theorem place_open (H : Space ≃ₜ R3) : IsOpenEmbedding (place H) :=
  OnePoint.isOpenEmbedding_coe.comp H.symm.isOpenEmbedding
theorem place_inj (H : Space ≃ₜ R3) : Injective (place H) := (place_open H).injective

@[simp] theorem place_apply (H : Space ≃ₜ R3) (x : Space) : place H (H x) = (↑x : Sphere) := by
  simp only [place,Homeomorph.symm_apply_apply]

theorem place_image (H : Space ≃ₜ R3) (S : Set Space) : place H '' (H '' S) = surface S := by
  rw [image_image]
  exact image_congr fun _ _ => place_apply _ _

theorem place_preimage (H : Space ≃ₜ R3) (S : Set Space) : place H ⁻¹' surface S = H '' S := by
  rw [← place_image H,(place_inj H).preimage_image]

theorem place_round (h : Poly.Round M) (H : Space ≃ₜ R3) : Standard (place H '' M) := by
  rw [show place H '' M = H.symm.onePointCongr '' (OnePoint.some '' M)
    from image_comp H.symm.onePointCongr OnePoint.some M]
  exact (standard_round h).map _

theorem surface_standard (s : Links K H S a b) : Standard (surface S) :=
  place_image H S ▸ place_round s.round H

theorem onK_cont (K : Knot) : Continuous (onK K) := OnePoint.continuous_coe.comp K.continuous
theorem period (K : Knot) (a : ℝ) : onK K (a+1) = onK K a := congrArg OnePoint.some (K.periodic a)

structure Cell (K : Knot) (H : Space ≃ₜ R3) (S : Set Space) (I O : Set Sphere) (a b : ℝ) : Prop where
  made : PL.Made H
  links : Links K H S a b
  lt : a < b
  short : b < a+1
  split : Split (surface S) I O
  arc : MapsTo (onK K) (Ioo a b) I
  rest : MapsTo (onK K) (Ioo b (a+1)) O

theorem distinct_sides (s : Links K H S a b) (q : Split (surface S) I O)
    (i : a < t) (j : t < b) (k : b < u) (l : u < a+1) (m : onK K t ∈ I) :
    onK K u ∈ O := by
  have n := Links.avoid s (j.trans k |> i.trans) l k.ne' (i.trans j) (k.trans l)
  refine (q.out (mt OnePoint.coe_injective.mem_set_image.mp n)).resolve_left fun h => ?_
  obtain ⟨f,g,w,_⟩ := q.sign
  have sign : ∀ z, Sides.Signed (H '' S) (f ∘ place H) z := by
    rw [← place_preimage H S]
    exact Banks.open_sign (place_open H) g
  apply Links.ordered s i j k l sign
  simp only [comp_apply,place_apply]
  exact (w _ m).trans (w _ h).symm

theorem cell (h : PL.Made H) (s : Links K H S a b) (i : a < b) (j : b < a+1) :
    ∃ I O, Cell K H S I O a b := by
  obtain ⟨t,l,r⟩ := exists_between i
  have d : Disjoint (onK K '' Ioo a b) (surface S) := by
    rw [disjoint_left]
    rintro _ ⟨z,⟨u,v⟩,rfl⟩
    exact mt OnePoint.coe_injective.mem_set_image.mp (Links.avoid s u (v.trans j) v.ne i j)
  obtain ⟨I,O,q,m⟩ := (surface_standard s).at_point
    (disjoint_left.mp d (show onK K t ∈ onK K '' Ioo a b from ⟨t,⟨l,r⟩,rfl⟩))
  refine ⟨_,_,h,s,i,j,q,image_subset_iff.mp
    (q.fills (isPreconnected_Ioo.image _ (onK_cont K).continuousOn) d ⟨_,⟨t,⟨l,r⟩,rfl⟩,m⟩),?_⟩
  exact fun _ y => distinct_sides s q l r y.1 y.2 m

namespace Cell
variable (s : Cell K H S I O a b)
include s

theorem closed_arc : MapsTo (onK K) (Icc a b) (closure I) := by
  intro t m
  refine closure_mono s.arc.image_subset (mem_closure_image (onK_cont K).continuousAt ?_)
  rwa [closure_Ioo s.lt.ne]

theorem first : onK K a ∈ surface S := mem_image_of_mem _ (Links.first s.links)
theorem last : onK K b ∈ surface S := mem_image_of_mem _ (Links.last s.links)
theorem standard : Standard (surface S) := surface_standard s.links

theorem closed_rest : MapsTo (onK K) (Icc b (a+1)) (closure O) := by
  intro t m
  refine closure_mono s.rest.image_subset (mem_closure_image (onK_cont K).continuousAt ?_)
  rwa [closure_Ioo s.short.ne]

theorem sector : Sector K H S (OnePoint.some ⁻¹' closure O) a b := by
  refine ⟨s.made,s.links,s.lt,s.short,isClosed_closure.preimage OnePoint.continuous_coe,
    fun _ h => s.split.right.limit (mem_image_of_mem _ h),?_,?_,s.closed_rest⟩
  · intro z i j
    have t := (s.split.right.edge.subset i).resolve_right (mt OnePoint.coe_injective.mem_set_image.mp j)
    exact (OnePoint.continuous_coe.tendsto z) (mem_of_superset (s.split.right.opened.mem_nhds t)
      subset_closure)
  exact fun _ h e => s.split.swap.opposite.subset e (s.arc h)

theorem rechart (j : PL.Made J) (q : EqOn J H S) : Cell K J S I O a b :=
  ⟨j,Links.agree s.links q,s.lt,s.short,s.split,s.arc,s.rest⟩

end Cell

end
end Tame.Subdivision
end

/-! ## Intrexagon.ArcCut -/
section

/-! # Cutting an old ball at a passage in a prescribed middle interval -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S : Set Space} {a b u v t l r : ℝ}
  {I O L R P Q : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut

theorem Cell.swap (s : Cell K H S I O a b) : Cell K H S O I b (a+1) := by
  refine ⟨s.made,?_,s.short,by linarith [s.lt],s.split.swap,s.rest,?_⟩
  · unfold Links
    rw [K.periodic a]
    exact Through.symm s.links
  rintro z ⟨m,n⟩
  have p := s.arc (show z-1 ∈ Ioo a b from ⟨by linarith,by linarith⟩)
  rwa [← sub_add_cancel z 1,period]

theorem placed_cell (h : PL.Made H) (s : Through (H '' range K.curve) M
    (H (K.curve a)) (H (K.curve b))) (i : a < b) (j : b < a+1) :
    ∃ I O, Cell K H (H ⁻¹' M) I O a b := by
  apply cell h _ i j
  unfold Links
  rwa [image_preimage_eq _ H.surjective]

theorem placed (H : Space ≃ₜ R3) (M : Set R3) : surface (H ⁻¹' M) = place H '' M := by
  rw [← place_image H,image_preimage_eq _ H.surjective]

abbrev Piece (H : Space ≃ₜ R3) (d e : Plane → R3) := H ⁻¹' (panel d ∪ panel e)
abbrev pane (H : Space ≃ₜ R3) (d : Plane → R3) := place H '' panel d

theorem pane_closed (H : Space ≃ₜ R3) (s : Poly.Disk d) : IsClosed (pane H d) :=
  (s.compact.image (place_open H).continuous).isClosed

theorem piece_eq (H : Space ≃ₜ R3) (d e : Plane → R3) :
    surface (Piece H d e) = pane H e ∪ pane H d := by
  rw [Piece,placed,image_union,union_comm]

abbrev SectionAt (K : Knot) (H : Space ≃ₜ R3) (S : Set Space) (a t b : ℝ)
    (d e f : Plane → R3) :=
  Slice (H '' range K.curve) (H '' S) (H (K.curve a)) (H (K.curve b)) (H (K.curve t)) d e f

theorem partition (s : Cell K H S I O a b) (i : a < t) (j : t < b)
    (k : SectionAt K H S a t b d e f) (q : Cell K H (Piece H f d) L P a t)
    (r : Cell K H (Piece H f e) R Q t b) :
    Banks.Cut (pane H d) (pane H e) (pane H f) I O L P R Q := by
  have inn : place H '' face f ⊆ I := by
    refine s.split.fills (k.disk.connected.image _ (place_open H).continuous.continuousOn) ?_
      ⟨onK K t,⟨_,k.middle,place_apply H _⟩,s.arc (show t ∈ Ioo a b from ⟨i,j⟩)⟩
    rw [← place_image H S]
    exact disjoint_image_of_injective (place_inj H) k.free
  have sub : pane H f ⊆ closure I := by
    rw [pane,panel,← k.disk.full]
    exact (image_closure_subset_closure_image (place_open H).continuous).trans (closure_mono inn)
  have eq : surface S = pane H d ∪ pane H e := by
    rw [← place_image H S,k.cap.union,image_union]
  have dis : Disjoint O (pane H d ∪ pane H e ∪ pane H f) := by
    rw [← eq]
    exact disjoint_left.mpr fun _ m n => s.split.opposite.subset
      (n.elim (fun w => s.split.left.limit w) (fun w => sub w)) m
  have l := q.split
  have l' := r.split
  rw [piece_eq] at l l'
  obtain ⟨u,m,n⟩ := exists_between s.short
  have o := s.rest (show u ∈ Ioo b (a+1) from ⟨m,n⟩)
  have g := q.rest (show u ∈ Ioo t (a+1) from ⟨j.trans m,n⟩)
  have g' := r.rest (show u ∈ Ioo b (t+1) from ⟨m,by linarith⟩)
  refine ⟨pane_closed H k.cap.a,pane_closed H k.cap.b,pane_closed H k.disk,?_,?_,
    eq ▸ s.split,l,l',l.swap.fills s.split.right.connected
      (dis.mono_right (union_subset_union subset_union_left Subset.rfl)) ⟨_,o,g⟩,
    l'.swap.fills s.split.right.connected
      (dis.mono_right (union_subset_union subset_union_right Subset.rfl)) ⟨_,o,g'⟩,?_,?_⟩
  · rw [pane,pane,pane,← image_inter (place_inj H),← image_inter (place_inj H),
      k.front.symm.boundary,k.cap.boundary]
  · rw [pane,pane,pane,← image_inter (place_inj H),← image_inter (place_inj H),
      k.swap.front.symm.boundary,k.cap.symm.boundary]
  · exact ⟨_,mem_image_of_mem (place H) (face_sub _ k.mark),
      mt (place_inj H).mem_set_image.mp (disjoint_left.mp k.cap.miss k.mark)⟩
  exact ⟨_,mem_image_of_mem (place H) (face_sub _ k.next),
    mt (place_inj H).mem_set_image.mp (disjoint_left.mp k.cap.symm.miss k.next)⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.ArcTrim -/
section

/-! # The ball bounded by the wall lies on the correct side -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H J : Space ≃ₜ R3} {S U : Set Space} {a b u v t l r : ℝ}
  {I O A B L P : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut

abbrev reduced (H : Space ≃ₜ R3) (d e : Plane → R3) (M : Set R3) :=
  H ⁻¹' shell d e M

/-- I is the original open ball, O its open complement, L the new ball. -/
structure Trim (K : Knot) (H : Space ≃ₜ R3) (S : Set Space)
    (I O L P : Set Sphere) (a b : ℝ) (d e : Plane → R3) (M : Set R3) : Prop where
  old : Cell K H S I O a b
  cut : Sleeve (H '' range K.curve) (H '' S) (H '' (OnePoint.some ⁻¹' closure O))
    (H (K.curve a)) (H (K.curve b)) d e M
  small : Cell K H (reduced H d e M) L P a b

namespace Trim
variable (q : Trim K H S I O L P a b d e M)
include q

theorem rim : surface (reduced H d e M) ∩ closure O = pane H d ∪ pane H e := by
  have pre : place H ⁻¹' closure O = H '' (OnePoint.some ⁻¹' closure O) := by
    ext z
    change H.symm z ∈ (OnePoint.some ⁻¹' closure O) ↔ _
    exact ⟨fun i => ⟨_,i,H.apply_symm_apply _⟩,by rintro ⟨x,h,rfl⟩; rwa [H.symm_apply_apply]⟩
  rw [reduced,placed,← image_inter_preimage,pre,q.cut.meet,image_union]

theorem on_surface : pane H d ∪ pane H e ⊆ surface S := by
  rw [← place_image H S,← image_union]
  exact image_mono (union_subset q.cut.front q.cut.back)

theorem guard : O ⊆ P := by
  obtain ⟨t,m,n⟩ := exists_between q.old.short
  have g : t ∈ Ioo b (a+1) := ⟨m,n⟩
  exact q.small.split.swap.fills q.old.split.right.connected
    (disjoint_left.mpr fun _ h t => disjoint_left.mp q.old.split.swap.miss h
      (q.on_surface (q.rim.subset ⟨t,subset_closure h⟩))) ⟨_,q.old.rest g,q.small.rest g⟩

theorem sub : L ⊆ I := q.old.split.rev q.small.split q.guard

theorem meet : closure L ∩ closure O = pane H d ∪ pane H e := by
  rw [q.small.split.left.edge,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp (show Disjoint L (closure O) from
      disjoint_left.mpr fun _ i j => q.old.split.swap.opposite.subset j (q.sub i)),empty_union,q.rim]

theorem outer : ∃ N, Capped (H '' S) N d e ∧ IsClosed N ∧
    N ∩ M = seam d ∪ seam e := by
  obtain ⟨N,h,z⟩ := q.cut.outer
  have le : N ∩ M ⊆ seam d ∪ seam e :=
    fun _ k => q.cut.rim ⟨k.2,q.cut.side.sub (h.wall k.1)⟩
  have t : seam d ⊆ N ∩ M := subset_inter (h.front.symm.subset.trans inter_subset_right)
    (q.cut.new.front.symm.subset.trans inter_subset_right)
  have u : seam e ⊆ N ∩ M := subset_inter (h.rear.symm.subset.trans inter_subset_right)
    (q.cut.new.rear.symm.subset.trans inter_subset_right)
  exact ⟨N,h,z,le.antisymm (union_subset t u)⟩

theorem bounds {x : Space} (p : 0 < r) (n : b < t) (j : t < a+1)
    (k : K.curve t ∉ ball x r) (m : shell d e M ⊆ H '' ball x r) :
    closure L ⊆ capAt x r := by
  have f : surface (reduced H d e M) ⊆ capAt x r :=
    image_mono (fun _ i => H.injective.mem_set_image.mp (m i))
  have g : onK K t ∉ capAt x r := mt OnePoint.coe_injective.mem_set_image.mp k
  have l := q.small.split.swap.fills (solid_complement x p)
    (disjoint_left.mpr fun _ n m => n (f m)) ⟨_,g,q.small.rest (show t ∈ Ioo b (a+1) from ⟨n,j⟩)⟩
  rw [q.small.split.opposite]
  exact compl_subset_comm.mp l

end Trim

end
end Tame.Subdivision
end

/-! ## Intrexagon.OrientationTest -/
section

/-! # Generic segments for a finite set of affine formulas
At every point of the chosen segment all coincidences of distinct
active formulas are confined to a single plane. -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
abbrev Piece := R3 →ᵃ[ℝ] R3
abbrev Test := R3 →ᵃ[ℝ] ℝ
variable {x y z v : R3} {U V : Set R3} {L M : Test} {T : Set Test} {f g : R3 → R3} {r t : ℝ}

theorem ext_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : R3 →ᵃ[ℝ] E} (e : ⇑a =ᶠ[𝓝 x] ⇑b) : a = b := by
  apply AffineMap.ext
  intro y
  have c := (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional
  have d := c.tendsto 0
  rw [AffineMap.lineMap_apply_zero] at d
  obtain ⟨t,p,h⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (d.eventually e)).exists
  change a (AffineMap.lineMap x y t) = b (AffineMap.lineMap x y t) at h
  rw [a.apply_lineMap,b.apply_lineMap,AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module,e.eq_of_nhds] at h
  exact (smul_right_inj p.ne').mp (add_left_cancel h)

theorem generic (fin : T.Finite) (o : IsOpen U) (m : U.Nonempty) :
    ∃ x ∈ U, ∀ L ∈ T, L x = 0 → L = 0 := by
  induction T,fin using Set.Finite.induction_on generalizing U with
  | empty => exact m.imp fun _ h => ⟨h,by simp⟩
  | @insert L S _ _ ih =>
    by_cases l : L = 0
    · obtain ⟨x,h,n⟩ := ih o m
      exact ⟨x,h,fun M i t => i.elim (fun e => e.trans l) (fun j => n M j t)⟩
    have k : (U ∩ {x | L x ≠ 0}).Nonempty := by
      by_contra h
      obtain ⟨x,u⟩ := m
      apply l
      apply ext_near (x := x)
      filter_upwards [o.mem_nhds u] with y j
      exact show L y = 0 from by_contra fun n => h ⟨y,j,n⟩
    obtain ⟨x,⟨h,b⟩,n⟩ := ih (o.inter (isOpen_ne_fun L.continuous_of_finiteDimensional
      continuous_const)) k
    exact ⟨x,h,fun M i t => n M (i.resolve_left (fun e => b (e ▸ t))) t⟩

def cross (x : R3) (L M : Test) : Test := L x • M - M x • L

def Clean (T : Set Test) (z : R3) : Prop :=
  ∃ L : Test, L ≠ 0 ∧ L z = 0 ∧ ∀ M ∈ T, M z = 0 → M ≠ 0 → ∀ v, M v = 0 → L v = 0

theorem clean_segment (fin : T.Finite) (o : IsOpen U) (m : U.Nonempty)
    (p : IsOpen V) (n : V.Nonempty) :
    ∃ x ∈ U, ∃ y ∈ V, ∀ z ∈ segment ℝ x y, Clean T z := by
  obtain ⟨x,h,g⟩ := generic fin o m
  obtain ⟨y,k,q⟩ := generic (fin.image2 (cross x) fin) p n
  refine ⟨x,h,y,k,?_⟩
  intro z j
  by_cases r : ∃ L ∈ T, L z = 0 ∧ L ≠ 0
  · obtain ⟨L,a,b,c⟩ := r
    refine ⟨L,c,b,fun M d e i v w => ?_⟩
    have f : cross x L M = 0 := by
      apply q _ (mem_image2.mpr ⟨L,a,M,d,rfl⟩)
      rw [segment_eq_image_lineMap] at j
      obtain ⟨t,_,rfl⟩ := j
      have nz : t ≠ 0 := by
        rintro rfl
        rw [AffineMap.lineMap_apply_zero] at b
        exact c (g _ a b)
      rw [L.apply_lineMap,AffineMap.lineMap_apply_ring] at b
      rw [M.apply_lineMap,AffineMap.lineMap_apply_ring] at e
      change L x * M y - M x * L y = 0
      apply (mul_eq_zero.mp (show t * (L x * M y - M x * L y) = 0 by
        linear_combination L x * e - M x * b)).resolve_left nz
    have l : L x * M v - M x * L v = 0 := congrArg (fun J : Test => J v) f
    rw [w,mul_zero,zero_sub,neg_eq_zero] at l
    exact (mul_eq_zero.mp l).resolve_left (fun t => i (g _ d t))
  let L : Test := AffineMap.fst - AffineMap.const ℝ _ z.1
  refine ⟨L,?_,sub_self _,fun M a b c => (r ⟨M,a,b,c⟩).elim⟩
  intro h
  have : z.1+1-z.1 = 0 := congrArg (fun J : Test => J (z.1+1,0)) h
  linarith

end
end Tame.Orientation
end

/-! ## Intrexagon.OrientationWall -/
section

/-! # The formulas on the two sides of a generic interface -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
variable {x y z v : R3} {U D : Set R3} {A B : Piece} {P : Set Piece} {L : Test} {T : Set Test}
  {f : R3 → R3} {r t s : ℝ}

theorem tests (fin : P.Finite) :
    ∃ T : Set Test, T.Finite ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
      ∃ L ∈ T, L ≠ 0 ∧ ∀ z, A z = B z → L z = 0 := by
  let c : Set (R3 →ᵃ[ℝ] ℝ) :=
    {AffineMap.fst,AffineMap.fst.comp AffineMap.snd,AffineMap.snd.comp AffineMap.snd}
  have t : c.Finite := by unfold c; simp
  refine ⟨_,t.image2 (fun l A => l.comp A) (fin.image2 (· - ·) fin),?_⟩
  intro A a B b n
  have j : ∃ l ∈ c, l.comp (A-B) ≠ 0 := by
    by_contra! h
    apply n
    ext z
    · exact sub_eq_zero.mp (show (A z).1 - (B z).1 = 0 from
        congrArg (fun J : Test => J z) (h _ (mem_insert _ _)))
    · exact sub_eq_zero.mp (show (A z).2.1 - (B z).2.1 = 0 from
        congrArg (fun J : Test => J z) (h _ (mem_insert_of_mem _ (mem_insert _ _))))
    exact sub_eq_zero.mp (show (A z).2.2 - (B z).2.2 = 0 from
      congrArg (fun J : Test => J z) (h (AffineMap.snd.comp AffineMap.snd) (Or.inr (Or.inr rfl))))
  obtain ⟨l,m,k⟩ := j
  refine ⟨_,mem_image2.mpr ⟨l,m,_,mem_image2.mpr ⟨A,a,B,b,rfl⟩,rfl⟩,k,?_⟩
  intro z e
  change l (A z - B z) = 0
  rw [e,sub_self]
  rcases m with e|e|e <;> subst l <;> rfl

theorem frequent_pos (ne : L ≠ 0) (h : L z = 0) : ∃ᶠ y in 𝓝 z, 0 < L y := by
  have a : ∃ y, 0 < L y := by
    by_contra! n
    apply ne
    ext y
    have t := n (AffineMap.lineMap z y (-1:ℝ))
    rw [L.apply_lineMap,AffineMap.lineMap_apply_ring,h] at t
    exact show L y = 0 from by linarith [n y]
  obtain ⟨y,m⟩ := a
  have p := (AffineMap.lineMap z y : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.tendsto 0
  rw [AffineMap.lineMap_apply_zero] at p
  intro k
  obtain ⟨t,b,q⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (p.eventually k)).exists
  apply q
  rw [L.apply_lineMap,AffineMap.lineMap_apply_ring,h,mul_zero,zero_add]
  exact mul_pos b m

theorem one_side (fin : P.Finite) (c : ContinuousOn f D) (conv : Convex ℝ D)
    (w : ∀ y ∈ D, ∃ A ∈ P, f y = A y)
    (u : ∀ y ∈ D, 0 < L y → ∀ A ∈ P, ∀ B ∈ P, f y = A y → f y = B y → A = B)
    (m : ∃ x ∈ D, 0 < L x) :
    ∃ A : Piece, ∀ y ∈ D, 0 ≤ L y → f y = A y := by
  choose! G a b using w
  obtain ⟨x,h,p⟩ := m
  let U := D ∩ L ⁻¹' Ioi 0
  have j : Convex ℝ U := conv.inter ((convex_Ioi _).affine_preimage L)
  have r (y) (t : y ∈ U) : ∀ᶠ v in 𝓝[U] y, G y = G v := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (active c t.1 fin),
      self_mem_nhdsWithin] with v i k
    exact u y t.1 t.2 _ (a y t.1) _ (a v k.1) (b y t.1) (i _ (a v k.1) k.1 (b v k.1))
  have e (y) (t : y ∈ U) : f y = G x y := by
    have d : G y = G x := j.isPreconnected.induction₂ (fun y v => G y = G v) r
      (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ l => l.symm) t ⟨h,p⟩
    rw [← d,b y t.1]
  refine ⟨G x,fun y t l => ?_⟩
  have s := (AffineMap.lineMap y x : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.tendsto 0
  rw [AffineMap.lineMap_apply_zero] at s
  have v : Tendsto (AffineMap.lineMap y x) (𝓝[>] (0:ℝ)) (𝓝[D] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨s.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with u q z
    rw [AffineMap.lineMap_apply_module]
    exact conv t h (by linarith [show u < 1 from z]) (le_of_lt q) (by ring)
  apply tendsto_nhds_unique (Tendsto.comp (c y t) v)
  apply (Tendsto.comp ((G x).continuous_of_finiteDimensional.tendsto y) (tendsto_nhdsWithin_iff.mp v).1).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),v self_mem_nhdsWithin] with u q z i
  apply Eq.symm
  apply e _ ⟨i,?_⟩
  change 0 < L (AffineMap.lineMap y x u)
  rw [L.apply_lineMap,AffineMap.lineMap_apply_ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (le_of_lt z)) l) (mul_pos q p)

end
end Tame.Orientation
end

/-! ## Intrexagon.OrientationDet -/
section

/-! # An injective fold preserves the sign of the determinant
Opposite points on a short line on the two sides of an interface
would have the same image if an interpolated linear map were singular. -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
variable {x y z v : R3} {D : Set R3} {A B : Piece} {L : Test} {f : R3 → R3} {r t : ℝ}

theorem add_rule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : R3 →ᵃ[ℝ] E) (x y : R3) : a (x + y) = a.linear x + a y := a.map_vadd y x

theorem no_kernel (n : D ∈ 𝓝 z) (i : InjOn f D) (h : L z = 0)
    (a : ∀ y ∈ D, 0 ≤ L y → f y = A y) (b : ∀ y ∈ D, L y ≤ 0 → f y = B y)
    (u : t ∈ Icc (0:ℝ) 1) (v : R3)
    (p : 0 ≤ L.linear v)
    (q : (1-t) • A.linear v + t • B.linear v = 0) : v = 0 := by
  have d (x : R3) : ∀ᶠ δ : ℝ in 𝓝 0, δ • x + z ∈ D := by
    have c : Continuous (fun δ : ℝ => δ • x + z) :=
      (continuous_id.smul continuous_const).add continuous_const
    exact c.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨δ,k,l,m⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((d ((1-t) • v)).and (d (-(t • v))))).exists
  have j := mem_of_mem_nhds n
  have e := (a z j h.ge).symm.trans (b z j h.le)
  have w := i l m (by
    rw [a _ l (by rw [add_rule,map_smul,map_smul,h,add_zero]; exact mul_nonneg k.le (mul_nonneg (sub_nonneg.mpr u.2) p)),
      b _ m (by rw [add_rule,map_smul,map_neg,map_smul,h,add_zero]; exact mul_nonpos_of_nonneg_of_nonpos k.le (neg_nonpos.mpr (mul_nonneg u.1 p))),
      add_rule,add_rule,map_smul,map_smul,map_smul,map_neg,map_smul,e,
      eq_neg_of_add_eq_zero_left q])
  have r := (smul_right_inj k.ne').mp (add_right_cancel w)
  have := add_eq_zero_iff_eq_neg.mpr r
  simpa [sub_smul,sub_add_cancel] using this

theorem nonsingular (n : D ∈ 𝓝 z) (i : InjOn f D) (h : L z = 0)
    (a : ∀ y ∈ D, 0 ≤ L y → f y = A y) (b : ∀ y ∈ D, L y ≤ 0 → f y = B y)
    (u : t ∈ Icc (0:ℝ) 1) :
    LinearMap.det ((1-t) • A.linear + t • B.linear) ≠ 0 := by
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff]
  apply LinearMap.ker_eq_bot'.mpr
  intro v e
  change (1-t) • A.linear v + t • B.linear v = 0 at e
  rcases le_total 0 (L.linear v) with l|l
  · exact no_kernel n i h a b u v l e
  have := no_kernel n i h a b u (-v) (by simpa using l) (by
    rw [map_neg,map_neg,smul_neg,smul_neg,← neg_add,e,neg_zero])
  exact neg_eq_zero.mp this

def detSign (A : Piece) := dir A.linear.det

theorem fold_sign (n : D ∈ 𝓝 z) (i : InjOn f D) (h : L z = 0)
    (a : ∀ y ∈ D, 0 ≤ L y → f y = A y) (b : ∀ y ∈ D, L y ≤ 0 → f y = B y) :
    detSign A = detSign B ∧ detSign A ≠ 0 := by
  let F (t : ℝ) := LinearMap.det ((1-t) • A.linear + t • B.linear)
  have c : Continuous F := by
    let a' := LinearMap.toContinuousLinearMap A.linear
    let b' := LinearMap.toContinuousLinearMap B.linear
    have m : Continuous (fun t : ℝ => (1-t) • a' + t • b') := by fun_prop
    exact ContinuousLinearMap.continuous_det.comp m
  have e : F 0 = A.linear.det := by simp [F]
  have d : F 1 = B.linear.det := by simp [F]
  have j : 0 ∉ F '' Icc (0:ℝ) 1 := by
    rintro ⟨t,u,p⟩
    exact nonsingular n i h a b u p
  have k : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have l : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  unfold detSign
  rw [← e,← d]
  refine ⟨?_,dir_ne.mpr (nonsingular n i h a b k)⟩
  rcases lt_or_gt_of_ne (show F 0 ≠ 0 from nonsingular n i h a b k) with p|p
  · have t : F 1 < 0 := lt_of_not_ge fun m =>
      j (isPreconnected_Icc.intermediate_value k l c.continuousOn ⟨p.le,m⟩)
    rw [dir_neg p,dir_neg t]
  have t : 0 < F 1 := lt_of_not_ge fun m =>
    j (isPreconnected_Icc.intermediate_value l k c.continuousOn ⟨m,p.le⟩)
  rw [dir_pos p,dir_pos t]

end
end Tame.Orientation
end

/-! ## Intrexagon.OrientationOpen -/
section

/-! # A PL embedding on an open convex set has a constant local orientation -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
variable {x y z v : R3} {U V D : Set R3} {A B : Piece} {P : Set Piece} {L M : Test}
  {T : Set Test} {f g : R3 → R3} {r t s : ℝ}

def HasSign (f : R3 → R3) (D : Set R3) (s : ℝ) : Prop :=
  ∀ x ∈ D, ∀ A : Piece, f =ᶠ[𝓝 x] ⇑A → detSign A = s

theorem HasSign.mono (p : HasSign f D s) (k : U ⊆ D) : HasSign f U s :=
  fun x m => p x (k m)

theorem regular (c : ContinuousOn f D) (w : Form D f) (h : U ∈ 𝓝 z) (n : D ∈ 𝓝 z) :
    ∃ x ∈ U ∩ D, ∃ A : Piece, f =ᶠ[𝓝 x] ⇑A := by
  obtain ⟨r,p,j⟩ := Metric.mem_nhds_iff.mp (inter_mem h n)
  obtain ⟨A,V,k,o,⟨x,m⟩,e⟩ := w.branch c isOpen_ball (nonempty_ball.mpr p)
    (j.trans inter_subset_right)
  exact ⟨x,j (k m),A,Filter.eventuallyEq_iff_exists_mem.mpr ⟨V,o.mem_nhds m,e⟩⟩

theorem local_sign (fin : P.Finite) (c : ContinuousOn f D) (i : InjOn f D)
    (w : ∀ y ∈ D, ∃ A ∈ P, f y = A y)
    (p : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∃ L ∈ T, L ≠ 0 ∧ ∀ z, A z = B z → L z = 0)
    (n : D ∈ 𝓝 z) (j : Clean T z) :
    ∃ s, s ≠ 0 ∧ ∃ U ∈ 𝓝 z, HasSign f U s := by
  obtain ⟨L,ne,l,u⟩ := j
  obtain ⟨r,h,g⟩ := Metric.mem_nhds_iff.mp
    (inter_mem n (active c (mem_of_mem_nhds n) fin))
  let U := ball z r
  have nz : U ∈ 𝓝 z := ball_mem_nhds _ h
  have sub : U ⊆ D := g.trans inter_subset_left
  have k (y) (m : y ∈ U) (q : L y ≠ 0) :
      ∀ A ∈ P, ∀ B ∈ P, f y = A y → f y = B y → A = B := by
    intro A a B b d e
    by_contra o
    obtain ⟨M,t,v,r⟩ := p _ a _ b o
    have fz := (g m).2
    exact q (u _ t (r _ ((fz A a (sub m) d).symm.trans (fz B b (sub m) e))) v y
      (r _ (d.symm.trans e)))
  have part {M : Test} (m : M ≠ 0) (e : M z = 0) (a : ∀ y, 0 < M y → L y ≠ 0) :
      ∃ A : Piece, ∀ y ∈ U, 0 ≤ M y → f y = A y := by
    obtain ⟨x,t,b⟩ := ((frequent_pos m e).and_eventually nz).exists
    exact one_side fin (c.mono sub) (convex_ball _ _) (fun y s => w _ (sub s))
      (fun y s o => k y s (a y o)) ⟨x,b,t⟩
  obtain ⟨A,a⟩ := part ne l (fun _ t => t.ne')
  obtain ⟨B,b'⟩ := part (neg_ne_zero.mpr ne) (by change -L z = 0; rw [l,neg_zero])
    (fun y h => (neg_pos.mp (show 0 < -L y from h)).ne)
  have b : ∀ y ∈ U, L y ≤ 0 → f y = B y := fun y m j => b' y m (neg_nonneg.mpr j)
  obtain ⟨e,non⟩ := fold_sign nz (i.mono sub) l a b
  refine ⟨detSign A,non,U,nz,?_⟩
  intro x m C t
  have o : U ∈ 𝓝 x := isOpen_ball.mem_nhds m
  obtain ⟨V,d,p⟩ := Metric.mem_nhds_iff.mp (inter_mem o t)
  have form : ∀ y ∈ ball x V, f y = A y ∨ f y = B y := fun y n =>
    (le_total 0 (L y)).imp (a y (p n).1) (b y (p n).1)
  have j : ∀ y ∈ ball x V, ∃ E ∈ ({A,B} : Set Piece), f y = E y := by
    intro y n
    rcases form y n with h|h
    · exact ⟨A,Or.inl rfl,h⟩
    exact ⟨B,Or.inr rfl,h⟩
  obtain ⟨E,fm,R,fq,ro,⟨v,mv⟩,rt⟩ := branch_of_finite
    (c.mono ((p.trans inter_subset_left).trans sub)) isOpen_ball (nonempty_ball.mpr d)
    (by simp : ({A,B}:Set Piece).Finite) j
  have same : C = E := by
    apply ext_near (x := v)
    filter_upwards [ro.mem_nhds mv] with y n
    exact ((p (fq n)).2 : f y = C y).symm.trans (rt n)
  rw [same]
  rcases fm with rfl|h
  · rfl
  exact (congrArg detSign (mem_singleton_iff.mp h)).trans e.symm

end
end Tame.Orientation
end

/-! ## Intrexagon.OrientationChart -/
section

/-! # The sign on a PL chart -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
noncomputable section
variable {x y z v : R3} {U V D : Set R3} {A B : Piece} {P : Set Piece} {L : Test} {T : Set Test}
  {f g : R3 → R3} {r t s : ℝ}

def NearSign (f : R3 → R3) (z : R3) (s : ℝ) := ∃ U ∈ 𝓝 z, HasSign f U s

theorem NearSign.unique (c : ContinuousOn f D) (w : Form D f) (j : D ∈ 𝓝 z)
    (a : NearSign f z s) (b : NearSign f z t) : s = t := by
  obtain ⟨U,m,h⟩ := a
  obtain ⟨V,n,k⟩ := b
  obtain ⟨x,⟨⟨p,q⟩,_⟩,A,e⟩ := regular c w (inter_mem m n) j
  exact (h _ p A e).symm.trans (k _ q A e)

theorem propagate {D : Set R3} {R : R3 → ℝ → Prop}
    (j : IsPreconnected D) (a : ∀ x ∈ D, ∃ s, R x s)
    (b : ∀ x ∈ D, ∀ s t, R x s → R x t → s = t)
    (c : ∀ x ∈ D, ∀ s, R x s → ∀ᶠ y in 𝓝[D] x, R y s)
    (h : x ∈ D) (k : y ∈ D) (l : R x s) (m : R y t) : s = t := by
  choose! d e using a
  have p (x) (h : x ∈ D) : ∀ᶠ y in 𝓝[D] x, d x = d y := by
    filter_upwards [c x h _ (e x h),self_mem_nhdsWithin] with y u v
    exact b y v _ _ u (e y v)
  rw [b x h _ _ l (e x h),b y k _ _ m (e y k)]
  exact j.induction₂ (fun x y => d x = d y) p
    (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ u => u.symm) h k

theorem chart (c : ContinuousOn f D) (w : Form D f) (i : InjOn f D) (o : IsOpen D)
    (j : Convex ℝ D) (m : D.Nonempty) : ∃ s, s ≠ 0 ∧ HasSign f D s := by
  obtain ⟨z,h⟩ := m
  obtain ⟨u,⟨p,_⟩,A,e⟩ := regular c w (o.mem_nhds h) (o.mem_nhds h)
  have t (x) (a : x ∈ D) (B : Piece) (b : f =ᶠ[𝓝 x] ⇑B) :
      detSign A ≠ 0 ∧ detSign B = detSign A := by
    obtain ⟨U,g,k,l⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds p) e)
    obtain ⟨V,g',k',l'⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds a) b)
    obtain ⟨P,fin,cover⟩ := w
    have w : Form D f := ⟨_,fin,cover⟩
    obtain ⟨T,F,J⟩ := tests fin
    obtain ⟨v,r,y,q,n⟩ := clean_segment F k ⟨_,l⟩ k' ⟨_,l'⟩
    have sub := j.segment_subset (g r).1 (g' q).1
    have N (z) (d : z ∈ segment ℝ v y) := o.mem_nhds (sub d)
    have d (z) (u : z ∈ segment ℝ v y) : ∃ s, s ≠ 0 ∧ NearSign f z s :=
      local_sign fin c i cover J (N z u) (n z u)
    have L := left_mem_segment ℝ v y
    have R := right_mem_segment ℝ v y
    obtain ⟨s,ne,sg⟩ := d v L
    obtain ⟨t,_,tg⟩ := d y R
    have l := propagate (R := NearSign f) (convex_segment v y).isPreconnected
      (fun z m => (d z m).imp fun _ h => h.2)
      (fun z m _ _ => NearSign.unique c w (N z m)) (by
        rintro z m s ⟨E,u,a⟩
        exact eventually_nhdsWithin_of_eventually_nhds (by
          filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr u)] with y t
          exact ⟨E,t,a⟩)) L R sg tg
    obtain ⟨B₁,u₁,v₁⟩ := sg
    obtain ⟨B₂,u₂,v₂⟩ := tg
    rw [v₁ _ (mem_of_mem_nhds u₁) A (by
      filter_upwards [k.mem_nhds r] with z t; exact (g t).2),
      v₂ _ (mem_of_mem_nhds u₂) B (by
      filter_upwards [k'.mem_nhds q] with z t; exact (g' t).2)]
    exact ⟨ne,l.symm⟩
  exact ⟨_,(t u p A e).1,fun x a B b => (t x a B b).2⟩

end
end Tame.Orientation
end

/-! ## Intrexagon.OrientationSurface -/
section

/-! # Local PL extensions of a parametrized sphere respecting both sides -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
open scoped OnePoint
noncomputable section
variable {x y z v : R3} {U W D : Set R3} {A B : Piece} {L M : Test} {f g : R3 → R3} {r t s : ℝ}
variable {S : Set R3} {φ : R3 → ℝ} {h k : R3 → R3}

def side (x : R3) := Sides.dir (1-‖x‖)

theorem signed_side (x : R3) : Signed cube side x := by
  obtain ⟨φ,w,p,q⟩ := (Banks.model (0:R3)).sign
  have j := Banks.open_sign OnePoint.isOpenEmbedding_coe w x
  rw [Banks.rimAt,OnePoint.coe_injective.preimage_image] at j
  apply j.congr
  filter_upwards with y
  change φ ↑y = Sides.dir (1-‖y‖)
  rcases lt_trichotomy ‖y‖ 1 with m|m|m
  · rw [dir_pos (sub_pos.mpr m)]
    exact p _ ⟨y,by simpa,rfl⟩
  · rw [m,sub_self,dir_zero]
    exact ((w _).1 ⟨y,by simpa,rfl⟩).1
  rw [dir_neg (sub_neg.mpr m)]
  exact q _ (by rw [Banks.farAt,mem_compl_iff,OnePoint.coe_injective.mem_set_image]; simpa)

structure Extension (f : R3 → R3) (φ : R3 → ℝ) (h : R3 → R3) (D : Set R3) : Prop where
  cont : ContinuousOn h D
  inj : InjOn h D
  pl : Form D h
  trace : ∀ y ∈ D, y ∈ cube → h y = f y
  sides : ∀ y ∈ D, φ (h y) = side y

theorem Extension.mono (a : Extension f φ h D) (n : U ⊆ D) : Extension f φ h U :=
  ⟨a.cont.mono n,a.inj.mono n,a.pl.mono n,fun _ m => a.trace _ (n m),fun _ m => a.sides _ (n m)⟩

theorem extend (p : Param f S) (q : ∀ y, Signed S φ y) (m : x ∈ cube) :
    ∃ D ∈ 𝓝 x, ∃ h, Extension f φ h D := by
  obtain ⟨E,b,e,k,w⟩ := cube_round.level_at signed_side m
  obtain ⟨G,B,g,K,W⟩ := p.round.level_at q (p.sub m)
  let a (y : R3) := E.symm (0,(E y).2)
  have c : Continuous a := E.symm.continuous.comp (continuous_const.prodMk E.continuous.snd)
  have ax : a x = x := E.symm_apply_eq.mpr (by rw [e]; rfl)
  have am : ∀ᶠ y in 𝓝 x, a y ∈ cube := by
    have t := c.tendsto x
    rw [ax] at t
    filter_upwards [t.eventually k] with y r
    exact r.mpr (by simp [a])
  have C : Tendsto (fun y => f (a y)) (𝓝 x) (𝓝 (f x)) := by
    exact Tendsto.comp (p.cont x m) (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [ax] using c.tendsto x,am⟩)
  let l (y : R3) := ((E y).1,(G (f (a y))).2)
  let h := G.symm ∘ l
  have H : Tendsto h (𝓝 x) (𝓝 (f x)) := by
    have t : Tendsto l (𝓝 x) (𝓝 (G (f x))) := by
      have t := (E.continuous.fst.tendsto x).prodMk_nhds ((G.continuous.snd.tendsto _).comp C)
      rw [e,g] at t
      rw [g]
      exact t
    simpa only [Homeomorph.symm_apply_apply] using (G.symm.continuous.tendsto _).comp t
  have loc : ∀ᶠ y in 𝓝 x,
      a y ∈ cube ∧ (G (f (a y))).1 = 0 ∧ (y ∈ cube → h y = f y) ∧ φ (h y) = side y := by
    filter_upwards [am,C.eventually K,H.eventually W,k,w] with y i j r d v
    have z := j.mp (p.sub i)
    have u : G (h y) = l y := G.apply_symm_apply _
    refine ⟨i,z,?_,r.trans ?_⟩
    · intro n
      have t : a y = y := E.symm_apply_eq.mpr (Prod.ext (d.mp n).symm rfl)
      apply G.injective
      rw [u]
      unfold l
      rw [d.mp n,t]
      rw [t] at z
      exact Prod.ext z.symm rfl
    rw [u,v]
  obtain ⟨r,j,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp loc
  let D := closedBall x r
  have u : IsCompact D := isCompact_closedBall _ _
  have v : MapsTo a D cube := fun _ y => (t y).1
  have A : Form D a := by
    let z (y : R3) : R3 := (0,(E y).2)
    have d : Continuous z := continuous_const.prodMk E.continuous.snd
    have s : Form D E := b.1 _ u
    exact Form.comp (show Form (z '' D) E.symm from b.2 _ (u.image d))
      ((Writes.const D id _).prod s.snd) (mapsTo_image z _)
  have F := p.cont.comp c.continuousOn v
  have R : ContinuousOn l D := E.continuous.fst.continuousOn.prodMk
    (G.continuous.comp_continuousOn F).snd
  have J : Form D E := b.1 _ u
  have M : Form S G := B.1 _ p.round.compact
  have Z : Form D l := J.fst.prod (M.comp (p.pl.comp A v) (p.sub.comp v)).snd
  refine ⟨D,closedBall_mem_nhds _ j,h,⟨G.symm.continuous.comp_continuousOn R,?_,
    Form.comp (y := l) (show Form (l '' D) G.symm from B.2 _ (u.image_of_continuousOn R))
      Z (mapsTo_image _ _),fun _ n => (t n).2.2.1,fun _ n => (t n).2.2.2⟩⟩
  intro y n z o e
  obtain ⟨l₁,l₂⟩ := Prod.mk.inj (G.symm.injective e)
  have Y := p.inj (v n) (v o) (G.injective (Prod.ext
    ((t n).2.1.trans (t o).2.1.symm) l₂))
  exact E.injective (Prod.ext l₁ (Prod.mk.inj (E.symm.injective Y)).2)

end
end Tame.Orientation
end

/-! ## Intrexagon.OrientationGlue -/
section

/-! # The orientation is independent of the local extension -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
open scoped OnePoint
noncomputable section
variable {x y z v : R3} {U V D : Set R3} {A : Piece} {f g : R3 → R3} {r t s : ℝ}
variable {S : Set R3} {φ ψ : R3 → ℝ} {h k : R3 → R3}

def Trace (f : R3 → R3) (φ : R3 → ℝ) (x : R3) (s : ℝ) : Prop :=
  ∃ D, IsOpen D ∧ x ∈ D ∧ ∃ h, Extension f φ h D ∧ HasSign h D s

theorem Trace.near (p : Trace f φ x s) : ∀ᶠ y in 𝓝 x, Trace f φ y s := by
  obtain ⟨D,o,m,w⟩ := p
  filter_upwards [o.mem_nhds m] with y l
  exact ⟨D,o,l,w⟩

theorem Trace.congr (p : Trace f φ x s) (m : x ∈ cube)
    (e : f =ᶠ[𝓝[cube] x] g) (w : φ =ᶠ[𝓝 (f x)] ψ) : Trace g ψ x s := by
  obtain ⟨D,o,i,h,a,b⟩ := p
  have c := a.cont.continuousAt (o.mem_nhds i)
  rw [← a.trace x i m] at w
  obtain ⟨U,q,t,r⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds i)
    (inter_mem (eventually_nhdsWithin_iff.mp e) (c.tendsto.eventually w)))
  have d := q.trans inter_subset_left
  refine ⟨U,t,r,h,⟨a.cont.mono d,a.inj.mono d,a.pl.mono d,?_,?_⟩,b.mono d⟩
  · exact fun _ y n => (a.trace _ (d y) n).trans ((q y).2.1 n)
  exact fun _ y => ((q y).2.2 : φ _ = ψ _).symm.trans (a.sides _ (d y))

theorem overlap (j : D ∈ 𝓝 x) (c : ContinuousOn h D) (p : Form D h)
    (a : HasSign h D s) (b : HasSign k D t) (e : h =ᶠ[𝓝 x] k) : s = t := by
  obtain ⟨y,⟨l,m⟩,A,r⟩ := regular c p e.eventually_nhds j
  exact (a _ m A r).symm.trans (b _ m A ((show h =ᶠ[𝓝 y] k from l).symm.trans r))

theorem mismatch (a : Extension f φ h D) (b : Extension f φ k D)
    (i : x ∈ D) (j : y ∈ D) (p : ‖x‖ ≤ 1) (q : 1 < ‖y‖) : h x ≠ k y := by
  intro e
  have t := a.sides x i
  rw [e,b.sides _ j,side,side,dir_neg (sub_neg.mpr q)] at t
  rcases p.eq_or_lt with l|l
  · rw [l,sub_self,dir_zero] at t
    norm_num at t
  rw [dir_pos (sub_pos.mpr l)] at t
  norm_num at t

theorem glue (a : Extension f φ h D) (b : Extension f φ k D)
    [∀ z : R3, Decidable (z ∈ closedBall (0:R3) 1)] :
    Extension f φ ((closedBall (0:R3) 1).piecewise h k) D := by
  have l (x) : x ∈ closedBall (0:R3) 1 ↔ ‖x‖ ≤ 1 := by simp
  constructor
  · apply ContinuousOn.piecewise _ (a.cont.mono inter_subset_left) (b.cont.mono inter_subset_left)
    rw [frontier_closedBall _ one_ne_zero]
    exact fun _ t => (a.trace _ t.1 t.2).trans (b.trace _ t.1 t.2).symm
  · intro x i y j e
    unfold Set.piecewise at e
    split_ifs at e with p q q
    · exact a.inj i j e
    · exact (mismatch a b i j ((l x).mp p) (lt_of_not_ge (mt (l y).mpr q)) e).elim
    · exact (mismatch a b j i ((l y).mp q) (lt_of_not_ge (mt (l x).mpr p)) e.symm).elim
    exact b.inj i j e
  · exact a.pl.either b.pl fun _ _ => by unfold Set.piecewise; split <;> simp
  · intro y i j
    unfold Set.piecewise
    split
    · exact a.trace _ i j
    exact b.trace _ i j
  intro y i
  unfold Set.piecewise
  split
  · exact a.sides _ i
  exact b.sides _ i

theorem Trace.unique (m : x ∈ cube) (p : Trace f φ x s) (q : Trace f φ x t) : s = t := by
  classical
  obtain ⟨U,o,i,h,a,l⟩ := p
  obtain ⟨V,z,j,k,b,r⟩ := q
  obtain ⟨δ,w,u⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds i) (z.mem_nhds j))
  have sub := u.trans inter_subset_left
  have sup := u.trans inter_subset_right
  let C := closedBall (0:R3) 1
  let g := C.piecewise h k
  have v : Extension f φ g (ball x δ) := glue (a.mono sub) (b.mono sup)
  obtain ⟨e,_,d⟩ := chart v.cont v.pl v.inj isOpen_ball (convex_ball _ _) (nonempty_ball.mpr w)
  have y := (signed_side x).1 m
  obtain ⟨b₁,f₁,m₁⟩ := (y.2.1.and_eventually (ball_mem_nhds x w)).exists
  obtain ⟨b₂,f₂,m₂⟩ := (y.2.2.and_eventually (ball_mem_nhds x w)).exists
  have p : ‖b₁‖ < 1 := sub_pos.mp (lt_of_not_ge fun h =>
    zero_lt_one.not_ge (f₁ ▸ (show side b₁ ≤ 0 from Sides.dir_nonpos.mpr h)))
  have q : 1 < ‖b₂‖ := sub_neg.mp (lt_of_not_ge fun h =>
    (neg_neg_of_pos zero_lt_one).not_ge (f₂ ▸ (show 0 ≤ side b₂ from Sides.dir_nonneg.mpr h)))
  have eq : e = s := by
    apply overlap (isOpen_ball.mem_nhds m₁) v.cont v.pl d (l.mono sub)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds p)] with y h'
    exact Set.piecewise_eq_of_mem C h k (by simpa [C] using (le_of_lt h'))
  rw [← eq]
  apply overlap (isOpen_ball.mem_nhds m₂) v.cont v.pl d (r.mono sup)
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds q)] with y h'
  exact Set.piecewise_eq_of_notMem C h k (by simpa [C] using (not_le_of_gt h'))

theorem orientation (p : Param f S) (q : ∀ y, Signed S φ y) :
    ∃ s, s ≠ 0 ∧ ∀ x ∈ cube, Trace f φ x s := by
  have d (x) (m : x ∈ cube) : ∃ s, s ≠ 0 ∧ Trace f φ x s := by
    obtain ⟨D,r,h,a⟩ := extend p q m
    obtain ⟨δ,w,k⟩ := Metric.mem_nhds_iff.mp r
    have b := a.mono k
    obtain ⟨s,t,e⟩ := chart b.cont b.pl b.inj isOpen_ball (convex_ball _ _) (nonempty_ball.mpr w)
    exact ⟨s,t,_,isOpen_ball,mem_ball_self w,h,b,e⟩
  have u := top_mem (inner_slab zero_inner)
  obtain ⟨s,t,j⟩ := d _ u
  refine ⟨s,t,fun x m => ?_⟩
  obtain ⟨r,_,l⟩ := d _ m
  rw [propagate (R := Trace f φ) cube_connected (fun y n => (d y n).imp fun _ z => z.2)
    (fun _ n _ _ => Trace.unique n) (fun _ _ _ v => v.near.filter_mono nhdsWithin_le_nhds)
    u m j l]
  exact l

end
end Tame.Orientation
end

/-! ## Intrexagon.OrientationFlip -/
section

/-! # Precomposing a parametrization with a reflection reverses orientation -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
open scoped OnePoint
noncomputable section
variable {x y z v : R3} {D : Set R3} {A : Piece} {f g : R3 → R3} {r t s : ℝ}
variable {φ : R3 → ℝ} {h : R3 → R3}

def flip3 : R3 →ₗ[ℝ] R3 :=
  let i : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  i.prodMap (i.prodMap ((-1 : ℝ) • i))

theorem flip_apply (x : R3) : flip3 x = (x.1,x.2.1,-x.2.2) := by
  change (x.1,x.2.1,(-1:ℝ) * x.2.2) = _
  simp

@[simp] theorem twice (x) : flip3 (flip3 x) = x := by simp [flip_apply]
@[simp] theorem flip_norm (x) : ‖flip3 x‖ = ‖x‖ := by simp [flip_apply,Prod.norm_def]
theorem flip_cont : Continuous flip3 := flip3.continuous_of_finiteDimensional

theorem flip_sign (A : Piece) : detSign (A.comp flip3.toAffineMap) = -detSign A := by
  have t : flip3.det = -1 := by
    unfold flip3
    dsimp only
    rw [LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_smul]
    simp
  change Sides.dir (A.linear.comp flip3).det = _
  rw [LinearMap.det_comp,t,mul_neg_one,dir_flip]
  rfl

theorem Trace.flip (p : Trace f φ (flip3 x) s) : Trace (f ∘ flip3) φ x (-s) := by
  obtain ⟨D,o,m,h,a,b⟩ := p
  have v : MapsTo flip3 (flip3 ⁻¹' D) D := fun _ n => n
  refine ⟨_,o.preimage flip_cont,m,h ∘ flip3,⟨a.cont.comp flip_cont.continuousOn v,
    a.inj.comp (show Injective flip3 from LeftInverse.injective (g := flip3) twice).injOn v,
    Form.comp (y := flip3) a.pl (Writes.affine _ id flip3.toAffineMap) v,?_,?_⟩,?_⟩
  · intro y m j
    exact a.trace _ m (by rwa [cube_iff,flip_norm,← cube_iff])
  · intro y m
    change φ (h (flip3 y)) = side y
    rw [a.sides _ m,side,side,flip_norm]
  intro y i A j
  have K : h =ᶠ[𝓝 (flip3 y)] ⇑(A.comp flip3.toAffineMap) := by
    have t := flip_cont.tendsto (flip3 y)
    rw [twice] at t
    filter_upwards [t.eventually j] with z l
    change h (flip3 (flip3 z)) = A (flip3 z) at l
    rwa [twice] at l
  have r := b _ i _ K
  rwa [flip_sign,neg_eq_iff_eq_neg] at r

end
end Tame.Orientation
end

/-! ## Intrexagon.SquareAct -/
section

/-! # Supported changes of square coordinates -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z : Plane} {a b c k l : ℝ} {F G : Plane ≃ₜ Plane}

structure Act (F : Plane ≃ₜ Plane) : Prop where
  pl : Form univ F
  off : EqOn F id innerᶜ

theorem Act.comp (h : Act G) (q : Act F) : Act (F.trans G) :=
  ⟨h.pl.comp q.pl (mapsTo_univ _ _),fun _ u => (congrArg G (q.off u)).trans (h.off u)⟩

theorem Act.symm (h : Act F) : Act F.symm := by
  have i := Poly.inverse h.pl F.continuous.continuousOn F.injective.injOn (by simp)
  have k := inverse_map (k := F.symm) i (fun _ _ => F.symm_apply_apply _)
  rw [image_univ,F.surjective.range_eq] at k
  exact ⟨k,fun z n => F.symm_apply_eq.mpr (h.off n).symm⟩

theorem Act.preserve (h : Act F) (m : x ∈ Poly.inner) : F x ∈ Poly.inner := by
  by_contra n
  have e : F x = x := F.injective (h.off n)
  exact n (e.symm ▸ m)

theorem Act.rim (h : Act F) : EqOn F id Poly.edge :=
  fun _ q => h.off (fun m => (inner_iff.mp m).ne (edge_iff.mp q))

theorem Act.slab (h : Act F) : MapsTo F WeakSakuma.slab WeakSakuma.slab := by
  intro x q
  rcases slab_cases q with e|e
  · exact inner_slab (h.preserve e)
  rw [h.rim e]; exact q

theorem Act.fit (h : Act F) : Fit F WeakSakuma.slab WeakSakuma.slab :=
  ⟨F.continuous.continuousOn,h.slab,F.injective.injOn,
    fun x m => ⟨_,h.symm.slab m,F.apply_symm_apply x⟩⟩

abbrev turn := Homeomorph.prodComm ℝ ℝ
theorem turn_pl : Form univ turn := (Writes.ident _ _).snd.prod (Writes.ident _ _).fst

theorem Act.other (h : Act F) : Act ((turn.trans F).trans turn) := by
  refine ⟨turn_pl.comp (h.pl.comp turn_pl (mapsTo_univ _ _)) (mapsTo_univ _ _),?_⟩
  intro z n
  have i : turn z ∉ Poly.inner := by
    change z.swap ∉ Poly.inner
    simpa only [mem_compl_iff,inner_iff,Prod.norm_def,Prod.fst_swap,Prod.snd_swap,max_comm] using n
  change turn (F (turn z)) = z
  rw [h.off i]
  rfl

def room (k l : ℝ) (x : Plane) :=
  max 0 (min (k*(1-|x.1|)) (l*(1-|x.2|)))

theorem room_nn (k l : ℝ) (x : Plane) : 0 ≤ room k l x := le_max_left _ _
theorem room_cont (k l : ℝ) : Continuous (room k l) := by unfold room; fun_prop
theorem room_form (k l : ℝ) : Form univ (room k l) :=
  (Writes.const _ _ _).mx ((((Writes.const _ _ _).sub (Writes.ident _ _).fst.abs).mul k).mn
    (((Writes.const _ _ _).sub (Writes.ident _ _).snd.abs).mul l))

theorem room_out (h : 0 ≤ k) (u : 0 ≤ l) (n : x ∉ Poly.inner) : room k l x = 0 := by
  rw [inner_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,not_lt,le_max_iff] at n
  refine max_eq_left (le_trans ?_ le_rfl)
  rcases n with t|t
  · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr t))
  exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos u (sub_nonpos.mpr t))

theorem room_lip (h : 0 ≤ k) (m : k < 1) (e : x.2 = y.2) (t : x.1 < y.1) :
    |room k l x - room k l y| < y.1 - x.1 := by
  have j := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y.1 x.1) h
  rw [abs_of_pos (sub_pos.mpr t)] at j
  have w := j.trans_lt (mul_lt_of_lt_one_left (sub_pos.mpr t) m)
  have b : |k*(1-|x.1|) - k*(1-|y.1|)| < y.1-x.1 := by
    rwa [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg h]
  unfold room
  rw [e, max_comm 0,max_comm 0]
  refine lt_of_le_of_lt (abs_max_sub_max_le_abs _ _ _) ?_
  exact (abs_min_sub_min_le_max _ _ _ _).trans_lt
    (max_lt b (by rw [sub_self,abs_zero]; exact sub_pos.mpr t))

end
end Tame.Square
end

/-! ## Intrexagon.SquareClip -/
section

/-! # Extending a positive affine change of one coordinate -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ} {F G : Plane ≃ₜ Plane} {f g : Plane → ℝ}

theorem clip (h : 0 ≤ k) (t : k < 1) (u : 0 ≤ l)
    (m : 0 < a) (b c : ℝ) :
    ∃ F : Plane ≃ₜ Plane, Act F ∧ ∀ z,
      |a*z.1+b*z.2+c-z.1| ≤ room k l z → F z = (a*z.1+b*z.2+c,z.2) := by
  let g := fun z : Plane => a*z.1+b*z.2+c-z.1
  let f := fun z : Plane => Flow.clipped (room k l z) (g z)
  have bd (z) : room k l z ∈ Icc 0 k := ⟨room_nn _ _ _,max_le h ((min_le_left _ _).trans
    (mul_le_of_le_one_right h (sub_le_self _ (abs_nonneg _))))⟩
  have cF : Continuous (fun z : Plane => a*z.1+b*z.2+c) := by fun_prop
  obtain ⟨F,_,w⟩ := Flow.clipped_product (room_cont _ _) bd
    (fun _ _ e r => room_lip h t e r) cF (fun x y e r => by
      rw [e]
      exact add_lt_add_left (add_lt_add_left (mul_lt_mul_of_pos_left r m) _) _)
  have ip := Writes.ident (univ : Set Plane) id
  have pg : Form univ g := ((((ip.fst.mul a).add (ip.snd.mul b)).add
    (Writes.const _ _ c)).sub ip.fst)
  have r := room_form k l
  have pf : Form univ f := r.neg.mx (r.mn pg)
  refine ⟨F,⟨((ip.fst.add pf).prod ip.snd).congr (fun _ _ => (w _).symm),?_⟩,?_⟩
  · intro z n
    rw [w,room_out h u n,Flow.clip_at_zero,add_zero,Prod.mk.eta,id_eq]
  intro z k0
  rw [w,Flow.clip_of_small k0]
  exact Prod.ext (add_sub_cancel _ _) rfl

theorem squeeze {r : ℝ} (p : 0 < r) (l : r ≤ 1) :
    ∃ F : Plane ≃ₜ Plane, Act F ∧ ∀ z : Plane, ‖z‖ ≤ 1/2 → F z = r • z := by
  obtain ⟨G,h,t⟩ := clip (sub_nonneg.mpr l) (sub_lt_self _ p) (sub_nonneg.mpr l) p 0 0
  have u (z : Plane) (m : ‖z‖ ≤ 1/2) : G z = (r*z.1,z.2) := by
    have e := (norm_fst_le z).trans m
    have v := (norm_snd_le z).trans m
    rw [Real.norm_eq_abs] at e v
    have a : r*z.1+0*z.2+0-z.1 = -(1-r)*z.1 := by
      rw [zero_mul,add_zero,add_zero,neg_sub,sub_mul,one_mul]
    have cap {t : ℝ} (w : |t| ≤ 1/2) : (1-r)*|z.1| ≤ (1-r)*(1-|t|) :=
      mul_le_mul_of_nonneg_left (e.trans (by
        simpa only [sub_half] using (sub_le_sub_left w 1))) (sub_nonneg.mpr l)
    have k : |r*z.1+0*z.2+0-z.1| ≤ room (1-r) (1-r) z := by
      rw [a,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr l)]
      exact (le_min (cap e) (cap v)).trans (le_max_right 0 _)
    simpa only [zero_mul,add_zero] using t z k
  refine ⟨_,h.other.comp h,fun z m => ?_⟩
  change turn (G (turn (G z))) = r • z
  rw [u z m]
  have a : ‖turn (r*z.1,z.2)‖ ≤ 1/2 := by
    rw [Prod.norm_def] at m
    change max ‖z.2‖ ‖r*z.1‖ ≤ 1/2
    rw [norm_mul,Real.norm_of_nonneg p.le]
    exact max_le (max_le_iff.mp m).2 ((mul_le_of_le_one_left (norm_nonneg _) l).trans (max_le_iff.mp m).1)
  rw [u _ a]
  rfl

end
end Tame.Square
end

/-! ## Intrexagon.SquareGerm -/
section

/-! # Realizing translations and elementary linear maps in a square -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ} {F G : Plane ≃ₜ Plane} {f g : Plane → ℝ}
variable {u v : Plane → Plane}

def Germ (p : Plane) (u : Plane → Plane) :=
  ∃ F : Plane ≃ₜ Plane, Act F ∧ F =ᶠ[𝓝 p] u

theorem Germ.congr (h : Germ p u) (e : ∀ z, u z = v z) : Germ p v :=
  funext e ▸ h

theorem Germ.comp (h : Germ (u p) v) (i : Germ p u) : Germ p (v ∘ u) := by
  obtain ⟨F,b,k⟩ := i
  obtain ⟨G,d,l⟩ := h
  have e : Tendsto F (𝓝 p) (𝓝 (u p)) := k.eq_of_nhds ▸ F.continuous.tendsto p
  refine ⟨_,d.comp b,?_⟩
  filter_upwards [k,e.eventually l] with z t h
  exact h.trans (congrArg v t)

theorem Germ.zero (h : Germ 0 v) (i : Germ 0 u) (e : u 0 = 0) : Germ 0 (v ∘ u) :=
  Germ.comp (e.symm ▸ h) i

theorem Germ.other (h : Germ p u) : Germ (turn p) (turn ∘ u ∘ turn) := by
  obtain ⟨F,b,t⟩ := h
  refine ⟨_,b.other,?_⟩
  have k : Tendsto turn (𝓝 (turn p)) (𝓝 p) := turn.continuous.tendsto _
  filter_upwards [k.eventually t] with y e
  exact congrArg turn e

theorem elementary (h : 0 < a) (b c : ℝ) (i : p.1 = 0) (j : |p.2| < 1)
    (t : |b*p.2+c| < 1) :
    Germ p (fun z => (a*z.1+b*z.2+c,z.2)) := by
  obtain ⟨k,g,l⟩ := exists_between t
  have m := (abs_nonneg _).trans_lt g
  let w := k/(1-|p.2|)
  have u : 0 < w := div_pos m (sub_pos.mpr j)
  obtain ⟨F,q,e⟩ := clip m.le l u.le h b c
  have r : room k w p = k := by
    unfold w
    rw [room,div_mul_cancel₀ _ (sub_pos.mpr j).ne',i,abs_zero,sub_zero,mul_one,min_self,max_eq_right m.le]
  have f : Continuous (fun z : Plane => |a*z.1+b*z.2+c-z.1|) := by fun_prop
  have b0 := (isOpen_lt f (room_cont k w)).mem_nhds
    (show p ∈ {z : Plane | |a*z.1+b*z.2+c-z.1| < room k w z} by
      simp only [mem_ofPred_eq,i,mul_zero,zero_add,sub_zero,r]; exact g)
  exact ⟨F,q,(eventually_mem_set.mpr b0).mono fun z p => e z (le_of_lt p)⟩

theorem move (m : p ∈ Poly.inner) : Germ 0 (fun x => p+x) := by
  rw [inner_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at m
  have h : Germ 0 (fun z : Plane => (p.1+z.1,z.2)) := by
    exact (elementary (p := 0) one_pos 0 p.1 rfl (by simp) (by simpa using m.1)).congr
      fun z => Prod.ext (by dsimp; ring) rfl
  have i : Germ (0,p.1) (fun z : Plane => (p.2+z.1,z.2)) := by
    exact (elementary (p := (0,p.1)) one_pos 0 p.2 rfl m.1 (by simpa using m.2)).congr
      fun z => Prod.ext (by dsimp; ring) rfl
  have t : Germ (p.1+(0:Plane).1,(0:Plane).2) (turn ∘ (fun z : Plane => (p.2+z.1,z.2)) ∘ turn) := by
    rw [Prod.fst_zero,add_zero]
    exact i.other
  exact (t.comp (u := fun z : Plane => (p.1+z.1,z.2)) h).congr fun _ => rfl

def shear (b : ℝ) (z : Plane) : Plane := (z.1+b*z.2,z.2)
def raise (b : ℝ) (z : Plane) : Plane := (z.1,z.2+b*z.1)

theorem shear_ok (b : ℝ) : Germ 0 (shear b) :=
  (elementary (p := 0) one_pos b 0 rfl (by simp) (by simp)).congr
    fun z => Prod.ext (by simp [shear]) rfl
theorem raise_ok (b : ℝ) : Germ 0 (raise b) := (shear_ok b).other
theorem scale_ok (h : 0 < a) : Germ 0 (fun z : Plane => (z.1,a*z.2)) := by
  have k : Germ 0 (fun z : Plane => (a*z.1,z.2)) :=
    (elementary (p := 0) h 0 0 rfl (by simp) (by simp)).congr
      fun z => Prod.ext (by simp) rfl
  exact k.other

end
end Tame.Square
end

/-! ## Intrexagon.SquareLinear -/
section

/-! # Local affine changes with at most one coordinate reversal -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k : ℝ} {g : Plane → ℝ}

def mirror (s : ℝ) (z : Plane) : Plane := (z.1,s*z.2)

theorem mirror_eq {s} (h : |s| = 1) (z : Plane) : mirror s (mirror s z) = z := by
  rcases (abs_eq one_pos.le).mp h with rfl|rfl <;> simp [mirror]

@[simp] theorem mirror_zero (s : ℝ) : mirror s 0 = 0 := by simp [mirror]

theorem mirror_norm {s} (h : |s| = 1) (z : Plane) : ‖mirror s z‖ = ‖z‖ := by
  simp [mirror,Prod.norm_def,Real.norm_eq_abs,h]

theorem mirror_smul (s t : ℝ) (z : Plane) : mirror s (t • z) = t • mirror s z :=
  Prod.ext rfl (by simp [mirror,mul_left_comm])

theorem mirror_cont (s : ℝ) : Continuous (mirror s) := by unfold mirror; fun_prop
theorem decomposition (L : Plane →ₗ[ℝ] Plane) (z : Plane) :
    L z = z.1 • L (1,0) + z.2 • L (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  simp

theorem pivot (z : Plane) (n : z ≠ 0) :
    ∃ c d, (shear d (raise c z)).1 = 1 := by
  have v : ∃ c, z.2+c*z.1 ≠ 0 := by
    by_cases a : z.2 = 0
    · refine ⟨1,?_⟩
      simp only [a,one_mul,zero_add]
      exact fun t => n (Prod.ext t a)
    exact ⟨0,by simpa using a⟩
  obtain ⟨c,h⟩ := v
  exact ⟨c,(1-z.1)/(z.2+c*z.1),by simp only [shear,raise,div_mul_cancel₀ _ h]; ring⟩

theorem triangular (B : Plane → Plane) (i : Injective B)
    (h : ∀ z : Plane, B z = z.1 • B (1,0) + z.2 • B (0,1)) (p : (B (1,0)).1 = 1) :
    ∃ s, |s| = 1 ∧ Germ 0 (fun z => B (mirror s z)) := by
  let c := (B (1,0)).2
  let b := (B (0,1)).1
  let d := (B (0,1)).2
  have v (z : Plane) : B z = (z.1+b*z.2,c*z.1+d*z.2) := by
    refine (h z).trans (Prod.ext ?_ ?_) <;> simp [c,b,d,p,mul_comm]
  have n : d-c*b ≠ 0 := by
    intro t
    have u : B (-b,1) = B 0 := by rw [v,v 0]; simp; linarith
    exact one_ne_zero (congrArg Prod.snd (i u))
  obtain ⟨s,r,k⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 < (d-c*b)*s := by
    rcases lt_or_gt_of_ne n with j|j
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,abs_one,by linarith⟩
  have m := (scale_ok k).zero (shear_ok (b*s)) (by simp [shear])
  refine ⟨s,r,((raise_ok c).zero m (by simp [shear])).congr fun z => ?_⟩
  rw [v]
  apply Prod.ext <;> simp only [comp_apply,raise,shear,mirror] <;> ring

theorem linear (L : Plane →ₗ[ℝ] Plane) (i : Injective L) :
    ∃ s, |s| = 1 ∧ Germ 0 (fun z => L (mirror s z)) := by
  obtain ⟨c,d,p⟩ := pivot (L (1,0)) (by
    rw [← L.map_zero]
    exact i.ne (by simp))
  let B := fun z => shear d (raise c (L z))
  have r (z) : raise (-c) (shear (-d) (B z)) = L z := by
    apply Prod.ext <;> simp only [B,shear,raise] <;> ring
  have u : Injective B :=
    fun x y h => i ((r x).symm.trans ((congrArg (raise (-c) ∘ shear (-d)) h).trans (r y)))
  have v (z : Plane) : B z = z.1 • B (1,0) + z.2 • B (0,1) := by
    unfold B
    rw [decomposition L z]
    apply Prod.ext <;> simp [raise,shear] <;> ring
  obtain ⟨s,h,m⟩ := triangular B u v p
  have b0 : B (mirror s 0) = 0 := by simp [B,raise,shear]
  have g := (raise_ok (-c)).zero (shear_ok (-d)) (by simp [shear])
  exact ⟨s,h,(g.zero m b0).congr fun z => r _⟩

theorem affine (L : Plane →ₗ[ℝ] Plane) (i : Injective L) (m : p ∈ Poly.inner) :
    ∃ s, |s| = 1 ∧ Germ 0 (fun z => p + L (mirror s z)) := by
  obtain ⟨s,h,g⟩ := linear L i
  have t : L (mirror s 0) = 0 := by simp
  exact ⟨s,h,Germ.comp (u := fun z => L (mirror s z)) (v := fun x => p+x)
    (by rw [t]; exact move m) g⟩

end
end Tame.Square
end

/-! ## Intrexagon.SquareBand -/
section

/-! # PL coordinates at all levels of the square annulus -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z : Plane} {a b r k : ℝ} {g : Plane → ℝ}

theorem radial_dir (h : ‖x‖ ≤ 1) : radial ‖x‖ (annDir x) = x :=
  Turnover.pairClip_back zero_lt_two (sub_nonneg.mpr h) x

theorem radial_one (m : y ∈ Poly.edge) : radial 1 y = y := by
  have h := edge_iff.mp m
  exact (show radial 1 y = radial ‖y‖ (annDir y) by rw [annDir_one h,h]).trans (radial_dir h.le)

theorem radial_cont {α : Type*} [TopologicalSpace α] {u : α → ℝ} {v : α → Plane}
    (a : Continuous u) (b : Continuous v) : Continuous (fun z => radial (u z) (v z)) := by
  unfold radial Turnover.pairClip Turnover.clip
  fun_prop

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type*} {S : Set ι} {u : ι → ℝ} {v : ι → Plane} {w : ι → Y}

theorem radial_form (a : Writes S w u) (b : Writes S w v) :
    Writes S w (fun z => radial (u z) (v z)) :=
  ((Writes.const S w (1:ℝ)).sub a).pairClip _ b

theorem dir_form (b : Writes S w v) : Writes S w (fun z => annDir (v z)) :=
  ((Writes.const _ _ (1:ℝ)).sub b.norm2).pairClip _ b

end
end Tame.Square
end

/-! ## Intrexagon.SquareCuff -/
section

/-! # Enlarging a polygonal disk slightly within its ambient sphere -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ}
open Tame.Cut
variable {S U : Set R3} {d e v : Plane → R3}

def half (x : Plane) := (1/2:ℝ) • x
theorem half_norm (x : Plane) : ‖half x‖ = ‖x‖/2 := by
  rw [half,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem half_in (m : x ∈ slab) : half x ∈ Hole.core := by
  change ‖half x‖ ≤ 1/2
  rw [half_norm]
  exact div_le_div_of_nonneg_right m (by norm_num)

theorem core_in : Hole.core ⊆ Poly.inner := fun _ m => inner_iff.mpr
  (lt_of_le_of_lt m (by norm_num : (1:ℝ)/2 < 1))

theorem half_in' (m : x ∈ slab) : half x ∈ slab := inner_slab (core_in (half_in m))

theorem double_half (x : Plane) : (2:ℝ) • half x = x := by
  rw [half,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]

def level (r : ℝ) (x : Plane) := 1 - r*(2*‖x‖-1)
def roll (r : ℝ) (x : Plane) := radial (level r x) (annDir x)
def enlarge (r : ℝ) (d e : Plane → R3) (x : Plane) :=
  if ‖x‖ ≤ 1/2 then d ((2:ℝ) • x) else e (roll r x)

theorem roll_cont (r) : Continuous (roll r) :=
  radial_cont (by unfold level; fun_prop) annDir_cont

theorem roll_form (r) : Form univ (roll r) := by
  have m := Writes.ident (univ : Set Plane) id
  exact radial_form ((Writes.const univ id (1:ℝ)).sub
    (((m.norm2.mul 2).sub (Writes.const univ id (1:ℝ))).mul r)) (dir_form m)

theorem roll_spec (i : 0 < r) (j : r ≤ 1/2) (m : x ∈ Hole.band) :
    ‖roll r x‖ = level r x ∧ annDir (roll r x) = annDir x := by
  apply radial_spec _ _ (Hole.dir_edge m)
  · unfold level
    nlinarith [m.1,m.2]
  unfold level
  nlinarith [m.1]

theorem roll_slab (i : 0 < r) (j : r ≤ 1/2) : MapsTo (roll r) Hole.band slab := by
  intro z m
  change ‖roll r z‖ ≤ 1
  rw [(roll_spec i j m).1,level]
  nlinarith [m.1]

theorem roll_strip (i : 0 < r) (j : r ≤ 1/2) (m : x ∈ slab) (n : 1/2 < ‖x‖) :
    roll r x ∈ strip (1-2*r) := by
  unfold strip
  rw [mem_ofPred_eq,(roll_spec i j ⟨n.le,m⟩).1,level]
  have t : ‖x‖ ≤ 1 := m
  constructor <;> nlinarith

theorem roll_inj (i : 0 < r) (j : r ≤ 1/2) : InjOn (roll r) Hole.band := by
  intro x h y k e
  obtain ⟨b,c⟩ := roll_spec i j h
  obtain ⟨l,m⟩ := roll_spec i j k
  rw [e,l] at b
  rw [e,m] at c
  unfold level at b
  apply annDir_inj _ c.symm
  linarith [mul_left_cancel₀ i.ne' (sub_right_inj.mp b)]

theorem enlarge_first (r) (d e) : EqOn (enlarge r d e) (fun x => d ((2:ℝ) • x)) Hole.core :=
  fun _ h => ite_eq_left h

theorem enlarge_rest (q : Pair d e) (r : ℝ) : EqOn (enlarge r d e) (e ∘ roll r) Hole.band := by
  intro z m
  rcases m.1.eq_or_lt with t|t
  · rw [enlarge_first _ _ _ t.ge,comp_apply,roll,
      show level r z = 1 by rw [level,← t]; ring,radial_one (Hole.dir_edge m),annDir_half t.symm]
    exact q.eq ((annDir_half t.symm) ▸ Hole.dir_edge m)
  exact ite_eq_right t.not_ge

theorem enlarge_disk (q : Pair d e) (i : 0 < r) (j : r ≤ 1/2) : Disk (enlarge r d e) := by
  have h : MapsTo (fun z : Plane => (2:ℝ) • z) Hole.core slab := fun _ m => Hole.core_double m
  have k := roll_slab i j
  refine ⟨?_,?_,?_⟩
  · rw [Hole.core_cover]
    exact ContinuousOn.union_of_isClosed
      ((q.a.cont.comp (continuous_const_smul _).continuousOn h).congr (enlarge_first _ _ _))
      ((q.b.cont.comp (roll_cont r).continuousOn k).congr (enlarge_rest q r))
      (isClosed_le continuous_norm continuous_const)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  · have ne {x y} (m : x ∈ Hole.core) (v : y ∈ slab) (p : 1/2 < ‖y‖) :
        enlarge r d e x ≠ enlarge r d e y := by
      rw [enlarge_first _ _ _ m,enlarge_rest q r ⟨p.le,v⟩,comp_apply]
      exact fun t => disjoint_left.mp q.symm.miss
        ⟨_,strip_inside _ (roll_strip i j v p),t.symm⟩ (mem_image_of_mem _ (h m))
    intro x m y n z
    rcases le_or_gt ‖x‖ (1/2) with a|a <;> rcases le_or_gt ‖y‖ (1/2) with b|b
    · rw [enlarge_first _ _ _ a,enlarge_first _ _ _ b] at z
      exact (smul_right_inj (by norm_num : (2:ℝ) ≠ 0)).mp (q.a.inj (h a) (h b) z)
    · exact (ne a n b z).elim
    · exact (ne b m a z.symm).elim
    rw [enlarge_rest q r ⟨a.le,m⟩,enlarge_rest q r ⟨b.le,n⟩] at z
    exact roll_inj i j ⟨a.le,m⟩ ⟨b.le,n⟩ (q.b.inj (k ⟨a.le,m⟩) (k ⟨b.le,n⟩) z)
  rw [Hole.core_cover]
  exact (q.a.pl.comp ((Writes.ident _ id).smul (2:ℝ)) h).congr (enlarge_first _ _ _).symm |>.join
    ((q.b.pl.comp ((roll_form r).mono (subset_univ _)) k).congr (enlarge_rest q r).symm)

theorem widen (q : Divide S d e) (c : IsClosed U) (s : U ⊆ face e) :
    ∃ v, Disk v ∧ panel v ⊆ S ∧ Disjoint (panel v) U ∧ ∀ x ∈ slab, v (half x) = d x := by
  obtain ⟨t,⟨a,b⟩,_,j⟩ := compact_core q.b c s
  let r := (1-t)/2
  have i : 0 < r := half_pos (sub_pos.mpr b)
  have l : r ≤ 1/2 := div_le_div_of_nonneg_right (sub_le_self _ a) (by norm_num)
  have h : panel (enlarge r d e) ⊆ panel d ∪ e '' strip t := by
    rintro _ ⟨x,m,rfl⟩
    rcases le_or_gt ‖x‖ (1/2) with n|n
    · rw [enlarge_first _ _ _ n]
      exact Or.inl (mem_image_of_mem _ (Hole.core_double n))
    rw [enlarge_rest q.toPair r ⟨n.le,m⟩]
    exact Or.inr ⟨_,(show 1-2*r = t by unfold r; ring) ▸ roll_strip i l m n,rfl⟩
  refine ⟨_,enlarge_disk q.toPair i l,h.trans (union_subset q.left
    ((image_mono (strip_slab _)).trans q.right)),
    (disjoint_union_left.mpr ⟨q.symm.miss.symm.mono_right s,j⟩).mono_left h,?_⟩
  intro x m
  rw [enlarge_first _ _ _ (half_in m)]
  exact congrArg d (double_half x)

end
end Tame.Square
end

/-! ## Intrexagon.SquareMatch -/
section

/-! # A simultaneous match of two overlapping planar neighborhoods -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ} {F : Plane ≃ₜ Plane} {f g : Plane → ℝ}
open Tame.Cut
variable {S : Set R3} {d e u : Plane → R3}

theorem Act.disk (h : Act F) (p : Disk d) : Disk (d ∘ F) :=
  ⟨p.cont.comp F.continuous.continuousOn h.slab,p.inj.comp F.injective.injOn h.slab,
    p.pl.comp (h.pl.mono (subset_univ _)) h.slab⟩

theorem Act.side (h : Act F) (q : Divide S d e) : Divide S d (e ∘ F) := by
  refine ⟨⟨q.a,h.disk q.b,fun x m => (q.eq m).trans (congrArg e (h.rim m).symm),
    q.dis.mono_right ?_⟩,?_⟩
  · rw [image_comp]
    exact image_mono (show F '' Poly.inner ⊆ Poly.inner from image_subset_iff.mpr fun _ m => h.preserve m)
  rw [panel, panel,image_comp,h.fit.image]
  exact q.union

theorem Act.surface (h : Act F) (q : Divide S d e) :
    ∃ g, Fit g S S ∧ Form S g ∧ EqOn g id (panel d) ∧ ∀ x ∈ WeakSakuma.slab, g (e x) = e (F x) := by
  have r := h.side q
  obtain ⟨g,a,b⟩ := q.toPair.map_on r.toPair
  obtain ⟨c,p,i,m⟩ := q.toPair.transport r.toPair a b
  rw [← r.union] at m
  rw [← q.union] at c p i m
  exact ⟨g,⟨c,by simpa only [m] using i.bijOn_image⟩,p,
    by rintro _ ⟨x,k,rfl⟩; exact a x k,b⟩

theorem common_branch (p : Round S) (i : Disk d) (j : Disk e)
    (m : panel d ⊆ S) (n : panel e ⊆ S) (t : (face d ∩ face e).Nonempty) :
    ∃ x ∈ Poly.inner, ∃ y ∈ Poly.inner, ∃ L : Plane →ₗ[ℝ] Plane,
      Injective L ∧ ∀ᶠ z in 𝓝 (0:Plane), d (x+z) = e (y+L z) := by
  obtain ⟨_,⟨u,b,rfl⟩,w⟩ := t
  have l := p.surface.disk j n _ w
  have r : Tendsto d (𝓝 u) (𝓝[S] (d u)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (i.cont.continuousAt (slab_nhds b)) ((eventually_mem_set.mpr (slab_nhds b)).mono
        (fun x h => m (mem_image_of_mem d h)))
  obtain ⟨B,q,o,a⟩ := _root_.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds b)
    (show d ⁻¹' face e ∈ 𝓝 u from r l))
  have s : B ⊆ slab := fun _ t => inner_slab (q t).1
  have k : MapsTo d B (panel e) := fun _ h => face_sub _ (q h).2
  let g := invFunOn e slab
  have f := (fit_disk j).inverse slab_compact
  have z : Form B (g ∘ d) := (form_inverse j).comp (i.pl.mono s) k
  obtain ⟨A,D,H,O,⟨x,mx⟩,eq⟩ := z.branch (f.cont.comp (i.cont.mono s) k) o ⟨_,a⟩ Subset.rfl
  have ni : Injective A := affine_inj (D := D)
    (((f.inj.comp (i.inj.mono s) k).mono H).congr eq) (O.mem_nhds mx)
  obtain ⟨y,r0,c⟩ := (q (H mx)).2
  have ey : A x = y := by
    rw [← eq mx,comp_apply,← c]
    exact (fit_disk j).left (inner_slab r0)
  refine ⟨x,(q (H mx)).1,y,r0,A.linear,A.linear_injective_iff.mpr ni,?_⟩
  have t0 : Tendsto (fun z => x+z) (𝓝 0) (𝓝 x) := by
    have ct : Continuous (fun z => x+z) := continuous_const.add continuous_id
    simpa only [add_zero] using ct.tendsto 0
  filter_upwards [t0.eventually (O.eventually_mem mx)] with z h
  have ea : A (x+z) = y + A.linear z := by
    rw [← ey]
    have ae (u) : A u = A.linear u + A 0 := congrFun A.decomp u
    rw [ae (x+z),ae x,map_add]
    abel
  rw [← ea,← eq h]
  exact ((fit_disk j).right (k (H h))).symm

end
end Tame.Square
end

/-! ## Intrexagon.SquareNest -/
section

/-! # Normal form for a disk strictly inside a second disk -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ} {F G : Plane ≃ₜ Plane} {f g : Plane → ℝ}
open Tame.Cut
variable {S : Set R3} {d e u v : Plane → R3}

theorem agree_small (h : Round S) (i : Disk d) (j : Disk e)
    (m : panel d ⊆ S) (n : panel e ⊆ S) (t : (face d ∩ face e).Nonempty) :
    ∃ (s : ℝ) (F G : Plane ≃ₜ Plane), |s| = 1 ∧ Act F ∧ Act G ∧
      ∀ z ∈ slab, d (F (half z)) = e (G (half (mirror s z))) := by
  obtain ⟨x,b,y,a,L,u,k⟩ := common_branch h i j m n t
  obtain ⟨F,q,l⟩ := move b
  obtain ⟨s,w,G,q',l'⟩ := affine L u a
  have h0 : Tendsto (mirror s) (𝓝 0) (𝓝 0) := by
    simpa only [mirror_zero] using (mirror_cont s).tendsto 0
  have f : ∀ᶠ z in 𝓝 0, d (F z) = e (G (mirror s z)) := by
    filter_upwards [l,k,h0.eventually l'] with z i j u
    rw [i,u,mirror_eq w]
    exact j
  obtain ⟨r,t,b⟩ := Metric.eventually_nhds_iff.mp f
  obtain ⟨δ,p,g⟩ := exists_between (lt_min t one_pos)
  obtain ⟨M,v,n⟩ := squeeze p (lt_min_iff.mp g).2.le
  refine ⟨s,_,_,w,q.comp v,q'.comp v,fun z r0 => ?_⟩
  have t0 : mirror s z ∈ slab := (mirror_norm w z).trans_le r0
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,n _ (half_in r0),n _ (half_in t0)]
  unfold half
  rw [← mirror_smul,← mirror_smul]
  apply b
  rw [dist_zero_right,norm_smul_of_nonneg p.le]
  exact (mul_le_of_le_one_right p.le (half_in' r0)).trans_lt (lt_min_iff.mp g).1

theorem divide_image (p : Divide S d e) {A : R3 → R3} (h : Fit A S S) (l : Form S A)
    (m : EqOn A id (panel d)) : Divide S d (A ∘ e) := by
  have t : MapsTo e slab S := image_subset_iff.mp p.right
  refine ⟨⟨p.a,⟨h.cont.comp p.b.cont t,h.inj.comp p.b.inj t,l.comp p.b.pl t⟩,?_,?_⟩,?_⟩
  · intro z k
    rw [comp_apply,← p.eq k]
    exact (m (mem_image_of_mem _ (rim_subset_slab k))).symm
  · rw [image_comp]
    apply disjoint_left.mpr
    rintro x a ⟨y,b,c⟩
    have i := h.inj (p.right (face_sub _ b)) (p.left (face_sub _ a))
      (c.trans (m (face_sub _ a)).symm)
    exact disjoint_left.mp p.dis a (i ▸ b)
  rw [panel,panel,image_comp]
  have r := h.image
  conv_lhs at r => rw [p.union,image_union,m.image_eq,image_id]
  exact r.symm

theorem nest (p : Divide S d e) (i : Disk u) (n : panel u ⊆ face e) :
    ∃ (s : ℝ) (v : Plane → R3), |s| = 1 ∧ Divide S d v ∧
      ∀ z ∈ slab, v (half z) = u (mirror s z) := by
  have m := n.trans ((face_sub _).trans p.right)
  obtain ⟨a,b,c⟩ := p.round.other i m
  have q : Divide S u a := ⟨b,c⟩
  have small : panel d ⊆ face a :=
    fun _ h => q.symm.out (p.left h) (fun t => disjoint_left.mp p.symm.miss (n t) h)
  obtain ⟨B,t,k,g,z⟩ := widen q p.a.compact.isClosed small
  have hit : (face e ∩ face B).Nonempty :=
    ⟨_,n (mem_image_of_mem _ (inner_slab zero_inner)),_,core_in (half_in (inner_slab zero_inner)),
      z 0 (inner_slab zero_inner)⟩
  obtain ⟨s,F,G,w,l,r,h⟩ := agree_small p.round p.b t p.right k hit
  obtain ⟨B',b',c'⟩ := p.round.other t k
  have R : Divide S B B' := ⟨b',c'⟩
  obtain ⟨A,a0,a1,a2,a3⟩ := r.symm.surface R.symm
  have eq : EqOn A id (panel d) :=
    a2.mono (fun _ h => face_sub _ (R.symm.out (p.left h) (disjoint_right.mp g h)))
  refine ⟨s,_,w,divide_image (l.side p) a0 a1 eq,fun x m => ?_⟩
  have v : mirror s x ∈ slab := (mirror_norm w _).trans_le m
  rw [comp_apply,comp_apply,h x m,a3 _ (r.slab (half_in' v)),G.symm_apply_apply,z _ v]

end
end Tame.Square
end

/-! ## Intrexagon.SquareCylinder -/
section

/-! # Product coordinates on a sphere with two specified end disks -/
namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k : ℝ} {F : Plane ≃ₜ Plane} {f : Plane → ℝ}
open Tame.Cut
variable {S : Set R3} {d e v : Plane → R3}

def topFace (x : Plane) : R3 := (1,x)
def rest (x : Plane) : R3 := (1 - 2 * height x,annDir x)

theorem top_disk : Disk topFace :=
  ⟨(continuous_const.prodMk continuous_id).continuousOn,
    fun _ _ _ _ h => congrArg Prod.snd h,(Writes.const _ _ _).prod (Writes.ident _ _)⟩

theorem rest_disk : Disk rest := by
  have h : ContinuousOn height slab := by unfold height; fun_prop
  have c := Writes.const slab id (1:ℝ)
  have a := Writes.ident slab id
  have t : Form slab height := c.mn ((c.sub a.norm2).mul 2)
  refine ⟨(continuousOn_const.sub (continuousOn_const.mul h)).prodMk annDir_cont.continuousOn,?_,
    (c.sub (t.mul 2)).prod (dir_form a)⟩
  intro x _ y _ e
  have j : 1-2*height x = 1-2*height y := congrArg Prod.fst e
  exact height_unique (mul_left_cancel₀ two_ne_zero (sub_right_injective j)) (congrArg Prod.snd e)

theorem rest_half (m : x ∈ slab) : rest (half x) = (-1,x) := by
  have h : ‖half x‖ ≤ 1/2 := half_in m
  have b : height (half x) = 1 := height_one.mpr h
  rw [rest,b,ann_small h,double_half]
  norm_num

theorem cylinder : Divide cube topFace rest := by
  have p : Pair topFace rest := by
    refine ⟨top_disk,rest_disk,?_,?_⟩
    · intro x m
      simp [topFace,rest,height_zero m,annDir_one (edge_iff.mp m)]
    apply disjoint_left.mpr
    rintro _ ⟨x,a,rfl⟩ ⟨y,b,j⟩
    have t : 1-2*height y = 1 := congrArg Prod.fst j
    exact (sub_lt_self _ (mul_pos zero_lt_two (height_pos b))).ne t
  have r : panel topFace ∪ panel rest ⊆ cube := by
    refine union_subset (image_subset_iff.mpr (fun _ h => top_mem h)) ?_
    rintro _ ⟨x,h,rfl⟩
    rcases le_or_gt ‖x‖ (1/2) with m|m
    · have a := half_mem h (by norm_num : |(-1:ℝ)| = 1)
      have e : height x = 1 := height_one.mpr m
      rwa [show rest x = halfShell (-1) x by rw [rest,halfShell,e]; norm_num]
    rw [cube_iff,rest,Prod.norm_mk,annDir_norm m.le h,Real.norm_eq_abs,max_eq_right]
    exact abs_le.mpr ⟨le_sub_comm.mpr (by
      rw [sub_neg_eq_add,one_add_one_eq_two]
      exact mul_le_of_le_one_right zero_le_two (min_le_left _ _)),
      sub_le_self _ (mul_nonneg zero_le_two (height_nonneg h))⟩
  exact ⟨p,(p.round.eq cube_round r).symm⟩

theorem capped_param {W : Set R3} (p : Capped S W d e) :
    ∃ (s : ℝ) (F : R3 → R3), |s| = 1 ∧ Param F S ∧
      (∀ z ∈ slab, F (1,z) = d z) ∧ (∀ z ∈ slab, F (-1,z) = e (mirror s z)) := by
  obtain ⟨v,q,_⟩ := p.cut
  have n : panel e ⊆ face v :=
    fun _ m => q.symm.out (p.swap.sub m) (disjoint_right.mp p.sep m)
  obtain ⟨s,f,h,r,z⟩ := nest q p.right n
  obtain ⟨F,a,b⟩ := cylinder.toPair.map_on r.toPair
  obtain ⟨c,t,i,m⟩ := cylinder.toPair.transport r.toPair a b
  rw [← cylinder.union] at c t i m
  rw [← r.union] at m
  exact ⟨s,F,h,⟨c,i,t,m⟩,a,fun x k => by rw [← rest_half k,b _ (half_in' k),z _ k]⟩

end
end Tame.Square
end

/-! ## Intrexagon.OrientationEnds -/
section

/-! # Compatibility of both end disks
The same side choices near the two end disks force the same reflection. -/
namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
open scoped OnePoint
noncomputable section
variable {x y z v : R3} {U V : Set R3} {A B : Piece} {f g : R3 → R3} {r t s : ℝ}
variable {S : Set R3} {φ ψ : R3 → ℝ} {h k : R3 → R3}
open Cut Square
variable {Z : Set R3} {d e : Plane → R3}

theorem cap_germ (r : ℝ) (p : |r| = 1)
    (a : ∀ z ∈ slab, f (r,z) = g (r,z)) :
    f =ᶠ[𝓝[cube] ((r,0):R3)] g := by
  apply eventually_nhdsWithin_iff.mpr
  have s : (0:ℝ) < r * r := by
    rcases (abs_eq one_pos.le).mp p with h|h <;> rw [h] <;> norm_num
  have c : Continuous (fun z : R3 => r * z.1) := continuous_const.mul continuous_fst
  filter_upwards [(c.tendsto (r,0)).eventually (lt_mem_nhds s),
    (continuous_snd.tendsto ((r,0):R3)).eventually (isOpen_ball.mem_nhds zero_inner)] with y i j m
  have b := cube_iff.mp m
  rw [Prod.norm_def,Real.norm_eq_abs] at b
  have h := ((max_choice |y.1| ‖y.2‖).resolve_right
    (fun e => (inner_iff.mp j).ne (e.symm.trans b))).symm.trans b
  have t : r = y.1 := by
    rcases (abs_eq one_pos.le).mp p with u|u <;>
      rcases (abs_eq one_pos.le).mp h with v|v <;>
      change 0 < r * y.1 at i <;> rw [u,v] at i ⊢ <;> norm_num at *
  exact (show (r,y.2) = y from Prod.ext t rfl) ▸ a _ (inner_slab j)

theorem ends (p : Capped S U d e) (q : Capped Z V d e)
    (j : ∀ x, Signed S φ x) (k : ∀ x, Signed Z ψ x)
    (u : φ =ᶠ[𝓝 (d 0)] ψ) (v : φ =ᶠ[𝓝 (e 0)] ψ) :
    ∃ (s : ℝ) (f g : R3 → R3), |s| = 1 ∧ Param f S ∧ Param g Z ∧
      (∀ z ∈ slab, f (1,z) = d z ∧ g (1,z) = d z) ∧
      (∀ z ∈ slab, f (-1,z) = e (mirror s z) ∧ g (-1,z) = e (mirror s z)) := by
  obtain ⟨s,f,a,b,h,l⟩ := capped_param p
  obtain ⟨t,g,c,i,o,r⟩ := capped_param q
  obtain ⟨α,αn,A⟩ := orientation b j
  obtain ⟨β,_,B⟩ := orientation i k
  have m := inner_slab zero_inner
  have n := top_mem m
  have top : f =ᶠ[𝓝[cube] ((1,0):R3)] g :=
    cap_germ _ abs_one fun z p => (h z p).trans (o z p).symm
  have t1 := Trace.unique n ((A _ n).congr n top (by rw [h _ m]; exact u)) (B _ n)
  have bot : ((-1,0):R3) ∈ cube := by rw [cube_iff,Prod.norm_mk]; norm_num
  have eq : t = s := by
    by_contra ne
    have y : t = -s := (abs_eq_abs.mp (c.trans a.symm)).resolve_left ne
    have R : f =ᶠ[𝓝[cube] ((-1,0):R3)] (g ∘ flip3) := by
      apply cap_germ _ (by norm_num)
      intro z m
      have p : (z.1,-z.2) ∈ slab := by
        change ‖(z.1,-z.2)‖ ≤ 1
        simpa only [Prod.norm_def,norm_neg] using (show ‖z‖ ≤ 1 from m)
      rw [l z m,comp_apply,flip_apply,r _ p,y]
      simp [mirror]
    have t2 := Trace.unique bot ((A _ bot).congr bot R (by rw [l _ m,mirror_zero]; exact v))
      ((B _ (by rwa [cube_iff,flip_norm,← cube_iff])).flip)
    exact αn (by linarith)
  subst t
  exact ⟨_,_,_,a,b,i,fun z p => ⟨h z p,o z p⟩,fun z p => ⟨l z p,r z p⟩⟩

end
end Tame.Orientation
end

/-! ## Intrexagon.TubeOrient -/
section

/-! # A common choice of coordinates on the two caps of a trimming -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma View Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {H : Space ≃ₜ R3} {S T : Set Space} {a b u v t l r : ℝ}
  {I O L P : Set Sphere} {M N : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {f g : R3 → R3} {x y : R3}
open Sides

theorem coincident {φ ψ : Sphere → ℝ} (m : x ∈ H '' S)
    (z : SameAt (H '' S) (H '' T) x)
    (p : Split (surface S) I O) (q : Split (surface T) L P) (u : O ⊆ P)
    (a : ∀ x, Signed (surface S) φ x) (b : ∀ x, Signed (surface T) ψ x)
    (c : ∀ x ∈ I, φ x = 1) (d : ∀ x ∈ O, φ x = -1)
    (e : ∀ x ∈ L, ψ x = 1) (f : ∀ x ∈ P, ψ x = -1) :
    φ ∘ place H =ᶠ[𝓝 x] ψ ∘ place H := by
  have l : place H x ∈ surface S := by rw [← place_image H]; exact mem_image_of_mem _ m
  have g : ∀ᶠ y in 𝓝 (place H x), y ∈ surface S ↔ y ∈ surface T := by
    filter_upwards [(place_open H).isOpenMap.image_mem_nhds
      (show {y | y ∈ H '' S ↔ y ∈ H '' T} ∈ 𝓝 x from z)] with w h
    obtain ⟨y,i,rfl⟩ := h
    rw [← place_image H,← place_image H T,(place_inj H).mem_set_image,(place_inj H).mem_set_image]
    exact i
  have j := (place_open H).continuous.tendsto x
  filter_upwards [j.eventually g,j.eventually (p.germ q u l g)] with y t h
  by_cases v : place H y ∈ surface S
  · exact ((a _).1 v).1.trans ((b _).1 (t.mp v)).1.symm
  rcases p.out v with w|w
  · exact (c _ w).trans (e _ (h w)).symm
  exact (d _ w).trans (f _ (u w)).symm

theorem Trim.params (q : Trim K H S I O L P a b d e M) :
    ∃ (s : ℝ) (f g : R3 → R3), |s| = 1 ∧ Param f (H '' S) ∧ Param g (shell d e M) ∧
      (∀ z ∈ slab, f (1,z) = d z ∧ g (1,z) = d z) ∧
      (∀ z ∈ slab, f (-1,z) = e (mirror s z) ∧ g (-1,z) = e (mirror s z)) := by
  obtain ⟨N,p,_⟩ := q.outer
  obtain ⟨φ,h,x,y⟩ := q.old.split.sign
  obtain ⟨ψ,h',x',y'⟩ := q.small.split.sign
  let T := reduced H d e M
  have j : H '' T = shell d e M := H.surjective.image_preimage _
  have c := q.cut.new
  rw [← j] at c ⊢
  have w : ∀ z, Signed (H '' S) (φ ∘ place H) z := by
    rw [← place_preimage H]
    exact open_sign (place_open H) h
  have v : ∀ z, Signed (H '' T) (ψ ∘ place H) z := by
    rw [← place_preimage H T]
    exact open_sign (place_open H) h'
  have t {u v : Plane → R3} (l : Capped (H '' S) N u v) (r : Capped (H '' T) M u v) :
      φ ∘ place H =ᶠ[𝓝 (u 0)] ψ ∘ place H := by
    have m : u 0 ∈ face u := mem_image_of_mem _ zero_inner
    exact coincident (l.sub (face_sub _ m)) ((l.at_mark m).trans (r.at_mark m).symm)
      q.old.split q.small.split q.guard h h' x y x' y'
  exact Orientation.ends p c w v (t p c) (t p.swap c.swap)

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeBall -/
section

/-! # Product charts on the two closed balls
The chosen boundary parametrizations are unchanged when the two sides
of a compactified sphere are exchanged. -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S U : Set Space} {a b u t l r : ℝ}
  {I O A L P : Set Sphere} {M : Set R3} {d e f g : Plane → R3}
open Tame.Cut
open Poly Square
variable {F : R3 → Sphere} {f g : R3 → R3} {x y : R3}
open WeakSakuma.Puncture

theorem choose_inside {X : Type} [TopologicalSpace X] {V U : Set X}
    (E : World ≃ₜ X) (q : Split (E '' equator) V U) :
    ∃ H : World ≃ₜ X, EqOn H E equator ∧ H '' base = V := by
  have h := (model (0:R3)).image E
  have b : E ↑(0:R3) ∈ E '' base :=
    mem_image_of_mem E (mem_image_of_mem OnePoint.some (mem_ball_self one_pos))
  rcases q.out (disjoint_left.mp h.miss b) with i|i
  · exact ⟨E,fun _ _ => rfl,(h.unique q ⟨_,b,i⟩).1⟩
  refine ⟨(involution (0:R3)).trans E,fun _ m => congrArg E (inversion_fixes _ m),?_⟩
  change (E ∘ involution (0:R3)) '' _ = _
  rw [image_comp,inversion_swaps]
  exact (h.unique q.swap ⟨_,b,i⟩).2

structure Fill (H : Space ≃ₜ R3) (F : R3 → Sphere) (L : Set Sphere) : Prop where
  full : Fit F box (closure L)
  inside : Fit F core L
  formulas : ∃ f, Form cube f ∧ EqOn F (place H ∘ f) cube

theorem fill (p : Param f M) (h : Split (place H '' M) I O) :
    ∃ F, Fill H F I ∧ EqOn F (place H ∘ f) cube := by
  obtain ⟨E,a⟩ := p.ball
  let J := E.symm.trans H.symm.onePointCongr
  have c (y : R3) (m : y ∈ cube) : J ↑y = place H (f y) :=
    congrArg H.symm.onePointCongr (E.symm_apply_eq.mpr (a y m).symm)
  have d : J '' equator = place H '' M := by
    rw [← p.eq,Banks.equator,rimAt,image_image,image_image]
    exact image_congr c
  obtain ⟨A,t,u⟩ := choose_inside J (show Split (J '' equator) I O from d.symm ▸ h)
  let F := A ∘ (OnePoint.some : R3 → World)
  have e : EqOn F (place H ∘ f) cube := fun y m =>
    (t (mem_image_of_mem _ m)).trans (c y m)
  have x := A.continuous.comp OnePoint.continuous_coe
  have y := A.injective.comp OnePoint.coe_injective
  have k : F '' box = closure I := by
    rw [← u,← A.image_closure,compact_ball _ zero_lt_one]
    exact image_comp _ _ _
  have l : F '' core = I := (image_comp _ _ _).trans u
  exact ⟨_,⟨k ▸ Fit.inclusion (x.continuousOn (s := box)) y.injOn,
    l ▸ Fit.inclusion (x.continuousOn (s := core)) y.injOn,⟨_,p.pl,e⟩⟩,e⟩

structure Twins (H : Space ≃ₜ R3) (F G : R3 → Sphere) (L O : Set Sphere)
    (d e : Plane → R3) (s : ℝ) : Prop where
  sign : |s| = 1
  first : Fill H F L
  second : Fill H G O
  start : ∀ z ∈ slab, F (1,z) = place H (d z) ∧ G (1,z) = place H (d z)
  finish : ∀ z ∈ slab, F (-1,z) = place H (e (mirror s z)) ∧ G (-1,z) = place H (e (mirror s z))
  meet : closure L ∩ closure O = pane H d ∪ pane H e

theorem Trim.twins (q : Trim K H S I O L P a b d e M) :
    ∃ F G s, Twins H F G L O d e s := by
  obtain ⟨s,f,g,j,p,u,l,r⟩ := q.params
  have h := q.small.split
  rw [reduced,placed] at h
  obtain ⟨F,Ft,Fq⟩ := fill u h
  obtain ⟨G,Gt,Gq⟩ := fill p (show Split (place H '' (H '' S)) O I from by
    rw [place_image]; exact q.old.split.swap)
  refine ⟨_,_,_,j,Ft,Gt,?_,?_,q.meet⟩
  · intro z m
    rw [Fq (top_mem m),Gq (top_mem m),comp_apply,comp_apply,(l z m).1,(l z m).2]
    exact ⟨rfl,rfl⟩
  intro z m
  have n : ((-1,z):R3) ∈ cube := by
    rw [cube_iff,Prod.norm_mk,Real.norm_eq_abs,abs_neg,abs_one,max_eq_left m]
  rw [Fq n,Gq n,comp_apply,comp_apply,(r z m).1,(r z m).2]
  exact ⟨rfl,rfl⟩

end
end Tame.Subdivision
end

/-! ## Intrexagon.TubeHalves -/
section

/-! # Two halves of the model solid torus -/
namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {a b u v t l r : ℝ} {e : Plane → R3}
open Tame.Cut
open Poly Square
variable {x y : R3}
open WeakSakuma.Radial
variable {z : Plane}

def east (x : R3) : Domain := (modOne ((1-x.1)/4),x.2)
def west (x : R3) : Domain := (modOne ((3+x.1)/4),x.2)
theorem east_cont : Continuous east := modOne_cont.comp
  ((continuous_const.sub continuous_fst).div_const _) |>.prodMk continuous_snd
theorem west_cont : Continuous west := modOne_cont.comp
  ((continuous_const.add continuous_fst).div_const _) |>.prodMk continuous_snd

theorem box_iff : x ∈ box ↔ (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ x.2 ∈ slab := by
  simp [box,Prod.norm_def,Real.norm_eq_abs,abs_le,slab]
theorem core_iff : x ∈ Banks.core ↔ (-1 < x.1 ∧ x.1 < 1) ∧ x.2 ∈ Poly.inner := by
  simp [Banks.core,Prod.norm_def,Real.norm_eq_abs,abs_lt,Poly.inner]
theorem cube_box : cube ⊆ box := sphere_subset_closedBall

theorem east_bounds (ha : 0 ≤ a) (hb : a ≤ 1/2) : -1 ≤ 1-4*a ∧ 1-4*a ≤ 1 :=
  ⟨(show (-1:ℝ) ≤ 1-4*(1/2) by norm_num).trans
     (sub_le_sub_left (mul_le_mul_of_nonneg_left hb (by norm_num)) 1),sub_le_self _ (mul_nonneg (by norm_num) ha)⟩

theorem west_bounds (ha : 1/2 ≤ a) (hb : a ≤ 1) : -1 ≤ 4*a-3 ∧ 4*a-3 ≤ 1 :=
  ⟨(show (-1:ℝ) ≤ 4*(1/2)-3 by norm_num).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left ha (by norm_num)) _),
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)) 3).trans
      (by norm_num)⟩

theorem east_back (a : ℝ) (z : Plane) : east (1-4*a,z) = (modOne a,z) := by
  simp only [east,sub_sub_cancel,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem west_back (a : ℝ) (z : Plane) : west (4*a-3,z) = (modOne a,z) := by
  simp only [west,add_sub_cancel,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]

theorem halves (x : Domain) (m : x ∈ Tube) : x ∈ east '' box ∪ west '' box := by
  let t := AddCircle.equivIco (1:ℝ) 0 x.1
  have b : t.val ∈ Ico (0:ℝ) 1 := by simpa using t.property
  have u : (modOne t.val,x.2) = x :=
    Prod.ext ((AddCircle.equivIco (1:ℝ) 0).symm_apply_apply x.1) rfl
  rcases le_total t.val (1/2) with l|l
  · exact .inl ⟨(1-4*t.val,x.2),box_iff.mpr ⟨east_bounds b.1 l,m⟩,(east_back _ _).trans u⟩
  exact .inr ⟨(4*t.val-3,x.2),box_iff.mpr ⟨west_bounds l b.2.le,m⟩,(west_back _ _).trans u⟩

theorem tube_eq : Tube = east '' box ∪ west '' box :=
  Subset.antisymm (fun x => halves x) (union_subset
    (image_subset_iff.mpr fun _ h => (box_iff.mp h).2)
    (image_subset_iff.mpr fun _ h => (box_iff.mp h).2))

theorem east_range (m : x ∈ box) : (1-x.1)/4 ∈ Ico (0:ℝ) (0+1) :=
  ⟨div_nonneg (sub_nonneg.mpr (box_iff.mp m).1.2) (by norm_num),
    (div_le_div_of_nonneg_right (sub_le_sub_left (box_iff.mp m).1.1 1)
      (by norm_num : (0:ℝ) ≤ 4)).trans_lt (by norm_num)⟩

theorem west_range (m : x ∈ box) : (3+x.1)/4 ∈ Ioc (0:ℝ) (0+1) :=
  ⟨div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3 + -1)
    (add_le_add_right (box_iff.mp m).1.1 _)) (by norm_num),
    (div_le_div_of_nonneg_right (add_le_add_right (box_iff.mp m).1.2 3)
      (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)⟩

theorem east_fit : Fit east box (east '' box) := by
  apply Fit.inclusion east_cont.continuousOn
  intro x m y n e
  have a := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (east_range m)
    (east_range n)).mp (Prod.mk.inj e).1
  exact Prod.ext (sub_right_injective ((div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp a))
    (Prod.mk.inj e).2

theorem west_fit : Fit west box (west '' box) := by
  apply Fit.inclusion west_cont.continuousOn
  intro x m y n e
  have a := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(1:ℝ)) (west_range m)
    (west_range n)).mp (Prod.mk.inj e).1
  exact Prod.ext (add_left_cancel ((div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp a))
    (Prod.mk.inj e).2

theorem shared (p : |r| = 1) (z : Plane) : east (r,z) = west (r,z) := by
  rcases (abs_eq one_pos.le).mp p with h|h
  · rw [h,east,west]
    norm_num
    simpa using (modOne_integer 1).symm
  rw [h,east,west]
  norm_num

theorem ends_only (m : x ∈ box) (n : y ∈ box) (e : east x = west y) :
    x = y ∧ (x.1 = 1 ∨ x.1 = -1) := by
  obtain ⟨a,b⟩ := (box_iff.mp m).1
  have h : x.1 = 1 ∨ x.1 = -1 := by
    rcases b.eq_or_lt with r|r
    · exact .inl r
    right
    have k : (1-x.1)/4 ∈ Ioc (0:ℝ) (0+1) :=
      ⟨div_pos (sub_pos.mpr r) (by norm_num),(east_range m).2.le⟩
    have t := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(1:ℝ)) k
      (west_range n)).mp (Prod.mk.inj e).1
    have w := (div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp t
    linarith only [w,a,(box_iff.mp n).1.1]
  exact ⟨west_fit.inj m n ((shared ((abs_eq zero_le_one).mpr h) x.2).symm.trans e),h⟩

end
end Tame.Subdivision
end

end
