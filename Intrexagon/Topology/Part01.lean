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

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## SweepSpacing -/
section

/-!
# A common station gap for independently chosen hits

The original choice of margins is uniform over all counted contacts.
Trim each hit separately before applying its color separation.
-/
namespace Tame.Ray
open Set
noncomputable section

def CrossSpacing (K : Knot) (ρ τ σ η : ℝ) : Prop :=
  ∀ (z : Base τ) (a b : Time) (r s : ℝ), Gaps z a b σ →
    0 ≤ r → 0 ≤ s →
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r →
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z s →
    dist (travel K (z,a)) (secant K z r) ≤ 2*η →
    dist (travel K (z,b)) (secant K z s) ≤ 2*η →
    σ ≤ |r-s|

theorem Margins.cross_spacing {K : Knot} {ρ τ σ η : ℝ} (m : Margins K ρ τ σ)
    (le : 2*η ≤ σ) : CrossSpacing K ρ τ σ η := by
  intro z a b r s gaps hr hs pr ps ar bs
  have red := (m.trim z a r hr pr (ar.trans le)).1
    (sub_nonneg.mp (m.sigma_pos.le.trans gaps.2.1))
  have blue := (m.trim z b s hs ps (bs.trans le)).2
    (sub_nonneg.mp (m.sigma_pos.le.trans gaps.2.2.1))
  exact (m.separate z a b r s red blue (ar.trans le) (bs.trans le)).2

end
end Tame.Ray
end

/-! ## InitialSlope -/
section

/-!
# An initial direction outside a countable exception set

If all upper slopes were exceptional, two omitted slopes would bound
a sector that is both open and closed. The nonvanishing assumption
excludes its vertex. An entire connected component would then lie
inside the upper half-plane and have a single slope.
-/
namespace Tame.Directions

open Set

/-- A preconnected subset of a countable set of reals is a singleton or empty. -/
theorem subsingleton_of_countable {S : Set ℝ} (hs : IsPreconnected S) (hc : S.Countable) :
    S.Subsingleton := by
  have le {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : a ≤ b := by
    by_contra! lt
    obtain ⟨r, lo, hi, hr⟩ := avoid_countable lt hc
    exact hr (hs.ordConnected.out hb ha ⟨lo.le, hi.le⟩)
  exact fun _ ha _ hb => le_antisymm (le ha hb) (le hb ha)

variable {X : Type*} [TopologicalSpace X]

/-- If no component lies in a single line through the origin, the upper
half-plane, when visited, sees more than countably many slopes. -/
theorem exists_slope (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (nz : ∀ z, y z = 0 → x z ≠ 0)
    (varies : ∀ t r, ∃ z ∈ connectedComponent t, x z ≠ r * y z)
    (posY : ∃ z, 0 < y z) {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ e, 0 < y e ∧ x e / y e ∉ Bad := by
  by_contra! all
  obtain ⟨t, ht⟩ := posY
  obtain ⟨l, _, hl, lgood⟩ := avoid_countable (sub_one_lt (x t / y t)) bad
  obtain ⟨r, hr, _, rgood⟩ := avoid_countable (lt_add_one (x t / y t)) bad
  let U := {z | 0 < y z ∧ l * y z < x z ∧ x z < r * y z}
  have cl : IsClosed U := by
    have eq : U = {z | 0 ≤ y z ∧ l * y z ≤ x z ∧ x z ≤ r * y z} := by
      ext z
      refine ⟨fun ⟨h, a, b⟩ => ⟨h.le, a.le, b.le⟩, ?_⟩
      rintro ⟨h, a, b⟩
      have hp := h.lt_of_ne (fun e => nz z e.symm (by
        rw [← e, mul_zero] at a b
        exact le_antisymm b a))
      have notAt {m : ℝ} (hm : m ∉ Bad) : x z ≠ m * y z := by
        intro e
        exact hm ((div_eq_iff hp.ne').mpr e ▸ all z hp)
      exact ⟨hp, a.lt_of_ne (notAt lgood).symm, b.lt_of_ne (notAt rgood)⟩
    rw [eq]
    exact (isClosed_le continuous_const cy).inter
      ((isClosed_le (continuous_const.mul cy) cx).inter (isClosed_le cx (continuous_const.mul cy)))
  have both : IsClopen U := ⟨cl, (isOpen_lt (continuous_const (y := (0:ℝ))) cy).inter
    ((isOpen_lt ((continuous_const (y := l)).mul cy) cx).inter (isOpen_lt cx ((continuous_const (y := r)).mul cy)))⟩
  have mem : t ∈ U := ⟨ht, (lt_div_iff₀ ht).mp hl, (div_lt_iff₀ ht).mp hr⟩
  have pos (z) (hz : z ∈ connectedComponent t) : 0 < y z :=
    (both.connectedComponent_subset mem hz).1
  have cont : ContinuousOn (fun z => x z / y z) (connectedComponent t) :=
    cx.continuousOn.div cy.continuousOn (fun z hz => (pos z hz).ne')
  have one := subsingleton_of_countable (isPreconnected_connectedComponent.image _ cont)
    (bad.mono (image_subset_iff.mpr fun z hz => all z (pos z hz)))
  obtain ⟨z, hz, diff⟩ := varies t (x t / y t)
  exact diff ((div_eq_iff (pos z hz).ne').mp
    (one ⟨z, hz, rfl⟩ ⟨t, mem_connectedComponent, rfl⟩))

end Tame.Directions
end

/-! ## PairedBrackets -/
section

/-!
Two coordinate charts suffice for the direction argument. In the second chart the
missing opposite ray is the negative horizontal axis. Countable exceptions may
be specified separately in every chart, including after the first slope is chosen.
-/
namespace Tame.Directions
open Set
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def Opposite (u v : X → ℝ) (m : ℝ) : Prop :=
  ∃ p q, 0 < v p ∧ v q < 0 ∧ u p = m*v p ∧ u q = m*v q

theorem opposite_good (u v : X → ℝ) (cu : Continuous u) (cv : Continuous v)
    (nz : ∀ z, v z = 0 → u z ≠ 0)
    (few : ∀ e p q : X, connectedComponent e = connectedComponent p ∨
      connectedComponent e = connectedComponent q ∨ connectedComponent p = connectedComponent q)
    (varies : ∀ t, ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      ∃ z ∈ connectedComponent t, a*u z + b*v z ≠ 0)
    (sur : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∃ z, a*u z + b*v z < 0)
    {B : Set ℝ} (b : B.Countable) {D : ℝ → Set ℝ} (d : ∀ m, (D m).Countable) :
    (∃ m ∉ B, Opposite u v m) ∨
      ∃ m n : ℝ, n ∉ D m ∧ Opposite v (fun z => u z - m*v z) n := by
  have up : ∃ z, 0 < v z := by simpa using sur 0 (-1) (by simp)
  have varies₀ (t : X) (r : ℝ) : ∃ z ∈ connectedComponent t, u z ≠ r*v z := by
    obtain ⟨z,hz,h⟩ := varies t 1 (-r) (by simp)
    exact ⟨z,hz,fun e => h (by rw [e]; ring)⟩
  obtain ⟨e,he,hgood⟩ := exists_slope u v cu cv nz varies₀ up b
  let m := u e / v e
  have em : u e = m*v e := (div_eq_iff he.ne').mp rfl
  by_cases h : ∃ q, v q < 0 ∧ u q = m*v q
  · obtain ⟨q,hq,eq⟩ := h
    exact Or.inl ⟨m,hgood,e,q,he,hq,em,eq⟩
  right
  let w := fun z => u z - m*v z
  have cw : Continuous w := cu.sub (continuous_const.mul cv)
  have pos (z) (hz : w z = 0) : 0 < v z := by
    have eq := sub_eq_zero.mp hz
    exact lt_of_le_of_ne (le_of_not_gt (fun l => h ⟨z,l,eq⟩))
      (fun l => nz z l.symm (by rw [eq, ←l, mul_zero]))
  have var' (t : X) (r : ℝ) : ∃ z ∈ connectedComponent t, v z ≠ r*w z := by
    obtain ⟨z,hz,hn⟩ := varies t (-r) (1+r*m) (by
      by_cases hr : r = 0 <;> simp [hr])
    refine ⟨z,hz,fun eq => hn ?_⟩
    dsimp [w] at eq
    linear_combination eq
  have cross (r : ℝ) : ∃ z, v z - r*w z < 0 := by
    obtain ⟨z,hz⟩ := sur (-r) (1+r*m) (by by_cases hr : r = 0 <;> simp [hr])
    exact ⟨z,by dsimp [w]; linarith only [hz]⟩
  have lo : ∃ z, w z < 0 := by
    simpa [w, sub_eq_add_neg] using sur 1 (-m) (by simp)
  have hi : ∃ z, 0 < w z := by
    obtain ⟨z,hz⟩ := sur (-1) m (by simp)
    exact ⟨z,by dsimp [w]; linarith only [hz]⟩
  obtain ⟨p,q,hp,hq,eq,good⟩ := opposite_slopes v w cv cw e (sub_eq_zero.mpr em)
    pos (few e) var' cross lo hi (d m)
  exact ⟨m,_,good,p,q,hp,hq,(div_eq_iff hp.ne').mp rfl,(div_eq_iff hq.ne).mp eq.symm⟩

omit [TopologicalSpace X] in
private theorem brackets_at {a b : ℝ} {x y : ℝ → ℝ} {u v : X → ℝ}
    (hit : ∀ p, ∃ t ∈ Icc a b, x t = u p ∧ y t = v p)
    {m : ℝ} (opp : Opposite u v m)
    (br : ∀ t ∈ Icc a b, x t = m*y t →
      (0 < y t → Bracket (Icc a b) y (fun s => x s - m*y s)) ∧
      (y t < 0 → Bracket (Icc a b) (fun s => -y s) (fun s => x s - m*y s))) :
    Bracket (Icc a b) y (fun s => x s - m*y s) ∧
    Bracket (Icc a b) (fun s => -y s) (fun s => x s - m*y s) := by
  obtain ⟨p,q,hp,hq,ep,eq⟩ := opp
  obtain ⟨s,hs,xs,ys⟩ := hit p
  obtain ⟨t,ht,xt,yt⟩ := hit q
  exact ⟨(br s hs (by rw [xs,ys,ep])).1 (ys.symm ▸ hp),
    (br t ht (by rw [xt,yt,eq])).2 (yt.symm ▸ hq)⟩

theorem paired_brackets {a b : ℝ} {x y : ℝ → ℝ} {u v : X → ℝ}
    (cx : ContinuousOn x (Icc a b)) (cy : ContinuousOn y (Icc a b))
    (cu : Continuous u) (cv : Continuous v)
    (hit : ∀ p, ∃ t ∈ Icc a b, x t = u p ∧ y t = v p)
    (nz : ∀ z, v z = 0 → u z ≠ 0)
    (few : ∀ e p q : X, connectedComponent e = connectedComponent p ∨
      connectedComponent e = connectedComponent q ∨ connectedComponent p = connectedComponent q)
    (varies : ∀ t, ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 →
      ∃ z ∈ connectedComponent t, i*u z + j*v z ≠ 0)
    (sur : ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → ∃ z, i*u z + j*v z < 0) :
    ∃ i j k l : ℝ, i*l - j*k ≠ 0 ∧
      Bracket (Icc a b) (fun t => i*x t + j*y t) (fun t => k*x t + l*y t) ∧
      Bracket (Icc a b) (fun t => -(i*x t + j*y t)) (fun t => k*x t + l*y t) := by
  obtain ⟨B,hB,br⟩ := bracket_except cx cy
  choose D hD dr using fun m : ℝ =>
    bracket_except cy (cx.sub (continuousOn_const (c := m) |>.mul cy))
  rcases opposite_good u v cu cv nz few varies sur hB hD with ⟨m,hm,o⟩ | ⟨m,n,hn,o⟩
  · refine ⟨0,1,1,-m,by simp,?_⟩
    simpa only [zero_mul,zero_add,one_mul,neg_mul,sub_eq_add_neg]
      using brackets_at hit o (br m hm)
  · have hit' (p) : ∃ t ∈ Icc a b, y t = v p ∧ x t - m*y t = u p - m*v p := by
      obtain ⟨t,ht,xt,yt⟩ := hit p
      exact ⟨t,ht,yt,by rw [xt,yt]⟩
    have h := brackets_at (x := y) (y := fun t => x t - m*y t) hit' o (dr m n hn)
    refine ⟨1,-m,-n,1+n*m,by ring_nf; simp,?_⟩
    have E : (fun t => -n*x t + (1+n*m)*y t) = (fun t => y t - n*(x t - m*y t)) :=
      by funext t; ring
    rw [E]
    simpa only [one_mul,neg_mul,sub_eq_add_neg] using h

end
end Tame.Directions
end

/-! ## GenericA -/
section

/-!
# The two choices of projection center

Both centers must meet countably many open conditions. It suffices
to meet each condition somewhere in every nonempty open subarc.
-/

namespace Tame.Directions
open Set TopologicalSpace
noncomputable section

theorem common_time {U : Set ℝ} {ι : Type*} [Countable ι]
    (oU : IsOpen U) (neU : U.Nonempty) (P : ι → ℝ → Prop)
    (op : ∀ i, IsOpen {a : U | P i a})
    (hit : ∀ i, ∀ W ⊆ U, IsOpen W → W.Nonempty → ∃ t ∈ W, P i t) :
    ∃ A ∈ U, ∀ i, P i A := by
  let : BaireSpace U := oU.baireSpace
  let : Nonempty U := neU.to_subtype
  have de (i : ι) : Dense {a : U | P i a} := by
    apply dense_iff_inter_open.mpr
    intro W oW nW
    obtain ⟨_,⟨a,ha,rfl⟩,g⟩ := hit i (Subtype.val '' W)
      (by rintro _ ⟨x, _, rfl⟩; exact x.property) (oU.isOpenMap_subtype_val W oW) (nW.image _)
    exact ⟨a,ha,g⟩
  obtain ⟨a,ha⟩ := (dense_iInter_of_isOpen op de).nonempty
  exact ⟨a,a.property,mem_iInter.mp ha⟩

end
end Tame.Directions
end

/-! ## PathComponents -/
section

/-!
# Components of the image of a path

A path on a compact real interval is a quotient map onto its image.
This gives local connectedness without any restriction on the fibers.
In particular, each component after deleting one point is open and
accumulates at the deleted point.
-/
namespace Tame
open Set Topology

/-- Components of open sets have open preimages under the quotient map. -/
theorem quotient_locallyConnected {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyConnectedSpace A] {f : A → B} (hf : IsQuotientMap f) :
    LocallyConnectedSpace B := by
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U ho x _
  apply hf.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  change f y ∈ connectedComponentIn U x at hy
  have mem : y ∈ f ⁻¹' U := connectedComponentIn_subset U x hy
  have hn := connectedComponentIn_mem_nhds ((ho.preimage hf.continuous).mem_nhds mem)
  apply Filter.mem_of_superset hn
  intro z hz
  change f z ∈ connectedComponentIn U x
  rw [connectedComponentIn_eq hy]
  exact connectedComponentIn_mono (f y) (image_preimage_subset f U)
    (hf.continuous.mapsTo_connectedComponentIn mem hz)

/-- Any continuous image of a closed real interval in a Hausdorff space is locally connected. -/
theorem path_locallyConnected {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : ℝ} {f : Icc a b → X} (hf : Continuous f) :
    LocallyConnectedSpace (range f) := by
  letI := (show Convex ℝ (Icc a b) from convex_Icc _ _).locPathConnectedSpace
  exact quotient_locallyConnected
    (IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hf.rangeFactorization)

variable {X : Type*} [TopologicalSpace X] [T1Space X]

variable [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- Otherwise the component would be a nonempty proper clopen set. -/
theorem puncture_closure {x y : X} (h : y ≠ x) :
    x ∈ closure (connectedComponentIn {x}ᶜ y) := by
  have hy : y ∈ ({x}ᶜ : Set X) := h
  have mem := mem_connectedComponentIn hy
  by_contra miss
  have sub : closure (connectedComponentIn {x}ᶜ y) ⊆ {x}ᶜ := by
    rintro z hz rfl
    exact miss hz
  have cl : IsClosed (connectedComponentIn {x}ᶜ y) :=
    isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure mem) sub)
  have both : IsClopen (connectedComponentIn {x}ᶜ y) :=
    ⟨cl, isClosed_singleton.isOpen_compl.connectedComponentIn⟩
  apply miss
  apply subset_closure
  rw [both.eq_univ ⟨y, mem⟩]
  exact mem_univ _

/-- Every component after deleting one point contains two distinct points of any dense set. -/
theorem puncture_dense_pair {D : Set X} (hD : Dense D) {x y : X} (h : y ≠ x) :
    ∃ p ∈ connectedComponentIn {x}ᶜ y, ∃ q ∈ connectedComponentIn {x}ᶜ y,
      p ∈ D ∧ q ∈ D ∧ p ≠ q := by
  have ho : IsOpen (connectedComponentIn {x}ᶜ y) :=
    isClosed_singleton.isOpen_compl.connectedComponentIn
  obtain ⟨p, hpD, hp⟩ := hD.exists_mem_open ho ⟨y, mem_connectedComponentIn h⟩
  have nonempty : (connectedComponentIn {x}ᶜ y \ {p}).Nonempty := by
    by_contra hn
    have sub : connectedComponentIn {x}ᶜ y ⊆ {p} := by
      intro q hq
      by_contra hqp
      exact hn ⟨q, hq, hqp⟩
    have eq : x = p := closure_minimal sub isClosed_singleton (puncture_closure h)
    exact (connectedComponentIn_subset _ _ hp) eq.symm
  obtain ⟨q, hqD, hq, ne⟩ := hD.exists_mem_open (ho.sdiff isClosed_singleton) nonempty
  exact ⟨p, hp, q, hq, hpD, hqD, Ne.symm ne⟩

/-- The same two witnesses in the subtype of the punctured space. -/
theorem puncture_component_dense_pair {D : Set X} (hD : Dense D) {x : X}
    (e : ↥({x}ᶜ : Set X)) :
    ∃ p ∈ connectedComponent e, ∃ q ∈ connectedComponent e,
      p.val ∈ D ∧ q.val ∈ D ∧ p.val ≠ q.val := by
  have pair := puncture_dense_pair hD (show e.val ≠ x from e.property)
  rw [connectedComponentIn_eq_image e.property] at pair
  obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rest⟩ := pair
  exact ⟨p, hp, q, hq, rest⟩

end Tame
end

/-! ## CutCenters -/
section

/-!
# Countably many points separate a continuum into at least three parts

Three points taken from distinct components determine the cut point.
Any other deletion leaves two of those components intact and joined
through the first cut point. A single countable dense set supplies
the witnesses for every cut.
-/
namespace Tame
open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  [LocallyConnectedSpace X] [T1Space X]

noncomputable abbrev partAt (x a : X) := connectedComponentIn {x}ᶜ a

/-- A component untouched by the second deletion is joined to the
first cut point in the remaining space. -/
private theorem part_rejoins {x y a : X} (ha : a ≠ x) (ne : x ≠ y)
    (away : y ∉ partAt x a) : partAt y a = partAt y x := by
  have pre : IsPreconnected (insert x (partAt x a)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset (puncture_closure ha) subset_closure)
  have sub : insert x (partAt x a) ⊆ {y}ᶜ := by
    apply insert_subset ne
    rintro z hz rfl
    exact away hz
  have mem : a ∈ partAt x a := mem_connectedComponentIn ha
  exact connectedComponentIn_eq
    (pre.subset_connectedComponentIn (mem_insert_of_mem x mem) sub (mem_insert _ _))

def cuts (a b c : X) : Set X :=
  {x | a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
    partAt x a ≠ partAt x b ∧ partAt x a ≠ partAt x c ∧ partAt x b ≠ partAt x c}

/-- No two points separate the same triple into three different components. -/
private theorem unique_cut (a b c : X) : (cuts a b c).Subsingleton := by
  rintro x ⟨ha,hb,hc,ab,ac,bc⟩ y ⟨_,_,_,ab',ac',bc'⟩
  by_contra ne
  have miss {u v : X} (h : partAt x u ≠ partAt x v) (hu : y ∈ partAt x u) :
      y ∉ partAt x v := fun hv =>
    h ((connectedComponentIn_eq hu).trans (connectedComponentIn_eq hv).symm)
  by_cases h : y ∈ partAt x a
  · exact bc' ((part_rejoins hb ne (miss ab h)).trans (part_rejoins hc ne (miss ac h)).symm)
  have a' := part_rejoins ha ne h
  by_cases k : y ∈ partAt x b
  · exact ac' (a'.trans (part_rejoins hc ne (miss bc k)).symm)
  exact ab' (a'.trans (part_rejoins hb ne k).symm)

/-- Except at countably many points, deleting one point leaves at most
two connected components. The space need only be separable and locally
connected, in addition to preconnectedness and the T1 axiom. -/
theorem countable_cut_centers (X : Type*) [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] [T1Space X] [SeparableSpace X] :
    ∃ E : Set X, E.Countable ∧ ∀ x ∉ E, ∀ a b c : X, a ≠ x → b ≠ x → c ≠ x →
      connectedComponentIn {x}ᶜ a = connectedComponentIn {x}ᶜ b ∨
      connectedComponentIn {x}ᶜ a = connectedComponentIn {x}ᶜ c ∨
      connectedComponentIn {x}ᶜ b = connectedComponentIn {x}ᶜ c := by
  obtain ⟨D,cd,dense⟩ := exists_countable_dense X
  letI : Countable D := cd.to_subtype
  let E := ⋃ a : D, ⋃ b : D, ⋃ c : D, cuts a.val b.val c.val
  have ec : E.Countable := countable_iUnion fun a => countable_iUnion fun b =>
    countable_iUnion fun c => (unique_cut a.val b.val c.val).countable
  refine ⟨E,ec,?_⟩
  intro x hx a b c ha hb hc
  have pick (z : X) (hz : z ≠ x) : ∃ d : D, d.val ≠ x ∧ partAt x z = partAt x d.val := by
    have op : IsOpen (partAt x z) := isClosed_singleton.isOpen_compl.connectedComponentIn
    obtain ⟨d,hd,hmem⟩ := dense.exists_mem_open op ⟨z,mem_connectedComponentIn hz⟩
    exact ⟨⟨d,hd⟩,connectedComponentIn_subset _ _ hmem,connectedComponentIn_eq hmem⟩
  obtain ⟨u,hu,eu⟩ := pick a ha
  obtain ⟨v,hv,ev⟩ := pick b hb
  obtain ⟨w,hw,ew⟩ := pick c hc
  by_contra! bad
  apply hx
  refine mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨w,hu,hv,hw,?_⟩⟩⟩
  rw [← eu,← ev,← ew]
  exact bad

/-- The same bound in the topology of the punctured subtype. -/
theorem countable_cut_centers_subtype (X : Type*) [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] [T1Space X] [SeparableSpace X] :
    ∃ E : Set X, E.Countable ∧ ∀ x ∉ E, ∀ a b c : ↥({x}ᶜ : Set X),
      connectedComponent a = connectedComponent b ∨
      connectedComponent a = connectedComponent c ∨
      connectedComponent b = connectedComponent c := by
  obtain ⟨E,hE,h⟩ := countable_cut_centers X
  refine ⟨E,hE,?_⟩
  intro x hx a b c
  simpa only [connectedComponentIn_eq_image a.property, connectedComponentIn_eq_image b.property,
    connectedComponentIn_eq_image c.property, Subtype.val_injective.image_injective.eq_iff]
    using h x hx a b c a.property b.property c.property

end Tame
end

/-! ## SelectCenter -/
section

/-!
# Selecting a center for a projected path

Adjoin the countable set of three-way cuts to a countable dense set.
Avoid one plane through each pair of these points, allowing equal
points. The diagonal excludes the exceptional cuts. The other pairs
exclude any punctured component contained in a plane through the center.
-/

namespace Tame.Directions
open Set TopologicalSpace

/-- Two distinct points in the affine slice determine the linear plane. -/
private theorem ker_pair {u v : Space} (ne : u ≠ v) (L : Space →ₗ[ℝ] ℝ)
    (lu : L u = 1) (lv : L v = 1) (H : Space →ₗ[ℝ] ℝ) (hn : H ≠ 0)
    (hu : H u = 0) (hv : H v = 0) : Submodule.span ℝ {u,v} = H.ker := by
  have nz : u ≠ 0 := by intro h; simp [h] at lu
  refine Arc.plane_basis hn hu hv nz ?_
  intro mem
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
  have one : r = 1 := by simpa [lu,lv] using congrArg L hr
  exact ne (by simpa [one] using hr)

theorem select_center {P : Set Space} [ConnectedSpace P] [LocallyConnectedSpace P]
    {V : Set ℝ} (oV : IsOpen V) (neV : V.Nonempty) (f : ℝ → Space)
    (cf : ContinuousOn f V) (hf : ∀ t ∈ V, f t ∈ P)
    (gen : ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ¬ ∀ t ∈ Z, H (f t) = 0)
    (L : Space →ₗ[ℝ] ℝ) (hL : ∀ p ∈ P, L p = 1) :
    ∃ t ∈ V, ∃ d : P, d.val = f t ∧
      (∀ a b c : ↥({d}ᶜ : Set P), connectedComponent a = connectedComponent b ∨
        connectedComponent a = connectedComponent c ∨ connectedComponent b = connectedComponent c) ∧
      (∀ a : ↥({d}ᶜ : Set P), ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → H d = 0 →
        ∃ b ∈ connectedComponent a, H b.val.val ≠ 0) := by
  obtain ⟨E, ec, cuts⟩ := countable_cut_centers_subtype P
  obtain ⟨D, dc, dense⟩ := exists_countable_dense P
  let A := D ∪ E
  letI : Countable A := (dc.union ec).to_subtype
  choose G gn gu gv using fun i : A × A => Arc.plane_through_pair i.1.val.val i.2.val.val
  obtain ⟨t, ht, avoids⟩ := common_time oV neV (fun i t => G i (f t) ≠ 0)
    (fun i => isOpen_ne_fun ((G i).continuous_of_finiteDimensional.comp cf.domRestrict) continuous_const)
    (fun i Z sub op ne => by simpa only [not_forall,exists_prop] using gen Z sub op ne _ (gn i))
  let d : P := ⟨f t, hf t ht⟩
  have away : d ∉ E := by
    intro he
    let p : A := ⟨d, Or.inr he⟩
    exact avoids (p,p) (gu (p,p))
  refine ⟨t, ht, d, rfl, cuts d away, ?_⟩
  intro a H hn hd
  by_contra! flat
  obtain ⟨p, hp, q, hq, dp, dq, ne⟩ := puncture_component_dense_pair dense a
  let i : A × A := (⟨p.val, Or.inl dp⟩, ⟨q.val, Or.inl dq⟩)
  have neq : p.val.val ≠ q.val.val := fun h => ne (Subtype.ext h)
  have eq := ker_pair neq L (hL _ p.val.property) (hL _ q.val.property)
  have same : H.ker = (G i).ker :=
    (eq H hn (flat p hp) (flat q hq)).symm.trans (eq (G i) (gn i) (gu i) (gv i))
  apply avoids i
  change d.val ∈ (G i).ker
  rw [← same]
  exact hd

end Tame.Directions
end

/-! ## TransverseFrame -/
section

/-!
# A transverse coordinate frame

Choose a nonzero coordinate of the marked point. Its two minors with
the remaining coordinates give linear coordinates relative to that
point on the affine plane L = 1.
-/

namespace Tame.Directions

theorem transverse_frame (d : Space) (L : Space →ₗ[ℝ] ℝ) (hd : L d = 1) :
    ∃ X Y : Space →ₗ[ℝ] ℝ, X d = 0 ∧ Y d = 0 ∧
      (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • X + b • Y ≠ 0) ∧
      (∀ z : Space, L z = 1 → Y z = 0 → X z = 0 → z = d) := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    have dz : d = 0 := by ext i; exact h i
    simp [dz] at hd
  have three : ∀ i : Fin 3, ∃ j k : Fin 3,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide
  obtain ⟨j, k, ij, ik, jk, all⟩ := three i
  let F (l : Fin 3) : Space →ₗ[ℝ] ℝ :=
    d i • EuclideanSpace.projₗ l - d l • EuclideanSpace.projₗ i
  have eval (l : Fin 3) (z : Space) : F l z = d i * z l - d l * z i := rfl
  have van (l : Fin 3) : F l d = 0 := by rw [eval, mul_comm, sub_self]
  refine ⟨F j, F k, van j, van k, ?_, ?_⟩
  · intro a b hab heq
    have atSingle (l : Fin 3) :
        a * F j (EuclideanSpace.single l 1) + b * F k (EuclideanSpace.single l 1) = 0 :=
      DFunLike.congr_fun heq (EuclideanSpace.single l 1)
    rcases hab with ha | hb
    · simpa [eval, ij, jk.symm, hi, ha] using atSingle j
    · simpa [eval, ik, jk, hi, hb] using atSingle k
  · intro z hz hy hx
    have prop : d i • z = z i • d := by
      ext l
      change d i * z l = z i * d l
      rw [mul_comm (z i)]
      rcases all l with rfl | rfl | rfl
      · rfl
      · exact sub_eq_zero.mp hx
      · exact sub_eq_zero.mp hy
    have same : d i = z i := by simpa [hz, hd] using congrArg L prop
    rw [← same] at prop
    exact (smul_right_injective Space hi) prop

private theorem det_zero {i j k l a b : ℝ} (det : i*l - j*k ≠ 0)
    (h : i*a + j*b = 0) (h' : k*a + l*b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · refine (mul_eq_zero.mp (show (i*l - j*k)*a = 0 from ?_)).resolve_left det
    calc
      _ = l*(i*a + j*b) - j*(k*a + l*b) := by ring
      _ = 0 := by rw [h, h']; simp
  · refine (mul_eq_zero.mp (show (i*l - j*k)*b = 0 from ?_)).resolve_left det
    calc
      _ = i*(k*a + l*b) - k*(i*a + j*b) := by ring
      _ = 0 := by rw [h, h']; simp

/-- An invertible change of the transverse coordinates preserves the frame. -/
theorem transverse_reframe {d : Space} {L X Y : Space →ₗ[ℝ] ℝ}
    (hx : X d = 0) (hy : Y d = 0)
    (ind : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • X + b • Y ≠ 0)
    (uniq : ∀ z : Space, L z = 1 → Y z = 0 → X z = 0 → z = d)
    {i j k l : ℝ} (det : i*l - j*k ≠ 0) :
    let U := i • X + j • Y
    let V := k • X + l • Y
    U d = 0 ∧ V d = 0 ∧
      (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • U + b • V ≠ 0) ∧
      (∀ z : Space, L z = 1 → V z = 0 → U z = 0 → z = d) := by
  intro U V
  refine ⟨by simp [U, hx, hy], by simp [V, hx, hy], ?_, ?_⟩
  · intro a b hab heq
    have nz : i*a + k*b ≠ 0 ∨ j*a + l*b ≠ 0 := by
      by_contra! h
      obtain ⟨ha, hb⟩ := det_zero (i := i) (j := k) (k := j) (l := l) (by rwa [mul_comm k j]) h.1 h.2
      exact hab.elim (· ha) (· hb)
    apply ind _ _ nz
    rw [← heq]
    ext z
    change (i*a + k*b)*X z + (j*a + l*b)*Y z =
      a*(i*X z + j*Y z) + b*(k*X z + l*Y z)
    ring
  · intro z hz hv hu
    obtain ⟨zx, zy⟩ := det_zero (a := X z) (b := Y z) det hu hv
    exact uniq z hz zy zx

end Tame.Directions
end

/-! ## ProjectedPath -/
section

/-!
# Opposite brackets on a continuous path in an affine plane

The candidate centers range over an open set of times whose image has no
subinterval on a line. A countable dense set, together with the countably
many branching centers, determines all planes that must be avoided.
-/
namespace Tame.Directions
open Set
noncomputable section

theorem projected_path {a b : ℝ} {V : Set ℝ} (oV : IsOpen V) (neV : V.Nonempty)
    (sub : V ⊆ Icc a b) (f : ℝ → Space) (cf : ContinuousOn f (Icc a b))
    (L : Space →ₗ[ℝ] ℝ) (hL : ∀ t ∈ Icc a b, L (f t) = 1)
    (gen : ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ¬ ∀ t ∈ Z, H (f t) = 0)
    (sur : ∀ t ∈ V, ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → H (f t) = 0 →
      ∃ z ∈ Icc a b, H (f z) < 0) :
    ∃ t ∈ V, ∃ G H : Space →ₗ[ℝ] ℝ, G (f t) = 0 ∧ H (f t) = 0 ∧
      (∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → i • G + j • H ≠ 0) ∧
      Bracket (Icc a b) (fun z => G (f z)) (fun z => H (f z)) ∧
      Bracket (Icc a b) (fun z => -G (f z)) (fun z => H (f z)) := by
  let F : Icc a b → Space := fun t => f t.val
  have cF : Continuous F := continuousOn_iff_continuous_restrict.mp cf
  let P := range F
  have mem (z) (hz : z ∈ Icc a b) : f z ∈ P := ⟨⟨z,hz⟩,rfl⟩
  have hP (p) (hp : p ∈ P) : L p = 1 := by
    obtain ⟨s,rfl⟩ := hp
    exact hL s s.property
  obtain ⟨t₀,ht₀⟩ := neV
  letI : ConnectedSpace (Icc a b) := isConnected_iff_connectedSpace.mp (isConnected_Icc ((sub ht₀).1.trans (sub ht₀).2))
  letI : ConnectedSpace P := isConnected_iff_connectedSpace.mp (isConnected_range cF)
  letI : LocallyConnectedSpace P := path_locallyConnected cF
  obtain ⟨t,ht,d,ed,few,nonflat⟩ := select_center (P := P) oV ⟨t₀,ht₀⟩ f (cf.mono sub)
    (fun z hz => mem z (sub hz)) gen L hP
  obtain ⟨X,Y,hx,hy,ind,uniq⟩ := transverse_frame d L (hP _ d.property)
  let Q := ↥({d}ᶜ : Set P)
  let val : Q → Space := fun p => p.val.val
  have cv : Continuous val := continuous_subtype_val.comp continuous_subtype_val
  have cX := X.continuous_of_finiteDimensional
  have cY := Y.continuous_of_finiteDimensional
  have hit (p : Q) : ∃ z ∈ Icc a b, X (f z) = X (val p) ∧ Y (f z) = Y (val p) := by
    obtain ⟨s,hs⟩ := p.val.property
    exact ⟨s,s.property,congrArg X hs,congrArg Y hs⟩
  have nz (p : Q) (h : Y (val p) = 0) (g : X (val p) = 0) : False :=
    p.property (Subtype.ext (uniq _ (hP _ p.val.property) h g))
  have kills (i j : ℝ) : (i • X + j • Y) d.val = 0 := by simp [hx,hy]
  have varies (p : Q) (i j : ℝ) (ij : i ≠ 0 ∨ j ≠ 0) :
      ∃ q ∈ connectedComponent p, i*X (val q) + j*Y (val q) ≠ 0 :=
    nonflat p _ (ind i j ij) (kills i j)
  have both (i j : ℝ) (ij : i ≠ 0 ∨ j ≠ 0) :
      ∃ q : Q, i*X (val q) + j*Y (val q) < 0 := by
    obtain ⟨z,hz,neg⟩ := sur t ht _ (ind i j ij) (ed ▸ kills i j)
    have ne : (⟨f z,mem z hz⟩ : P) ≠ d := by
      intro eq
      exact neg.ne ((congrArg (fun p : P => (i • X + j • Y) p.val) eq).trans (kills i j))
    exact ⟨⟨⟨f z,mem z hz⟩,ne⟩,neg⟩
  obtain ⟨i,j,k,l,det,bp,bn⟩ := paired_brackets
    (x := fun s => X (f s)) (y := fun s => Y (f s))
    (u := fun p => X (val p)) (v := fun p => Y (val p))
    (cX.comp_continuousOn cf) (cY.comp_continuousOn cf)
    (cX.comp cv) (cY.comp cv) hit nz few varies both
  obtain ⟨hg,hh,lin,_⟩ := transverse_reframe hx hy ind uniq det
  exact ⟨t,ht,_,_,ed ▸ hg,ed ▸ hh,lin,bp,bn⟩

end
end Tame.Directions
end

/-! ## Tame.ChangedRay -/
section

/-!
# Safe changed rays at unequal starting points

The weight k of U is 1−κ for red and κ for blue. We clip the
denominator outside the valid region and cut off the actual error at
each station. This gives a globally continuous ray for arbitrary frames,
even for a starting point at W. The cutoffs are identically one at
sufficiently small levels on counted records.
-/

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set
open scoped RealInnerProductSpace
noncomputable section

def vector (A U W : Space) (k : ℝ) := W - ((1-k) • A + k • U)
def ahead (A U W u : Space) (k : ℝ) := ⟪vector A U W k,u⟫
def station (δ : ℝ) (A U W : Space) (k r : ℝ) := 1 + r / max δ ‖vector A U W k‖
def model (k m μ s : ℝ) : Point := (s, m * ξ μ s, (2*k-1)*(s-1))

theorem model_red (κ μ s : ℝ) : model (1-κ) 1 μ s = V μ κ s := by
  simp only [model,V,one_mul,show 2*(1-κ)-1 = 1-2*κ by ring]

theorem model_blue (κ μ s : ℝ) : model κ (-1) μ s = D μ κ s := by
  simp only [model,D,neg_one_mul,show 2*κ-1 = -(1-2*κ) by ring]

def sample (δ : ℝ) (A U W Z : Space) (k m r p μ : ℝ) (e : Point) :=
  frameMap A U W Z p (toSpace (model k m μ (station δ A U W k r) + e))

theorem sample_zero (δ : ℝ) (A U W Z : Space) (k m r : ℝ) :
    sample δ A U W Z k m r 0 0 0 =
    W + (r / max δ ‖vector A U W k‖) • vector A U W k := by
  unfold sample
  rw [add_zero,frameMap_apply]
  simp only [model,ξ,station,zero_mul,zero_div,sub_zero,mul_zero,add_sub_cancel_left]
  unfold vector
  module

theorem vector_multiple {A U W : Space} {c : ℝ} (eq : W-U = c • (W-A)) (k : ℝ) :
    vector A U W k = (1-k+k*c) • (W-A) := by
  rw [add_smul,mul_smul,← eq]
  unfold vector
  module

/-- No orientation assumption is needed to get this identity. -/
theorem parallel {K : Knot} {τ : ℝ} (ht : 0 < τ) (z : Base τ) {h : Time}
    {l : LineParam} (onW : second K z ∈ through K l)
    (zero : increase K l z.1 h = 0) (k : ℝ) :
    let A := first K z
    let U := travel K (z,h)
    let W := second K z
    vector A U W k = ahead A U W (direction K z) k • direction K z := by
  obtain ⟨c,hc⟩ := scalar_of_zero K ht z onW zero
  dsimp only
  unfold ahead
  rw [vector_multiple hc,scalar_direction K ht z,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,direction_norm K ht z,one_pow,mul_one,mul_smul]

theorem forward {K : Knot} {τ : ℝ} {z : Base τ} {a b h : Time} {r s : ℝ}
    (q : Straight K z a b r s) {l : LineParam} (onW : second K z ∈ through K l)
    (zero : increase K l z.1 h = 0) (k : Time) :
    0 < ahead (first K z) (travel K (z,h)) (second K z) (direction K z) k := by
  obtain ⟨c,cp,hc⟩ := q.positive_scalar onW zero
  have kv : 0 < 1-k.val + k.val*c := by
    rcases k.property.1.eq_or_lt with e|p
    · rw [← e]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr k.property.2) (mul_pos p cp)
  unfold ahead
  rw [vector_multiple hc,scalar_direction K q.positive z,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,direction_norm K q.positive z,one_pow,mul_one]
  exact mul_pos kv (norm_pos_iff.mpr (secant_nonzero K q.positive z))

/-- A continuous switch, off below 0 and fully on above 1. -/
def switch (x : ℝ) := max 0 (min 1 x)

def weight (δ σ a : ℝ) (v : Space) :=
  switch (a/δ - 1) * switch (2 - ‖v‖/σ)

theorem small {δ σ a : ℝ} (hs : 0 < σ) (v : Space) :
    ‖weight δ σ a v • v‖ ≤ 2*σ := by
  have nn (x : ℝ) : 0 ≤ switch x := le_max_left _ _
  have ub (x : ℝ) : switch x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have bound : weight δ σ a v ≤ 1 := mul_le_one₀ (ub _) (nn _) (ub _)
  rw [norm_smul_of_nonneg (show 0 ≤ weight δ σ a v from mul_nonneg (nn _) (nn _))]
  rcases le_total ‖v‖ (2*σ) with h|h
  · exact (mul_le_of_le_one_left (norm_nonneg _) bound).trans h
  have hz : switch (2 - ‖v‖/σ) = 0 :=
    max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr ((le_div_iff₀ hs).mpr h)))
  rw [weight,hz,mul_zero,zero_mul]; positivity

theorem full {δ σ a : ℝ} (hd : 0 < δ) (hs : 0 < σ) {v : Space}
    (ha : 2*δ ≤ a) (hv : ‖v‖ ≤ σ) : weight δ σ a v = 1 := by
  have on (x : ℝ) (h : 1 ≤ x) : switch x = 1 := by
    rw [switch,min_eq_left h,max_eq_right zero_le_one]
  rw [weight,on _ (by linarith [(le_div_iff₀ hd).mpr ha]),
    on _ (by linarith [(div_le_one hs).mpr hv]),one_mul]

def change (δ σ : ℝ) (A U W Z u : Space) (k m r p μ : ℝ) (e : Point) :=
  let v := sample δ A U W Z k m r p μ e - (W + r • u)
  W + r • u + weight δ σ (ahead A U W u k) v • v

theorem close {δ σ : ℝ} (hs : 0 < σ) (A U W Z u : Space) (k m r p μ : ℝ) (e : Point) :
    dist (change δ σ A U W Z u k m r p μ e) (W + r • u) ≤ 2*σ := by
  rw [dist_eq_norm,change,add_sub_cancel_left]
  exact small hs _

theorem exact_change {δ σ : ℝ} (hd : 0 < δ) (hs : 0 < σ) {A U W Z u : Space}
    {k m r p μ : ℝ} {e : Point} (ha : 2*δ ≤ ahead A U W u k)
    (hv : dist (sample δ A U W Z k m r p μ e) (W + r • u) ≤ σ) :
    change δ σ A U W Z u k m r p μ e = sample δ A U W Z k m r p μ e := by
  rw [dist_eq_norm] at hv
  rw [change,full hd hs ha hv,one_smul,add_sub_cancel]

theorem parallel_sample {δ : ℝ} {A U W Z u : Space} {k : ℝ} (m r : ℝ)
    (unit : ‖u‖ = 1) (par : vector A U W k = ahead A U W u k • u)
    (hd : 0 < δ) (ha : δ ≤ ahead A U W u k) :
    sample δ A U W Z k m r 0 0 0 = W + r • u := by
  have hp := hd.trans_le ha
  rw [sample_zero,par,norm_smul_of_nonneg hp.le,unit,mul_one,max_eq_right ha,
    smul_smul,div_mul_cancel₀ _ hp.ne']

/-- On the zero level the clipped ray is always the original one.
Even a collinear starting point beyond W causes no problem. -/
theorem change_zero {δ : ℝ} (hd : 0 < δ) (σ m r : ℝ) {A U W Z u : Space}
    {k : ℝ} (unit : ‖u‖ = 1) (par : vector A U W k = ahead A U W u k • u) :
    change δ σ A U W Z u k m r 0 0 0 = W + r • u := by
  rcases le_total δ (ahead A U W u k) with h|h
  · simp [change,parallel_sample m r unit par hd h]
  have off : switch (ahead A U W u k / δ - 1) = 0 :=
    max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr ((div_le_one hd).mpr h)))
  simp only [change,weight,off,zero_mul,zero_smul,add_zero]

end
end Tame.Ray.Split
end

/-! ## Tame.ContinuousChange -/
section

/-!
# Continuity and exact stations of the switched ray
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set
open scoped RealInnerProductSpace
noncomputable section

variable {X : Type*} [TopologicalSpace X] {A U W Z u : X → Space}
    {k m r p μ : X → ℝ} {e : X → Point} {δ σ : ℝ}

theorem vector_cont (a : Continuous A) (b : Continuous U) (c : Continuous W)
    (hk : Continuous k) : Continuous (fun x => vector (A x) (U x) (W x) (k x)) :=
  c.sub (((continuous_const.sub hk).smul a).add (hk.smul b))

theorem ahead_cont (a : Continuous A) (b : Continuous U) (c : Continuous W)
    (d : Continuous u) (hk : Continuous k) :
    Continuous (fun x => ahead (A x) (U x) (W x) (u x) (k x)) :=
  (vector_cont a b c hk).inner d

theorem sample_cont (hd : 0 < δ) (a : Continuous A) (b : Continuous U)
    (c : Continuous W) (d : Continuous Z) (hk : Continuous k) (hm : Continuous m)
    (hr : Continuous r) (hp : Continuous p) (hμ : Continuous μ) (he : Continuous e) :
    Continuous (fun x => sample δ (A x) (U x) (W x) (Z x) (k x) (m x) (r x) (p x) (μ x) (e x)) := by
  have hs : Continuous (fun x => station δ (A x) (U x) (W x) (k x) (r x)) :=
    continuous_const.add (hr.div (continuous_const.max (vector_cont a b c hk).norm)
      (fun _ => (lt_of_lt_of_le hd (le_max_left _ _)).ne'))
  let q (x : X) := model (k x) (m x) (μ x) (station δ (A x) (U x) (W x) (k x) (r x)) + e x
  have hq : Continuous q :=
    (hs.prodMk ((hm.mul ((hμ.mul hs).sub ((hμ.mul (hs.sub continuous_const)).div_const _))).prodMk
      (((continuous_const.mul hk).sub continuous_const).mul (hs.sub continuous_const)))).add he
  simp only [sample,frameMap_apply]
  have mid := (a.add b).const_smul (1/2 : ℝ)
  exact mid.add (((hq.fst.smul ((((continuous_const.sub hp).smul c).add (hp.smul d)).sub mid)).add
    (hq.snd.fst.smul (d.sub c))).add (hq.snd.snd.smul ((a.sub b).const_smul (1/2 : ℝ))))

theorem change_cont (hd : 0 < δ) (σ : ℝ) (a : Continuous A) (b : Continuous U)
    (c : Continuous W) (d : Continuous Z) (du : Continuous u) (hk : Continuous k) (hm : Continuous m)
    (hr : Continuous r) (hp : Continuous p) (hμ : Continuous μ) (he : Continuous e) :
    Continuous (fun x => change δ σ (A x) (U x) (W x) (Z x) (u x) (k x) (m x)
      (r x) (p x) (μ x) (e x)) := by
  have st := c.add (hr.smul du)
  have v := (sample_cont hd a b c d hk hm hr hp hμ he).sub st
  have sw {f : X → ℝ} (h : Continuous f) : Continuous (fun x => switch (f x)) :=
    continuous_const.max (continuous_const.min h)
  have ha := ahead_cont a b c du hk
  exact st.add (((sw ((ha.div_const δ).sub continuous_const)).mul
    (sw (continuous_const.sub (v.norm.div_const σ)))).smul v)

theorem ahead_le (A U W u : Space) (k : ℝ) (unit : ‖u‖ = 1) :
    ahead A U W u k ≤ ‖vector A U W k‖ := by
  simpa only [unit,mul_one] using! real_inner_le_norm (vector A U W k) u

theorem increase_cont {K : Knot} {l : X → LineParam} {a h : X → ℝ}
    (cl : Continuous l) (ca : Continuous a) (ch : Continuous h) :
    Continuous (fun x => increase K (l x) (a x) (h x)) := by
  have c := (line_normalization K)
  have d := c.comp (cl.prodMk (ca.add ch))
  have e' := c.comp (cl.prodMk ca)
  exact d.sub e'

end
end Tame.Ray.Split
end

/-! ## Tame.ColorPair -/
section

/-!
# Two model rays on the augmented annulus

The box width w controls the two time gaps. It is independent of the
denominator cutoff c and the displacement cutoff η. The two perturbations
can depend on the entire base and on the station.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

variable {τ w : ℝ}

def offset (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ) (i : Bool) : Time :=
  ⟨gap w x i, hw.le.trans (gap_mem hw' x i).1,
    (gap_mem hw' x i).2.trans (sub_le_self _ hw.le)⟩

theorem offset_pos (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ) (i : Bool) :
    0 < (offset hw hw' x i).val := hw.trans_le (gap_mem hw' x i).1

def tip (K : Knot) (z : Base τ) (j : Time) :=
  K.curve (z.1.val + z.2.val + j.val)

def leanU (κ : Time) (i : Bool) := if i then κ.val else 1-κ.val
def side (i : Bool) : ℝ := if i then -1 else 1

abbrev Errors (τ : ℝ) := Bool → FrameBase τ → ℝ → Point

def pair (K : Knot) (hw : 0 < w) (hw' : w < 1/2)
    (c η p μ : ℝ) (κ : Time) (E : Errors τ) (i : Bool) (x : FrameBase τ) (r : ℝ) :=
  change c η (first K x.1) (travel K (x.1,offset hw hw' x false))
    (second K x.1) (tip K x.1 (offset hw hw' x true)) (direction K x.1)
    (leanU κ i) (side i) r p μ (E i x r)

variable (K : Knot) {c η : ℝ} (hw : 0 < w) (hw' : w < 1/2)
    (p μ : ℝ) (κ : Time) (E : Errors τ)

theorem pair_cont (ht : 0 < τ) (hc : 0 < c) (η : ℝ)
    (ce : ∀ i, Continuous (E i).uncurry) (i : Bool) :
    Continuous (pair K hw hw' c η p μ κ E i).uncurry := by
  have a : Continuous (fun x : FrameBase τ => first K x.1) :=
    K.continuous.comp continuous_fst.fst.subtype_val
  have u : Continuous (fun x : FrameBase τ => travel K (x.1,offset hw hw' x false)) :=
    K.continuous.comp (continuous_fst.fst.subtype_val.add (gap_continuous w false))
  have b : Continuous (fun x : FrameBase τ => second K x.1) :=
    K.continuous.comp (continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val)
  have z : Continuous (fun x : FrameBase τ => tip K x.1 (offset hw hw' x true)) :=
    K.continuous.comp ((continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val).add
      (gap_continuous w true))
  have d : Continuous (fun x : FrameBase τ => direction K x.1) :=
    ((b.sub a).norm.inv₀ fun x => norm_ne_zero_iff.mpr (secant_nonzero K ht x.1)).smul (b.sub a)
  exact change_cont hc η (a.comp continuous_fst) (u.comp continuous_fst)
    (b.comp continuous_fst) (z.comp continuous_fst) (d.comp continuous_fst)
    continuous_const continuous_const continuous_snd continuous_const continuous_const (ce i)

theorem pair_periodic (c η : ℝ) (se : ∀ i d u, E i (topEdge d,u) = E i (bottom d,u))
    (i : Bool) (d : Icc τ (1-τ)) (u : Bool → Time) :
    pair K hw hw' c η p μ κ E i (topEdge d,u) =
      pair K hw hw' c η p μ κ E i (bottom d,u) := by
  have a : first K (topEdge d) = first K (bottom d) := by
    simpa [first,topEdge,bottom] using K.periodic 0
  have b : second K (topEdge d) = second K (bottom d) := by
    simpa [second,topEdge,bottom,add_comm] using K.periodic d.val
  have dir : direction K (topEdge d) = direction K (bottom d) := by
    rw [direction,direction,a,b]
  have next (j : Bool) :
      K.curve (start (topEdge d,u) j + gap w (topEdge d,u) j) =
      K.curve (start (bottom d,u) j + gap w (bottom d,u) j) := by
    rw [start_seam,add_right_comm,K.periodic]
    rfl
  have red : travel K (topEdge d,offset hw hw' (topEdge d,u) false) =
      travel K (bottom d,offset hw hw' (bottom d,u) false) := next false
  have blue : tip K (topEdge d) (offset hw hw' (topEdge d,u) true) =
      tip K (bottom d) (offset hw hw' (bottom d,u) true) := next true
  funext r
  simp only [pair,a,b,dir,red,blue,se]

theorem anchor_wz (x : FrameBase τ) :
    K.curve (wz K hw hw' x).1 = second K x.1 :=
  knot_fract K (x.1.1.val + x.1.2.val)

end
end Tame.Ray.Split
end

/-! ## Tame.SupportRecord -/
section

/-!
# Three local supporting contacts of a rank-two plane

The one-sided contacts include any points having whole neighborhoods in
the plane. Each selected contact may use either weak side independently.
-/
namespace Tame.Lift.Record
open Model Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

def AtMostTwoSided : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    R.TwoSided i → R.TwoSided j → R.TwoSided k → False

/-- At a contact missing one sign, the entire nearby curve lies in a
closed half-space. This uses the neighborhood filter, with no regularity
or isolation of the zeros. -/
theorem weak_side (r : Fin 6) (h : ¬ R.TwoSided (cyclicIndex r)) :
    (∀ᶠ u in 𝓝 (R.t r), R.a ≤ R.H (K.curve u)) ∨
    (∀ᶠ u in 𝓝 (R.t r), R.H (K.curve u) ≤ R.a) := by
  have offers {s : ℝ} (hs : R.Occurs r s) : R.Offers (cyclicIndex r) s := by
    intro j e
    rwa [cyclicIndex_bijective.1 e]
  by_cases hp : R.Occurs r 1
  · have hn : ¬ R.Occurs r (-1) := fun hn => h ⟨offers hp, offers hn⟩
    left
    filter_upwards [not_frequently.mp hn] with u hu
    simpa only [mul_neg_one, not_lt, neg_nonpos, sub_nonneg] using hu
  · right
    filter_upwards [not_frequently.mp hp] with u hu
    simpa only [mul_one, not_lt, sub_nonpos] using hu

/-- Of four one-sided vertices, three span the plane. If the first
three are collinear, exchange the third with the fourth. -/
theorem supporting_triple (exchange : R.SpanExchange) (few : R.AtMostTwoSided) :
    ∃ i j k, ¬ R.TwoSided i ∧ ¬ R.TwoSided j ∧ ¬ R.TwoSided k ∧
      Transverse R.P R.n i j k := by
  classical
  let S := Finset.univ.filter R.TwoSided
  have mem (i) : i ∈ S ↔ R.TwoSided i := by simp [S]
  have card : S.card ≤ 2 := by
    by_contra! gt
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp gt
    exact few i j k ij ik jk ((mem _).mp hi) ((mem _).mp hj) ((mem _).mp hk)
  have four : 3 < Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,ik,il,jk,jl,kl⟩ := Finset.three_lt_card.mp four
  simp only [Finset.mem_compl, mem] at hi hj hk hl
  by_cases span : Transverse R.P R.n i j k
  · exact ⟨i,j,k,hi,hj,hk,span⟩
  exact ⟨i,j,l,hi,hj,hl,exchange i j k l ij ik il jk jl kl span⟩

/-- The record plane satisfies the three-contact criterion used to
count the possible planes. The three times are in traversal coordinates. -/
theorem support_plane (hb : b ≠ 0) (hd : d ≠ 0) (sec : Sectors (changed p b d v w))
    (rank : R.RankTwo) (few : R.AtMostTwoSided) :
    ∃ (H : Space →L[ℝ] ℝ) (a : ℝ) (t : Fin 3 → ℝ) (n : Space),
      {x | R.H x = R.a} = {x | H x = a} ∧ H n = 1 ∧
      Submodule.span ℝ {K.curve (t 1) - K.curve (t 0), K.curve (t 2) - K.curve (t 0), n} = ⊤ ∧
      (∀ i, H (K.curve (t i)) = a) ∧
      ∀ i, (∀ᶠ u in 𝓝 (t i), a ≤ H (K.curve u)) ∨
           (∀ᶠ u in 𝓝 (t i), H (K.curve u) ≤ a) := by
  obtain ⟨i,j,k,hi,hj,hk,span⟩ := R.supporting_triple (R.spanExchange hb hd sec rank) few
  obtain ⟨r,rfl⟩ := cyclicIndex_bijective.2 i
  obtain ⟨s,rfl⟩ := cyclicIndex_bijective.2 j
  obtain ⟨q,rfl⟩ := cyclicIndex_bijective.2 k
  let order : Fin 3 → Fin 6 := ![r,s,q]
  refine ⟨⟨R.H, R.H.continuous_of_finiteDimensional⟩, R.a, R.t ∘ order, R.n,
    rfl, R.unit, ?_, ?_, ?_⟩
  · unfold Transverse at span
    simp only [R.at_time] at span
    exact span
  · intro i
    change R.H (K.curve (R.t (order i))) = R.a
    rw [← R.at_time]
    exact R.plane _
  · intro i
    apply R.weak_side (order i)
    fin_cases i
    · exact hi
    · exact hj
    · exact hk

end
end Tame.Lift.Record
end

/-! ## Tame.RecordCases -/
section

/-!
# Where a two-hit configuration can lie

The separation and collinearity tests below only involve the original
points. In particular, neither test asks for a choice of normal or plane.
-/
namespace Tame.Lift
open Set Model
noncomputable section

def OnLine (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∀ r, K.curve (t r) - K.curve (t 0) ∈ Submodule.span ℝ {K.curve (t 1) - K.curve (t 0)}

variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

theorem Record.onLine_of_not_rank (low : ¬ R.RankTwo) : OnLine K R.t := by
  intro r
  have diff : cyclicIndex 0 ≠ cyclicIndex 1 := cyclicIndex_bijective.injective.ne (by decide)
  have mem := R.axis_of_not_transverse (k := cyclicIndex r) diff (fun h => low ⟨_,_,_,h⟩)
  simpa only [Record.Axis,R.at_time] using mem

theorem Record.support_if_few (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (few : R.AtMostTwoSided) :
    ∃ P ∈ Support.planes K, ∀ i, K.curve (R.t i) ∈ P := by
  refine ⟨{x | R.H x = R.a}, R.support_plane hb.ne' hd.ne' sec rank few, ?_⟩
  intro i
  rw [← R.at_time]
  exact R.plane _

end
end Tame.Lift
end

/-! ## Tame.SignedSlide -/
section

/-!
# The signed-column lemma by a maximal straight motion

A kernel vector supported on the three fixed labels gives simultaneous
motions along a line. Its overall sign is chosen to keep two labels
separated. The third, in another component, cannot meet either of them.
The new six points still arise by affine projection, so straightness applies
again at a farthest position and forces a strictly farther position.
-/

namespace Tame.Lift.Record
open Model Set Filter Topology
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

private theorem rates (hb : b ≠ 0) (hd : d ≠ 0) (sec : Sectors (changed p b d v w))
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ (c : Fin 6 → ℝ) (a : Space →ᵃ[ℝ] ℝ), c i ≤ c j ∧
      (∀ r, a (modelSpaceVertex p v w r) = c r) ∧
      ∀ r, c r ≠ 0 ↔ r = i ∨ r = j ∨ r = k := by
  obtain ⟨_,_,dep⟩ := choose_signs sec.ordered ij ik jk (fun _ => 0)
  let B := Classical.choice dep
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd B.kernel
  let ξ : ℝ := if B.height i ≤ B.height j then 1 else -1
  have ne : ξ ≠ 0 := by unfold ξ; split <;> norm_num
  refine ⟨fun r => ξ * B.height r,ξ • a,?_,?_,?_⟩
  · dsimp [ξ]; split <;> linarith
  · intro r
    change ξ * a _ = _
    rw [ha]
  · intro r
    rw [Ne, mul_eq_zero, or_iff_right ne]
    constructor
    · intro h
      by_contra! bad
      exact h (B.support r bad.1 bad.2.1 bad.2.2)
    · rintro (rfl|rfl|rfl)
      · exact B.ne_u
      · exact B.ne_v
      · exact B.ne_w

private theorem complement {sg : Fin 6 → ℝ} {u y z : Fin 6}
    (D : Dependence (changed p b d v w) sg u y z)
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0) (r : Fin 6) :
    D.height r = 0 ↔ r = i ∨ r = j ∨ r = k := by
  have nu (r) (h : D.height r = 0) : r ≠ u := by rintro rfl; exact D.ne_u h
  have ny (r) (h : D.height r = 0) : r ≠ y := by rintro rfl; exact D.ne_v h
  have nz (r) (h : D.height r = 0) : r ≠ z := by rintro rfl; exact D.ne_w h
  have eq : ({i,j,k,u,y,z} : Finset (Fin 6)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [ij,ik,jk,nu i hi,nu j hj,nu k hk,ny i hi,ny j hj,ny k hk,
      nz i hi,nz j hj,nz k hk,D.uv,D.uw,D.vw]
  constructor
  · intro h
    have mem : r ∈ ({i,j,k,u,y,z} : Finset (Fin 6)) := eq.symm ▸ Finset.mem_univ r
    simpa [nu r h,ny r h,nz r h] using mem
  · rintro (rfl|rfl|rfl) <;> assumption

private theorem moving_span {Q : Fin 6 → Space} {i j u : Fin 6}
    (span : Transverse R.P R.n i j u)
    {a b : ℝ} (ha : a ≠ 0)
    (hj : Q j - Q i = a • (R.P j - R.P i))
    (hu : R.P u - R.P i = Q u - Q i + b • (R.P j - R.P i)) :
    Transverse Q R.n i j u := by
  let M := Submodule.span ℝ {Q j - Q i,Q u - Q i,R.n}
  have jmem : R.P j - R.P i ∈ M := by
    apply (M.smul_mem_iff ha).mp
    rw [← hj]; exact Submodule.subset_span (by simp)
  have umem : R.P u - R.P i ∈ M := by
    rw [hu]
    exact M.add_mem (Submodule.subset_span (by simp)) (M.smul_mem b jmem)
  have nmem : R.n ∈ M := Submodule.subset_span (by simp)
  change M = ⊤
  apply top_unique
  unfold Transverse at span
  rw [← span]
  exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨jmem,Set.insert_subset_iff.mpr
    ⟨umem,Set.singleton_subset_iff.mpr nmem⟩⟩)

private theorem distinct_moving {Q : Fin 6 → Space} {i j k : Fin 6}
    (pair : Q i ≠ Q j)
    (isolated : connectedComponentIn (R.lineSection i j) (R.P k) ≠
      connectedComponentIn (R.lineSection i j) (R.P i) ∧
      connectedComponentIn (R.lineSection i j) (R.P k) ≠
      connectedComponentIn (R.lineSection i j) (R.P j))
    (keep : ∀ r, r = i ∨ r = j ∨ r = k →
      Q r ∈ connectedComponentIn (R.lineSection i j) (R.P r)) :
    InjOn Q {r | r = i ∨ r = j ∨ r = k} := by
  have ki : Q k ≠ Q i := by
    intro e
    apply isolated.1
    rw [connectedComponentIn_eq (keep k (by simp)),connectedComponentIn_eq (keep i (by simp)),e]
  have kj : Q k ≠ Q j := by
    intro e
    apply isolated.2
    rw [connectedComponentIn_eq (keep k (by simp)),connectedComponentIn_eq (keep j (by simp)),e]
  rintro r hr s hs e
  rcases hr with h|h|h <;> subst r <;> rcases hs with a|a|a <;> subst s <;> try rfl
  · exact (pair e).elim
  · exact (ki e.symm).elim
  · exact (pair e.symm).elim
  · exact (kj e.symm).elim
  · exact (ki e).elim
  · exact (kj e).elim

private theorem near_on_axis (S : Record K p v w)
    (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : S.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → S.Offers r (sg r)) (no : ¬ Minor.HasCertificate K)
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0)
    (axis : ∀ r, D.height r = 0 → S.P r - R.P i ∈ R.Axis i j)
    (m : Fin 6) (hm : D.height (cyclicIndex m) = 0) :
    ∀ᶠ a in 𝓝 (S.t m), K.curve a ∈ R.lineSection i j ∧
      K.curve a - K.curve (S.t m) ∈ R.Axis i j := by
  have aux (r s : Fin 6) (rs : r ≠ s) (rm : r ≠ cyclicIndex m) (sm : s ≠ cyclicIndex m)
      (hr : D.height r = 0) (hs : D.height s = 0) :
      ∀ᶠ a in 𝓝 (S.t m), K.curve a - R.P i ∈ R.Axis i j := by
    filter_upwards [S.straight_near_fixed model hb hd sec rank D sides no m rs rm sm hr hs hm]
      with a ha
    have dir : S.P s - S.P r ∈ R.Axis i j := by
      simpa using (R.Axis i j).sub_mem (axis s hs) (axis r hr)
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp ha
    have h := (R.Axis i j).smul_mem c dir
    rw [e] at h
    simpa using (R.Axis i j).add_mem h (axis r hr)
  have ev : ∀ᶠ a in 𝓝 (S.t m), K.curve a - R.P i ∈ R.Axis i j := by
    by_cases e : i = cyclicIndex m
    · exact aux j k jk (e ▸ ij.symm) (e ▸ ik.symm) hj hk
    by_cases f : j = cyclicIndex m
    · exact aux i k ik e (f ▸ jk.symm) hi hk
    exact aux i j ij e f hi hj
  filter_upwards [ev] with a ha
  refine ⟨⟨⟨a,rfl⟩,ha⟩,?_⟩
  rw [← S.at_time]
  simpa using (R.Axis i j).sub_mem ha (axis _ hm)

/-- The signed-column lemma with the isolated fixed label named explicitly. -/
theorem signed_columns (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r))
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : D.height i = 0) (hj : D.height j = 0) (hk : D.height k = 0)
    (isolated : connectedComponentIn (R.lineSection i j) (R.P k) ≠
      connectedComponentIn (R.lineSection i j) (R.P i) ∧
      connectedComponentIn (R.lineSection i j) (R.P k) ≠
      connectedComponentIn (R.lineSection i j) (R.P j)) : Minor.HasCertificate K := by
  by_contra no
  have fail := R.fixed_collinear model hb hd D sides no hi hj hk
  have nu (r) (h : D.height r = 0) : r ≠ u := by rintro rfl; exact D.ne_u h
  have span := R.spanExchange hb hd sec rank i j k u ij ik (nu i hi) jk (nu j hj) (nu k hk) fail
  obtain ⟨F,_,_,hf,_,_,ax,_⟩ :=
    R.planar_completion model hb hd sec rank D ij ik jk hi hj hk fail
  have axis (r) : R.P r - R.P i ∈ R.Axis i j ↔ D.height r = 0 := by
    rw [ax _ (R.plane r),hf]
  let V := R.P j - R.P i
  have nv : V ≠ 0 := sub_ne_zero.mpr (R.injective.ne ij.symm)
  obtain ⟨c,a,le,ae,ce⟩ := rates hb hd sec ij ik jk
  have mv (r) : c r ≠ 0 ↔ D.height r = 0 :=
    (ce r).trans (complement D ij ik jk hi hj hk r).symm
  have rest (r) (hr : D.height r ≠ 0) : c r = 0 := by
    by_contra h
    exact hr ((mv r).mp h)
  obtain ⟨l,el⟩ := cyclicIndex_bijective.2 u
  obtain ⟨m,em⟩ := cyclicIndex_bijective.2 i
  have initial (r) (h : (c ∘ cyclicIndex) r ≠ 0) : K.curve (R.t r) ∈ R.lineSection i j := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rw [← R.at_time]
    exact (axis _).mpr ((mv _).mp h)
  have fixed : (c ∘ cyclicIndex) l = 0 := by rw [Function.comp_apply,el]; exact rest _ D.ne_u
  have moves : (c ∘ cyclicIndex) m ≠ 0 := by rw [Function.comp_apply,em]; exact (mv _).mpr hi
  obtain ⟨x,q,s,maxq⟩ := Slide.maximum R.ord R.width nv (R.closed_lineSection i j) initial fixed moves
  let Q (r) := R.P r + (q * c r) • V
  have same (r) (hr : D.height r ≠ 0) : Q r = R.P r := by simp [Q,rest r hr]
  have atX (r) : Q (cyclicIndex r) = K.curve (x r) := by
    rw [s.point,← R.at_time]; rfl
  have keep (r) (h : r = i ∨ r = j ∨ r = k) :
      Q r ∈ connectedComponentIn (R.lineSection i j) (R.P r) := by
    obtain ⟨r,rfl⟩ := cyclicIndex_bijective.2 r
    rw [atX,R.at_time]
    exact s.contact r ((ce _).mpr h)
  have move_axis (r) : Q r - R.P i ∈ R.Axis i j ↔ D.height r = 0 := by
    have dir : V ∈ R.Axis i j := Submodule.subset_span (by simp [V])
    have eq : Q r - R.P i = R.P r - R.P i + (q*c r) • V := by unfold Q; abel
    rw [eq,(R.Axis i j).add_mem_iff_left ((R.Axis i j).smul_mem _ dir),axis]
  have pos : 0 < 1 + q*(c j - c i) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg s.forward (sub_nonneg.mpr le))
  have eq : Q j - Q i = (1 + q*(c j - c i)) • V := by unfold Q V; module
  have pair : Q i ≠ Q j := by
    apply Ne.symm
    apply sub_ne_zero.mp
    rw [eq]
    exact smul_ne_zero pos.ne' nv
  have inj : Function.Injective Q := by
    intro r t e
    have iff : D.height r = 0 ↔ D.height t = 0 := by rw [← move_axis,← move_axis,e]
    by_cases h : D.height r = 0
    · exact R.distinct_moving pair isolated keep ((ce _).mp ((mv _).mpr h))
        ((ce _).mp ((mv _).mpr (iff.mp h))) e
    · rw [same r h,same t (mt iff.mpr h)] at e
      exact R.injective e
  have curve_inj : Function.Injective (K.curve ∘ x) := by
    intro r t e
    apply cyclicIndex_bijective.1
    apply inj
    rw [atX,atX]; exact e
  obtain ⟨ord,width⟩ := s.strict curve_inj
  let f := R.f + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (q • V)).toAffineMap.comp a
  have proj (r) : f (modelSpaceVertex p v w r) = Q r := by
    change R.f _ + a (modelSpaceVertex p v w r) • (q • V) = _
    rw [R.projection,ae]
    unfold Q
    module
  have plane (r) : R.H (Q r) = R.a := by simp [Q,V,R.plane]
  let S : Record K p v w := ⟨x,ord,width,Q,atX,f,proj,R.H,R.a,R.n,R.unit,plane⟩
  have rank' : S.RankTwo := by
    refine ⟨i,j,u,R.moving_span span pos.ne' eq (b := q*c i) ?_⟩
    change R.P u - R.P i = Q u - Q i + (q*c i) • V
    rw [same u D.ne_u]
    unfold Q
    abel
  have sides' (r) (h : D.height r ≠ 0) : S.Offers r (sg r) := by
    intro t e
    have e' : (c ∘ cyclicIndex) t = 0 := by rw [Function.comp_apply,e]; exact rest _ h
    change ∃ᶠ a in 𝓝 (x t), 0 < (R.H (K.curve a) - R.a) * sg r
    rw [s.anchor t e']
    exact sides r h t e
  obtain ⟨y,r,lt,st⟩ := s.advance ord width nv (fun m h =>
    R.near_on_axis S model hb hd sec rank' D sides' no ij ik jk hi hj hk
      (fun r => (move_axis r).mpr) m ((mv _).mp h))
  exact lt.not_ge (maxq y r st)

end
end Tame.Lift.Record
end

/-! ## Tame.SupportColumns -/
section

/-!
# From signed columns to supporting planes

At three two-sided vertices every cofactor sign is available. The signs
need only occur in arbitrarily small neighborhoods of the three times.
-/
namespace Tame.Lift.Record
open Model
noncomputable section
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

/-- The three minors give a dependence with every required sign
available on the curve. -/
theorem dependence_of_twoSided (sec : Sectors (changed p b d v w))
    {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : R.TwoSided i) (hj : R.TwoSided j) (hk : R.TwoSided k) :
    ∃ (sg : Fin 6 → ℝ) (D : Dependence (changed p b d v w) sg i j k),
      ∀ r, D.height r ≠ 0 → R.Offers r (sg r) := by
  obtain ⟨sg, _, ⟨D⟩⟩ := choose_signs sec.ordered ij ik jk (fun _ => 0)
  refine ⟨sg, D, ?_⟩
  intro r ne
  by_cases ri : r = i
  · subst r
    exact R.either_sign hi D.su
  by_cases rj : r = j
  · subst r
    exact R.either_sign hj D.sv
  by_cases rk : r = k
  · subst r
    exact R.either_sign hk D.sw
  exact (ne (D.support r ri rj rk)).elim

private theorem same_line {i j x y : Fin 6} (xy : x ≠ y)
    (base : R.P x - R.P i ∈ R.Axis i j) (dir : R.P y - R.P x ∈ R.Axis i j) :
    R.lineSection x y = R.lineSection i j := by
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp dir
  have ne : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e
    exact xy (R.injective (sub_eq_zero.mp e.symm).symm)
  have axes : R.Axis i j = R.Axis x y :=
    Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 a ne,e⟩
  ext X
  simp only [lineSection,Set.mem_setOf,← axes]
  apply and_congr_right
  intro _
  constructor
  · intro h
    simpa only [sub_add_sub_cancel] using (R.Axis i j).add_mem h base
  · intro h
    simpa only [sub_sub_sub_cancel_right] using (R.Axis i j).sub_mem h base

/-- Select the two fixed points whose separation may need protection
when sliding. The third fixed point is in a different component from each. -/
theorem separated_fixed (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sep : R.NoTriple)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r)) (no : ¬ Minor.HasCertificate K) :
    ∃ i j k : Fin 6, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      D.height i = 0 ∧ D.height j = 0 ∧ D.height k = 0 ∧
      connectedComponentIn (R.lineSection i j) (R.P k) ≠
        connectedComponentIn (R.lineSection i j) (R.P i) ∧
      connectedComponentIn (R.lineSection i j) (R.P k) ≠
        connectedComponentIn (R.lineSection i j) (R.P j) := by
  have card : 2 < ({u,y,z} : Finset (Fin 6))ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have h : ({u,y,z} : Finset (Fin 6)).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp card
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj hk
  have zi := D.support i hi.1 hi.2.1 hi.2.2
  have zj := D.support j hj.1 hj.2.1 hj.2.2
  have zk := D.support k hk.1 hk.2.1 hk.2.2
  have fail := R.fixed_collinear model hb hd D sides no zi zj zk
  have mk := R.axis_of_not_transverse ij fail
  have mj : R.P j - R.P i ∈ R.Axis i j := Submodule.subset_span (by simp)
  let C (r) := connectedComponentIn (R.lineSection i j) (R.P r)
  have separate : ¬ (C i = C j ∧ C i = C k) := sep i j k ij ik jk mk
  by_cases ki : C k = C i
  · have ji : C j ≠ C i := fun h => separate ⟨h.symm,ki.symm⟩
    refine ⟨i,k,j,ik,ij,jk.symm,zi,zk,zj,?_⟩
    rw [R.same_line ik (by simp) mk]
    exact ⟨ji,fun e => ji (e.trans ki)⟩
  by_cases kj : C k = C j
  · have dir : R.P k - R.P j ∈ R.Axis i j := by
      simpa only [sub_sub_sub_cancel_right] using (R.Axis i j).sub_mem mk mj
    refine ⟨j,k,i,jk,ij.symm,ik.symm,zj,zk,zi,?_⟩
    rw [R.same_line jk mj dir]
    exact ⟨fun e => ki (kj.trans e.symm),Ne.symm ki⟩
  exact ⟨i,j,k,ij,ik,jk,zi,zj,zk,ki,kj⟩

/-- The geometric separation of straight components allows the fixed
vertices to be relabeled so the sliding argument applies. -/
theorem signed_columns_of_no_triple (model : ModelCertificate p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (sep : R.NoTriple)
    {sg : Fin 6 → ℝ} {u y z : Fin 6} (D : Dependence (changed p b d v w) sg u y z)
    (sides : ∀ r, D.height r ≠ 0 → R.Offers r (sg r)) : Minor.HasCertificate K := by
  by_contra no
  obtain ⟨i,j,k,ij,ik,jk,hi,hj,hk,isolated⟩ :=
    R.separated_fixed model hb hd sep D sides no
  exact no (R.signed_columns model hb hd sec rank D sides ij ik jk hi hj hk isolated)

/-- For a rank-two record with the straight-component separation
property, three two-sided vertices would give an inscribed trefoil. -/
theorem atMostTwoSided (hb : 0 < b) (hd : 0 < d)
    (sec : Sectors (changed p b d v w)) (rank : R.RankTwo) (sep : R.NoTriple)
    (no : ¬ Minor.HasCertificate K) : R.AtMostTwoSided := by
  intro i j k ij ik jk hi hj hk
  obtain ⟨sg,D,sides⟩ := R.dependence_of_twoSided sec ij ik jk hi hj hk
  exact no (R.signed_columns_of_no_triple (model_certificate hb hd sec) hb.ne' hd.ne'
    sec rank sep D sides)

end
end Tame.Lift.Record
end

/-! ## Tame.FrameImage -/
section

/-!
# The gap coordinate as a function of the four spatial vertices

The growth of a directed gap is independent of the chosen lift of its
starting parameter. The quotient by equality of the four vertices thus
retains a continuous scalar even at the seam of the annulus.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

def vertices (w : ℝ) (x : FrameBase τ) : Fin 4 → Space :=
  ![first K x.1, K.curve (x.1.1.val + gap w x false), second K x.1,
    K.curve (x.1.1.val + x.1.2.val + gap w x true)]

def clock (w : ℝ) (x : FrameBase τ) : Fin 4 → ℝ :=
  ![start x false,start x false + gap w x false,start x true,start x true + gap w x true]

theorem clock_continuous (w : ℝ) (j : Fin 4) :
    Continuous (fun x : FrameBase τ => clock w x j) := by
  fin_cases j
  · exact start_continuous false
  · exact (start_continuous false).add (gap_continuous w false)
  · exact start_continuous true
  · exact (start_continuous true).add (gap_continuous w true)

theorem clock_vertices (w : ℝ) (x : FrameBase τ) (j : Fin 4) :
    K.curve (clock w x j) = vertices K w x j := by fin_cases j <;> rfl

theorem vertices_continuous (w : ℝ) : Continuous (vertices K (τ := τ) w) := by
  apply continuous_pi
  intro j
  simp_rw [← clock_vertices]
  exact K.continuous.comp (clock_continuous w j)

theorem vertices_seam (w : ℝ) (d : Icc τ (1-τ)) (u : Bool → Time) :
    vertices K w (topEdge d,u) = vertices K w (bottom d,u) := by
  have base (i : Bool) :
      K.curve (start (topEdge d,u) i) = K.curve (start (bottom d,u) i) := by
    rw [start_seam,K.periodic]
  have tip (i : Bool) :
      K.curve (start (topEdge d,u) i + gap w (topEdge d,u) i) =
      K.curve (start (bottom d,u) i + gap w (bottom d,u) i) := by
    rw [start_seam,add_right_comm _ (1 : ℝ),K.periodic]
    rfl
  funext i
  fin_cases i
  · exact base false
  · exact tip false
  · exact base true
  · exact tip true

end
end Tame.Ray.Box
end

/-! ## Tame.SixTimes -/
section

/-!
# From the two split-ray equations to an ordered configuration

The times live in a single lifted turn. The definition of Fit retains
the two exact frame equations, including both perturbations, without
presupposing that the frame is spatial.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section
variable {τ w : ℝ} {K : Knot}

def six (z : Base τ) (a b h j : Time) : Fin 6 → ℝ :=
  ![z.1.val, z.1.val + h.val, z.1.val + a.val, z.1.val + z.2.val,
    z.1.val + z.2.val + j.val, z.1.val + b.val]

theorem six_order {z : Base τ} {a b h j : Time} {σ : ℝ}
    (hs : 0 < σ) (gaps : Gaps z a b σ)
    (ph : 0 < h.val) (pj : 0 < j.val)
    (ha : h.val < a.val) (jb : z.2.val + j.val < b.val) :
    StrictMono (six z a b h j) ∧ six z a b h j 5 < six z a b h j 0 + 1 := by
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,add_lt_add_right (sub_pos.mp (hs.trans_le gaps.2.2.2)) _⟩
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨lt_add_of_pos_right _ ph,add_lt_add_right ha _,
    add_lt_add_right (sub_pos.mp (hs.trans_le gaps.2.1)) _,lt_add_of_pos_right _ pj,
    (add_assoc ..).trans_lt (add_lt_add_right jb _)⟩

def frameIndex : Fin 4 → Fin 6 := ![0,1,3,4]

/-- The frame is read off the six times in the same way at positive
width and at the limiting width zero. -/
theorem frame_at_gaps (K : Knot) (x : FrameBase τ) (a b h j : Time)
    (eh : h.val = gap w x false) (ej : j.val = gap w x true) (i : Fin 4) :
    K.curve (six x.1 a b h j (frameIndex i)) = vertices K w x i := by
  revert i
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨rfl,congrArg (fun t => K.curve (x.1.1.val + t)) eh,rfl,
    congrArg (fun t => K.curve (x.1.1.val+x.1.2.val+t)) ej⟩

theorem six_frame (K : Knot) (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ)
    (a b : Time) (i : Fin 4) :
    K.curve (six x.1 a b (offset hw hw' x false) (offset hw hw' x true) (frameIndex i)) =
    vertices K w x i :=
  frame_at_gaps K x a b _ _ rfl rfl i

structure Fit (K : Knot) (t : Fin 6 → ℝ) (p B D' : ℝ) (v d : Point) : Prop where
  order : StrictMono t
  width : t 5 < t 0 + 1
  separated : SeparatedTriples K (K.curve ∘ t)
  beyondRed : 1 < B
  beyondBlue : 1 < D'
  sectors : Sectors (changed p B D' v d)
  red : knotFrame K t p (toSpace v) = K.curve (t 2)
  blue : knotFrame K t p (toSpace d) = K.curve (t 5)

theorem fit_of_samples {z : Base τ} {a b h j κ : Time} {σ c r s p μ : ℝ} {e f : Point}
    (hs : 0 < σ) (gaps : Gaps z a b σ)
    (ph : 0 < h.val) (pj : 0 < j.val)
    (ha : h.val < a.val) (jb : z.2.val + j.val < b.val)
    (sep : SeparatedTriples K (K.curve ∘ six z a b h j))
    (red : sample c (first K z) (travel K (z,h)) (second K z) (tip K z j)
      (1-κ.val) 1 r p μ e = travel K (z,a))
    (blue : sample c (first K z) (travel K (z,h)) (second K z) (tip K z j)
      κ.val (-1) s p μ f = travel K (z,b)) :
    let u := station c (first K z) (travel K (z,h)) (second K z) (1-κ.val) r
    let v := station c (first K z) (travel K (z,h)) (second K z) κ.val s
    1 < u ∧ 1 < v ∧ Sectors (changed p u v (V μ κ.val u + e) (D μ κ.val v + f)) →
    Fit K (six z a b h j) p u v (V μ κ.val u + e) (D μ κ.val v + f) := by
  intro u v good
  obtain ⟨ord,width⟩ := six_order hs gaps ph pj ha jb
  unfold sample at red blue
  rw [model_red] at red
  rw [model_blue] at blue
  exact ⟨ord,width,sep,good.1,good.2.1,good.2.2,red,blue⟩

variable {t : Fin 6 → ℝ} {p u v : ℝ} {X Y : Point}

theorem Fit.alternative (h : Fit K t p u v X Y) :
    Minor.HasCertificate K ∨ OnLine K t ∨ ∃ P ∈ Support.planes K, ∀ i, K.curve (t i) ∈ P := by
  by_cases no : Minor.HasCertificate K
  · exact Or.inl no
  have hu := zero_lt_one.trans h.beyondRed
  have hv := zero_lt_one.trans h.beyondBlue
  obtain ⟨R,eq,_,_⟩ := (hexagon_or_frame_record K t h.order h.width
    (model_certificate hu hv h.sectors) h.red h.blue).resolve_left no
  have sep : R.NoTriple := by
    apply R.noTriple_of_separated
    intro i j k ij ik jk
    obtain ⟨i,rfl⟩ := cyclicIndex_bijective.surjective i
    obtain ⟨j,rfl⟩ := cyclicIndex_bijective.surjective j
    obtain ⟨k,rfl⟩ := cyclicIndex_bijective.surjective k
    rw [R.at_time,R.at_time,R.at_time,eq]
    exact h.separated i j k (fun e => ij (congrArg _ e)) (fun e => ik (congrArg _ e))
      (fun e => jk (congrArg _ e))
  right
  by_cases rank : R.RankTwo
  · right
    rw [← eq]
    exact R.support_if_few hu hv h.sectors rank
      (R.atMostTwoSided hu hv h.sectors rank sep no)
  left
  rw [← eq]
  exact R.onLine_of_not_rank rank

theorem small_increase {x y l ε : ℝ} (level : x * y = l)
    (hy : y ∈ Icc (3/4 : ℝ) (5/4)) (h : 0 < l) (small : l ≤ ε/2) : |x| < ε := by
  have hp : 0 < x := pos_of_mul_pos_left (level.symm ▸ h) (by linarith [hy.1])
  rw [abs_of_pos hp]
  nlinarith [hy.1]

end
end Tame.Ray.Split
end

/-! ## Tame.UniformChange -/
section

/-!
# Uniform removal of the cutoffs

The compact set can include limits of WZ lines even when the second gap
shrinks to zero. Only the first gap and the incidence of W on the limiting
line are needed for direction control. The second gap controls cyclic order.
-/

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set
noncomputable section

abbrev Controls := (ℝ × ℝ) × Point × Point
abbrev Angles (τ : ℝ) :=
  (Base τ × Time × Time) × (Time × Time) × LineParam × Time
abbrev Inputs (τ : ℝ) := Angles τ × (ℝ × ℝ) × Controls

namespace Inputs
variable (τ : ℝ)

def z (x : Inputs τ) := x.1.1.1
def a (x : Inputs τ) := x.1.1.2.1
def b (x : Inputs τ) := x.1.1.2.2
def h (x : Inputs τ) := x.1.2.1.1
def j (x : Inputs τ) := x.1.2.1.2
def l (x : Inputs τ) := x.1.2.2.1
def κ (x : Inputs τ) := x.1.2.2.2
def r (x : Inputs τ) := x.2.1.1
def s (x : Inputs τ) := x.2.1.2
def p (x : Inputs τ) := x.2.2.1.1
def μ (x : Inputs τ) := x.2.2.1.2
def e (x : Inputs τ) := x.2.2.2.1
def f (x : Inputs τ) := x.2.2.2.2

theorem cz : Continuous (z τ) := continuous_fst.fst.fst
theorem ca : Continuous (a τ) := continuous_fst.fst.snd.fst
theorem cb : Continuous (b τ) := continuous_fst.fst.snd.snd
theorem ch : Continuous (h τ) := continuous_fst.snd.fst.fst
theorem cj : Continuous (j τ) := continuous_fst.snd.fst.snd
theorem cl : Continuous (l τ) := continuous_fst.snd.snd.fst
theorem cκ : Continuous (κ τ) := continuous_fst.snd.snd.snd
theorem cr : Continuous (r τ) := continuous_snd.fst.fst
theorem cs : Continuous (s τ) := continuous_snd.fst.snd
theorem cp : Continuous (p τ) := continuous_snd.snd.fst.fst
theorem cμ : Continuous (μ τ) := continuous_snd.snd.fst.snd
theorem ce : Continuous (e τ) := continuous_snd.snd.snd.fst
theorem cf : Continuous (f τ) := continuous_snd.snd.snd.snd

variable (K : Knot)

def A (x : Inputs τ) := first K (z τ x)
def U (x : Inputs τ) := travel K (z τ x,h τ x)
def W (x : Inputs τ) := second K (z τ x)
def Z (x : Inputs τ) := K.curve ((z τ x).1.val + (z τ x).2.val + (j τ x).val)
def dir (x : Inputs τ) := direction K (z τ x)

def g (x : Inputs τ) := increase K (l τ x) (z τ x).1 (h τ x)
def t (x : Inputs τ) := increase K (l τ x) ((z τ x).1.val + (z τ x).2.val) (j τ x)

def clearance (x : Inputs τ) := min
    (ahead (A τ K x) (U τ K x) (W τ K x) (dir τ K x) (1-(κ τ x).val))
    (ahead (A τ K x) (U τ K x) (W τ K x) (dir τ K x) (κ τ x))

theorem cA : Continuous (A τ K) := K.continuous.comp (cz τ).fst.subtype_val
theorem cU : Continuous (U τ K) := (travel_continuous K).comp ((cz τ).prodMk (ch τ))
theorem cW : Continuous (W τ K) :=
  K.continuous.comp ((cz τ).fst.subtype_val.add (cz τ).snd.subtype_val)
theorem cZ : Continuous (Z τ K) :=
  K.continuous.comp (((cz τ).fst.subtype_val.add (cz τ).snd.subtype_val).add (cj τ).subtype_val)
theorem cdir (ht : 0 < τ) : Continuous (dir τ K) :=
  ((((cW τ K).sub (cA τ K)).norm.inv₀
    (fun x => norm_ne_zero_iff.mpr (secant_nonzero K ht (z τ x))))).smul ((cW τ K).sub (cA τ K))
theorem cg : Continuous (g τ K) :=
  increase_cont (cl τ) (cz τ).fst.subtype_val (ch τ).subtype_val
theorem ct : Continuous (t τ K) :=
  increase_cont (cl τ) ((cz τ).fst.subtype_val.add (cz τ).snd.subtype_val) (cj τ).subtype_val

theorem cclearance (ht : 0 < τ) : Continuous (clearance τ K) :=
  (ahead_cont (cA τ K) (cU τ K) (cW τ K) (cdir τ K ht)
    (continuous_const.sub (cκ τ).subtype_val)).min
      (ahead_cont (cA τ K) (cU τ K) (cW τ K) (cdir τ K ht) (cκ τ).subtype_val)

def exactSet : Set (Inputs τ) := {x | g τ K x = 0 ∧ t τ K x = 0 ∧
    secant K (z τ x) (r τ x) = travel K (z τ x,a τ x) ∧
    secant K (z τ x) (s τ x) = travel K (z τ x,b τ x)}

theorem exact_closed (ht : 0 < τ) : IsClosed (exactSet τ K) :=
  (isClosed_eq (cg τ K) continuous_const).inter
    ((isClosed_eq (ct τ K) continuous_const).inter
      ((isClosed_eq ((secant_continuous K ht).comp ((cz τ).prodMk (cr τ)))
        ((travel_continuous K).comp ((cz τ).prodMk (ca τ)))).inter
      (isClosed_eq ((secant_continuous K ht).comp ((cz τ).prodMk (cs τ)))
        ((travel_continuous K).comp ((cz τ).prodMk (cb τ))))))

def Valid (x : Inputs τ) := W τ K x ∈ through K (l τ x) ∧
    (x ∈ exactSet τ K → Straight K (z τ x) (a τ x) (b τ x) (r τ x) (s τ x))

theorem uniform_clearance (ht : 0 < τ) {E : Set (Inputs τ)} (com : IsCompact E)
    (valid : ∀ x ∈ E, Valid τ K x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, x ∈ exactSet τ K → 2*δ < clearance τ K x := by
  have positive (x) (hx : x ∈ E ∩ exactSet τ K) : 0 < clearance τ K x := by
    obtain ⟨w,Q⟩ := valid x hx.1
    have pos := forward (Q hx.2) w (h := h τ x) hx.2.1
    exact lt_min (pos (unitInterval.symm (κ τ x))) (pos (κ τ x))
  obtain ⟨d,hd,lower⟩ := (com.inter_right (exact_closed τ K ht)).exists_forall_le'
    (cclearance τ K ht).continuousOn positive
  exact ⟨d/3,by positivity,fun x hx he => lt_of_lt_of_le (by linarith) (lower x ⟨hx,he⟩)⟩

end Inputs
end
end Tame.Ray.Split
end

/-! ## Tame.LongSeparate -/
section

/-!
# Separation at a split with long straight arcs

The six labels have a bipartition into A,Z and U,V,W,D. At zero gap
levels, no chord joining labels on the same side lies in the knot. In
particular a triple cannot have all three joining segments in the knot.
This argument also covers either split collapsing to a single point.
-/

namespace Tame.Ray
open Set
noncomputable section

variable {K : Knot}

private theorem bipartite_separation {P : Fin 6 → Space}
    (az : ¬ segment ℝ (P 0) (P 4) ⊆ range K.curve)
    (uv : ¬ segment ℝ (P 1) (P 2) ⊆ range K.curve)
    (uw : ¬ segment ℝ (P 1) (P 3) ⊆ range K.curve)
    (ud : ¬ segment ℝ (P 1) (P 5) ⊆ range K.curve)
    (vw : ¬ segment ℝ (P 2) (P 3) ⊆ range K.curve)
    (vd : ¬ segment ℝ (P 2) (P 5) ⊆ range K.curve)
    (wd : ¬ segment ℝ (P 3) (P 5) ⊆ range K.curve) :
    SeparatedTriples K P := by
  let side : Fin 6 → Bool := ![true,false,false,false,true,false]
  have forbidden : ∀ i j, i < j → side i = side j →
      (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 5) ∨
      (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5) := by
    unfold side
    decide
  have forward (i j) (lt : i < j) (seg : segment ℝ (P i) (P j) ⊆ range K.curve) :
      side i ≠ side j := by
    intro eq
    rcases forbidden i j lt eq with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [az seg, uv seg, uw seg, ud seg, vw seg, vd seg, wd seg]
  have opposite (i j : Fin 6) (ne : i ≠ j) (seg : segment ℝ (P i) (P j) ⊆ range K.curve) :
      side i ≠ side j := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact forward i j lt seg
    rw [segment_symm] at seg
    exact (forward j i lt seg).symm
  have two : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False := by decide
  rintro i j k ij ik jk ⟨a,b,c⟩
  exact two _ _ _ (opposite i j ij a) (opposite i k ik b) (opposite j k jk c)

variable {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

/-- A zero level may move U along the line, but its station remains
strictly on the negative side of W. -/
theorem Straight.negative_station (q : Straight K z a b r s) {h : Time} {l : LineParam}
    (onW : second K z ∈ through K l) (zeroA : increase K l z.1 h = 0) :
    ∃ x : ℝ, x < 0 ∧ secant K z x = travel K (z,h) := by
  obtain ⟨c,hc,eq⟩ := q.positive_scalar onW zeroA
  have hp := norm_pos_iff.mpr (secant_nonzero K q.positive z)
  refine ⟨-(c * ‖second K z - first K z‖), neg_neg_of_pos (mul_pos hc hp), ?_⟩
  rw [secant, direction, smul_smul, neg_mul,
      mul_inv_cancel_right₀ hp.ne',neg_smul,← eq]
  abel

/-- Every limiting split, including a long gap along a straight subarc,
has separated triples in the traversal order A,U,V,W,Z,D. -/
theorem Straight.long_separate (q : Straight K z a b r s) {h j : Time} {l : LineParam}
    (onW : second K z ∈ through K l)
    (zeroA : increase K l z.1 h = 0)
    (zeroW : increase K l (z.1.val + z.2.val) j = 0) :
    SeparatedTriples K (K.curve ∘ Split.six z a b h j) := by
  obtain ⟨x,hx,ex⟩ := q.negative_station (h := h) (l := l) onW zeroA
  obtain ⟨uv,ud⟩ := q.barriers hx.le ex
  obtain ⟨ha,jb⟩ := q.split_order (l := l) (h := h.val) (k := j.val) zeroA zeroW
  obtain ⟨av,ad⟩ := q.front_barriers
  obtain ⟨wv,wd⟩ := q.rear_barriers
  rw [segment_symm] at wv
  have az := no_interleaved_chord (K := K)
    (x := z.1.val) (a := z.1.val+a.val)
    (y := z.1.val+z.2.val+j.val) (b := z.1.val+b.val)
    (by linarith only [q.firstGap]) (by linarith only [q.secondGap,j.property.1])
    (by linarith only [jb]) (by linarith only [q.fourthGap])
    av ad
  have uw := no_interleaved_chord (K := K)
    (x := z.1.val+h.val) (a := z.1.val+a.val)
    (y := z.1.val+z.2.val) (b := z.1.val+b.val)
    (by linarith only [ha]) (by linarith only [q.secondGap]) (by linarith only [q.thirdGap])
    (by linarith only [q.fourthGap,h.property.1]) uv ud
  exact bipartite_separation az uv uw ud wv q.hit_gap wd

end
end Tame.Ray
end

/-! ## Tame.RemoveCutoffs -/
section

/-!
# Exact two-hit equations at small levels

For each compact family with the straight-record margins fixed, the
switched ray values at counted stations agree exactly with the two
prescribed model positions after sufficiently small changes. The same
bound separates the triples and leaves room behind the last short arc.
-/

namespace Tame.Ray.Split.Inputs
open Tame.Model Tame.Lift Set Filter Topology
noncomputable section
variable (τ : ℝ) (K : Knot)

def k (i : Bool) (x : Inputs τ) : ℝ := if i then (κ τ x).val else 1 - (κ τ x).val
def m (i : Bool) : ℝ := if i then -1 else 1
def radius (i : Bool) (x : Inputs τ) : ℝ := if i then s τ x else r τ x
def err (i : Bool) (x : Inputs τ) : Point := if i then f τ x else e τ x
def contact (i : Bool) (x : Inputs τ) : Space := travel K (z τ x,if i then b τ x else a τ x)

def target (δ : ℝ) (i : Bool) (x : Inputs τ) :=
  sample δ (A τ K x) (U τ K x) (W τ K x) (Z τ K x) (k τ i x) (m i) (radius τ i x)
    (p τ x) (μ τ x) (err τ i x)

def changedHit (δ σ : ℝ) (i : Bool) (x : Inputs τ) :=
  change δ σ (A τ K x) (U τ K x) (W τ K x) (Z τ K x) (dir τ K x) (k τ i x) (m i)
    (radius τ i x) (p τ x) (μ τ x) (err τ i x)

theorem ck (i : Bool) : Continuous (k τ i) := by
  cases i
  · exact continuous_const.sub (cκ τ).subtype_val
  · exact (cκ τ).subtype_val
theorem cRadius (i : Bool) : Continuous (radius τ i) := by cases i; exact (cr τ); exact (cs τ)
theorem cErr (i : Bool) : Continuous (err τ i) := by cases i; exact (ce τ); exact (cf τ)
theorem cContact (i : Bool) : Continuous (contact τ K i) := by
  cases i
  · exact (travel_continuous K).comp ((cz τ).prodMk (ca τ))
  · exact (travel_continuous K).comp ((cz τ).prodMk (cb τ))

variable {δ σ : ℝ}

theorem cTarget (hd : 0 < δ) (i : Bool) : Continuous (target τ K δ i) :=
  sample_cont hd (cA τ K) (cU τ K) (cW τ K) (cZ τ K) (ck τ i) continuous_const
    (cRadius τ i) (cp τ) (cμ τ) (cErr τ i)

theorem cChangedHit (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) (i : Bool) :
    Continuous (changedHit τ K δ σ i) :=
  change_cont hd σ (cA τ K) (cU τ K) (cW τ K) (cZ τ K) (cdir τ K ht) (ck τ i)
    continuous_const (cRadius τ i) (cp τ) (cμ τ) (cErr τ i)

def records (δ σ : ℝ) : Set (Inputs τ) :=
  {x | changedHit τ K δ σ false x = contact τ K false x ∧
    changedHit τ K δ σ true x = contact τ K true x}

theorem closed_records (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) : IsClosed (records τ K δ σ) :=
  (isClosed_eq (cChangedHit τ K ht hd σ false) (cContact τ K false)).inter
    (isClosed_eq (cChangedHit τ K ht hd σ true) (cContact τ K true))

/-- Actual vertices in traversal order, with no model correction. -/
def points (x : Inputs τ) : Fin 6 → Space :=
  K.curve ∘ six (z τ x) (a τ x) (b τ x) (h τ x) (j τ x)

theorem cPoints : Continuous (points τ K) := by
  apply continuous_pi
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact ⟨cA τ K,cU τ K,cContact τ K false,cW τ K,cZ τ K,cContact τ K true⟩

def ok (δ σ : ℝ) : Set (Inputs τ) := {x | (h τ x).val < (a τ x).val ∧
  SeparatedTriples K (points τ K x) ∧ 2*δ < clearance τ K x ∧
  ∀ i, dist (target τ K δ i x) (secant K (z τ x) (radius τ i x)) < σ}

theorem open_ok (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) : IsOpen (ok τ K δ σ) := by
  have last : IsOpen {x | ∀ i, dist (target τ K δ i x) (secant K (z τ x) (radius τ i x)) < σ} := by
    rw [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    have hd' := (cTarget τ K hd i).dist ((secant_continuous K ht).comp ((cz τ).prodMk (cRadius τ i)))
    simpa only [Function.comp_def, Function.uncurry] using!
      (isOpen_lt hd' (continuous_const (y := σ)))
  exact (isOpen_lt (ch τ).subtype_val (ca τ).subtype_val).inter
    (((isOpen_separatedTriples K).preimage (cPoints τ K)).inter
    ((isOpen_lt continuous_const (cclearance τ K ht)).inter last))

theorem clearance_le (x : Inputs τ) (i : Bool) :
    clearance τ K x ≤ ahead (A τ K x) (U τ K x) (W τ K x) (dir τ K x) (k τ i x) := by
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem target_eq (hd : 0 < δ) (hs : 0 < σ)
    {x : Inputs τ} (hits : x ∈ records τ K δ σ) (good : x ∈ ok τ K δ σ)
    (i : Bool) : target τ K δ i x = contact τ K i x := by
  have eq : changedHit τ K δ σ i x = target τ K δ i x :=
    exact_change hd hs (good.2.2.1.le.trans (clearance_le τ K x i)) (good.2.2.2 i).le
  rw [← eq]
  cases i
  · exact hits.1
  · exact hits.2

/-- The six small quantities are the two increases, the two model
parameters and the two independent perturbations of the hit triples. -/
def controls (x : Inputs τ) := ((g τ K x,t τ K x), (p τ x,μ τ x), e τ x,f τ x)

theorem cControls : Continuous (controls τ K) :=
  ((cg τ K).prodMk (ct τ K)).prodMk (((cp τ).prodMk (cμ τ)).prodMk ((ce τ).prodMk (cf τ)))

theorem zero_ok (ht : 0 < τ) (hd : 0 < δ) (hs : 0 < σ) {x : Inputs τ} (val : Valid τ K x)
    (safe : x ∈ exactSet τ K → 2*δ < clearance τ K x)
    (hits : x ∈ records τ K δ σ) (zero : controls τ K x = 0) :
    x ∈ ok τ K δ σ ∧ (z τ x).2.val + (j τ x).val < (b τ x).val := by
  simp only [controls,Prod.mk_eq_zero] at zero
  obtain ⟨⟨g,t⟩,⟨p,μ⟩,e,f⟩ := zero
  have err0 (i) : err τ i x = 0 := by cases i; exact e; exact f
  have par (i) := parallel ht (z τ x) (h := h τ x) val.1 g (k τ i x)
  have unit := direction_norm K ht (z τ x)
  have back (i) : changedHit τ K δ σ i x = secant K (z τ x) (radius τ i x) := by
    rw [changedHit,p,μ,err0]
    exact change_zero hd _ _ _ unit (par i)
  have hit (i) : secant K (z τ x) (radius τ i x) = contact τ K i x := by
    rw [← back]
    cases i
    · exact hits.1
    · exact hits.2
  have ex : x ∈ exactSet τ K := ⟨g,t,hit false,hit true⟩
  obtain ⟨a,b⟩ := (val.2 ex).split_order g t
  refine ⟨⟨a,(val.2 ex).long_separate (h := h τ x) (j := j τ x) val.1 g t,
    safe ex,fun i => ?_⟩,b⟩
  have ha := (safe ex).trans_le (clearance_le τ K x i)
  have eq : target τ K δ i x = secant K (z τ x) (radius τ i x) := by
    rw [target,p,μ,err0]
    exact parallel_sample _ _ unit (par i) hd ((show δ ≤ 2 * δ by linarith).trans ha.le)
  rw [eq,dist_self]
  exact hs

/-- Uniform statement, with the quantifiers in the order needed for
choosing a cutoff before the positive levels. -/
theorem remove_cutoffs (ht : 0 < τ) {E : Set (Inputs τ)} (com : IsCompact E)
    (valid : ∀ x ∈ E, Valid τ K x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ x ∈ E, x ∈ records τ K δ σ → ‖controls τ K x‖ < ε →
        x ∈ ok τ K δ σ ∧ (z τ x).2.val + (j τ x).val + ε < (b τ x).val ∧
        ∀ i, target τ K δ i x = contact τ K i x := by
  obtain ⟨δ,hd,guard⟩ := uniform_clearance τ K ht com valid
  refine ⟨δ,hd,fun σ hs => ?_⟩
  have near : ∀ᶠ e : ℝ in 𝓝 0, ∀ x ∈ E ∩ records τ K δ σ, ‖controls τ K x‖ < e →
      x ∈ ok τ K δ σ ∧ (z τ x).2.val + (j τ x).val + e < (b τ x).val := by
    apply (com.inter_right (closed_records τ K ht hd σ)).eventually_forall_of_forall_eventually
    rintro x ⟨hx,h⟩
    have sp := continuous_snd.tendsto ((0:ℝ),x)
    have ep := continuous_fst.tendsto ((0:ℝ),x)
    by_cases zero : controls τ K x = 0
    · obtain ⟨good,gap⟩ := zero_ok τ K ht hd hs (valid x hx) (guard x hx) h zero
      have low := ((((cz τ).snd.subtype_val.add (cj τ).subtype_val).tendsto x).comp sp).add ep
      have high := ((cb τ).subtype_val.tendsto x).comp sp
      have ok := sp.eventually ((open_ok τ K ht hd σ).eventually_mem good)
      exact (ok.and (low.eventually_lt high (by simpa using gap))).mono fun _ v _ => v
    · have pos := norm_pos_iff.mpr zero
      exact (ep.eventually_lt (((cControls τ K).norm.tendsto x).comp sp) pos).mono
        fun _ h' small => (h'.not_ge small.le).elim
  obtain ⟨ε,he,unit,all⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (((gt_mem_nhds zero_lt_one : ∀ᶠ e : ℝ in 𝓝 0, e < 1).and near).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε,he,unit,fun x hx hits small => ?_⟩
  obtain ⟨good,gap⟩ := all x ⟨hx,hits⟩ small
  exact ⟨good,gap,target_eq τ K hd hs hits good⟩

end
end Tame.Ray.Split.Inputs
end

/-! ## Tame.CompactSplit -/
section

/-!
# A single cutoff for all counted split records

We keep the direction of WZ as an independent variable in a compact
space. Including lines whose anchor is W, without imposing the further
constraint that Z lies on the line, avoids choosing any limiting
direction when Z tends to W.
-/

namespace Tame.Ray.Split
open Tame.Model Set Metric
noncomputable section

namespace Inputs
variable (τ : ℝ) (K : Knot) {ρ σ : ℝ}

/-- The closed margin conditions inherited from opposite counted hits. -/
def marginSet (ρ σ : ℝ) : Set (Inputs τ) :=
  {x | K.curve (l τ x).1 = second K (z τ x) ∧
    Gaps (z τ x) (a τ x) (b τ x) σ ∧ σ ≤ |r τ x - s τ x| ∧
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) (z τ x) (r τ x) ∧
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) (z τ x) (s τ x)}

theorem closed_marginSet (ht : 0 < τ) (ρ σ : ℝ) :
    IsClosed (marginSet τ K ρ σ) := by
  have closedGaps : IsClosed {x | Gaps (z τ x) (a τ x) (b τ x) σ} :=
    (isClosed_le continuous_const (ca τ).subtype_val).inter
      ((isClosed_le continuous_const ((cz τ).snd.subtype_val.sub (ca τ).subtype_val)).inter
        ((isClosed_le continuous_const ((cb τ).subtype_val.sub (cz τ).snd.subtype_val)).inter
          (isClosed_le continuous_const (continuous_const.sub (cb τ).subtype_val))))
  have cp := continuous_progress (K := range K.curve) (secant_continuous K ht)
  exact (isClosed_eq (K.continuous.comp (cl τ).fst.subtype_val) (cW τ K)).inter
    (closedGaps.inter ((isClosed_le continuous_const ((cr τ).sub (cs τ)).abs).inter
      ((isClosed_le continuous_const (cp.comp ((cz τ).prodMk (cr τ)))).inter
        (isClosed_le continuous_const (cp.comp ((cz τ).prodMk (cs τ)))))))

theorem valid_marginSet (ht : 0 < τ) (hp : 0 < ρ) (hs : 0 < σ)
    {x : Inputs τ} (hx : x ∈ marginSet τ K ρ σ) : Valid τ K x := by
  obtain ⟨anchor,⟨a,b,c,d⟩,sep,hr,hb⟩ := hx
  constructor
  · change second K (z τ x) - K.curve (l τ x).1 ∈ Submodule.span ℝ {(l τ x).2.val}
    rw [anchor,sub_self]
    exact Submodule.zero_mem _
  rintro ⟨_,_,red,blue⟩
  refine ⟨ht,hs.trans_le a,sub_pos.mp (hs.trans_le b),sub_pos.mp (hs.trans_le c),
    sub_pos.mp (hs.trans_le d),?_,red,blue,
    lt_of_lt_of_le (by positivity) hr,lt_of_lt_of_le (by positivity) hb⟩
  intro he
  simp [he,not_le.mpr hs] at sep

end Inputs

def box (K : Knot) (τ : ℝ) : Set (Inputs τ) :=
  univ ×ˢ ((Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)) ×ˢ closedBall 0 1)

theorem compact_box (K : Knot) (τ : ℝ) : IsCompact (box K τ) := by
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact isCompact_univ.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))

end
end Tame.Ray.Split
end

/-! ## Tame.SmallModel -/
section

/-!
# A uniform model for all counted split rays

A single positive angular parameter cannot in general handle a station
arbitrarily close to one while keeping the other fixed. Counted rays have
positive progress, so both distances are at least ρ. Since each starting
point belongs to the chord AU, the clipped denominator is bounded above
independently of the gap and of κ. This puts both stations in one compact
interval above one before choosing the model parameters.
-/

namespace Tame.Ray.Split
open Tame.Model Set Metric
noncomputable section

variable (K : Knot) {τ ρ δ ε : ℝ}

theorem vector_bound (z : Base τ) (h : Time) {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) :
    ‖vector (first K z) (travel K (z,h)) (second K z) k‖ ≤ diam (range K.curve) := by
  have bd (x : Space) (hx : x ∈ range K.curve) :
      ‖second K z - x‖ ≤ diam (range K.curve) := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem (knot_compact K).isBounded ⟨_, rfl⟩ hx
  have e : vector (first K z) (travel K (z,h)) (second K z) k =
      (1-k) • (second K z - first K z) + k • (second K z - travel K (z,h)) := by
    unfold vector
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg (sub_nonneg.mpr hk.2), norm_smul_of_nonneg hk.1]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (bd (first K z) ⟨_, rfl⟩) (sub_nonneg.mpr hk.2))
    (mul_le_mul_of_nonneg_left (bd (travel K (z,h)) ⟨_, rfl⟩) hk.1)).trans ?_
  exact le_of_eq (by ring)

/-- Uniform bounds on the station for either color at any counted hit. -/
theorem station_interval (ht : 0 < τ) (hd : 0 < δ)
    (z : Base τ) (h : Time) {k r : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc 0 (lastStation K)) (g : ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r) :
    station δ (first K z) (travel K (z,h)) (second K z) k r ∈
      Icc (1 + ρ / max δ (diam (range K.curve))) (1 + lastStation K / δ) := by
  have low := counted_ge (secant_isometry K ht z) (secant_mem K z) hr.1 g
  have den : 0 < max δ ‖vector (first K z) (travel K (z,h)) (second K z) k‖ :=
    hd.trans_le (le_max_left _ _)
  unfold station
  constructor
  · exact add_le_add le_rfl (div_le_div₀ hr.1 low den
      (max_le_max le_rfl (vector_bound K z h hk)))
  · exact add_le_add le_rfl (div_le_div₀ (hr.1.trans hr.2) hr.2 hd (le_max_left _ _))

end
end Tame.Ray.Split
end

/-! ## Tame.OrderedFamily -/
section

/-!
# Ordered, separated model configurations on the original curve

All six vertices lie on the given embedding. The model, the perturbation
allowance and both gap bounds are fixed before the two weights, levels
and changes to the model coordinates are specified.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

variable {τ w : ℝ}

def orderedTimes (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ) (a b : Time) :=
  six x.1 a b (offset hw hw' x false) (offset hw hw' x true)

/-- Information retained at a solution, even when the model projection
has deficient rank. -/
structure Realized (K : Knot) (hw : 0 < w) (hw' : w < 1/2) (σ c p μ : ℝ)
    (κ : Time) (E : Errors τ) (x : FrameBase τ) (a b : Time) (r s : ℝ) : Prop where
  gaps : Gaps x.1 a b σ
  redRange : r ∈ Icc 0 (lastStation K)
  blueRange : s ∈ Icc 0 (lastStation K)
  clearRed : 2*c < ahead (first K x.1) (travel K (x.1,offset hw hw' x false))
    (second K x.1) (direction K x.1) (1-κ.val)
  clearBlue : 2*c < ahead (first K x.1) (travel K (x.1,offset hw hw' x false))
    (second K x.1) (direction K x.1) κ.val
  fit :
    let A := first K x.1
    let U := travel K (x.1,offset hw hw' x false)
    let W := second K x.1
    let B := station c A U W (1-κ.val) r
    let D' := station c A U W κ.val s
    Fit K (orderedTimes hw hw' x a b) p B D'
      (V μ κ.val B + E false x r) (D μ κ.val D' + E true x s)

end
end Tame.Ray.Split
end

/-! ## Alternating -/
section

/-!
# Forward hit order for a split configuration

Both counted stations are at least ρ. Restricting the two perturbations to
half this distance keeps both actual hits strictly beyond the second frame
basepoint after projection to the original secant. In the collinear case
these projections are the actual points themselves.
-/
namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
open scoped RealInnerProductSpace
noncomputable section

variable {τ : ℝ}

def AheadHits (K : Knot) (x : FrameBase τ) (a b : Time) : Prop :=
  0 < ⟪travel K (x.1,a) - second K x.1, second K x.1 - first K x.1⟫ ∧
  0 < ⟪travel K (x.1,b) - second K x.1, second K x.1 - first K x.1⟫

theorem ahead_of_counted (K : Knot) (ht : 0 < τ) {z : Base τ} {r η ρ : ℝ} {P : Space}
    (small : η < ρ) (hr : 0 ≤ r) (g : ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r)
    (near : dist P (secant K z r) ≤ η) :
    0 < ⟪P - second K z,second K z - first K z⟫ := by
  have low := counted_ge (secant_isometry K ht z) (secant_mem K z) hr g
  have bound := real_inner_le_norm (secant K z r - P) (direction K z)
  rw [direction_norm K ht z,mul_one,← dist_eq_norm,dist_comm] at bound
  have e : secant K z r - P = r • direction K z - (P - second K z) := by
    unfold secant
    abel
  rw [e,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    direction_norm K ht z,one_pow,mul_one] at bound
  rw [scalar_direction K ht z,real_inner_smul_right]
  exact mul_pos (norm_pos_iff.mpr (secant_nonzero K ht z))
    (by linarith only [low,near,small,bound])

end
end Tame.Ray.Split
end

/-! ## Tame.ActiveImage -/
section

/-!
# Active contacts on a continuous knot

A contact with a closed set is active when the curve does not stay in
that set on a neighborhood of the parameter. The real parameter line
is a periodic lift. Cutting it at an inactive time gives a compact set
of representatives on which the curve is injective.
-/

namespace Tame.Knot
open Set
noncomputable section

variable (K : Knot) {H : Set Space}

/-- Active parameters on the periodic lift of the knot. -/
def activeTimes (H : Set Space) : Set ℝ := frontier (K.curve ⁻¹' H)

/-- Active positions in the ambient space. -/
def activeImage (H : Set Space) : Set Space := K.curve '' K.activeTimes H

theorem activeTimes_eq (hH : IsClosed H) :
    K.activeTimes H = (K.curve ⁻¹' H) \ interior (K.curve ⁻¹' H) :=
  (hH.preimage K.continuous).frontier_eq

theorem activeTimes_interior (hH : IsClosed H) :
    interior (K.activeTimes H) = ∅ :=
  interior_frontier (hH.preimage K.continuous)

theorem activeTimes_totallyDisconnected (hH : IsClosed H) :
    IsTotallyDisconnected (K.activeTimes H) := by
  rw [isTotallyDisconnected_iff_lt]
  intro x _ y _ hxy
  by_contra! h
  have sub : Ioo x y ⊆ K.activeTimes H := by
    intro z hz
    by_contra hn
    exact h z hn hz
  have h' := (Set.nonempty_Ioo.mpr hxy).mono (interior_maximal sub isOpen_Ioo)
  rw [K.activeTimes_interior hH] at h'
  exact Set.not_nonempty_empty h'

theorem activeImage_subset (hH : IsClosed H) : K.activeImage H ⊆ H := by
  rw [activeImage, K.activeTimes_eq hH]
  exact image_subset_iff.mpr diff_subset

/-- A spatial position is active exactly when any parameter above it is. -/
theorem curve_mem_activeImage_iff (H : Set Space) (t : ℝ) :
    K.curve t ∈ K.activeImage H ↔ t ∈ K.activeTimes H := by
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨s,hs,he⟩
  simp only [activeTimes,frontier_eq_closure_inter_closure,mem_inter_iff,
    mem_closure_iff_frequently] at hs ⊢
  exact ⟨Ray.transfer_often (R := fun v => v ∈ H) he hs.1,
    Ray.transfer_often (R := fun v => v ∉ H) he hs.2⟩

/-- At a zero of the height function, activity is exactly the availability
of at least one departure side in the displacement equations. -/
theorem curve_mem_activeImage_zero_iff {h : Space → ℝ} {t : ℝ} (hz : h (K.curve t) = 0) :
    K.curve t ∈ K.activeImage {x | h x = 0} ↔
      Displacement.upAt (h ∘ K.curve) t ∨ Displacement.downAt (h ∘ K.curve) t := by
  have eq : (K.curve ⁻¹' {x | h x = 0})ᶜ =
      {s | 0 < h (K.curve s)} ∪ {s | h (K.curve s) < 0} := by
    ext s
    exact ne_iff_lt_or_gt.trans or_comm
  rw [K.curve_mem_activeImage_iff, activeTimes, frontier_eq_closure_inter_closure, eq,
    closure_union, mem_inter_iff, and_iff_right (subset_closure (show t ∈
      K.curve ⁻¹' {x | h x = 0} from hz))]
  rfl

theorem activeImage_interval (H : Set Space) (a : ℝ) :
    K.activeImage H = K.curve '' (Icc a (a+1) ∩ K.activeTimes H) := by
  have eq : K.curve ⁻¹' K.activeImage H = K.activeTimes H :=
    Set.ext fun t => K.curve_mem_activeImage_iff H t
  rw [← eq]
  exact (Ray.turn_image K (image_subset_range _ _) a).symm

/-- Compactness of the spatial image holds for any frontier. -/
theorem activeImage_compact (H : Set Space) : IsCompact (K.activeImage H) := by
  rw [K.activeImage_interval H 0]
  exact (isCompact_Icc.inter_right isClosed_frontier).image K.continuous

/-- Cut the lift at a time outside the frontier to avoid double counting
the identified endpoints of a period. -/
theorem activeImage_totallyDisconnected (hH : IsClosed H) :
    IsTotallyDisconnected (K.activeImage H) := by
  obtain ⟨a,ha⟩ : ∃ a, a ∉ K.activeTimes H := by
    by_contra! all
    have eq : K.activeTimes H = univ := eq_univ_of_forall all
    have h := K.activeTimes_interior hH
    rw [eq, interior_univ] at h
    exact Set.univ_nonempty.ne_empty h
  let S := Icc a (a+1) ∩ K.activeTimes H
  have emb := Ray.turn_embedding K (show IsClosed (K.activeTimes H) from isClosed_frontier) ha
  have ran : range (fun x : S => K.curve x) = K.curve '' S := range_domRestrict _ _
  rw [K.activeImage_interval H a, ← ran, emb.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  exact fun u hu => K.activeTimes_totallyDisconnected hH u (hu.trans inter_subset_right)

end
end Tame.Knot
end

/-! ## Tame.ThinFrames -/
section

/-!
# Choosing a weight to exclude countably many sets of frames

For a closed spatial set its active contacts form a compact totally
disconnected set. Whenever all four vertices of a frame are active,
each coordinate of a connected family of such frames must be constant.
One weight can therefore exclude all these frames at a fixed positive
level, simultaneously for a countable collection of closed sets.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w L : ℝ} {ι : Type*} [Countable ι]

/-- Every contact is active if no nontrivial parameter interval maps into P. -/
theorem active_of_thin {P : Set Space} (closed : IsClosed P)
    (thin : ∀ a b : ℝ, a < b → ∃ t ∈ Icc a b, K.curve t ∉ P)
    {v : Space} (hv : v ∈ range K.curve) (hp : v ∈ P) : v ∈ K.activeImage P := by
  obtain ⟨t,rfl⟩ := hv
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq closed]
  refine ⟨hp,?_⟩
  intro ht
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s,⟨a,b⟩,out⟩ := thin t (t+ε/2) (by linarith)
  apply out
  refine sub (show s ∈ Metric.ball t ε from ?_)
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem vertices_mem (w : ℝ) (x : FrameBase τ) (j : Fin 4) :
    vertices K w x j ∈ range K.curve := by
  fin_cases j
  · exact ⟨x.1.1.val,rfl⟩
  · exact ⟨x.1.1.val + gap w x false,rfl⟩
  · exact ⟨x.1.1.val + x.1.2.val,rfl⟩
  · exact ⟨x.1.1.val + x.1.2.val + gap w x true,rfl⟩

end
end Tame.Ray.Box
end

/-! ## PairAvoid -/
section

/-! The four clock readings determine the parameter frame. -/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

variable {τ w : ℝ}

theorem clock_injective (hs : w < 1/2) : Function.Injective (clock (τ := τ) w) := by
  intro x y eq
  have a : x.1.1.val = y.1.1.val := congrFun eq 0
  have b : x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val := congrFun eq 2
  have c : x.1.1.val + gap w x false = y.1.1.val + gap w y false := congrFun eq 1
  have d : x.1.1.val+x.1.2.val+gap w x true = y.1.1.val+y.1.2.val+gap w y true := congrFun eq 3
  refine Prod.ext (Prod.ext (Subtype.ext a) (Subtype.ext (by linarith))) ?_
  funext i
  have e : gap w x i = gap w y i := by cases i <;> linarith
  exact Subtype.ext (mul_left_cancel₀ (show 1-2*w ≠ 0 by linarith) (add_left_cancel e))

end
end Tame.Ray.Box
end

/-! ## Tame.Obstruction -/
section

/-!
# An obstruction on the given knot

Without an inscribed trefoil the surviving configurations can be forced
off all frames whose four vertices are active contacts of the same member
of a prescribed countable collection of closed sets. In particular, if
there is no planar subarc, uncountably many different lines carry six
ordered points with separated triples.
-/

namespace Tame
open Ray Ray.Box Ray.Split Lift Set
noncomputable section

def recordLine (K : Knot) (t : Fin 6 → ℝ) :=
  axisLine (K.curve (t 0)) (K.curve (t 1) - K.curve (t 0))

theorem listed_closed {K : Knot} {L : Set Space} (h : L ∈ Support.planes K) : IsClosed L := by
  obtain ⟨H,a,t,n,rfl,_⟩ := h
  exact isClosed_eq H.continuous continuous_const

end
end Tame
end

/-! ## Tame.LineAndPlane -/
section

/-!
# Simultaneous exclusions for the two gap equations

The first multiplier excludes frames of four active contacts. The second
excludes a prescribed countable set of lines as well as all lines carrying
a nontrivial straight interval. They are allowed to see the same base.
-/
namespace Tame
open Ray Ray.Box Ray.Split Lift Set
noncomputable section

def rearLine (K : Knot) (t : Fin 6 → ℝ) :=
  axisLine (K.curve (t 3)) (K.curve (t 4) - K.curve (t 3))

theorem ordered_rearLine (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (x : FrameBase τ) (a b : Time) :
    through K (wz K hw hs x) = rearLine K (orderedTimes hw hs x a b) :=
  wz_line K hw hs x

theorem common_line {K : Knot} {t : Fin 6 → ℝ} (ord : StrictMono t)
    (width : t 5 < t 0 + 1) (line : OnLine K t) :
    rearLine K t = recordLine K t := by
  have ne := knot_distinct K (ord (show (3:Fin 6) < 4 by decide))
    (by linarith [ord (show (0:Fin 6) < 3 by decide), ord (show (4:Fin 6) < 5 by decide)])
  exact chord_line (A := K.curve (t 0)) (V := K.curve (t 1) - K.curve (t 0))
    (line 3) (line 4) ne

end
end Tame
end

/-! ## KernelData -/
section

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable {τ w : ℝ}

abbrev FramePair := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}

def pairClock (w : ℝ) (i : FramePair) (x : FrameBase τ) :=
  (clock w x i.val.1, clock w x i.val.2)

theorem pairClock_continuous (w : ℝ) (i : FramePair) :
    Continuous (pairClock (τ := τ) w i) :=
  (clock_continuous w _).prodMk (clock_continuous w _)

def FlatFrame (K : Knot) (w : ℝ) (x : FrameBase τ) : Prop :=
  ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧
    ∀ i, clock w x i ∈ interior (K.curve ⁻¹' {y | H y = d})

end
end Tame.Ray.Box
end

/-! ## Tame.Continuum -/
section

/-!
# Simultaneous exclusion of disconnected families of lines

We code a line by its distance function with the pointwise topology.
A connected family of frames whose rear lines have codes in a totally
disconnected set has one fixed rear line. If the line carries no arc of
the knot, a connected family with all four vertices on that line is
constant. Compactness of families of codes permits countably many such
exclusions together with countably many active-contact exclusions.
-/
namespace Tame.Ray.Box
open Set
open scoped RealInnerProductSpace
noncomputable section

def lineCode (A : Set Space) : Space → ℝ := fun x => Metric.infDist x A

theorem lineCode_injective {A B : Set Space}
    (ca : IsClosed A) (na : A.Nonempty) (cb : IsClosed B) (nb : B.Nonempty)
    (eq : lineCode A = lineCode B) : A = B := by
  ext x
  rw [ca.mem_iff_infDist_zero na,cb.mem_iff_infDist_zero nb,
    show Metric.infDist x A = Metric.infDist x B from congrFun eq x]

theorem lineCode_eval_continuous {X : Type*} [TopologicalSpace X] {a v y : X → Space}
    (ca : Continuous a) (cv : Continuous v) (nz : ∀ x, v x ≠ 0) (cy : Continuous y) :
    Continuous (fun x => lineCode (axisLine (a x) (v x)) (y x)) := by
  let n (x : X) := ‖v x‖⁻¹ • v x
  have cn : Continuous n :=
    (cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cv
  have norm (x : X) : ‖n x‖ = 1 := by
    unfold n
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))]
  have same (x : X) : axisLine (a x) (n x) = axisLine (a x) (v x) := by
    unfold n axisLine
    rw [Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr (nz x))).isUnit]
  have h := continuous_axis_dist ca cn norm cy
  simp_rw [same] at h
  exact h

theorem lineCode_continuous {X : Type*} [TopologicalSpace X] {a v : X → Space}
    (ca : Continuous a) (cv : Continuous v) (nz : ∀ x, v x ≠ 0) :
    Continuous (fun x => lineCode (axisLine (a x) (v x))) := by
  apply continuous_pi
  intro y
  exact lineCode_eval_continuous ca cv nz (continuous_const : Continuous (fun _ : X => y))

variable (K : Knot) {τ w L : ℝ} {ι κ : Type*} [Countable ι] [Countable κ]

end
end Tame.Ray.Box
end

/-! ## FullTuples -/
section

/-!
# Compact exhaustion with strictly forward hits

Keep both additional times until after cutting up the open conditions.
Projection of a closed piece then retains its two witnesses even at a
limit of frames. Closing the projected locus directly could merge times.
-/
namespace Tame.Ray.Box
open Set Topology Filter
open scoped RealInnerProductSpace
noncomputable section

abbrev FullBase (τ : ℝ) := FrameBase τ × Time × Time

theorem six_time_cont {τ : ℝ} {X : Type} [TopologicalSpace X] {z : X → Base τ}
    {a b h j : X → Time} (cz : Continuous z) (ca : Continuous a) (cb : Continuous b)
    (ch : Continuous (fun x => (h x).val)) (cj : Continuous (fun x => (j x).val)) (i : Fin 6) :
    Continuous (fun x => Split.six (z x) (a x) (b x) (h x) (j x) i) := by
  have u := cz.fst.subtype_val
  have v := u.add cz.snd.subtype_val
  fin_cases i
  · exact u
  · exact u.add ch
  · exact u.add ca.subtype_val
  · exact v
  · exact v.add cj
  · exact u.add cb.subtype_val

theorem time_continuous {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (i : Fin 6) :
    Continuous (fun y : FullBase τ => Split.orderedTimes hw hs y.1 y.2.1 y.2.2 i) := by
  unfold Split.orderedTimes
  apply six_time_cont continuous_fst.fst continuous_snd.fst continuous_snd.snd _ _ i
  · exact (gap_continuous w false).comp continuous_fst
  exact (gap_continuous w true).comp continuous_fst

def ForwardTuple (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (z : FullBase τ) : Prop :=
  let t := Split.orderedTimes hw hs z.1 z.2.1 z.2.2
  StrictMono t ∧ t 5 < t 0 + 1 ∧ SeparatedTriples K (K.curve ∘ t) ∧
    (∀ i, K.curve (t i) ∈ through K (wz K hw hs z.1)) ∧ Split.AheadHits K z.1 z.2.1 z.2.2

def CompletedForward (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (x : FrameBase τ) : Prop :=
  ∃ a b : Time, ForwardTuple K hw hs (x,a,b)

theorem ForwardTuple.forget {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {z : FullBase τ} (h : ForwardTuple K hw hs z) : CompletedForward K hw hs z.1 :=
  ⟨z.2.1,z.2.2,h⟩

theorem tuple_pieces (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) :
    ∃ F : ℕ → Set (FullBase τ), (∀ n, IsCompact (F n)) ∧
      ∀ z, ForwardTuple K hw hs z ↔ ∃ n, z ∈ F n := by
  let X := FrameBase τ × Time × Time
  let t (p : X) := Split.orderedTimes hw hs p.1 p.2.1 p.2.2
  have ct (i : Fin 6) : Continuous (fun p => t p i) := time_continuous hw hs i
  let P (p : X) := K.curve ∘ t p
  have cp (i : Fin 6) : Continuous (fun p => P p i) := K.continuous.comp (ct i)
  let U := {p : X | StrictMono (t p) ∧ t p 5 < t p 0 + 1 ∧ SeparatedTriples K (P p) ∧
    Split.AheadHits K p.1 p.2.1 p.2.2}
  have ou : IsOpen U := by
    have om : IsOpen {p : X | StrictMono (t p)} := by
      apply isOpen_iff_mem_nhds.mpr
      intro p hp
      change ∀ᶠ q in 𝓝 p, ∀ i j : Fin 6, i < j → t q i < t q j
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases ij : i < j
      · exact ((isOpen_lt (ct i) (ct j)).eventually_mem (x := p) (hp ij)).mono
          fun _ h _ => h
      exact Eventually.of_forall fun _ h => (ij h).elim
    have oa : IsOpen {p : X | Split.AheadHits K p.1 p.2.1 p.2.2} := by
      have dir := (cp 3).sub (cp 0)
      have e (i : Fin 6) : Continuous (fun p => ⟪P p i - P p 3,P p 3 - P p 0⟫) :=
        ((cp i).sub (cp 3)).inner dir
      have c : Continuous (fun _ : X => (0:ℝ)) := continuous_const
      exact (isOpen_lt c (e 2)).inter (isOpen_lt c (e 5))
    exact om.inter ((isOpen_lt (ct 5) ((ct 0).add continuous_const)).inter
      (((isOpen_separatedTriples K).preimage (continuous_pi cp)).inter oa))
  let D := {p : X | ∀ i, P p i ∈ through K (wz K hw hs p.1)}
  have cd : IsClosed D := by
    unfold D
    rw [ofPred_forall]
    apply isClosed_iInter
    intro i
    simp_rw [wz_line, (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)]
    exact isClosed_eq (lineCode_eval_continuous
      ((K.continuous.comp (start_continuous true)).comp continuous_fst)
      ((chord_continuous K w).comp continuous_fst)
      (fun p => chord_ne K hw hs p.1) (cp i)) continuous_const
  obtain ⟨C,cC,sub,eq,_⟩ := ou.exists_iUnion_isClosed
  refine ⟨fun n => C n ∩ D,fun n => ((cC n).inter cd).isCompact,?_⟩
  intro x
  constructor
  · rintro ⟨ord,width,sep,onLine,forward⟩
    have h : x ∈ ⋃ n, C n := by rw [eq]; exact ⟨ord,width,sep,forward⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ⟨n,hn,onLine⟩
  · rintro ⟨n,hn,onLine⟩
    obtain ⟨ord,width,sep,forward⟩ := sub n hn
    exact ⟨ord,width,sep,onLine,forward⟩

def RegularTuple {τ : ℝ} (w : ℝ) (S : Set (FullBase τ)) (x : FullBase τ) : Prop :=
  ∀ i : FramePair, ∀ U ∈ 𝓝 x, pairClock w i x.1 ∈ interior ((pairClock w i ∘ Prod.fst) '' (U ∩ S))

structure FullFamily (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (S : Set (FullBase τ)) : Prop where
  nonempty : S.Nonempty
  regular : Dense {z : S | RegularTuple w S z.val}
  complete : ∀ z ∈ S, ForwardTuple K hw hs z
  nonflat : ∀ z ∈ S, ¬ FlatFrame K w z.1

def OpenPairs (K : Knot) : Prop :=
  ∃ (τ w : ℝ) (hw : 0 < w) (hs : w < 1/2) (S : Set (FullBase τ)), FullFamily K hw hs S

end
end Tame.Ray.Box
end

/-! ## GridSlices -/
section
namespace Tame
open Set Topology

/-!
# Choosing slices away from a countable family of closed exceptional sets

A compact planar set of empty interior meets every line of a suitably
chosen countable dense rectangular grid in a totally disconnected set.
If all joint fibers are totally disconnected, the preimages of these
sections are themselves compact totally disconnected sets. Off those
sections, any connected subset has both coordinates constant.
-/

variable {ι : Type*} [Countable ι]

theorem vertical_grid_avoiding (Q : Set (ℝ × ℝ)) (hc : IsCompact Q) (empty : interior Q = ∅)
    (A : ι → Set ℝ) (closed : ∀ j, IsClosed (A j)) (thin : ∀ j, interior (A j) = ∅) :
    ∃ D : Set ℝ, D.Countable ∧ Dense D ∧ (∀ d ∈ D, ∀ j, d ∉ A j) ∧
      ∀ d ∈ D, IsTotallyDisconnected {y : ℝ | (d,y) ∈ Q} := by
  let J := {p : ℚ × ℚ // p.1 < p.2}
  let I (p : J) := Ioo (p.val.1 : ℝ) (p.val.2 : ℝ)
  let U (p : J) := ⋃ y ∈ I p, {x : ℝ | (x,y) ∉ Q}
  have op (p : J) : IsOpen (U p) :=
    isOpen_biUnion fun y _ => hc.isClosed.isOpen_compl.preimage
      ((continuous_id : Continuous (fun x : ℝ => x)).prodMk (continuous_const (y := y)))
  have dq : Dense Qᶜ := by rw [dense_iff_closure_eq, closure_compl, empty, compl_empty]
  have de (p : J) : Dense (U p) := by
    apply dense_iff_inter_open.mpr
    intro W ow nw
    have ni : (I p).Nonempty := nonempty_Ioo.mpr (Rat.cast_lt.mpr p.property)
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,miss⟩ :=
      dq.inter_open_nonempty (W ×ˢ I p) (ow.prod isOpen_Ioo) (nw.prod ni)
    exact ⟨x,hx,mem_biUnion hy miss⟩
  let V : J ⊕ ι → Set ℝ := Sum.elim U (fun j => (A j)ᶜ)
  have ov (j) : IsOpen (V j) := by
    cases j with
    | inl i => exact op i
    | inr i => exact (closed i).isOpen_compl
  have dv (j) : Dense (V j) := by
    cases j with
    | inl i => exact de i
    | inr i =>
      change Dense (A i)ᶜ
      rw [dense_iff_closure_eq, closure_compl, thin, compl_empty]
  obtain ⟨D,sub,count,dense⟩ := (dense_iInter_of_isOpen ov dv).exists_countable_dense_subset
  refine ⟨D,count,dense,fun _ hd j => mem_iInter.mp (sub hd) (.inr j),?_⟩
  intro d hd
  apply isTotallyDisconnected_iff_lt.mpr
  intro x _ y _ xy
  obtain ⟨p,xp,py⟩ := exists_rat_btwn xy
  obtain ⟨q,pq,qy⟩ := exists_rat_btwn py
  let j : J := ⟨(p,q), Rat.cast_lt.mp pq⟩
  obtain ⟨z,hz,miss⟩ := mem_iUnion₂.mp (show d ∈ U j from mem_iInter.mp (sub hd) (.inl j))
  exact ⟨z,miss,xp.trans hz.1,hz.2.trans qy⟩

theorem rectangular_grid_avoiding (Q : Set (ℝ × ℝ)) (hc : IsCompact Q) (empty : interior Q = ∅)
    (A : ι → Set ℝ) (closed : ∀ j, IsClosed (A j)) (thin : ∀ j, interior (A j) = ∅) :
    ∃ D E : Set ℝ, D.Countable ∧ E.Countable ∧ Dense D ∧ Dense E ∧
      (∀ d ∈ D, ∀ j, d ∉ A j) ∧ (∀ e ∈ E, ∀ j, e ∉ A j) ∧
      (∀ d ∈ D, IsTotallyDisconnected {y : ℝ | (d,y) ∈ Q}) ∧
      (∀ e ∈ E, IsTotallyDisconnected {x : ℝ | (x,e) ∈ Q}) := by
  let h := Homeomorph.prodComm ℝ ℝ
  obtain ⟨D,cd,dd,ad,sd⟩ := vertical_grid_avoiding Q hc empty A closed thin
  obtain ⟨E,ce,de,ae,se⟩ := vertical_grid_avoiding (h ⁻¹' Q) (h.isCompact_preimage.mpr hc)
    (by rw [← h.preimage_interior,empty,preimage_empty]) A closed thin
  exact ⟨D,E,cd,ce,dd,de,ad,ae,sd,se⟩

variable {B : Type*} [TopologicalSpace B]

omit [Countable ι] in
private theorem good_thin_slice (S : Set B) (a b : B → ℝ) (hc : IsCompact S)
    (ca : Continuous a) (cb : Continuous b)
    (fib : ∀ u v, IsTotallyDisconnected {x ∈ S | a x = u ∧ b x = v})
    (d : ℝ) (hs : IsTotallyDisconnected {y | (d,y) ∈ (fun x => (a x,b x)) '' S}) :
    IsCompact {x ∈ S | a x = d} ∧ IsTotallyDisconnected {x ∈ S | a x = d} := by
  refine ⟨hc.inter_right (isClosed_eq ca continuous_const),?_⟩
  apply Continuation.isTotallyDisconnected_of_image_fibers cb.continuousOn
  · intro T sub
    apply hs T
    intro y hy
    obtain ⟨x,⟨hx,eq⟩,rfl⟩ := sub hy
    exact ⟨x,hx,Prod.ext eq rfl⟩
  · intro y _ T sub
    apply fib d y T
    intro x hx
    exact ⟨(sub hx).1.1,(sub hx).1.2,(sub hx).2⟩

omit [Countable ι] [TopologicalSpace B] in
private theorem image_misses_grid {T : Set B} {D : Set ℝ} (dense : Dense D)
    (a : B → ℝ) (miss : ∀ x ∈ T, a x ∉ D) : IsTotallyDisconnected (a '' T) := by
  apply isTotallyDisconnected_iff_lt.mpr
  intro x _ y _ xy
  obtain ⟨d,hd,btw⟩ := dense.exists_between xy
  refine ⟨d,?_,btw⟩
  rintro ⟨z,hz,rfl⟩
  exact miss z hz hd

theorem slicing_avoiding (S : Set B) (a b : B → ℝ) (hc : IsCompact S)
    (ca : Continuous a) (cb : Continuous b)
    (empty : interior ((fun x => (a x,b x)) '' S) = ∅)
    (fib : ∀ u v, IsTotallyDisconnected {x ∈ S | a x = u ∧ b x = v})
    (A : ι → Set ℝ) (closed : ∀ j, IsClosed (A j)) (thin : ∀ j, interior (A j) = ∅) :
    ∃ F : ℕ → Set B, (∀ i, IsCompact (F i) ∧ IsTotallyDisconnected (F i) ∧ F i ⊆ S ∧
      (∀ x ∈ F i, (∀ j, a x ∉ A j) ∨ (∀ j, b x ∉ A j))) ∧
      ∀ T ⊆ S, (∀ i x, x ∈ T → x ∉ F i) → IsTotallyDisconnected T := by
  obtain ⟨D,E,cd,ce,dd,de,ad,ae,sd,se⟩ := rectangular_grid_avoiding _
    (hc.image (ca.prodMk cb)) empty A closed thin
  letI : Countable D := cd.to_subtype
  letI : Countable E := ce.to_subtype
  letI : Nonempty D := dd.nonempty.to_subtype
  obtain ⟨idx,onto⟩ := exists_surjective_nat (D ⊕ E)
  let G : D ⊕ E → Set B := Sum.elim (fun d => {x ∈ S | a x = d.val})
    (fun e => {x ∈ S | b x = e.val})
  have good (j) : IsCompact (G j) ∧ IsTotallyDisconnected (G j) := by
    cases j with
    | inl d => exact good_thin_slice S a b hc ca cb fib d.val (sd d.val d.property)
    | inr e =>
      apply good_thin_slice S b a hc cb ca
      · intro u v T sub
        apply fib v u T
        intro x hx
        exact ⟨(sub hx).1,(sub hx).2.2,(sub hx).2.1⟩
      · intro T sub
        apply se e.val e.property T
        intro y hy
        obtain ⟨x,hx,eq⟩ := sub hy
        exact ⟨x,hx,congrArg Prod.swap eq⟩
  have bound (j) : G j ⊆ S ∧ ∀ x ∈ G j, (∀ u, a x ∉ A u) ∨ (∀ u, b x ∉ A u) := by
    cases j with
    | inl d =>
      refine ⟨fun _ h => h.1,fun x hx => Or.inl ?_⟩
      rw [show a x = d.val from hx.2]
      exact ad d.val d.property
    | inr e =>
      refine ⟨fun _ h => h.1,fun x hx => Or.inr ?_⟩
      rw [show b x = e.val from hx.2]
      exact ae e.val e.property
  refine ⟨G ∘ idx,fun i => ⟨(good (idx i)).1,(good (idx i)).2,bound (idx i)⟩,?_⟩
  intro T sub miss
  have ma : IsTotallyDisconnected (a '' T) := by
    apply image_misses_grid dd
    intro x hx hd
    obtain ⟨i,hi⟩ := onto (.inl ⟨a x,hd⟩)
    apply miss i x hx
    rw [Function.comp_apply,hi]
    exact ⟨sub hx,rfl⟩
  have mb : IsTotallyDisconnected (b '' T) := by
    apply image_misses_grid de
    intro x hx he
    obtain ⟨i,hi⟩ := onto (.inr ⟨b x,he⟩)
    apply miss i x hx
    rw [Function.comp_apply,hi]
    exact ⟨sub hx,rfl⟩
  intro V vs con x hx y hy
  have va := ma (a '' V) (image_mono vs) (con.image a ca.continuousOn)
  have vb := mb (b '' V) (image_mono vs) (con.image b cb.continuousOn)
  apply fib (a x) (b x) V _ con hx hy
  intro z hz
  exact ⟨sub (vs hz),va (mem_image_of_mem a hz) (mem_image_of_mem a hx),
    vb (mem_image_of_mem b hz) (mem_image_of_mem b hx)⟩

end Tame
end

/-! ## GridKernel -/
section
namespace Tame
open Set Topology TopologicalSpace
variable {B ι Y : Type*} [MetricSpace B] [SecondCountableTopology B]
    [TopologicalSpace Y] [T2Space Y] [Countable ι]

/-!
# A compact family with simultaneous local freedom of the projections

Remove every open part that admits a countable cover by compact sets
whose image under one of the maps has empty interior. A countable basis
keeps the removed part countably covered. If anything remains, each map
is open at every point of a single dense set, relative to the remaining
compact set. The map witnessing thinness may vary between cover pieces.
-/

omit [T2Space Y] [Countable ι] in
theorem compact_projection_kernel (S : Set B) (f : ι → B → Y) (hc : IsCompact S) :
    (∃ C : Set (Set B), C.Countable ∧
      (∀ A ∈ C, A ⊆ S ∧ IsCompact A ∧ ∃ i, interior (f i '' A) = ∅) ∧ S ⊆ ⋃₀ C) ∨
    ∃ K ⊆ S, IsCompact K ∧ K.Nonempty ∧
      ∀ W : Set B, IsOpen W → (W ∩ K).Nonempty → ∀ i, (interior (f i '' (W ∩ K))).Nonempty := by
  classical
  let thin (A : Set B) := A ⊆ S ∧ IsCompact A ∧ ∃ i, interior (f i '' A) = ∅
  let good (U : Set B) := ∃ C : Set (Set B), C.Countable ∧
    (∀ A ∈ C, thin A) ∧ U ∩ S ⊆ ⋃₀ C
  let L := {U ∈ countableBasis B | good U}
  letI : Countable L := ((countable_countableBasis B).mono
    (show L ⊆ countableBasis B from fun _ hu => hu.1)).to_subtype
  have localC (U : L) : good U.val := U.property.2
  unfold good at localC
  choose sets small valid covers using localC
  let C := ⋃ U, sets U
  let V := ⋃ U : L, U.val
  have cnt : C.Countable := countable_iUnion small
  have ok : ∀ A ∈ C, thin A := by
    intro A hA
    obtain ⟨U,hU⟩ := mem_iUnion.mp hA
    exact valid U A hU
  have removed : V ∩ S ⊆ ⋃₀ C := by
    intro x hx
    obtain ⟨U,hU⟩ := mem_iUnion.mp hx.1
    obtain ⟨A,ha,hx⟩ := mem_sUnion.mp (covers U ⟨hU,hx.2⟩)
    exact mem_sUnion.mpr ⟨A,mem_iUnion.mpr ⟨U,ha⟩,hx⟩
  let K := S ∩ Vᶜ
  have op : IsOpen V := isOpen_iUnion fun U => isOpen_of_mem_countableBasis U.property.1
  have kc : IsCompact K := hc.inter_right op.isClosed_compl
  by_cases kn : K.Nonempty
  · right
    refine ⟨K,inter_subset_left,kc,kn,?_⟩
    rintro W ow ⟨x,hx,hk⟩ i
    obtain ⟨U,hU,xU,sub⟩ := (isBasis_countableBasis B).exists_closure_subset (ow.mem_nhds hx)
    by_contra bad
    let A := closure U ∩ K
    have ta : thin A := by
      refine ⟨fun _ hz => hz.2.1,kc.inter_left isClosed_closure,i,?_⟩
      apply not_nonempty_iff_eq_empty.mp
      intro h
      exact bad (h.mono (interior_mono (image_mono (show A ⊆ W ∩ K from fun _ h => ⟨sub h.1,h.2⟩))))
    have g : good U := by
      refine ⟨insert A C,cnt.insert A,?_,?_⟩
      · intro Z hz
        rcases mem_insert_iff.mp hz with rfl|hz
        · exact ta
        exact ok Z hz
      rw [sUnion_insert]
      intro z hz
      by_cases h : z ∈ V
      · exact Or.inr (removed ⟨h,hz.2⟩)
      exact Or.inl ⟨subset_closure hz.1,hz.2,h⟩
    exact hk.2 (mem_iUnion.mpr ⟨⟨U,hU,g⟩,xU⟩)
  · left
    refine ⟨C,cnt,ok,?_⟩
    intro x hx
    exact removed ⟨by_contra (fun h => kn ⟨x,hx,h⟩),hx⟩

theorem dense_open_projections (K : Set B) (f : ι → B → Y)
    (kc : IsCompact K) (cf : ∀ i, Continuous (f i))
    (project : ∀ W : Set B, IsOpen W → (W ∩ K).Nonempty → ∀ i,
      (interior (f i '' (W ∩ K))).Nonempty) :
    Dense {x : K | ∀ i : ι, ∀ U ∈ 𝓝 (x.val : B), f i x.val ∈ interior (f i '' (U ∩ K))} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp kc
  letI : Countable (countableBasis B) := (countable_countableBasis B).to_subtype
  let J := ι × ↥(countableBasis B)
  let P (j : J) := f j.1 '' (closure j.2.val ∩ K)
  let D (j : J) := {x : K | f j.1 x.val ∉ frontier (P j)}
  have cp (j : J) : IsClosed (P j) :=
    ((kc.inter_left isClosed_closure).image (cf j.1)).isClosed
  have op (j : J) : IsOpen (D j) :=
    isClosed_frontier.isOpen_compl.preimage ((cf j.1).comp continuous_subtype_val)
  have de (j : J) : Dense (D j) := by
    apply dense_iff_inter_open.mpr
    intro A oA nA
    obtain ⟨W,ow,rfl⟩ := isOpen_induced_iff.mp oA
    obtain ⟨x,hx⟩ := nA
    have h := project W ow ⟨x.val,hx,x.property⟩ j.1
    by_contra miss
    have sub : f j.1 '' (W ∩ K) ⊆ frontier (P j) := by
      rintro _ ⟨z,hz,rfl⟩
      by_contra out
      exact miss ⟨⟨z,hz.2⟩,hz.1,out⟩
    exact h.ne_empty (eq_empty_of_subset_empty
      ((interior_mono sub).trans (interior_frontier (cp j)).subset))
  apply (dense_iInter_of_isOpen op de).mono
  intro x hx i U hU
  obtain ⟨W,hw,xw,sub⟩ := (isBasis_countableBasis B).exists_closure_subset hU
  let j : J := (i,⟨W,hw⟩)
  have ins : f i x.val ∈ interior (P j) := by
    by_contra miss
    apply mem_iInter.mp hx j
    exact ⟨subset_closure (mem_image_of_mem (f i) (show x.val ∈ closure W ∩ K from
      ⟨subset_closure xw,x.property⟩)),miss⟩
  exact interior_mono (image_mono (show closure W ∩ K ⊆ U ∩ K from
    fun _ h => ⟨sub h.1,h.2⟩)) ins

theorem projection_kernel (S : Set B) (f : ι → B → Y) (hc : IsCompact S)
    (cf : ∀ i, Continuous (f i)) :
    (∃ C : Set (Set B), C.Countable ∧
      (∀ A ∈ C, A ⊆ S ∧ IsCompact A ∧ ∃ i, interior (f i '' A) = ∅) ∧ S ⊆ ⋃₀ C) ∨
    ∃ K ⊆ S, IsCompact K ∧ K.Nonempty ∧
      Dense {x : K | ∀ i : ι, ∀ U ∈ 𝓝 (x.val : B), f i x.val ∈ interior (f i '' (U ∩ K))} := by
  rcases compact_projection_kernel S f hc with c|⟨K,ks,kc,kn,project⟩
  · exact Or.inl c
  exact Or.inr ⟨K,ks,kc,kn,dense_open_projections K f kc cf project⟩

end Tame
end

/-! ## LinePieces -/
section

/-!
# Active contacts with a moving line

At any given time a knot can be locally straight on at most one line.
The times of local straightness form an open set. Among those times the
condition that the moving line differs from the local straight line is
also open. Exhausting this latter open set by closed sets gives a
countable closed cover of the active incidence locus, including for a
knot with arbitrarily many straight pieces.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot)

theorem local_line_unique {t : ℝ} {l m : LineParam}
    (hl : t ∈ interior (K.curve ⁻¹' through K l))
    (hm : t ∈ interior (K.curve ⁻¹' through K m)) :
    through K l = through K m := by
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hl) (mem_interior_iff_mem_nhds.mp hm))
  obtain ⟨s,ts,hs⟩ := exists_between (lt_min hb (lt_add_of_pos_right t zero_lt_one))
  have ne := knot_distinct K ts (lt_min_iff.mp hs).2
  have ht := sub (show t ∈ Ioo a b from ⟨ha,hb⟩)
  have hy := sub (show s ∈ Ioo a b from ⟨ha.trans ts,(lt_min_iff.mp hs).1⟩)
  exact (chord_line (A := K.curve l.1) (V := l.2) ht.1 hy.1 ne).symm.trans
    (chord_line (A := K.curve m.1) (V := m.2) ht.2 hy.2 ne)

theorem active_moving_line {X : Type*} [PseudoMetricSpace X] (L : X → LineParam)
    (t : X → ℝ) (ct : Continuous t)
    (cl : Continuous (fun x => lineCode (through K (L x))))
    (inc : IsClosed {x | K.curve (t x) ∈ through K (L x)}) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧
      ∀ x, K.curve (t x) ∈ K.activeImage (through K (L x)) ↔ ∃ n, x ∈ F n := by
  let A (l : LineParam) := t ⁻¹' interior (K.curve ⁻¹' through K l)
  let B (l : LineParam) := {x | lineCode (through K (L x)) ≠ lineCode (through K l)}
  have oa (l) : IsOpen (A l) := isOpen_interior.preimage ct
  have ob (l) : IsOpen (B l) := (isClosed_eq cl continuous_const).isOpen_compl
  have oc := isOpen_iUnion fun l => (oa l).inter (ob l)
  obtain ⟨C,cC,sub,eq,_⟩ := oc.exists_iUnion_isClosed
  refine ⟨fun n => {x | K.curve (t x) ∈ through K (L x)} ∩ ((⋃ l, A l)ᶜ ∪ C n),
    fun n => inc.inter ((isOpen_iUnion oa).isClosed_compl.union (cC n)), ?_⟩
  intro x
  have closed : IsClosed (through K (L x)) := axisLine_closed _ _
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq closed]
  constructor
  · rintro ⟨hx,bad⟩
    by_cases h : x ∈ ⋃ l, A l
    · obtain ⟨l,hl⟩ := mem_iUnion.mp h
      have diff : x ∈ B l := by
        intro e
        have same : through K (L x) = through K l :=
          lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
            (axisLine_closed _ _) (axisLine_nonempty _ _) e
        apply bad
        rw [same]
        exact hl
      have hh : x ∈ ⋃ n, C n := by rw [eq]; exact mem_iUnion.mpr ⟨l,hl,diff⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp hh
      exact ⟨n,hx,Or.inr hn⟩
    exact ⟨0,hx,Or.inl h⟩
  · rintro ⟨n,hx,hn⟩
    refine ⟨hx,fun h => ?_⟩
    rcases hn with absent|present
    · exact absent (mem_iUnion.mpr ⟨L x,h⟩)
    obtain ⟨l,hl,ne⟩ := mem_iUnion.mp (sub n present)
    exact ne (congrArg lineCode (local_line_unique K h hl))

theorem active_line_pieces {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (j : Fin 4) :
    ∃ F : ℕ → Set (FrameBase τ), (∀ n, IsClosed (F n)) ∧
      ∀ x, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x)) ↔ ∃ n, x ∈ F n := by
  simp_rw [← clock_vertices]
  have ct := clock_continuous (τ := τ) w j
  apply active_moving_line K (wz K hw hs) _ ct
  · simp_rw [wz_line]
    exact lineCode_continuous (K.continuous.comp (start_continuous true))
      (chord_continuous K w) (chord_ne K hw hs)
  simp_rw [wz_line, (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)]
  exact isClosed_eq (lineCode_eval_continuous (K.continuous.comp (start_continuous true))
    (chord_continuous K w) (chord_ne K hw hs) (K.continuous.comp ct)) continuous_const

end
end Tame.Ray.Box
end

/-! ## PlanePieces -/
section

/-! Active coordinates and coordinates avoiding the rational grid both have
totally disconnected ranges. Together they determine the whole frame. -/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

theorem disconnected_clocks (hs : w < 1/2) {S : Set (FrameBase τ)}
    (small : ∀ j, IsTotallyDisconnected ((fun z => clock w z j) '' S)) :
    IsTotallyDisconnected S := by
  intro T sub con x hx y hy
  apply clock_injective hs
  funext j
  exact small j _ (image_mono sub) (con.image _ (clock_continuous w j).continuousOn)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem fixed_clock {P : Set Space} (c : IsClosed P) (i : Fin 4)
    {T : Set (FrameBase τ)} (h : ∀ x ∈ T, vertices K w x i ∈ K.activeImage P) :
    IsTotallyDisconnected ((fun z => clock w z i) '' T) := by
  intro U sub
  apply K.activeTimes_totallyDisconnected c U
  intro a ha
  obtain ⟨z,hz,rfl⟩ := sub ha
  rw [← K.curve_mem_activeImage_iff,clock_vertices]
  exact h z hz

theorem irrational_clock {T : Set (FrameBase τ)} (i : Fin 4)
    (h : ∀ x ∈ T, ∀ r : ℚ, clock w x i ≠ (r : ℝ)) :
    IsTotallyDisconnected ((fun z => clock w z i) '' T) := by
  apply isTotallyDisconnected_iff_lt.mpr
  intro a _ b _ ab
  obtain ⟨r,ar,rb⟩ := exists_rat_btwn ab
  refine ⟨r,?_,ar,rb⟩
  rintro ⟨z,hz,e⟩
  exact h z hz r e

end
end Tame.Ray.Box
end

/-! ## MovingFibers -/
section

namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

theorem CompletedForward.distinct (h : CompletedForward K hw hs x) :
    Function.Injective (vertices K w x) := by
  obtain ⟨a,b,ord,width,_⟩ := h
  let t := orderedTimes hw hs x a b
  have ne (i j : Fin 6) (ij : i < j) : K.curve (t i) ≠ K.curve (t j) :=
    knot_distinct K (ord ij) (by
      exact lt_of_le_of_lt (ord.monotone (show j ≤ 5 from Fin.le_last _))
        (width.trans_le (add_le_add_left (ord.monotone (Fin.zero_le i)) _)))
  have inj : Function.Injective frameIndex := by decide
  intro i j eq
  rw [← six_frame K hw hs x a b i,← six_frame K hw hs x a b j] at eq
  apply inj
  rcases lt_trichotomy (frameIndex i) (frameIndex j) with l|e|l
  · exact (ne _ _ l eq).elim
  · exact e
  exact (ne _ _ l eq.symm).elim

theorem CompletedForward.on_line (co : CompletedForward K hw hs x) (j : Fin 4) :
    vertices K w x j ∈ through K (wz K hw hs x) := by
  obtain ⟨a,b,h⟩ := co
  rw [← six_frame K hw hs x a b j]
  exact h.2.2.2.1 _

theorem CompletedForward.same_height (co : CompletedForward K hw hs x)
    {i j : Fin 4} (ij : i ≠ j) (H : Space →ₗ[ℝ] ℝ) {d : ℝ}
    (a : H (vertices K w x i) = d) (b : H (vertices K w x j) = d) (k : Fin 4) :
    H (vertices K w x k) = d :=
  (height_on_line (co.on_line i) (co.on_line j) (co.distinct.ne ij) H
    (b.trans a.symm) (co.on_line k)).trans a

open scoped RealInnerProductSpace in
/-- Projection along the secant separates every pair on the line. -/
theorem CompletedForward.projection (co : CompletedForward K hw hs x) :
    let p := innerₗ Space (vertices K w x 2 - vertices K w x 0)
    p (vertices K w x 0) < p (vertices K w x 2) ∧ InjOn p (through K (wz K hw hs x)) := by
  intro p
  have pos : p (vertices K w x 0) < p (vertices K w x 2) := by
    rw [← sub_pos,← map_sub]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr (co.distinct.ne (by decide)))
  refine ⟨pos,fun a ha b hb eq => ?_⟩
  by_contra ne
  have all := @height_on_line _ _ _ _ ha hb ne p eq.symm
  exact pos.ne ((all (co.on_line 0)).trans (all (co.on_line 2)).symm)

theorem isOpen_flat (K : Knot) (τ w : ℝ) : IsOpen {x : FrameBase τ | FlatFrame K w x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨H,d,hn,h⟩
  have m : ∀ᶠ y in 𝓝 x, ∀ j,
      clock w y j ∈ interior (K.curve ⁻¹' {z | H z = d}) :=
    Filter.eventually_all.mpr fun j => (clock_continuous w j).continuousAt
      (isOpen_interior.mem_nhds (h j))
  exact m.mono fun _ e => ⟨H,d,hn,e⟩

/-- Two distinct clock readings determine the geometric line. Each remaining
clock belongs to the frontier of that line's contact set. -/
theorem light_fiber {A : Set (FrameBase τ)}
    (comp : ∀ x ∈ A, CompletedForward K hw hs x)
    (act : ∀ x ∈ A, ∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x)))
    (i : FramePair) (u v : ℝ) :
    IsTotallyDisconnected {x ∈ A | clock w x i.val.1 = u ∧ clock w x i.val.2 = v} := by
  let L := axisLine (K.curve u) (K.curve v - K.curve u)
  apply disconnected_clocks hs
  intro j
  apply fixed_clock K (axisLine_closed (K.curve u) (K.curve v - K.curve u))
  rintro z ⟨az,hu,hv⟩
  have on (k) := K.activeImage_subset (axisLine_closed _ _) (act z az k)
  have eq : L = through K (wz K hw hs z) := by
    unfold L
    rw [← hu,← hv,clock_vertices,clock_vertices]
    exact chord_line (on _) (on _) ((comp z az).distinct.ne i.property)
  change _ ∈ K.activeImage L
  rw [eq]
  exact act z az j
end
end Tame.Ray.Box
end

/-! ## GridSupport -/
section

/-!
# Local supports at regular collinear frames

For an embedded knot the four frame vertices in a completed frame are
distinct. If a plane through their line supports a neighborhood of
one frame contact, pairwise openness forces every frame contact to be
interior to that plane. The arguments only vary frame coordinates.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

/-- For any position on the line, two choices of the fixed station
give opposite ratios with the same moving station. -/
private theorem opposite_ratios {s : Fin 4 → ℝ} (inj : Function.Injective s) (x : ℝ) :
    ∃ j k l, j ≠ k ∧ j ≠ l ∧
      0 < (x - s k) / (s j - s k) ∧ (x - s l) / (s j - s l) < 0 := by
  let f := Tuple.sort s
  have inc : StrictMono (s ∘ f) := (Tuple.monotone_sort s).strictMono_of_injective
    (inj.comp f.injective)
  have ab : s (f 0) < s (f 1) := inc (by decide : (0 : Fin 4) < 1)
  have bc : s (f 1) < s (f 2) := inc (by decide : (1 : Fin 4) < 2)
  have cd : s (f 2) < s (f 3) := inc (by decide : (2 : Fin 4) < 3)
  have ad := ab.trans (bc.trans cd)
  rcases lt_or_ge x (s (f 1)) with l|l
  · exact ⟨f 2,f 3,f 1,f.injective.ne (by decide),f.injective.ne (by decide),
      div_pos_of_neg_of_neg (sub_neg.mpr (l.trans (bc.trans cd))) (sub_neg.mpr cd),
      div_neg_of_neg_of_pos (sub_neg.mpr l) (sub_pos.mpr bc)⟩
  rcases lt_or_ge x (s (f 2)) with m|m
  · exact ⟨f 3,f 0,f 2,f.injective.ne (by decide),f.injective.ne (by decide),
      div_pos (sub_pos.mpr (ab.trans_le l)) (sub_pos.mpr ad),
      div_neg_of_neg_of_pos (sub_neg.mpr m) (sub_pos.mpr cd)⟩
  rcases lt_or_ge x (s (f 3)) with h|h
  · exact ⟨f 0,f 3,f 1,f.injective.ne (by decide),f.injective.ne (by decide),
      div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr ad),
      div_neg_of_pos_of_neg (sub_pos.mpr (bc.trans_le m)) (sub_neg.mpr ab)⟩
  exact ⟨f 1,f 0,f 2,f.injective.ne (by decide),f.injective.ne (by decide),
    div_pos (sub_pos.mpr (ab.trans_le l)) (sub_pos.mpr ab),
    div_neg_of_pos_of_neg (sub_pos.mpr (cd.trans_le h)) (sub_neg.mpr bc)⟩

private theorem signed_height {i j k A n : Space}
    (hi : i ∈ axisLine A n) (hj : j ∈ axisLine A n) (hk : k ∈ axisLine A n)
    (p H : Space →ₗ[ℝ] ℝ) (ne : p j ≠ p k) :
    H i - H k = ((p i - p k) / (p j - p k)) * (H j - H k) := by
  have jk : k ≠ j := fun e => ne (congrArg p e.symm)
  rw [← chord_line hk hj jk] at hi
  obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp hi
  have eq (f : Space →ₗ[ℝ] ℝ) : f i - f k = r * (f j - f k) := by
    rw [← map_sub,← e,map_smul,smul_eq_mul,map_sub]
  rw [eq H,eq p,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne)]

variable {τ w : ℝ} {K : Knot} {x : FrameBase τ}
    {hw : 0 < w} {hs : w < 1/2}

/-- The contact may be a frame vertex or either additional hit.
A one-sided support forces an open planar germ at every frame vertex. -/
theorem FullFamily.no_support {S : Set (FullBase τ)} {a : FullBase τ}
    (R : FullFamily K hw hs S) (ha : a ∈ S) (reg : RegularTuple w S a)
    (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (hn : H ≠ 0)
    (plane : ∀ j, H (vertices K w a.1 j) = d) (i : Fin 6) :
    ¬ ∀ᶠ t in 𝓝 (Split.orderedTimes hw hs a.1 a.2.1 a.2.2 i), d ≤ H (K.curve t) := by
  intro sup
  -- Vary one clock, keeping another fixed on the plane.
  have move {j k : Fin 4} (jk : j ≠ k) {P : FullBase τ → Prop} (ev : ∀ᶠ y in 𝓝 a, P y) :
      ∀ᶠ t in 𝓝 (clock w a.1 j), ∃ y ∈ S, P y ∧ clock w y.1 j = t ∧
        H (vertices K w y.1 k) = d := by
    let q : FramePair := ⟨(j,k),jk⟩
    have near := mem_interior_iff_mem_nhds.mp (reg q _ ev)
    have c : Continuous (fun t : ℝ => (t,clock w a.1 k)) := continuous_id.prodMk continuous_const
    filter_upwards [c.continuousAt.preimage_mem_nhds (x := clock w a.1 j) near] with t ht
    obtain ⟨y,⟨py,hy⟩,e⟩ := ht
    have eqk : clock w y.1 k = clock w a.1 k := congrArg Prod.snd e
    exact ⟨y,hy,py,congrArg Prod.fst e,by rw [← clock_vertices,eqk,clock_vertices,plane]⟩
  let p := innerₗ Space (vertices K w a.1 2 - vertices K w a.1 0)
  have co := (R.complete a ha).forget
  have inj : Function.Injective (fun j => p (vertices K w a.1 j)) :=
    fun i j eq => co.distinct (co.projection.2 (co.on_line i) (co.on_line j) eq)
  let u (y : FullBase τ) := Split.orderedTimes hw hs y.1 y.2.1 y.2.2 i
  have cu : Continuous u := time_continuous hw hs i
  let b (j : Fin 4) (y : FullBase τ) := p (vertices K w y.1 j)
  let r (j k : Fin 4) (y) := (p (K.curve (u y)) - b k y) / (b j y - b k y)
  have cb (j) : Continuous (b j) := p.continuous_of_finiteDimensional.comp
    ((continuous_apply j).comp ((vertices_continuous K w).comp continuous_fst))
  have sign {j k : Fin 4} (jk : j ≠ k) {P : ℝ → Prop} (op : IsOpen {x | P x})
      (h : P (r j k a)) :
      ∀ᶠ t in 𝓝 (clock w a.1 j), ∃ s, P s ∧ 0 ≤ s * (H (K.curve t) - d) := by
    have den := ((cb j).sub (cb k)).continuousAt (x := a)
    have diff := sub_ne_zero.mpr (inj.ne jk)
    have cr : ContinuousAt (r j k) a :=
      ((p.continuous_of_finiteDimensional.comp (K.continuous.comp cu)).sub (cb k)).continuousAt.div den diff
    filter_upwards [move jk ((cu.continuousAt.tendsto.eventually sup).and
      ((den.eventually_ne diff).and (cr.preimage_mem_nhds (op.mem_nhds h))))] with t ht
    obtain ⟨y,hy,⟨up,ne,py⟩,rfl,eq⟩ := ht
    have co := R.complete y hy
    have e := signed_height (co.2.2.2.1 i) (co.forget.on_line j) (co.forget.on_line k) p H
      (sub_ne_zero.mp ne)
    rw [eq] at e
    refine ⟨r j k y,py,?_⟩
    rw [clock_vertices]
    exact e ▸ sub_nonneg.mpr up
  obtain ⟨j,k,l,jk,jl,pos,neg⟩ := opposite_ratios inj (p (K.curve (u a)))
  have zero : ∀ᶠ t in 𝓝 (clock w a.1 j), H (K.curve t) = d := by
    filter_upwards [sign jk (P := fun s => 0 < s) isOpen_Ioi pos,
      sign jl (P := fun s => s < 0) isOpen_Iio neg] with t h₁ h₂
    obtain ⟨_,py,hy⟩ := h₁
    obtain ⟨_,mu,hu⟩ := h₂
    exact sub_eq_zero.mp (le_antisymm (nonpos_of_mul_nonneg_right hu mu)
      (nonneg_of_mul_nonneg_right hy py))
  apply R.nonflat a ha
  refine ⟨H,d,hn,?_⟩
  intro m
  apply mem_interior_iff_mem_nhds.mpr
  obtain ⟨q,mq,jq⟩ : ∃ q, m ≠ q ∧ j ≠ q :=
    (show ∀ m j : Fin 4, ∃ q, m ≠ q ∧ j ≠ q by decide) m j
  have cv := (clock_continuous (τ := τ) w j).comp
    (continuous_fst : Continuous (@Prod.fst (FrameBase τ) (Time × Time)))
  filter_upwards [move mq (cv.continuousAt.tendsto.eventually zero)] with t ht
  obtain ⟨y,hy,zy,rfl,hq⟩ := ht
  change H (K.curve (clock w y.1 j)) = d at zy
  rw [clock_vertices] at zy
  change H (K.curve (clock w y.1 m)) = d
  rw [clock_vertices]
  exact (R.complete y hy).forget.same_height jq H zy hq m

end
end Tame.Ray.Box
end

/-! ## AlternatingArc -/
section

/-!
# The two hits on the forward ray

Any functional that vanishes on the secant direction also vanishes
on the displacement from the anchor to either hit.
-/
namespace Tame.Ray.Box
open Set Topology Filter
open scoped RealInnerProductSpace
noncomputable section

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {z : FullBase τ}

def hitTime (z : FullBase τ) (blue : Bool) : ℝ :=
  z.1.1.1.val + (if blue then z.2.2.val else z.2.1.val)

theorem hitTime_continuous (i : Bool) :
    Continuous (fun z : FullBase τ => hitTime z i) := by
  cases i
  · exact continuous_fst.fst.fst.subtype_val.add continuous_snd.fst.subtype_val
  · exact continuous_fst.fst.fst.subtype_val.add continuous_snd.snd.subtype_val

theorem ForwardTuple.hit_height (h : ForwardTuple K hw hs z) (i : Bool)
    (H : Space →ₗ[ℝ] ℝ)
    (eq : H (K.curve (clock w z.1 2) - K.curve (clock w z.1 0)) = 0) :
    H (K.curve (hitTime z i) - K.curve (clock w z.1 0)) = 0 := by
  rw [map_sub,sub_eq_zero,clock_vertices,clock_vertices] at eq
  rw [map_sub,sub_eq_zero,clock_vertices]
  apply height_on_line (h.forget.on_line 0) (h.forget.on_line 2)
    (h.forget.distinct.ne (by decide)) H eq
  cases i
  · exact h.2.2.2.1 2
  exact h.2.2.2.1 5

end
end Tame.Ray.Box
end

/-! ## FullSurround -/
section

/-!
# Alternating quadrisecants with transverse excursions

The two middle arcs surround every secant in a whole open rectangle.
Inside each smaller rectangle a regular tuple supplies the same property
on the smaller arc. This lets us choose the projection center directly.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

/-- Each oriented plane through the line has a witness strictly below it.
Applying the assertion to the negative functional gives the other side. -/
def Surrounds (K : Knot) (A C : ℝ) (I : Set ℝ) : Prop :=
  ∀ H : Space →L[ℝ] ℝ, ‖H‖ = 1 → H (K.curve A) = H (K.curve C) →
    ∃ t ∈ I, H (K.curve t) < H (K.curve A)

/-- Stability for fixed witnesses. No compactness assumption on their index set is needed. -/
theorem open_surrounds (K : Knot) (I : Set ℝ) :
    IsOpen {p : ℝ × ℝ | Surrounds K p.1 p.2 I} := by
  let E := Metric.sphere (0 : Space →L[ℝ] ℝ) 1
  let : CompactSpace E := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := (ℝ × ℝ) × ↥E
  let L (q : X) := q.2.val (K.curve q.1.1)
  let R (q : X) := q.2.val (K.curve q.1.2)
  have c : Continuous (fun q : X => q.2.val) := continuous_snd.subtype_val
  have cl : Continuous L := c.clm_apply (K.continuous.comp continuous_fst.fst)
  have cr : Continuous R := c.clm_apply (K.continuous.comp continuous_fst.snd)
  let Bad := {q : X | L q = R q} ∩ ⋂ t ∈ I, {q : X | L q ≤ q.2.val (K.curve t)}
  have cb : IsClosed Bad := (isClosed_eq cl cr).inter
    (isClosed_biInter fun t _ => isClosed_le cl (c.clm_apply continuous_const))
  have e : {p : ℝ × ℝ | Surrounds K p.1 p.2 I} = (Prod.fst '' Bad)ᶜ := by
    ext p
    constructor
    · rintro good ⟨⟨q,h⟩,⟨eq,no⟩,rfl⟩
      have hn : ‖h.val‖ = 1 := by simp [E]
      obtain ⟨t,ht,lt⟩ := good h.val hn eq
      exact (not_lt.mpr (mem_iInter₂.mp no t ht)) lt
    · intro no H hn eq
      by_contra! miss
      have he : H ∈ E := by simp [E,hn]
      exact no ⟨(p,⟨H,he⟩),⟨eq,mem_iInter₂.mpr miss⟩,rfl⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace Bad cb).isOpen_compl

variable {τ w : ℝ} {K : Knot} {S : Set (FullBase τ)} {x : FullBase τ}
    {hw : 0 < w} {hs : w < 1/2}

theorem FullFamily.surrounds (R : FullFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularTuple w S x) (i : Fin 6)
    {I : Set ℝ} (hi : I ∈ 𝓝 (orderedTimes hw hs x.1 x.2.1 x.2.2 i)) :
    Surrounds K (clock w x.1 0) (clock w x.1 2) I := by
  intro H hn eq
  have nz : H.toLinearMap ≠ 0 := by
    intro e
    have hz : H = 0 := ContinuousLinearMap.coe_injective e
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  rw [clock_vertices,clock_vertices] at eq
  have plane := (R.complete x hx).forget.same_height
    (i := 0) (j := 2) (by decide) H.toLinearMap (d := H (vertices K w x.1 0)) rfl eq.symm
  by_contra miss
  apply R.no_support hx reg H.toLinearMap _ nz plane i
  exact Filter.eventually_of_mem hi fun t ht => not_lt.mp fun lt => miss ⟨t,ht,lt⟩

end
end Tame.Ray.Box
end

/-! ## CentralBrackets -/
section

/-!
# Central projection preserves the opposite brackets

Fix A. Rescale each vector from A until its station is one. This map can
identify many points of the original arc. Work with its image, and use
positive rescaling to recover the two brackets on the original parameter
interval. The argument never chooses an inverse to the projection.
-/
namespace Tame.Directions
open Set Ray Box TopologicalSpace
noncomputable section

theorem below {K : Knot} {A C : ℝ} {I : Set ℝ} (s : Surrounds K A C I)
    (H : Space →ₗ[ℝ] ℝ) (ne : H ≠ 0) (eq : H (K.curve C - K.curve A) = 0) :
    ∃ z ∈ I, H (K.curve z - K.curve A) < 0 := by
  let L := H.toContinuousLinearMap
  have nl : L ≠ 0 := fun e => ne (by ext x; exact DFunLike.congr_fun e x)
  have pn := norm_pos_iff.mpr nl
  have unity : ‖‖L‖⁻¹ • L‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pn),inv_mul_cancel₀ pn.ne']
  have h : L (K.curve C) = L (K.curve A) := sub_eq_zero.mp (by rw [← map_sub]; exact eq)
  obtain ⟨z,hz,lt⟩ := s _ unity (by simp only [ContinuousLinearMap.smul_apply,h])
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul] at lt
  refine ⟨z,hz,?_⟩
  rw [map_sub,sub_neg]
  exact lt_of_mul_lt_mul_left lt (inv_pos.mpr pn).le

/-- In every smaller contact rectangle there is a secant surrounded
on the smaller arc. Impose this open condition once per basis element. -/
theorem generic_A {K : Knot} {U V : Set ℝ}
    (oU : IsOpen U) (neU : U.Nonempty)
    (hit : ∀ W ⊆ U, IsOpen W → W.Nonempty → ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∃ A ∈ W, ∃ C ∈ Z, Surrounds K A C Z) :
    ∃ A ∈ U, ∀ Z ⊆ V, IsOpen Z → Z.Nonempty → ∀ H : Space →ₗ[ℝ] ℝ,
      H ≠ 0 → ¬ ∀ t ∈ Z, H (K.curve t - K.curve A) = 0 := by
  obtain ⟨B,ct,_,base⟩ := exists_countable_basis ℝ
  let J := {Z : Set ℝ | Z ∈ B ∧ Z ⊆ V ∧ Z.Nonempty}
  have cJ : J.Countable := ct.mono fun _ h => h.1
  letI : Countable J := cJ.to_subtype
  let P (i : J) (A : ℝ) := ∃ C ∈ i.val, Surrounds K A C i.val
  have op (i : J) : IsOpen {a : U | P i a} := by
    rw [isOpen_iff_mem_nhds]
    rintro a ⟨C,hc,h⟩
    have c : Continuous (fun a : U => (a.val,C)) := continuous_subtype_val.prodMk continuous_const
    exact Filter.mem_of_superset (c.continuousAt.preimage_mem_nhds ((open_surrounds K i).mem_nhds h))
      fun _ m => ⟨C,hc,m⟩
  obtain ⟨A,hA,g⟩ := common_time oU neU P op (fun i W wu ow nw =>
    hit W wu ow nw i i.property.2.1 (base.isOpen i.property.1) i.property.2.2)
  refine ⟨A,hA,?_⟩
  rintro Z sv oz ⟨z,hz⟩ H hn eq
  obtain ⟨T,ht,zt,tz⟩ := base.exists_subset_of_mem_open hz oz
  obtain ⟨C,hC,s⟩ := g ⟨T,ht,tz.trans sv,⟨z,zt⟩⟩
  obtain ⟨u,hu,lt⟩ := below s H hn (eq C (tz hC))
  exact lt.ne (eq u (tz hu))

private theorem unscale {a b : ℝ} {c x y : ℝ → ℝ}
    (pos : ∀ t ∈ Icc a b, 0 < c t)
    (br : Bracket (Icc a b) (fun s => c s * x s) (fun s => c s * y s)) :
    Bracket (Icc a b) x y := by
  obtain ⟨p,hp,q,hq,sign,neg,post⟩ := br
  have sub : uIcc p q ⊆ Icc a b := uIcc_subset_Icc hp hq
  exact ⟨p,hp,q,hq,fun t ht => pos_of_mul_pos_right (sign t ht) (pos t (sub ht)).le,
    neg_of_mul_neg_right neg (pos p hp).le, pos_of_mul_pos_right post (pos q hq).le⟩

theorem central_brackets {K : Knot} {A a b : ℝ} {V : Set ℝ}
    (oV : IsOpen V) (neV : V.Nonempty) (sub : V ⊆ Icc a b)
    (L : Space →ₗ[ℝ] ℝ) (hL : ∀ t ∈ Icc a b, L (K.curve A) < L (K.curve t))
    (gen : ∀ Z ⊆ V, IsOpen Z → Z.Nonempty → ∀ H : Space →ₗ[ℝ] ℝ,
      H ≠ 0 → ¬ ∀ t ∈ Z, H (K.curve t - K.curve A) = 0)
    (sur : ∀ C ∈ V, Surrounds K A C (Icc a b)) :
    ∃ C ∈ V, ∃ G H : Space →ₗ[ℝ] ℝ, G (K.curve C - K.curve A) = 0 ∧
      H (K.curve C - K.curve A) = 0 ∧ (∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → i • G + j • H ≠ 0) ∧
      Bracket (Icc a b) (fun s => G (K.curve s - K.curve A)) (fun s => H (K.curve s - K.curve A)) ∧
      Bracket (Icc a b) (fun s => -G (K.curve s - K.curve A)) (fun s => H (K.curve s - K.curve A)) := by
  let v := fun t => K.curve t - K.curve A
  let c := fun t => (L (v t))⁻¹
  let f := fun t => c t • v t
  have pos (t) (ht : t ∈ Icc a b) : 0 < L (v t) := by
    simpa [v] using sub_pos.mpr (hL t ht)
  have pc (t) (ht : t ∈ Icc a b) : 0 < c t := inv_pos.mpr (pos t ht)
  have cv : Continuous v := K.continuous.sub continuous_const
  have cc : ContinuousOn c (Icc a b) :=
    (L.continuous_of_finiteDimensional.comp cv).continuousOn.inv₀ (fun t ht => (pos t ht).ne')
  have cf : ContinuousOn f (Icc a b) := cc.smul cv.continuousOn
  have norm (t) (ht : t ∈ Icc a b) : L (f t) = 1 := by
    simp only [f,c,map_smul,smul_eq_mul,inv_mul_cancel₀ (pos t ht).ne']
  have cancel (H : Space →ₗ[ℝ] ℝ) (t) (ht : t ∈ Icc a b) (eq : H (f t) = 0) :
      H (v t) = 0 := by
    rw [show f t = c t • v t from rfl,map_smul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pc t ht).ne'
  have good (Z) (hz : Z ⊆ V) (o : IsOpen Z) (n : Z.Nonempty) (H : Space →ₗ[ℝ] ℝ)
      (ne : H ≠ 0) : ¬ ∀ t ∈ Z, H (f t) = 0 := by
    intro flat
    exact gen Z hz o n H ne (fun t ht => cancel H t (sub (hz ht)) (flat t ht))
  have both (C) (hC : C ∈ V) (H : Space →ₗ[ℝ] ℝ) (ne : H ≠ 0) (eq : H (f C) = 0) :
      ∃ t ∈ Icc a b, H (f t) < 0 := by
    obtain ⟨t,ht,h⟩ := below (sur C hC) H ne (cancel H C (sub hC) eq)
    exact ⟨t,ht,by simpa only [f,map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg (pc t ht) h⟩
  obtain ⟨C,hC,G,H,hg,hh,lin,bp,bn⟩ := projected_path oV neV sub f cf L norm good both
  refine ⟨C,hC,G,H,cancel G C (sub hC) hg,cancel H C (sub hC) hh,lin,?_,?_⟩
  · apply unscale pc
    simpa only [f,v,map_smul,smul_eq_mul] using bp
  · apply unscale pc
    simpa only [f,v,map_smul,smul_eq_mul,mul_neg] using bn

end
end Tame.Directions
end

/-! ## TransverseChord -/
section

namespace Tame.Directions
open Set

/-- A connected set strictly surrounding a missing point contains a chord
through it transverse to the prescribed horizontal line. -/
theorem transverse_chord {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (nz : ∀ z, y z = 0 → x z ≠ 0)
    (sur : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∃ z, a*x z + b*y z < 0) :
    ∃ p q, y p < 0 ∧ 0 < y q ∧ x p * y q = x q * y p := by
  have few (e p q : X) : connectedComponent e = connectedComponent p ∨
      connectedComponent e = connectedComponent q ∨ connectedComponent p = connectedComponent q :=
    Or.inl (by simp only [PreconnectedSpace.connectedComponent_eq_univ])
  have varies (t : X) (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
      ∃ z ∈ connectedComponent t, a*x z + b*y z ≠ 0 := by
    obtain ⟨z,hz⟩ := sur a b h
    exact ⟨z,by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,hz.ne⟩
  rcases opposite_good x y cx cy nz few varies sur
      (countable_empty (α := ℝ)) (D := fun _ => {0}) (fun _ => countable_singleton _) with
    ⟨m,_,p,q,hp,hq,ep,eq⟩ | ⟨m,n,hn,p,q,hp,hq,ep,eq⟩
  · exact ⟨q,p,hq,hp,by rw [ep,eq]; ring⟩
  change n ≠ 0 at hn
  change y p = n * (x p - m * y p) at ep
  change y q = n * (x q - m * y q) at eq
  have det : x p * y q = x q * y p := by
    apply mul_left_cancel₀ hn
    linear_combination y p * eq - y q * ep
  rcases hn.lt_or_gt with h|h
  · exact ⟨p,q,ep.trans_lt (mul_neg_of_neg_of_pos h hp),
      eq.symm ▸ mul_pos_of_neg_of_neg h hq,det⟩
  exact ⟨q,p,eq.trans_lt (mul_neg_of_pos_of_neg h hq),
      ep.symm ▸ mul_pos h hp,det.symm⟩

end Tame.Directions
end

/-! ## WedgeChord -/
section

/-!
# A transverse chord in an arbitrarily small sector

At one small radius choose two nearby slopes, one of each sign. If both
points occur, the chord joining them works. At any missing point the
translated curve still surrounds zero and has no zero, so we may use the
direction theorem. Only two point tests are required.
-/
namespace Tame.Directions

theorem wedge_chord {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (sur : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∃ z, a*x z + b*y z < 0)
    {δ ε : ℝ} (d : 0 < δ) (e : 0 < ε) :
    ∃ r k : ℝ, 0 < r ∧ r < δ ∧ |k| < ε ∧ ∃ p q, y p - k*x p < 0 ∧
      0 < y q - k*x q ∧ (x p - r)*(y q - k*x q) = (x q - r)*(y p - k*x p) := by
  obtain ⟨η,hη,margin⟩ := surround_margin x y sur
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min d hη)
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min e zero_lt_one)
  have small : |r| < η := (abs_of_pos hr).trans_lt (lt_min_iff.mp hr').2
  have missing (k : ℝ) (hk : |k| < min ε 1)
      (miss : ¬ ∃ z, x z = r ∧ y z = k*r) :
      ∃ p q, y p - k*x p < 0 ∧ 0 < y q - k*x q ∧
        (x p - r)*(y q - k*x q) = (x q - r)*(y p - k*x p) := by
    have small' : |k*r| < η := by
      rw [abs_mul]
      exact lt_trans (mul_lt_of_lt_one_left (abs_pos.mpr hr.ne') (lt_min_iff.mp hk).2) small
    refine transverse_chord (fun z => x z - r) (fun z => y z - k*x z)
      (cx.sub continuous_const) (cy.sub (continuous_const.mul cx)) ?_ ?_
    · intro z hzero hzr
      have hx := sub_eq_zero.mp hzr
      exact miss ⟨z,hx,by rw [sub_eq_zero.mp hzero,hx]⟩
    · intro a b hab
      have ne : a - b*k ≠ 0 ∨ b ≠ 0 := by
        by_cases hb : b = 0
        · simpa [hb] using hab
        · exact Or.inr hb
      obtain ⟨z,hz⟩ := margin r (k*r) small small' _ _ ne
      refine ⟨z,?_⟩
      change a*(x z - r) + b*(y z - k*x z) < 0
      rw [show a*(x z - r) + b*(y z - k*x z) =
        (a - b*k)*(x z - r) + b*(y z - k*r) by ring]
      exact hz
  have hp : |l| < min ε 1 := (abs_of_pos hl).trans_lt hl'
  have hn : |-l| < min ε 1 := by rwa [abs_neg]
  have rd := (lt_min_iff.mp hr').1
  by_cases low : ∃ z, x z = r ∧ y z = -l*r
  · by_cases high : ∃ z, x z = r ∧ y z = l*r
    · obtain ⟨p,xp,yp⟩ := low
      obtain ⟨q,xq,yq⟩ := high
      refine ⟨r,0,hr,rd,by simpa using e,p,q,?_,?_,?_⟩
      · simpa [yp] using neg_lt_zero.mpr (mul_pos hl hr)
      · simpa [yq] using mul_pos hl hr
      · simp [xp,xq]
    · exact ⟨r,l,hr,rd,(lt_min_iff.mp hp).1,missing l hp high⟩
  · exact ⟨r,-l,hr,rd,(lt_min_iff.mp hn).1,missing (-l) hn low⟩

end Tame.Directions
end

/-! ## TiltChord -/
section

/-!
# A chord and two contacts in a common tilted direction

The positive bracket supplies a uniform lower bound on the distance to
the origin. Choose the chord at a smaller radius, then read both brackets
at its slope. The first chord endpoint in traversal order selects which
side of the negative bracket must approach the contact.
-/
namespace Tame.Directions
open Set

theorem tilt_chord {b₁ b₂ w₁ w₂ z₁ z₂ : ℝ} {g h : ℝ → ℝ}
    (cg : Continuous g) (ch : Continuous h)
    (bw : Bracket (Icc w₁ w₂) (fun s => -g s) h)
    (bz : Bracket (Icc z₁ z₂) g h)
    (sur : ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → ∃ s ∈ Icc b₁ b₂, i*g s + j*h s < 0)
    (asc : Bool) {d n : ℝ} (hd : 0 < d) (nd : n < d) :
    ∃ k r : ℝ, ∃ u ∈ Icc b₁ b₂, ∃ v ∈ Icc b₁ b₂,
      ∃ w ∈ Icc w₁ w₂, ∃ z ∈ Icc z₁ z₂,
      let f := fun s => h s - k*g s
      (if asc then u < v else v < u) ∧ f w = 0 ∧ f z = 0 ∧ g w < 0 ∧ 0 < g z ∧
        f u*f v < 0 ∧ (g u-r)*f v = (g v-r)*f u ∧ 0 < r ∧ r*d < g z*(d-n) ∧
        w ∈ closure {s | s ∈ Icc w₁ w₂ ∧ 0 < f u*f s} := by
  obtain ⟨δw, dw, εw, ew, W⟩ := bw.secure_neg cg.continuousOn ch.continuousOn
  obtain ⟨δ, dz, εz, ez, Z⟩ := bz.secure cg.continuousOn ch.continuousOn
  obtain ⟨_, ht, _⟩ := sur 1 0 (Or.inl one_ne_zero)
  letI : ConnectedSpace (Icc b₁ b₂) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (ht.1.trans ht.2))
  have surround (i j : ℝ) (hij : i ≠ 0 ∨ j ≠ 0) :
      ∃ s : Icc b₁ b₂, i*g s.val + j*h s.val < 0 := by
    obtain ⟨s, hs, lt⟩ := sur i j hij
    exact ⟨⟨s, hs⟩, lt⟩
  have rad : 0 < δ*(d-n)/d := div_pos (mul_pos dz (sub_pos.mpr nd)) hd
  obtain ⟨r, k, hr, small, tol, p, q, hp, hq, eq⟩ :=
    wedge_chord (fun s : Icc b₁ b₂ => g s.val) (fun s => h s.val)
      (cg.comp continuous_subtype_val) (ch.comp continuous_subtype_val)
      surround rad (lt_min ew ez)
  let f := fun s => h s - k*g s
  have cf : Continuous f := ch.sub (continuous_const.mul cg)
  have ne : p.val ≠ q.val := fun e => (show f p.val < f q.val from hp.trans hq).ne (congrArg f e)
  have ordered : ∃ u ∈ Icc b₁ b₂, ∃ v ∈ Icc b₁ b₂,
      (if asc then u < v else v < u) ∧ f u * f v < 0 ∧
      (g u-r)*f v = (g v-r)*f u := by
    by_cases ord : if asc then p.val < q.val else q.val < p.val
    · exact ⟨_, p.property, _, q.property, ord, mul_neg_of_neg_of_pos hp hq, eq⟩
    refine ⟨_, q.property, _, p.property, ?_, mul_neg_of_pos_of_neg hq hp, eq.symm⟩
    cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte, not_lt] at ord ⊢
    · exact ord.lt_of_ne ne
    · exact ord.lt_of_ne ne.symm
  obtain ⟨u, hu, v, hv, ord, uv, line⟩ := ordered
  obtain ⟨z, hz, gz, fz, _⟩ := (Z k (lt_min_iff.mp tol).2).zero_neg cf.continuousOn
  have bound := (lt_div_iff₀ hd).mp small |>.trans
    (mul_lt_mul_of_pos_right (sub_pos.mp gz) (sub_pos.mpr nd))
  have chooseW : ∃ w ∈ Icc w₁ w₂, g w < 0 ∧ f w = 0 ∧
      w ∈ closure {s | s ∈ Icc w₁ w₂ ∧ 0 < f u*f s} := by
    have br := W k (lt_min_iff.mp tol).1
    have nu : f u ≠ 0 := (mul_ne_zero_iff.mp uv.ne).1
    rcases lt_or_gt_of_ne nu with neg | pos
    · obtain ⟨w, hw, gw, fw, cl⟩ := br.zero_neg cf.continuousOn
      refine ⟨w, hw, neg_pos.mp (dw.trans (sub_pos.mp gw)), fw, closure_mono ?_ cl⟩
      exact fun s hs => ⟨hs.1, mul_pos_of_neg_of_neg neg hs.2.2⟩
    · obtain ⟨w, hw, gw, fw, cl⟩ := br.zero_pos cf.continuousOn
      refine ⟨w, hw, neg_pos.mp (dw.trans (sub_pos.mp gw)), fw, closure_mono ?_ cl⟩
      exact fun s hs => ⟨hs.1, mul_pos pos hs.2.2⟩
  obtain ⟨w, hw, gw, fw, cl⟩ := chooseW
  exact ⟨k, r, u, hu, v, hv, w, hw, z, hz, ord, fw, fz, gw, dz.trans (sub_pos.mp gz),
    uv, line, hr, bound, cl⟩

end Tame.Directions
end

/-! ## OrderedBrackets -/
section

/-!
# Ordering two opposite brackets

Each bracket keeps its sign on the closed interval joining its witnesses.
The two intervals are disjoint, so changing the sign of the first
coordinate lets us put them in either prescribed traversal order.
-/
namespace Tame.Directions
open Set

theorem order_brackets {a b : ℝ} {g h : ℝ → ℝ}
    (bp : Bracket (Icc a b) g h) (bn : Bracket (Icc a b) (fun s => -g s) h)
    (asc : Bool) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ w₁ w₂ z₁ z₂ : ℝ,
      Icc w₁ w₂ ⊆ Icc a b ∧ Icc z₁ z₂ ⊆ Icc a b ∧
      (∀ w ∈ Icc w₁ w₂, ∀ z ∈ Icc z₁ z₂, if asc then w < z else z < w) ∧
      Bracket (Icc w₁ w₂) (fun t => -(e*g t)) h ∧
      Bracket (Icc z₁ z₂) (fun t => e*g t) h := by
  obtain ⟨p, hp, q, hq, gp, lp, hq'⟩ := bp
  obtain ⟨u, hu, v, hv, gn, lu, hv'⟩ := bn
  have pos : Bracket (uIcc p q) g h :=
    ⟨p, left_mem_uIcc, q, right_mem_uIcc, gp, lp, hq'⟩
  have neg : Bracket (uIcc u v) (fun s => -g s) h :=
    ⟨u, left_mem_uIcc, v, right_mem_uIcc, gn, lu, hv'⟩
  have apart (t : ℝ) (ht : t ∈ uIcc p q) (ht' : t ∈ uIcc u v) : False :=
    (gp t ht).asymm (neg_pos.mp (gn t ht'))
  have ord : p ⊔ q < u ⊓ v ∨ u ⊔ v < p ⊓ q := by
    rcases le_total (p ⊓ q) (u ⊓ v) with hle | hle
    · exact Or.inl (lt_of_not_ge fun h => apart _ ⟨hle, h⟩ ⟨le_rfl, inf_le_sup⟩)
    · exact Or.inr (lt_of_not_ge fun h => apart _ ⟨le_rfl, inf_le_sup⟩ ⟨hle, h⟩)
  have first : (∀ s ∈ uIcc p q, ∀ t ∈ uIcc u v, if asc then s < t else t < s) ∨
      (∀ s ∈ uIcc u v, ∀ t ∈ uIcc p q, if asc then s < t else t < s) := by
    cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rcases ord with h | h
      · exact Or.inr fun _ hs _ ht => ht.2.trans_lt (h.trans_le hs.1)
      · exact Or.inl fun _ hs _ ht => ht.2.trans_lt (h.trans_le hs.1)
    · rcases ord with h | h
      · exact Or.inl fun _ hs _ ht => hs.2.trans_lt (h.trans_le ht.1)
      · exact Or.inr fun _ hs _ ht => hs.2.trans_lt (h.trans_le ht.1)
  rcases first with h | h
  · refine ⟨-1, Or.inr rfl, p ⊓ q, p ⊔ q, u ⊓ v, u ⊔ v,
      uIcc_subset_Icc hp hq, uIcc_subset_Icc hu hv, h, ?_⟩
    simpa only [neg_one_mul, neg_neg] using! And.intro pos neg
  · refine ⟨1, Or.inl rfl, u ⊓ v, u ⊔ v, p ⊓ q, p ⊔ q,
      uIcc_subset_Icc hu hv, uIcc_subset_Icc hp hq, h, ?_⟩
    simpa only [one_mul] using! And.intro neg pos

end Tame.Directions
end

/-! ## TriangleFrame -/
section

/-!
# The two frames of a crossing triangle

The opposite signs of G at w and z, with positive stations S, make
the corresponding two by two determinant positive. The third vertex
u lies off H = 0. The two facts give both a basis and separating forms.
-/

namespace Tame.Directions

/-- Only the signs at the three vertices enter the basis argument. -/
theorem triangle_frame_of_signs {S G H : Space →ₗ[ℝ] ℝ} {u w z : Space}
    (sw : 0 < S w) (sz : 0 < S z) (gw : G w < 0) (gz : 0 < G z)
    (hw : H w = 0) (hz : H z = 0) (hu : H u ≠ 0) :
    Submodule.span ℝ {u,w,z} = ⊤ ∧
    (∀ x y, S x = S y → G x = G y → H x = H y → x = y) := by
  let X := S w • G - G w • S
  have xw : X w = 0 := by simp [X,mul_comm]
  have xz : X z ≠ 0 :=
    (sub_pos.mpr ((mul_neg_of_neg_of_pos gw sz).trans (mul_pos sw gz))).ne'
  have nz : w ≠ 0 := fun e => sw.ne' (by rw [e,map_zero])
  have nh : H ≠ 0 := fun e => hu (by rw [e]; rfl)
  refine ⟨Arc.span_with_normal hu hw hz nz (Arc.off_span X xw xz)
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp)),fun x y s g h => ?_⟩
  apply Arc.separate_axes nh hw hz xw xz sw.ne' x y s _ h
  simp only [X,LinearMap.sub_apply,LinearMap.smul_apply,s,g]

end Tame.Directions
end

/-! ## TriangleWeights -/
section

/-! # Interior parameters for a crossing and a triangle piercing -/
namespace Tame.Triangle
open Set

theorem fraction {y f t : ℝ} (lo : f < y) (hi : y < t) :
    ∃ b : ℝ, b ∈ Ioo (0:ℝ) 1 ∧ b*t+(1-b)*f=y := by
  have m := Ioo_subset_openSegment (show y ∈ Ioo f t from ⟨lo,hi⟩)
  rw [openSegment_eq_image] at m
  obtain ⟨b,hb,e⟩ := m
  exact ⟨b,hb,(add_comm ..).trans e⟩

theorem zero_fraction {u v : ℝ} (opp : u*v < 0) :
    ∃ q : ℝ, q ∈ Ioo (0:ℝ) 1 ∧ (1-q)*u+q*v=0 := by
  rcases mul_neg_iff.mp opp with ⟨hu,hv⟩|⟨hu,hv⟩
  · obtain ⟨q,hq,e⟩ := fraction hv hu
    exact ⟨1-q,⟨sub_pos.mpr hq.2,sub_lt_self _ hq.1⟩,by rwa [sub_sub_cancel]⟩
  obtain ⟨q,hq,e⟩ := fraction hu hv
  exact ⟨q,hq,by rwa [add_comm]⟩

end Tame.Triangle
end

/-! ## MixedSlice -/
section

/-!
# Slicing the triangle between two stations

In coordinates (station, displacement) take the vertices (s,0), (y,w)
and (t,0). At a station v between both near vertices and the far vertex,
the displacement determines the weight on (y,w). The remaining weights
are positive exactly when the point is inside this open slice.
-/
namespace Tame.Triangle
open Set

private theorem slope_weight {d w u : ℝ} (hu : 0 < u) (h : d ∈ uIoo 0 (w*u)) :
    ∃ a : ℝ, 0 < a ∧ a < u ∧ a*w = d := by
  rw [uIoo_eq_union] at h
  rcases h with ⟨pos,less⟩ | ⟨less,neg⟩
  · have hw := pos_of_mul_pos_left (pos.trans less) hu.le
    exact ⟨d/w,div_pos pos hw,(div_lt_iff₀ hw).mpr (by rwa [mul_comm]),
      div_mul_cancel₀ d hw.ne'⟩
  · have hw := neg_of_mul_neg_left (less.trans neg) hu.le
    exact ⟨d/w,div_pos_of_neg_of_neg neg hw,(div_lt_iff_of_neg hw).mpr (by rwa [mul_comm]),
      div_mul_cancel₀ d hw.ne⟩

theorem mixed_slice {s y v t x w : ℝ} (hy : y < v) (hs : s < v) (ht : v < t)
    (h : x ∈ uIoo 0 (w*(t-v)/(t-y))) :
    ∃ i j k : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧ i+j+k = 1 ∧
      v = k*s + i*y + j*t ∧ x = i*w := by
  have ty := sub_pos.mpr (hy.trans ht)
  rw [mul_div_assoc] at h
  obtain ⟨i,hi,bound,eq⟩ := slope_weight (div_pos (sub_pos.mpr ht) ty) h
  have i1 := bound.trans ((div_lt_one ty).mpr (sub_lt_sub_left hy t))
  -- Once the weight on (y,w) is fixed, split the remaining weight
  -- between the endpoints on the axis.
  have d := sub_pos.mpr i1
  have lo : (1-i)*s < v-i*y := lt_sub_iff_add_lt.mpr
    (convex_Iio (𝕜 := ℝ) v hs hy d.le hi.le (sub_add_cancel _ _))
  have up : v-i*y < (1-i)*t := by
    rw [sub_mul,one_mul,sub_lt_iff_lt_add,sub_add_eq_add_sub,← sub_sub_eq_add_sub,lt_sub_comm,← mul_sub]
    exact (lt_div_iff₀ ty).mp bound
  obtain ⟨a,b,ha,hb,ab,e⟩ := (Convex.mem_Ioo (lo.trans up)).mp ⟨lo,up⟩
  refine ⟨i,b*(1-i),a*(1-i),hi,mul_pos hb d,mul_pos ha d,?_,?_,eq.symm⟩
  · rw [add_assoc,← add_mul,add_comm b,ab,one_mul,add_sub_cancel]
  rw [add_right_comm,mul_assoc,mul_assoc b, e,sub_add_cancel]

theorem chord_coord (L : Space →ₗ[ℝ] ℝ) (O E F : Space) (t : ℝ) :
    L ((1-t) • E + t • F-O) = (1-t)*L (E-O) + t*L (F-O) := by
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,sub_add_cancel,one_mul]

theorem triangle_coord (L : Space →ₗ[ℝ] ℝ) (O X Y Z : Space) {i j k : ℝ}
    (total : i+j+k = 1) :
    L (i • X + j • Y + k • Z-O) = i*L (X-O) + j*L (Y-O) + k*L (Z-O) := by
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  rw [mul_sub,mul_sub,mul_sub,sub_add_sub_comm,sub_add_sub_comm,
    ← add_mul,← add_mul,total,one_mul]

/-- In the plane of the triangle take YZ as the zero line of the lateral coordinate.
The open slice condition is independent of which side of that line contains X. -/
theorem in_slice {O X Y Z Q : Space} {S G H : Space →ₗ[ℝ] ℝ}
    (sep : ∀ a b, S a = S b → G a = G b → H a = H b → a = b)
    (hx : H (X-O) = 0) (hy : H (Y-O) = 0) (hz : H (Z-O) = 0) (hq : H (Q-O) = 0)
    (gy : G (Y-O) = 0) (gz : G (Z-O) = 0)
    (xq : S (X-O) < S (Q-O)) (zq : S (Z-O) < S (Q-O)) (qy : S (Q-O) < S (Y-O))
    (slice : G (Q-O) ∈ uIoo 0 (G (X-O)*(S (Y-O)-S (Q-O))/(S (Y-O)-S (X-O)))) :
    ∃ i j k : ℝ, 0 < i ∧ 0 < j ∧ 0 < k ∧ i+j+k = 1 ∧ Q = i • X + j • Y + k • Z := by
  obtain ⟨i,j,k,pi,pj,pk,total,st,lat⟩ := mixed_slice xq zq qy slice
  refine ⟨i,j,k,pi,pj,pk,total,sub_left_inj.mp (sep (Q-O) _ ?_ ?_ ?_)⟩
  · rw [triangle_coord _ _ _ _ _ total,add_comm _ (k * _),← add_assoc]
    exact st
  · rw [triangle_coord _ _ _ _ _ total,gy,gz,mul_zero,mul_zero,add_zero,add_zero]
    exact lat
  simp only [triangle_coord _ _ _ _ _ total,hx,hy,hz,hq,mul_zero,add_zero]

end Tame.Triangle
end

/-! ## Tame.TriangleTest -/
section

/-! # Signed frame coordinates depend continuously on all five points

Invert the linear frame based at A. The first coordinate is negated
and the middle two are exchanged to match the column order. -/
namespace Tame.Triangle
open Filter Topology
noncomputable section

def frameOp (A U W Z : Space) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj 0).smulRight (U-A) + (EuclideanSpace.proj 1).smulRight (W-A) +
    (EuclideanSpace.proj 2).smulRight (Z-A)

def coeff (A U W Z X : Space) : Coeff :=
  let v := (frameOp A U W Z).inverse (X-A)
  (-(v 0),v 2,v 1,v 0+v 2+v 1-1)

theorem coeff_normal (A U W Z X : Space) : Normal (coeff A U W Z X) := by
  simp only [Normal,coeff,neg_neg]
  ring

variable {A U W Z X : Space}

private theorem frame_invertible :
    Submodule.span ℝ {U-A,W-A,Z-A} = ⊤ ↔ (frameOp A U W Z).IsInvertible := by
  constructor
  · intro span
    have onto : Function.Surjective (frameOp A U W Z).toLinearMap := by
      intro x
      have h : x ∈ Submodule.span ℝ {U-A,W-A,Z-A} := by rw [span]; trivial
      obtain ⟨a,b,c,e⟩ := Submodule.mem_span_triple.mp h
      exact ⟨!₂[a,b,c],e⟩
    exact ⟨(LinearEquiv.ofBijective (frameOp A U W Z).toLinearMap
      ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩).toContinuousLinearEquiv,rfl⟩
  intro inv
  apply top_unique
  intro x _
  obtain ⟨v,rfl⟩ := inv.bijective.2 x
  exact Submodule.mem_span_triple.mpr ⟨v 0,v 1,v 2,rfl⟩

theorem point_sub (A U W Z : Space) {r : Coeff} (hn : Normal r) :
    point A U W Z r - A =
      (-r.1) • (U-A) + r.2.2.1 • (W-A) + r.2.1 • (Z-A) := by
  conv_lhs => rhs; rw [← one_smul ℝ A,← hn]
  unfold point
  module

theorem point_coeff (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤) :
    point A U W Z (coeff A U W Z X) = X := by
  let v := (frameOp A U W Z).inverse (X-A)
  have eq : v 0 • (U-A) + v 1 • (W-A) + v 2 • (Z-A) = X-A :=
    (frame_invertible.mp span).self_apply_inverse _
  have h := point_sub A U W Z (coeff_normal A U W Z X)
  simp only [coeff,neg_neg] at h
  exact sub_left_inj.mp (h.trans eq)

theorem coeff_unique {r : Coeff} (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (hn : Normal r) (he : point A U W Z r = X) : coeff A U W Z X = r := by
  obtain ⟨u,z,w,a⟩ := r
  have hx : X-A = frameOp A U W Z !₂[-u,w,z] := by
    rw [← he]
    exact point_sub A U W Z hn
  simp only [coeff,hx,(frame_invertible.mp span).inverse_apply_self]
  change (- -u,z,w,-u+z+w-1) = _
  rw [neg_neg,show -u+z+w-1 = a from sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp hn)]

private theorem tendsto_frame {α : Type*} {L : Filter α} {A' U' W' Z' : α → Space}
    (ca : Tendsto A' L (𝓝 A)) (cu : Tendsto U' L (𝓝 U)) (cw : Tendsto W' L (𝓝 W))
    (cz : Tendsto Z' L (𝓝 Z)) :
    Tendsto (fun x => frameOp (A' x) (U' x) (W' x) (Z' x)) L (𝓝 (frameOp A U W Z)) := by
  have h (i : Fin 3) := (ContinuousLinearMap.smulRightL ℝ Space Space (EuclideanSpace.proj i)).continuous
  exact (((h 0).tendsto _ |>.comp (cu.sub ca)).add ((h 1).tendsto _ |>.comp (cw.sub ca))).add
    ((h 2).tendsto _ |>.comp (cz.sub ca))

theorem tendsto_coeff {α : Type*} {L : Filter α} {A' U' V' W' Z' : α → Space}
    {V : Space} (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ca : Tendsto A' L (𝓝 A)) (cu : Tendsto U' L (𝓝 U)) (cw : Tendsto W' L (𝓝 W))
    (cz : Tendsto Z' L (𝓝 Z)) (cv : Tendsto V' L (𝓝 V)) :
    Tendsto (fun x => coeff (A' x) (U' x) (W' x) (Z' x) (V' x)) L (𝓝 (coeff A U W Z V)) := by
  have inv : ContinuousAt ContinuousLinearMap.inverse (frameOp A U W Z) := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    obtain ⟨e,h⟩ := frame_invertible.mp span
    rw [←h]
    exact NormedRing.inverse_continuousAt e.toUnit
  have app : Continuous fun p : (Space →L[ℝ] Space) × Space => p.1 p.2 :=
    continuous_fst.clm_apply continuous_snd
  have v := (app.tendsto _).comp ((inv.tendsto.comp (tendsto_frame ca cu cw cz)).prodMk_nhds (cv.sub ca))
  have coord (i : Fin 3) := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).tendsto _).comp v
  exact (coord 0).neg.prodMk_nhds ((coord 2).prodMk_nhds ((coord 1).prodMk_nhds
    ((((coord 0).add (coord 2)).add (coord 1)).sub_const 1)))

end
end Tame.Triangle

/-!
# Resolving a transverse triangle crossing

The line AD crosses WZ, and UV passes through the open triangle on
that intersection, Z and D. The signed coefficient of U records the
side of the plane AWZ. All six points may vary independently.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

variable {A U V W Z D : Space}

theorem value_of_point (H : Space →ₗ[ℝ] ℝ) (s : ℝ) {r : Coeff} (hn : Normal r) :
    H (point A U W Z r) - s = -r.1*(H U-s) + r.2.1*(H Z-s) +
      r.2.2.1*(H W-s) - r.2.2.2*(H A-s) := by
  simp only [point,map_add,map_sub,map_smul,smul_eq_mul]
  unfold Normal at hn
  linear_combination s * hn

variable {α : Type*} {L : Filter α} {A' U' V' W' Z' D' : α → Space}

/-- The two rows vary in one open set of spanning frames. -/
theorem eventually_rows (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (ca : Tendsto A' L (𝓝 A)) (cu : Tendsto U' L (𝓝 U)) (cv : Tendsto V' L (𝓝 V))
    (cw : Tendsto W' L (𝓝 W)) (cz : Tendsto Z' L (𝓝 Z)) (cd : Tendsto D' L (𝓝 D))
    {P : Coeff × Coeff → Prop}
    (near : ∀ᶠ p in 𝓝 (coeff A U W Z V,coeff A U W Z D), P p) :
    ∀ᶠ x in L, Submodule.span ℝ {U' x-A' x,W' x-A' x,Z' x-A' x} = ⊤ ∧
      P (coeff (A' x) (U' x) (W' x) (Z' x) (V' x),
        coeff (A' x) (U' x) (W' x) (Z' x) (D' x)) := by
  have frame := tendsto_frame ca cu cw cz
  have v := tendsto_coeff span ca cu cw cz cv
  have d := tendsto_coeff span ca cu cw cz cd
  exact ((frame.eventually (frame_invertible.mp span).eventually_nhds).mono
    (fun _ h => frame_invertible.mpr h)).and ((v.prodMk_nhds d).eventually near)

/-- Once the stated incidence holds at the limit, a single signed height
test certifies the knot type for every sufficiently close resolution. -/
theorem triangle_resolution (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (good : markerReady (coeff A U W Z V) (coeff A U W Z D))
    (ca : Tendsto A' L (𝓝 A)) (cw : Tendsto W' L (𝓝 W))
    (H : Space →ₗ[ℝ] ℝ) (s : ℝ) (hz : H Z = s) (hd : H D = s) :
    ∀ᶠ x in L, (H (A' x) = s ∧ 0 < (H U-s)*(H (W' x)-s)) ∨
      (H (W' x) = s ∧ (H U-s)*(H (A' x)-s) < 0) →
        Minor.Certified ![A' x,U,V,W' x,Z,D] := by
  filter_upwards [eventually_rows span ca tendsto_const_nhds tendsto_const_nhds cw
    tendsto_const_nhds tendsto_const_nhds (ready_open.eventually_mem good)] with x h side
  obtain ⟨sp,ok⟩ := h
  have nd := coeff_normal (A' x) U (W' x) Z D
  refine coefficient_certificate sp (coeff_normal _ _ _ _ _) nd
    (direct_order ok ?_) (point_coeff sp).symm (point_coeff sp).symm
  have e := value_of_point (A := A' x) (U := U) (W := W' x) (Z := Z) H s nd
  rw [point_coeff sp,hz,hd,sub_self,mul_zero,add_zero] at e
  apply pos_of_mul_pos_left _ (sq_nonneg (H U-s))
  rcases side with ⟨ha,p⟩|⟨hw,p⟩
  · rw [ha,sub_self,mul_zero,sub_zero] at e
    exact (mul_pos ok.1.2.1.2.1 p).trans_eq (by linear_combination -(H U-s) * e)
  rw [hw,sub_self,mul_zero,add_zero] at e
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg ok.1.2.1.2.2 p)).trans_eq
    (by linear_combination -(H U-s) * e)

end
end Tame.Triangle

/-!
# Five planar contacts

Keep the two normalized rows of the signed frame. Their first
coefficients vanish in the plane, so their values are independent of
the off-plane point. The adjacent minors specify the strict crossing
and interior conditions, including when the five points are collinear.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

structure Marker (E Q F G T : Space) where
  v : Coeff
  d : Coeff
  core : markerCore v d
  nv : Normal v
  nd : Normal d
  zv : v.1 = 0
  zd : d.1 = 0
  ev : point E E F G v = Q
  ed : point E E F G d = T

theorem point_base {E M F G : Space} {v : Coeff} (z : v.1 = 0) (N : Space) :
    point E M F G v = point E N F G v := by
  simp only [point,z,neg_zero,zero_smul]

theorem Marker.nominal {E M Q F G T : Space} (mk : Marker E Q F G T)
    (span : Submodule.span ℝ {M-E,F-E,G-E} = ⊤) :
    coeff E M F G Q = mk.v ∧ coeff E M F G T = mk.d :=
  ⟨coeff_unique span mk.nv ((point_base mk.zv E).trans mk.ev),
   coeff_unique span mk.nd ((point_base mk.zd E).trans mk.ed)⟩

def Narrow (E Q F G T : Space) (B : ℝ) : Prop :=
  ∃ m : Marker E Q F G T, m.v.2.1*m.d.2.2.1 - m.v.2.2.1*m.d.2.1 < B*m.d.2.1

variable {E F G n U : Space} {H : Space →ₗ[ℝ] ℝ} {s : ℝ}

/-- A point away from the plane may replace the normal direction. -/
theorem frame_of_height (base : Submodule.span ℝ {n,F-E,G-E} = ⊤)
    (he : H E = s) (hf : H F = s) (hg : H G = s) (hu : H U ≠ s) :
    Submodule.span ℝ {U-E,F-E,G-E} = ⊤ := by
  have mem : U-E ∈ Submodule.span ℝ {n,F-E,G-E} := by rw [base]; exact Submodule.mem_top
  obtain ⟨c,b,d,e⟩ := Submodule.mem_span_triple.mp mem
  have hc : c ≠ 0 := by
    intro zero
    have h := congrArg H e
    simp [zero,he,hf,hg] at h
    exact hu (sub_eq_zero.mp (by simpa [eq_comm] using h))
  apply top_unique
  rw [← base]
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · apply Submodule.mem_span_triple.mpr
    refine ⟨c⁻¹,-(c⁻¹*b),-(c⁻¹*d),?_⟩
    rw [← e]
    calc
      _ = (c⁻¹*c) • x := by module
      _ = _ := by rw [inv_mul_cancel₀ hc,one_smul]
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ h)

end
end Tame.Triangle
end

/-! ## ResolveCrossing -/
section

/-!
# Resolving a crossing along the projected arc

Only the vertex W moves. If it approaches from the side of U, the
coefficient of U with the triangle test's sign convention is positive.
The argument only needs closure, even for infinitely many contacts.
-/
namespace Tame.Directions
open Set Filter Topology Triangle

theorem resolve_crossing {A U V W Z D : Space}
    (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (good : markerReady (coeff A U W Z V) (coeff A U W Z D))
    (H : Space →ₗ[ℝ] ℝ) (hd0 : H (D-A) = 0)
    (hz0 : H (Z-A) = 0) {f : ℝ → Space} {s : ℝ} (cf : Continuous f) (eq : f s = W)
    {J : Set ℝ} (approach : s ∈ closure {r | r ∈ J ∧ 0 < H (U-A) * H (f r-A)}) :
    ∃ r ∈ J, Minor.Certified ![A,U,V,f r,Z,D] := by
  have cw : Tendsto f (𝓝 s) (𝓝 W) := eq ▸ cf.tendsto s
  have test := triangle_resolution span good tendsto_const_nhds cw H (H A)
    (sub_eq_zero.mp (by rwa [← map_sub])) (sub_eq_zero.mp (by rwa [← map_sub]))
  obtain ⟨r,⟨jr,side⟩,resolve⟩ :=
    ((mem_closure_iff_frequently.mp approach).and_eventually test).exists
  exact ⟨r,jr,resolve (.inl ⟨rfl,by rwa [←map_sub,←map_sub]⟩)⟩

end Tame.Directions
end

/-! ## ArcTriangleWeights -/
section

/-!
# Converting a crossing and a piercing to the triangle test

Use the original interpolation weights on Z and W. Their ratio is
the same in both rows, so they cancel in the first adjacent minor.
At q = 1 the first coefficient vanishes, giving the planar case.
-/

namespace Tame.Triangle

theorem crossing_rows {A T S Z W V : Space} {y β q r l j : ℝ}
    (hy : 0 < y) (y1 : y < 1) (pb : 0 < β) (b1 : β < 1)
    (pq : 0 < q) (pr : 0 < r) (pl : 0 < l) (pj : 0 < j)
    (sum : r+l+j=1) (cross : (1-y) • A + y • V = (1-β) • Z + β • W)
    (pierce : (1-q) • T + q • S = r • ((1-β) • Z + β • W) + l • W + j • V) :
    ∃ v d : Coeff, markerCore v d ∧ Normal v ∧ Normal d ∧ v.1 = (1-q)/q ∧ d.1 = 0 ∧
      point A T Z W v = S ∧ point A T Z W d = V := by
  let z := β/y
  let w := (1-β)/y
  let a := (1-y)/y
  let t := j/q
  let m := r/q
  let b := l/q
  let c := (1-q)/q
  have hz := div_pos pb hy
  have hw := div_pos (sub_pos.mpr b1) hy
  have ha := div_pos (sub_pos.mpr y1) hy
  have ht := div_pos pj pq
  have hm := div_pos pr pq
  have hb := div_pos pl pq
  -- Collect the common ratio of the Z and W coefficients before comparing minors.
  let k := t + m*y
  have tk : t < k := lt_add_of_pos_right _ (mul_pos hm hy)
  have hk := ht.trans tk
  let v : Coeff := (c,k*z+b,k*w,t*a)
  -- The two row identities give their normalizations by taking every vertex to 1.
  have rows {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (A T S Z W V : X)
      (e : (1-y) • A + y • V = (1-β) • Z + β • W)
      (p : (1-q) • T + q • S = r • ((1-β) • Z + β • W) + l • W + j • V) :
      z • W + w • Z - a • A = V ∧
        (-c) • T + (k*z+b) • W + (k*w) • Z - (t*a) • A = S := by
    have hit : y • (z • W + w • Z) = (1-β) • Z + β • W := by
      rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne',add_comm]
    have tip : z • W + w • Z - a • A = V := by
      apply smul_right_injective X hy.ne'
      dsimp only
      rw [smul_sub,hit,smul_smul,mul_div_cancel₀ _ hy.ne',← e,add_sub_cancel_left]
    refine ⟨tip,?_⟩
    have mix : k • (z • W + w • Z) - (t*a) • A =
        t • V + m • ((1-β) • Z + β • W) := by
      unfold k
      rw [add_smul,mul_smul,mul_smul,hit,add_sub_right_comm,← smul_sub,tip]
    rw [neg_smul,add_assoc (-(c • T)),add_smul (k*z) b,mul_smul k z,mul_smul k w,
      add_right_comm (k • (z • W)),← smul_add,add_sub_assoc,add_sub_right_comm,mix,
      add_comm (t • V),add_right_comm (m • _),neg_add_eq_sub]
    apply smul_right_injective X pq.ne'
    dsimp only
    rw [smul_sub,smul_add,smul_add]
    simp only [smul_smul q,c,t,b,m,mul_div_cancel₀ _ pq.ne']
    rw [← p,add_sub_cancel_left]
  obtain ⟨sd,sv⟩ := rows (1:ℝ) 1 1 1 1 1 (by simp) (by simp [sum])
  obtain ⟨tip,res⟩ := rows A T S Z W V cross pierce
  refine ⟨v,nomD a z w,?_,by simpa [v,Normal] using sv,by simpa [nomD,Normal] using sd,
    rfl,rfl,res,by simpa [point,nomD] using tip⟩
  refine ⟨⟨add_pos (mul_pos hk hz) hb,mul_pos hk hw,mul_pos ht ha⟩,⟨hz,hw,ha⟩,?_,?_⟩
  · change k*w*z < (k*z+b)*w
    rw [add_mul (k*z) b,mul_right_comm k z w]
    exact lt_add_of_pos_right _ (mul_pos hb hw)
  change t*a*w < k*w*a
  rw [mul_right_comm t a w]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right tk hw) ha

end Tame.Triangle
end

/-! ## TrianglePierce -/
section

/-!
# A radial bound certifies a triangle crossing

The two chords meet their respective coordinate planes at interior
parameters. The common crossing test uses these parameters directly.
-/
namespace Tame.Directions
open Set

/-- After a strict piercing at the limit, a point of the original path
approaching W from the side of U resolves the crossing into a trefoil. -/
theorem triangle_pierce {A U V W Z D : Space} {S G H : Space →ₗ[ℝ] ℝ} {m n r : ℝ}
    (gd : G (D-A)=0) (hd : H (D-A)=0) (hw : H (W-A)=0) (hz : H (Z-A)=0)
    (sw : 0 < S (W-A)) (wm : S (W-A) < m) (sz : 0 < S (Z-A)) (zm : S (Z-A) < m)
    (mu : m < S (U-A)) (un : S (U-A) < n) (mv : m < S (V-A)) (vn : S (V-A) < n)
    (nd : n < S (D-A)) (nw : G (W-A) < 0) (pz : 0 < G (Z-A))
    (opp : H (U-A)*H (V-A) < 0)
    (align : (G (U-A)-r)*H (V-A) = (G (V-A)-r)*H (U-A)) (hr : 0 < r)
    (small : r*S (D-A) < G (Z-A)*(S (D-A)-n))
    {f : ℝ → Space} {s : ℝ} (cf : Continuous f) (eq : f s = W)
    {J : Set ℝ} (approach : s ∈ closure {q | q ∈ J ∧ 0 < H (U-A)*H (f q-A)}) :
    ∃ q ∈ J, Minor.Certified ![A,U,V,f q,Z,D] := by
  obtain ⟨span, separate⟩ :=
    triangle_frame_of_signs sw sz nw pz hw hz (left_ne_zero_of_mul opp.ne)
  obtain ⟨β,hβ,gb⟩ := Triangle.fraction nw pz
  obtain ⟨q,hq,hq0⟩ := Triangle.zero_fraction opp
  have gq : (1-q)*G (U-A)+q*G (V-A) = r := by
    apply mul_right_cancel₀ (left_ne_zero_of_mul opp.ne)
    linear_combination (G (U-A)-r) * hq0 - q * align
  let y := (1-β)*S (W-A) + β*S (Z-A)
  let p := (1-q)*S (U-A) + q*S (V-A)
  have hy : y ∈ Ioo 0 m := convex_Ioo (𝕜 := ℝ) 0 m ⟨sw,wm⟩ ⟨sz,zm⟩
    (sub_nonneg.mpr hβ.2.le) hβ.1.le (sub_add_cancel _ _)
  have hp : p ∈ Ioo m n := convex_Ioo (𝕜 := ℝ) m n ⟨mu,un⟩ ⟨mv,vn⟩
    (sub_nonneg.mpr hq.2.le) hq.1.le (sub_add_cancel _ _)
  have zm' := zm.trans hp.1
  have pn := hp.2.trans nd
  have radial : r < G (Z-A) * (S (D-A) - p) / (S (D-A) - S (Z-A)) := by
    apply (lt_div_iff₀ (sub_pos.mpr (zm'.trans pn))).mpr
    exact ((mul_lt_mul_of_pos_left (sub_lt_self _ sz) hr).trans small).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hp.2 _) pz)
  let Y := (1-β) • W + β • Z
  have coord := fun L => Triangle.chord_coord L A
  have ys : S (Y-A) = y := coord S W Z β
  have yg : G (Y-A) = 0 := by unfold Y; rw [coord,add_comm,gb]
  have yh : H (Y-A) = 0 := by unfold Y; rw [coord,hw,hz,mul_zero,mul_zero,add_zero]
  have yd := hy.2.trans (mu.trans (un.trans nd))
  have pd := hy.1.trans yd
  have cr : (1-y/S (D-A)) • A + (y/S (D-A)) • D = Y := by
    suffices (1-y/S (D-A)) • A + (y/S (D-A)) • D - A = Y-A from sub_left_inj.mp this
    apply separate
    · rw [coord,sub_self,map_zero,mul_zero,zero_add,div_mul_cancel₀ _ pd.ne',ys]
    · rw [coord,sub_self,map_zero,mul_zero,gd,mul_zero,zero_add,yg]
    · rw [coord,sub_self,map_zero,mul_zero,hd,mul_zero,zero_add,yh]
  let P := (1-q) • U + q • V
  have ps : S (P-A) = p := coord S U V q
  obtain ⟨l,j,k,pl,pj,pk,sum,pi⟩ := Triangle.in_slice (Q := P) separate hz hd yh
    ((coord H U V q).trans hq0) gd yg (by rw [ps]; exact zm') (by rw [ys,ps]; exact hy.2.trans hp.1)
    (by rw [ps]; exact pn) (by rw [ps,show G (P-A) = r from (coord G U V q).trans gq]
                               exact mem_uIoo_of_lt hr radial)
  rw [add_comm _ k,← add_assoc] at sum
  rw [add_comm _ (k • Y),← add_assoc] at pi
  obtain ⟨v,d,core,nv,dd,zv,zd,ev,ed⟩ := Triangle.crossing_rows (div_pos hy.1 pd)
    ((div_lt_one pd).mpr yd) hβ.1 hβ.2 hq.1 pk pl pj sum cr pi
  apply resolve_crossing span _ H hd hz cf eq approach
  rw [Triangle.coeff_unique span nv ev,Triangle.coeff_unique span dd ed]
  exact Triangle.ready_of_height core (zv.symm ▸ div_pos (sub_pos.mpr hq.2) hq.1) zd

end Tame.Directions
end

/-! ## ArcTriangle -/
section

/-!
# From opposite brackets to an inscribed trefoil

Use the order of the two disjoint brackets to orient the transverse
coordinate. The direction of traversal is specified independently. After
choosing the tilted chord, only the earlier of the bracket contacts is
moved, within its own parameter interval on the original knot.
-/
namespace Tame.Directions
open Set Ray Box
noncomputable section

theorem arc_triangle {K : Knot} {A C D b₁ b₂ c₁ c₂ m n : ℝ} {asc : Bool}
    {S G H : Space →ₗ[ℝ] ℝ}
    (sc : ∀ t ∈ Icc c₁ c₂, S (K.curve A) < S (K.curve t) ∧ S (K.curve t) < m)
    (sb : ∀ t ∈ Icc b₁ b₂, m < S (K.curve t) ∧ S (K.curve t) < n)
    (sd : n < S (K.curve D)) (hC : C ∈ Icc c₁ c₂)
    (line : ∀ F : Space →ₗ[ℝ] ℝ, F (K.curve C - K.curve A) = 0 →
      F (K.curve D - K.curve A) = 0)
    (order : ∀ u ∈ Icc b₁ b₂, ∀ w ∈ Icc c₁ c₂,
      if asc then A < u ∧ u < w ∧ w < D ∧ D < A+1 else A < D ∧ D < w ∧ w < u ∧ u < A+1)
    (sur : Surrounds K A C (Icc b₁ b₂))
    (gc : G (K.curve C - K.curve A) = 0) (hc : H (K.curve C - K.curve A) = 0)
    (ind : ∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → i • G + j • H ≠ 0)
    (bp : Bracket (Icc c₁ c₂) (fun s => G (K.curve s - K.curve A)) (fun s => H (K.curve s - K.curve A)))
    (bn : Bracket (Icc c₁ c₂) (fun s => -G (K.curve s - K.curve A)) (fun s => H (K.curve s - K.curve A))) :
    Minor.HasCertificate K := by
  obtain ⟨e,he,w₁,w₂,z₁,z₂,ws,zs,wz,bw,bz⟩ := order_brackets bp bn asc
  have ne : e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  let X := e • G
  let P := fun t => K.curve t - K.curve A
  let g := fun t => X (P t)
  let h := fun t => H (P t)
  have cp : Continuous P := K.continuous.sub continuous_const
  have cg : Continuous g := X.continuous_of_finiteDimensional.comp cp
  have ch : Continuous h := H.continuous_of_finiteDimensional.comp cp
  have ix (i j : ℝ) (ij : i ≠ 0 ∨ j ≠ 0) : i • X + j • H ≠ 0 := by
    rw [show X = e • G from rfl, ← mul_smul]
    exact ind _ _ (ij.imp_left fun h => mul_ne_zero h ne)
  have both (i j : ℝ) (ij : i ≠ 0 ∨ j ≠ 0) : ∃ t ∈ Icc b₁ b₂, i*g t + j*h t < 0 :=
    below sur _ (ix i j ij) (by simp [X,gc,hc])
  have xd : X (P D) = 0 := line X (by simp [X,gc])
  have yd : H (P D) = 0 := line H hc
  let m' := m - S (K.curve A)
  let n' := n - S (K.curve A)
  have cs (t) (ht : t ∈ Icc c₁ c₂) : 0 < S (P t) ∧ S (P t) < m' := by
    dsimp [P]; rw [map_sub]
    exact ⟨sub_pos.mpr (sc t ht).1,sub_lt_sub_right (sc t ht).2 _⟩
  have bs (t) (ht : t ∈ Icc b₁ b₂) : m' < S (P t) ∧ S (P t) < n' := by
    dsimp [P]
    rw [map_sub]
    exact ⟨sub_lt_sub_right (sb t ht).1 _,sub_lt_sub_right (sb t ht).2 _⟩
  have nd : n' < S (P D) := by
    dsimp [P]; rw [map_sub]; exact sub_lt_sub_right sd _
  obtain ⟨b,hb,_⟩ := both 1 0 (Or.inl one_ne_zero)
  have hd : 0 < S (P D) := (cs C hC).1.trans ((cs C hC).2.trans
    ((bs b hb).1.trans ((bs b hb).2.trans nd)))
  obtain ⟨k,r,u,hu,v,hv,w,hw,z,hz,uv,hw0,hz0,gw,gz,opp,align,hr,small,approach⟩ :=
    tilt_chord cg ch bw bz both asc hd nd
  let Y := H - k • X
  have yd' : Y (P D) = 0 := by simp [Y,xd,yd]
  obtain ⟨w',hw',hex⟩ := triangle_pierce
    (A := K.curve A) (U := K.curve u) (V := K.curve v) (W := K.curve w)
    (Z := K.curve z) (D := K.curve D) (S := S) (G := X) (H := Y) (r := r)
    xd yd' hw0 hz0
    (cs w (ws hw)).1 (cs w (ws hw)).2 (cs z (zs hz)).1 (cs z (zs hz)).2
    (bs u hu).1 (bs u hu).2 (bs v hv).1 (bs v hv).2 nd gw gz opp align hr small
    (s := w) (J := Icc w₁ w₂) K.continuous rfl approach
  refine ordered_hex (K := K) (a := A) (u := u) (v := v) (w := w') (z := z) (d := D) ?_ hex
  have wz' := wz w' hw' z hz
  have left := order u hu z (zs hz)
  have mid := order v hv w' (ws hw')
  cases asc
  · exact Or.inr ⟨left.1,left.2.1,wz',mid.2.2.1,uv,left.2.2.2⟩
  · exact Or.inl ⟨left.1,uv,mid.2.1,wz',left.2.2.1,left.2.2.2⟩

end
end Tame.Directions
end

/-! ## SeparatedBands -/
section

/-!
# Separate the four positions on an alternating secant

An ordered lift to a single period gives independent neighborhoods of the
parameters. Intersecting these with open height bands preserves both orders
under arbitrary independent choices of a point in each neighborhood.
-/
namespace Tame.Directions
open Set Topology Filter Ray Box
open scoped RealInnerProductSpace

private theorem period_boxes {a b c d : ℝ} (ord : a < b ∧ b < c ∧ c < d ∧ d < a+1) :
    ∃ IA ∈ 𝓝 a, ∃ IB ∈ 𝓝 b, ∃ IC ∈ 𝓝 c, ∃ ID ∈ 𝓝 d,
      ∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
        A < B ∧ B < C ∧ C < D ∧ D < A+1 := by
  obtain ⟨p, ap, pb⟩ := exists_between ord.1
  obtain ⟨q, bq, qc⟩ := exists_between ord.2.1
  obtain ⟨r, cr, rd⟩ := exists_between ord.2.2.1
  obtain ⟨s, ds, sa⟩ := exists_between ord.2.2.2
  refine ⟨_, Ioo_mem_nhds (sub_lt_iff_lt_add.mpr sa) ap, _, Ioo_mem_nhds pb bq,
    _, Ioo_mem_nhds qc cr, _, Ioo_mem_nhds rd ds, ?_⟩
  intro A ha B hb C hc D hd
  exact ⟨ha.2.trans hb.1, hb.2.trans hc.1, hc.2.trans hd.1,
    hd.2.trans (sub_lt_iff_lt_add.mp ha.1)⟩

/-- Project the original six contacts onto the secant. Its two forward
hits are strictly beyond C and have distinct projections. Choose the
nearer one while keeping the original cyclic order of the time boxes. -/
theorem separated_bands {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {z : FullBase τ} (h : ForwardTuple K hw hs z) :
    let a := clock w z.1 0
    let c := clock w z.1 2
    ∃ L : Space →ₗ[ℝ] ℝ, ∃ (l m n : ℝ) (i : Bool),
      ∃ IA ∈ 𝓝 a, ∃ IB ∈ 𝓝 (hitTime z i), ∃ IC ∈ 𝓝 c, ∃ ID ∈ 𝓝 (hitTime z (!i)),
        (∀ A ∈ IA, L (K.curve A) < l) ∧
        (∀ C ∈ IC, l < L (K.curve C) ∧ L (K.curve C) < m) ∧
        (∀ B ∈ IB, m < L (K.curve B) ∧ L (K.curve B) < n) ∧
        (∀ D ∈ ID, n < L (K.curve D)) ∧
        (∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
          if !i then A < B ∧ B < C ∧ C < D ∧ D < A+1
          else A < D ∧ D < C ∧ C < B ∧ B < A+1) := by
  intro a c
  let L := innerₗ Space (vertices K w z.1 2 - vertices K w z.1 0)
  have hac : L (K.curve a) < L (K.curve c) := h.forget.projection.1
  have front (i : Bool) : L (K.curve c) < L (K.curve (hitTime z i)) := by
    rw [← sub_pos,← map_sub]
    change 0 < ⟪vertices K w z.1 2 - vertices K w z.1 0, K.curve (hitTime z i) - K.curve c⟫
    rw [real_inner_comm]
    cases i
    · exact h.2.2.2.2.1
    exact h.2.2.2.2.2
  let u := hitTime z false
  let v := hitTime z true
  have au : a < u := h.1 (by decide : (0:Fin 6) < 2)
  have va : v < a+1 := h.2.1
  have ne : L (K.curve u) ≠ L (K.curve v) := fun e =>
    knot_distinct K (h.1 (by decide : (2:Fin 6) < 5)) (va.trans (add_lt_add_left au 1))
      (h.forget.projection.2 (h.2.2.2.1 2) (h.2.2.2.1 5) e)
  obtain ⟨IA,ha,IU,hu,IC,hc,IV,hv,ord⟩ := period_boxes (a := a) (b := u) (c := c) (d := v)
    ⟨au,h.1 (by decide : (2:Fin 6) < 3),h.1 (by decide : (3:Fin 6) < 5),va⟩
  have choice : ∃ i, L (K.curve (hitTime z i)) < L (K.curve (hitTime z (!i))) ∧
      ∃ IB ∈ 𝓝 (hitTime z i), ∃ ID ∈ 𝓝 (hitTime z (!i)),
        ∀ A ∈ IA, ∀ B ∈ IB, ∀ C ∈ IC, ∀ D ∈ ID,
          if !i then A < B ∧ B < C ∧ C < D ∧ D < A+1
          else A < D ∧ D < C ∧ C < B ∧ B < A+1 := by
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨false,lt,IU,hu,IV,hv,ord⟩
    exact ⟨true,gt,IV,hv,IU,hu,fun A i B j C k D r => ord A i D r C k B j⟩
  obtain ⟨i,hbd,IB,hb,ID,hd,order⟩ := choice
  obtain ⟨l, al, lc⟩ := exists_between hac
  obtain ⟨m, cm, mb⟩ := exists_between (front i)
  obtain ⟨n, bn, nd⟩ := exists_between hbd
  have cf := L.continuous_of_finiteDimensional.comp K.continuous
  refine ⟨L, l, m, n, i,
    _, inter_mem ha (cf.continuousAt.preimage_mem_nhds (Iio_mem_nhds al)),
    _, inter_mem hb (cf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds mb bn)),
    _, inter_mem hc (cf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds lc cm)),
    _, inter_mem hd (cf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds nd)),
    fun _ i => i.2, fun _ k => k.2, fun _ j => j.2, fun _ l => l.2, ?_⟩
  exact fun A i B j C k D r => order A i.1 B j.1 C k.1 D r.1

end Tame.Directions
end

/-! ## OpenPairsResolved -/
section

/-!
# The open-pairs case for arbitrary continuous knots

The two open arcs come from the open-pairs alternative. We impose no
regularity or planar-subarc condition on the knot.
-/
namespace Tame.Ray.Box
open Set Filter Topology Tame.Directions

theorem OpenPairs.trefoil {K : Knot} (h : OpenPairs K) :
    Minor.HasCertificate K := by
  obtain ⟨τ,w,hw,hs,S,R⟩ := h
  let : Nonempty S := R.nonempty.to_subtype
  obtain ⟨x,reg⟩ := R.regular.nonempty
  let a := clock w x.val.1 0
  let c := clock w x.val.1 2
  obtain ⟨L,l,m,n,i,IA,ha,IB,hb,IC,hc,ID,hd,sa,sc,sb,sd,order⟩ :=
    separated_bands (R.complete x x.property)
  obtain ⟨b₁,b₂,_,bn,bs⟩ := exists_Icc_mem_subset_of_mem_nhds hb
  obtain ⟨c₁,c₂,_,cn,cs⟩ := exists_Icc_mem_subset_of_mem_nhds hc
  have sC := R.surrounds x.property reg 3 cn
  have sB : Surrounds K a c (Icc b₁ b₂) := by
    cases i
    · exact R.surrounds x.property reg 2 bn
    · exact R.surrounds x.property reg 5 bn
  -- Keep the far hit in its band. The nearer hit need not be tracked.
  let p : FramePair := ⟨(0,2),by decide⟩
  have lift := mem_interior_iff_mem_nhds.mp
    (reg p _ ((hitTime_continuous (!i)).continuousAt.preimage_mem_nhds hd))
  obtain ⟨P,hp,Q,hq,sub⟩ := (mem_nhds_prod_iff (x := a) (y := c)).mp
    (inter_mem lift (((open_surrounds K (Icc c₁ c₂)).inter
      (open_surrounds K (Icc b₁ b₂))).mem_nhds ⟨sC,sB⟩))
  obtain ⟨U,su,ou,au⟩ := mem_nhds_iff.mp (inter_mem ha hp)
  obtain ⟨V,sv,ov,cv⟩ := mem_nhds_iff.mp (inter_mem cn hq)
  have rect (A) (hA : A ∈ U) (C) (hC : C ∈ V) :=
    sub (show (A,C) ∈ P ×ˢ Q from ⟨(su hA).2,(sv hC).2⟩)
  -- Regular tuples in the smaller rectangles give the generic center.
  obtain ⟨A,hA,gen⟩ := generic_A (K := K) (V := V) ou ⟨a,au⟩ (by
    rintro W wu ow ⟨A,hA⟩ Z zv oz ⟨C,hC⟩
    obtain ⟨y,hy,e⟩ := (rect A (wu hA) C (zv hC)).1
    have cp : Continuous (fun z : S => pairClock w p z.val.1) :=
      (pairClock_continuous w p).comp continuous_subtype_val.fst
    obtain ⟨z,hz,az,cz⟩ := R.regular.exists_mem_open ((ow.prod oz).preimage cp)
      ⟨⟨y,hy.2⟩,show (pairClock w p ∘ Prod.fst) y ∈ W ×ˢ Z from e.symm ▸ ⟨hA,hC⟩⟩
    exact ⟨_,az,_,cz,R.surrounds z.property hz 3 (oz.mem_nhds cz)⟩)
  have lo (t) (ht : t ∈ Icc c₁ c₂) := (sa A (su hA).1).trans (sc t (cs ht)).1
  obtain ⟨C,hC,G,H,gc,hc,ind,bp,bn⟩ :=
    central_brackets (K := K) (A := A) ov ⟨c,cv⟩ (fun _ h => (sv h).1) L lo
      gen (fun C hC => (rect A hA C hC).2.1)
  obtain ⟨⟨y,⟨hy,ys⟩,e⟩,_,sur⟩ := rect A hA C hC
  have ay : clock w y.1 0 = A := congrArg Prod.fst e
  have cy : clock w y.1 2 = C := congrArg Prod.snd e
  have eq := (R.complete y ys).hit_height (!i)
  rw [ay,cy] at eq
  exact arc_triangle (asc := !i) (fun t ht => ⟨lo t ht,(sc t (cs ht)).2⟩)
    (fun t ht => sb t (bs ht)) (sd _ hy) (sv hC).1 eq
    (fun u hu v hv => order A (su hA).1 u (bs hu) v (cs hv) _ hy) sur gc hc ind bp bn

theorem no_openPairs_continuous {K : Knot} (no : ¬ Minor.HasCertificate K) :
    ¬ OpenPairs K := fun h => no h.trefoil

end Tame.Ray.Box
end

/-! ## ClosedTests -/
section

/-!
# Compact raw solutions before removal of the cutoffs

No strict condition on the auxiliary gap coordinates enters this set.
The two station bounds, the four cyclic gap margins, the equations of
the two hits, and the two counted-progress conditions are all closed.
-/
namespace Tame.Ray.Split
open Set Box
noncomputable section

abbrev TestPoint (τ : ℝ) := FrameBase τ × Time × Time × ℝ × ℝ

/-- Both unperturbed and displaced records are contacts of two rays.
Only continuity of the chosen stations and their evaluations enters closedness. -/
def contactSet (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (ρ σ : ℝ) (C : Bool → FrameBase τ → ℝ) (level : Bool → ℝ)
    (R : Bool → FrameBase τ → ℝ → Space) : Set (TestPoint τ) :=
  {z | let x := z.1
       let a := z.2.1
       let b := z.2.2.1
       let r := z.2.2.2.1
       let s := z.2.2.2.2
       (∀ i, growth K hw hs x i * C i x = level i) ∧
       Gaps x.1 a b σ ∧ σ ≤ |r-s| ∧
       r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
       R false x r = travel K (x.1,a) ∧
       R true x s = travel K (x.1,b) ∧
       ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) x.1 r ∧
       ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) x.1 s}

def RawTest (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (ρ σ c η p μ : ℝ) (κ : Time) (E : Errors τ) (C : Bool → FrameBase τ → ℝ)
    (level : Bool → ℝ) : Set (TestPoint τ) :=
  contactSet K hw hs ρ σ C level (pair K hw hs c η p μ κ E)

def testWindow (K : Knot) (τ : ℝ) : Set (TestPoint τ) :=
  univ ×ˢ univ ×ˢ univ ×ˢ Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)

theorem compact_testWindow (K : Knot) (τ : ℝ) : IsCompact (testWindow K τ) :=
  isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)))

theorem contact_closed {X : Type} [TopologicalSpace X] (K : Knot) {τ w : ℝ}
    (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2) (ρ σ : ℝ)
    (C : Bool → FrameBase τ → ℝ) (cc : ∀ i, Continuous (C i))
    {z : X → TestPoint τ} (c : Continuous z) {L : X → Bool → ℝ} (cl : Continuous L)
    {R : X → Bool → FrameBase τ → ℝ → Space}
    (cm : ∀ i, ∀ {r : X → ℝ}, Continuous r → Continuous (fun x => R x i (z x).1 (r x))) :
    IsClosed {x | z x ∈ contactSet K hw hs ρ σ C (L x) (R x)} := by
  have cx := c.fst
  have cz := cx.fst
  have ct := cz.snd.subtype_val
  have ca := c.snd.fst
  have cb := c.snd.snd.fst
  have cr := c.snd.snd.snd.fst
  have cs := c.snd.snd.snd.snd
  have cp := continuous_progress (K := range K.curve) (secant_continuous K ht)
  have ch (i) := ((growth_continuous K hw hs i).mul (cc i)).comp cx
  simp only [contactSet,mem_ofPred_eq]
  simp only [Gaps,ofPred_and,ofPred_forall]
  refine (isClosed_iInter (fun i => isClosed_eq (ch i) ((continuous_apply i).comp cl))).inter ?_
  refine (IsClosed.inter (isClosed_le continuous_const ca.subtype_val)
    (IsClosed.inter (isClosed_le continuous_const (ct.sub ca.subtype_val))
      (IsClosed.inter (isClosed_le continuous_const (cb.subtype_val.sub ct))
        (isClosed_le continuous_const (continuous_const.sub cb.subtype_val))))).inter ?_
  refine (isClosed_le continuous_const (cr.sub cs).abs).inter ?_
  refine (isClosed_Icc.preimage cr).inter ((isClosed_Icc.preimage cs).inter ?_)
  refine (isClosed_eq (cm false cr) ((travel_continuous K).comp (cz.prodMk ca))).inter ?_
  refine (isClosed_eq (cm true cs) ((travel_continuous K).comp (cz.prodMk cb))).inter ?_
  have g := isClosed_le (continuous_const (y := ρ^2/2)) (cp.comp (cz.prodMk cr))
  have j := isClosed_le (continuous_const (y := ρ^2/2)) (cp.comp (cz.prodMk cs))
  simpa only [Function.comp_def,Function.uncurry] using! g.inter j

set_option maxHeartbeats 1200000 in
theorem raw_compact (K : Knot) {τ w : ℝ} (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (ρ σ : ℝ) {c : ℝ} (hc : 0 < c) (η p μ : ℝ) (κ : Time)
    (E : Errors τ) (ce : ∀ i, Continuous (E i).uncurry)
    (C : Bool → FrameBase τ → ℝ) (cc : ∀ i, Continuous (C i)) (level : Bool → ℝ) :
    IsCompact (RawTest K hw hs ρ σ c η p μ κ E C level) := by
  apply (compact_testWindow K τ).of_isClosed_subset
  · apply contact_closed (X := TestPoint τ) K ht hw hs ρ σ C cc (z := id) continuous_id
      (L := fun _ => level) continuous_const (R := fun _ => pair K hw hs c η p μ κ E)
    intro i r hr
    have ce' : Continuous (fun z : TestPoint τ => z.1) := continuous_fst
    simpa only [Function.comp_def,Function.uncurry,id_eq] using!
      (pair_cont K hw hs p μ κ E ht hc η ce i).comp (ce'.prodMk hr)
  intro z hz
  exact ⟨mem_univ _,mem_univ _,mem_univ _,hz.2.2.2.1,hz.2.2.2.2.1⟩

end
end Tame.Ray.Split
end

/-! ## Tame.Cubical -/
section

/-!
# Corners and coordinate steps of a cubical grid

Both the square crossing and periodic cube arguments use this grid.
The oriented coboundary specializes to the mod-two case.
-/
namespace Tame.Grid

abbrev Pt (ι : Type) := ι → ℕ

variable {ι : Type} [DecidableEq ι]

def step (i : ι) (p : Pt ι) : Pt ι := Function.update p i (p i + 1)

@[simp] theorem step_self (i : ι) (p : Pt ι) : step i p i = p i + 1 :=
  Function.update_self _ _ _

theorem step_of_ne {i j : ι} (h : j ≠ i) (p : Pt ι) : step i p j = p j :=
  Function.update_of_ne h _ _

theorem step_comm (i j : ι) (p : Pt ι) : step i (step j p) = step j (step i p) := by
  by_cases ij : i = j
  · rw [ij]
  funext k
  by_cases ki : k = i
  · subst k
    rw [step_self,step_of_ne ij,step_of_ne ij,step_self]
  by_cases kj : k = j
  · subst k
    rw [step_of_ne ki,step_self,step_self,step_of_ne ki]
  rw [step_of_ne ki,step_of_ne kj,step_of_ne kj,step_of_ne ki]

open Function

lemma step_update {i j : ι} (ne : j ≠ i) (p : Pt ι) (n : ℕ) :
    step j (update p i n) = update (step j p) i n := by
  funext a
  by_cases ai : a = i
  · subst a
    simp [step, ne.symm]
  by_cases aj : a = j
  · subst a
    simp [step,ne]
  simp [step,ai,aj]

variable [Fintype ι]

/-- Lower corners of cells with variable coordinates in S. -/
def corners (N : ℕ) (S : Finset ι) : Finset (Pt ι) :=
  Fintype.piFinset (fun i => if i ∈ S then Finset.range N else {0})

theorem mem_corners {N : ℕ} {S : Finset ι} {p : Pt ι} :
    p ∈ corners N S ↔ (∀ i ∈ S, p i < N) ∧ (∀ i ∉ S, p i = 0) := by
  rw [corners, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h, k⟩ i
    by_cases hi : i ∈ S
    · simpa [hi] using h i hi
    · simpa [hi] using k i hi

end Tame.Grid
end

/-! ## OrientedCubical -/
section

/-! Oriented cubical cochains over arbitrary residue rings.
The position of a direction in the increasing list of axes determines
the sign of its opposite-face difference. -/
namespace Tame.Oriented
open Tame.Grid

variable {ι : Type} [LinearOrder ι] {d : ℕ}

def sign (d : ℕ) (S : Finset ι) (i : ι) : ZMod d :=
  (-1) ^ (S.filter fun j => j < i).card

def cob (A : Finset ι → Pt ι → ZMod d) (S : Finset ι) (p : Pt ι) :=
  ∑ i ∈ S, sign d S i * (A (S.erase i) (step i p) - A (S.erase i) p)

def vol (f : ι → Pt ι → ZMod d) : List ι → Finset ι → Pt ι → ZMod d
  | [] => fun _ _ => 1
  | i :: l => cob (fun T q => f i q * vol f l T q)

theorem sign_survives (d : ℕ) (S : Finset ι) (i : ι) (a : ZMod d) :
    sign d S i * a = 0 ↔ a = 0 := by
  unfold sign
  generalize (S.filter fun j => j < i).card = n
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ, mul_neg_one, neg_mul, neg_eq_zero] using ih

private theorem swap_sign_lt (d : ℕ) (S : Finset ι) {i j : ι} (hi : i ∈ S) (lt : i < j) :
    sign d S i * sign d (S.erase i) j + sign d S j * sign d (S.erase j) i = 0 := by
  have fixed : sign d (S.erase j) i = sign d S i := by
    have out : j ∉ S.filter (fun k => k < i) := fun h => lt.not_gt (Finset.mem_filter.mp h).2
    rw [sign,sign,Finset.filter_erase,Finset.erase_eq_of_notMem out]
  have flipped : sign d S j = -sign d (S.erase i) j := by
    have inside : i ∈ S.filter (fun k => k < j) := Finset.mem_filter.mpr ⟨hi,lt⟩
    rw [sign,sign,Finset.filter_erase,← Finset.card_erase_add_one inside,pow_succ,mul_neg_one]
  rw [fixed,flipped]
  ring

theorem swap_sign (d : ℕ) (S : Finset ι) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) :
    sign d S i * sign d (S.erase i) j + sign d S j * sign d (S.erase j) i = 0 := by
  rcases ne.lt_or_gt with lt|gt
  · exact swap_sign_lt d S hi lt
  rw [add_comm]
  exact swap_sign_lt d S hj gt

/-- Each pair of distinct directions contributes equal mixed differences
with opposite signs in the two orders of erasure. -/
theorem cob_cob (A : Finset ι → Pt ι → ZMod d) (S : Finset ι) (p : Pt ι) :
    cob (cob A) S p = 0 := by
  let B (i j : ι) :=
    (A ((S.erase i).erase j) (step j (step i p)) - A ((S.erase i).erase j) (step i p)) -
    (A ((S.erase i).erase j) (step j p) - A ((S.erase i).erase j) p)
  have sym (i j : ι) : B i j = B j i := by
    unfold B
    rw [Finset.erase_right_comm (a := i) (b := j),step_comm j i]
    ring
  let C (i j : ι) := sign d S i * sign d (S.erase i) j * B i j
  have expand : cob (cob A) S p = ∑ i ∈ S, ∑ j ∈ S.erase i, C i j := by
    simp only [cob,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold C B
    ring
  rw [expand,Finset.sum_sigma' S (fun i => S.erase i) C]
  refine Finset.sum_involution (fun a _ => ⟨a.2,a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
    change C i j + C j i = 0
    unfold C
    rw [sym i j,← add_mul,swap_sign d S hi hj ji.symm,zero_mul]
  · rintro ⟨i,j⟩ h _ e
    exact Finset.ne_of_mem_erase (Finset.mem_sigma.mp h).2 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_sigma.mpr ⟨hj,Finset.mem_erase.mpr ⟨ji.symm,hi⟩⟩
  · intro _ _
    rfl

theorem cob_vol (f : ι → Pt ι → ZMod d) (l : List ι) (S : Finset ι) (p : Pt ι) :
    cob (vol f l) S p = 0 := by
  cases l with
  | nil => simp [cob,vol]
  | cons i l => exact cob_cob (fun T q => f i q * vol f l T q) S p

/-- At the head of the list only the lower corner and its immediate
neighbors enter the coboundary. -/
theorem vol_zero_head (f : ι → Pt ι → ZMod d) (i : ι) (l : List ι)
    (S : Finset ι) (p : Pt ι) (h : ∀ j ∈ S, f i (step j p) = f i p) :
    vol f (i :: l) S p = 0 := by
  calc
    _ = f i p * cob (vol f l) S p := by
      rw [vol,cob,cob,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [h j hj]
      ring
    _ = 0 := by rw [cob_vol,mul_zero]

/-- If any listed coordinate is constant on the vertices of a cube,
the volume on that cube vanishes. The list may have repetitions, and no
cardinality hypothesis on the directions is needed. -/
theorem vol_zero (f : ι → Pt ι → ZMod d) (l : List ι) (S : Finset ι) (p : Pt ι)
    {i : ι} (hi : i ∈ l)
    (const : ∀ q : Pt ι, (∀ j ∈ S, p j ≤ q j ∧ q j ≤ p j + 1) →
      (∀ j ∉ S, q j = p j) → f i q = f i p) :
    vol f l S p = 0 := by
  induction l generalizing S p with
  | nil => simp at hi
  | cons a l ih =>
    have edge (j : ι) (hj : j ∈ S) : f i (step j p) = f i p := by
      apply const
      · intro k _
        by_cases h : k = j
        · subst k
          rw [step_self]
          exact ⟨Nat.le_succ _,le_rfl⟩
        rw [step_of_ne h]
        exact ⟨le_rfl,Nat.le_succ _⟩
      · intro k hk
        exact step_of_ne (fun e : k = j => hk (e.symm ▸ hj)) p
    rcases List.mem_cons.mp hi with e|h
    · subst a
      exact vol_zero_head f i l S p edge
    rw [vol,cob]
    apply Finset.sum_eq_zero
    intro j hj
    have lower : vol f l (S.erase j) p = 0 := by
      apply ih _ _ h
      intro q inside outside
      apply const
      · intro k hk
        by_cases e : k = j
        · subst k
          rw [outside j (Finset.notMem_erase _ _)]
          exact ⟨le_rfl,Nat.le_succ _⟩
        exact inside k (Finset.mem_erase.mpr ⟨e,hk⟩)
      · exact fun k hk => outside k (fun m => hk (Finset.mem_of_mem_erase m))
    have upper : vol f l (S.erase j) (step j p) = 0 := by
      apply ih _ _ h
      intro q inside outside
      rw [edge j hj]
      apply const
      · intro k hk
        by_cases e : k = j
        · subst k
          rw [outside j (Finset.notMem_erase _ _),step_self]
          exact ⟨Nat.le_succ _,le_rfl⟩
        simpa only [step_of_ne e] using inside k (Finset.mem_erase.mpr ⟨e,hk⟩)
      · intro k hk
        rw [outside k (fun m => hk (Finset.mem_of_mem_erase m))]
        exact step_of_ne (fun e : k = j => hk (e.symm ▸ hj)) p
    rw [lower,upper,mul_zero,mul_zero,sub_zero,mul_zero]

end Tame.Oriented
end

/-! ## OrientedSum -/
section

/-!
# Oriented sums over a cubical grid

Interior faces cancel along each coordinate line. The sign of that
coordinate multiplies the resulting boundary difference. Opposite faces
of a periodic direction have equal volume when their colors agree.
-/

namespace Tame.Oriented
open Function
open Tame.Grid (Pt step step_update corners mem_corners)

variable {ι : Type} [LinearOrder ι] {d : ℕ}

section
variable [Fintype ι]

def total (N : ℕ) (S : Finset ι) (F : Pt ι → ZMod d) : ZMod d :=
  ∑ p ∈ corners N S, F p

theorem total_congr (N : ℕ) (S : Finset ι) {F G : Pt ι → ZMod d}
    (h : ∀ p, F p = G p) : total N S F = total N S G := by
  rw [funext h]

theorem total_congr_on (N : ℕ) (S : Finset ι) {F G : Pt ι → ZMod d}
    (h : ∀ p : Pt ι, (∀ i ∈ S, p i < N) → (∀ i ∉ S, p i = 0) → F p = G p) :
    total N S F = total N S G := by
  apply Finset.sum_congr rfl
  intro p hp
  exact h p (mem_corners.mp hp).1 (mem_corners.mp hp).2

@[simp] theorem total_zero (N : ℕ) (S : Finset ι) : total (d := d) N S (fun _ => 0) = 0 := by
  simp [total]

@[simp] theorem total_empty (N : ℕ) (F : Pt ι → ZMod d) : total N ∅ F = F 0 := by
  have eq : corners N (∅ : Finset ι) = {0} := by
    ext p
    simp [mem_corners, funext_iff]
  simp [total, eq]

/-- The corner splits uniquely as a corner of the lower face and a
coordinate in the half-open interval from zero to N. -/
theorem total_slice (N : ℕ) {S : Finset ι} {i : ι} (hi : i ∈ S) (F : Pt ι → ZMod d) :
    total N S F = total N (S.erase i)
      (fun q => ∑ k ∈ Finset.range N, F (Function.update q i k)) := by
  unfold total
  rw [← Finset.sum_product _ _ (fun a : Pt ι × ℕ => F (Function.update a.1 i a.2))]
  refine Finset.sum_bij' (fun p _ => (Function.update p i 0, p i))
    (fun a _ => Function.update a.1 i a.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨bound, zero⟩ := mem_corners.mp hp
    refine Finset.mem_product.mpr ⟨mem_corners.mpr ⟨?_, ?_⟩, Finset.mem_range.mpr (bound i hi)⟩
    · intro j hj
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hj
      simpa only [Function.update_of_ne ne] using bound j mem
    · intro j hj
      by_cases ne : j = i
      · subst j; exact Function.update_self _ _ _
      · simp only [Function.update_of_ne ne]
        exact zero j (fun mem => hj (Finset.mem_erase.mpr ⟨ne,mem⟩))
  · rintro ⟨q,k⟩ h
    obtain ⟨hq,hk⟩ := Finset.mem_product.mp h
    obtain ⟨bound,zero⟩ := mem_corners.mp hq
    refine mem_corners.mpr ⟨?_,?_⟩
    · intro j hj
      by_cases ne : j = i
      · subst j; simp only [Function.update_self]; exact Finset.mem_range.mp hk
      · simp only [Function.update_of_ne ne]
        exact bound j (Finset.mem_erase.mpr ⟨ne,hj⟩)
    · intro j hj
      simp only [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact zero j (fun mem => hj (Finset.mem_erase.mp mem).2)
  · intro p _
    simp only [Function.update_idem, Function.update_eq_self]
  · rintro ⟨q,k⟩ h
    have hz : q i = 0 :=
      (mem_corners.mp (Finset.mem_product.mp h).1).2 i (Finset.notMem_erase _ _)
    simp only [Function.update_idem, Function.update_self, ← hz, Function.update_eq_self]
  · intro p _
    simp only [Function.update_idem, Function.update_eq_self]

/-- Interior faces cancel pairwise on each line of cells. -/
theorem total_difference (N : ℕ) {S : Finset ι} {i : ι} (hi : i ∈ S) (F : Pt ι → ZMod d) :
    total N S (fun p => F (step i p) - F p) =
      total N (S.erase i) (fun p => F (Function.update p i N) - F (Function.update p i 0)) := by
  rw [total_slice N hi]
  apply total_congr
  intro q
  simp only [step, Function.update_self, Function.update_idem]
  exact Finset.sum_range_sub (fun k => F (Function.update q i k)) N

/-- Discrete Stokes formula for a cubical cochain on the full grid. -/
theorem stokes (N : ℕ) (S : Finset ι) (A : Finset ι → Pt ι → ZMod d) :
    total N S (cob A S) = ∑ i ∈ S, sign d S i * total N (S.erase i)
      (fun p => A (S.erase i) (Function.update p i N) -
        A (S.erase i) (Function.update p i 0)) := by
  unfold total cob
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum]
  exact congrArg (sign d S i * ·) (total_difference N hi (A (S.erase i)))

end

theorem vol_faces (f : ι → Pt ι → ZMod d) (l : List ι) (S : Finset ι)
    (p : Pt ι) {i : ι} {N : ℕ} (outside : i ∉ S)
    (eq : ∀ j ∈ l, ∀ q, f j (update q i N) = f j (update q i 0)) :
    vol f l S (update p i N) = vol f l S (update p i 0) := by
  induction l generalizing S p with
  | nil => rfl
  | cons k l ih =>
    rw [vol, cob, cob]
    apply Finset.sum_congr rfl
    intro j hj
    have ne : j ≠ i := fun he => outside (he ▸ hj)
    have out : i ∉ S.erase j := fun hi => outside (Finset.mem_of_mem_erase hi)
    have e := ih (S.erase j) (outside := out) (eq := fun a ha => eq a (List.mem_cons_of_mem _ ha))
    rw [step_update ne, step_update ne, e (step j p), e p,
      eq k (by simp),eq k (by simp)]

/-- A normal color equals one at the lower face and zero at the upper
face. This convention lets each induction step retain the base at zero. -/
def Walls (N : ℕ) (f : ι → Pt ι → ZMod d) (l : List ι) : Prop :=
  ∀ i ∈ l, ∀ p : Pt ι, (p i = 0 → f i p = 1) ∧ (p i = N → f i p = 0)

end Tame.Oriented
end

/-! ## OrientedDegree -/
section

/-!
# Oriented degree on a periodic cube

A wall contributes minus its lower face and a seam contributes plus
its lower face. Each term also carries the direction sign in the
oriented coboundary. Neither multiplication by that sign nor negation
can turn a nonzero total into zero, even over a composite modulus.
-/
namespace Tame.Oriented
open Function Set Filter Topology
open Tame.Grid (Pt)
variable {ι : Type} [Fintype ι] {d : ℕ}

section Faces
variable [LinearOrder ι] {N : ℕ}
variable {f : ι → Pt ι → ZMod d} {l : List ι} {i : ι}

omit [Fintype ι] in
private lemma wall_zero (walls : Walls N f l) {j : ι} (hj : j ∈ l)
    {T : Finset ι} (out : j ∉ T) (p : Pt ι) (n : ℕ) (face : n = 0 ∨ n = N) :
    vol f l T (update p j n) = 0 := by
  apply vol_zero f l T _ hj
  intro q _ same
  have eq : q j = n := (same j out).trans (update_self _ _ _)
  rcases face with e|e
  · rw [(walls j hj q).1 (eq.trans e),(walls j hj _).1 ((update_self _ _ _).trans e)]
  · rw [(walls j hj q).2 (eq.trans e),(walls j hj _).2 ((update_self _ _ _).trans e)]

private lemma peel (hi : i ∉ l) (walls : Walls N f l) (G : Pt ι → ZMod d)
    (jump : ∀ p : Pt ι, f i (update p i N) * vol f l l.toFinset (update p i N) -
        f i (update p i 0) * vol f l l.toFinset (update p i 0) = G (update p i 0)) :
    total N (i::l).toFinset (vol f (i::l) (i::l).toFinset) =
      sign d (i::l).toFinset i * total N l.toFinset G := by
  have out : i ∉ l.toFinset := by simpa using hi
  rw [vol,stokes,Finset.sum_eq_single_of_mem i (by simp)]
  · rw [List.toFinset_cons,Finset.erase_insert out]
    apply congrArg (fun a => sign d (insert i l.toFinset) i * a)
    apply total_congr_on
    intro p _ off
    rw [jump p,← off i out,update_eq_self]
  · intro j hj ji
    have mem : j ∈ l := by simpa [ji] using hj
    let T := (i::l).toFinset.erase j
    have outj : j ∉ T := Finset.notMem_erase j _
    rw [sign_survives]
    change total N T _ = 0
    rw [← total_zero (d := d) N T]
    apply total_congr
    intro p
    rw [wall_zero walls mem outj p N (Or.inr rfl),wall_zero walls mem outj p 0 (Or.inl rfl)]
    simp

variable [Nontrivial (ZMod d)]

theorem degree_one (nd : l.Nodup) (walls : Walls N f l) :
    total N l.toFinset (vol f l l.toFinset) ≠ 0 := by
  induction l with
  | nil => simp [vol]
  | cons i l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have rest : Walls N f l := fun j hj => walls j (List.mem_cons_of_mem i hj)
    have e := peel (i := i) out rest (fun p => -vol f l l.toFinset p) (fun p => by
      rw [(walls i (by simp) _).2 (update_self _ _ _),
        (walls i (by simp) _).1 (update_self _ _ _),zero_mul,one_mul,zero_sub])
    rw [e,ne_eq,sign_survives]
    simpa only [total,Finset.sum_neg_distrib,neg_eq_zero] using (ih nd rest)

theorem seam_degree (nd : l.Nodup) (out : i ∉ l) (walls : Walls N f l)
    (jump : ∀ p, f i (update p i N) = f i (update p i 0) + 1)
    (period : ∀ j ∈ l, ∀ p, f j (update p i N) = f j (update p i 0)) :
    total N (i::l).toFinset (vol f (i::l) (i::l).toFinset) ≠ 0 := by
  have e := peel out walls (vol f l l.toFinset) (fun p => by
    rw [vol_faces f l l.toFinset p (by simpa using out) period,jump p,add_mul,one_mul,
      add_sub_cancel_left])
  rw [e,ne_eq,sign_survives]
  exact degree_one nd walls

/-- Local constancy of at least one color per cell contradicts a jump by
one on the seam and the prescribed colors on the remaining faces. -/
theorem grid_impossible (i : ι)
    (walls : ∀ j, j ≠ i → ∀ p : Pt ι, (p j = 0 → f j p = 1) ∧ (p j = N → f j p = 0))
    (jump : ∀ p, f i (update p i N) = f i (update p i 0) + 1)
    (period : ∀ j, j ≠ i → ∀ p, f j (update p i N) = f j (update p i 0))
    (cells : ∀ p : Pt ι, ∃ j, ∀ q : Pt ι, (∀ a, p a ≤ q a ∧ q a ≤ p a + 1) →
        f j q = f j p) : False := by
  let l := (Finset.univ.erase i).toList
  have mem (j) : j ∈ l ↔ j ≠ i := by simp [l]
  have wh : Walls N f l := fun j hj => walls j ((mem j).mp hj)
  have deg := seam_degree (i := i) (Finset.nodup_toList _) (by simp) wh jump
    (fun j hj => period j ((mem j).mp hj))
  let S := (i::l).toFinset
  have full (a) : a ∈ i::l := List.mem_cons.mpr ((eq_or_ne a i).imp_right (mem a).mpr)
  have zero : total N S (vol f (i::l) S) = 0 := by
    rw [← total_zero (d := d) N S]
    apply total_congr
    intro p
    obtain ⟨j,hj⟩ := cells p
    apply vol_zero f _ S p (full j)
    intro q hq _
    exact hj q fun a => hq a (List.mem_toFinset.mpr (full a))
  exact deg zero

end Faces

variable [Nontrivial (ZMod d)]

theorem seam_cube (g : ι → (ι → Time) → ZMod d) (i : ι)
    (wall : ∀ j, j ≠ i → ∀ x : ι → Time, (x j = 0 → g j x = 1) ∧ (x j = 1 → g j x = 0))
    (jump : ∀ x y : ι → Time, x i = 0 → y i = 1 → (∀ j, j ≠ i → x j = y j) →
      g i y = g i x + 1)
    (period : ∀ x y : ι → Time, x i = 0 → y i = 1 → (∀ j, j ≠ i → x j = y j) →
      ∀ j, j ≠ i → g j y = g j x)
    (locality : ∀ x : ι → Time, ∃ j : ι, ∀ᶠ y in 𝓝 x, g j y = g j x) : False := by
  classical
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨N,t,t0,tN,cells⟩ := Grid.mesh g locality
  let f (j : ι) (p : Pt ι) := g j (t ∘ p)
  have same (p : Pt ι) (j : ι) (ne : j ≠ i) :
      (t ∘ update p i 0) j = (t ∘ update p i N) j := by simp [ne]
  refine grid_impossible (f := f) (N := N) i ?_ ?_ ?_ cells
  · intro j ne p
    obtain ⟨a,b⟩ := wall j ne (t ∘ p)
    exact ⟨fun h => a (by simp [h,t0]),fun h => b (by simp [h,tN])⟩
  · intro p
    exact jump _ _ (by simp [t0]) (by simp [tN]) (same p)
  · intro j ne p
    exact period _ _ (by simp [t0]) (by simp [tN]) (same p) j ne

end Tame.Oriented
end

/-! ## ManySeparator -/
section

/-!
# Unit total winding with a finite family of scalar equations

If the available windings do not generate one, a common divisor gives
residue labels on the lifted complement. The oriented seam formula over
the same residue ring rules out these labels.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {ι : Type}

namespace Many

private theorem labels_mod {U : Set (Strip ι)} {d : ℕ}
    (period : ∀ (n : ℤ) (p : Strip ι), p ∈ U → shift n p ∈ U)
    (dvd : ∀ n : ℤ, (∃ p, JoinedIn U p (shift n p)) → (d : ℤ) ∣ n) :
    ∃ k : Strip ι → ZMod d, (∀ p, k (shift 1 p) = k p + 1) ∧
      ∀ p q, JoinedIn U p q → k p = k q := by
  let J (p q : Strip ι) := p = q ∨ JoinedIn U p q
  have sym {p q} (h : J p q) : J q p := h.imp Eq.symm JoinedIn.symm
  have tr {p q r} (h : J p q) (g : J q r) : J p r := by
    rcases h with rfl|h
    · exact g
    rcases g with rfl|g
    · exact Or.inr h
    exact Or.inr (h.trans g)
  have action (n : ℤ) {p q} (h : J p q) : J (shift n p) (shift n q) := by
    rcases h with rfl|h
    · exact Or.inl rfl
    have c : Continuous (shift (ι := ι) n) := (continuous_fst.add continuous_const).prodMk continuous_snd
    exact Or.inr ((h.map c.continuousOn).mono (image_subset_iff.mpr (fun p hp => period n p hp)))
  let S : Winding.Strip (Strip ι) :=
    ⟨shift,shift_zero,shift_add,J,fun _ => Or.inl rfl,sym,tr,action⟩
  have div (n : ℤ) (hn : S.wind n) : (d : ℤ) ∣ n := by
    obtain ⟨ne,p,hp⟩ := hn
    change p = shift n p ∨ JoinedIn U p (shift n p) at hp
    rcases hp with e|h
    · have a := congrArg Prod.fst e
      change p.1 = p.1 + ↑n at a
      exact (ne (by exact_mod_cast (show (n : ℝ) = 0 by linarith))).elim
    exact dvd n ⟨p,h⟩
  obtain ⟨k,jump,join⟩ := S.labels_of_divisor div
  refine ⟨fun p => (k p : ZMod d),?_,?_⟩
  · intro p
    have e := (ZMod.intCast_eq_intCast_iff' _ _ d).mpr (jump p)
    rw [Int.cast_add, Int.cast_one] at e
    exact e
  · intro p q h
    exact (ZMod.intCast_eq_intCast_iff' _ _ d).mpr (join p q (Or.inr h))

variable [Fintype ι]

def color {d : ℕ} (a : ℝ) : ZMod d := if a < 0 then 1 else 0

private lemma color_local {d : ℕ} {X : Type} [TopologicalSpace X] {x : X} {g : X → ℝ}
    (c : Continuous g) (ne : g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, color (d := d) (g y) = color (g x) := by
  rcases ne.lt_or_gt with h|h
  · filter_upwards [(c.tendsto x).eventually_lt_const h] with y hy
    simp only [color,if_pos hy,if_pos h]
  filter_upwards [(c.tendsto x).eventually_const_lt h] with y hy
  simp only [color,if_neg (not_lt.mpr hy.le),if_neg (not_lt.mpr h.le)]

private lemma winding {A B : Set (Sq ι)} (ha : IsClosed A) (hb : IsClosed B)
    (sa : Seam A) (sb : Seam B)
    (h : Option ι → Sq ι → ℝ) (cont : ∀ j, Continuous (h j))
    (seam : ∀ j y, h j (0,y) = h j (1,y))
    (walls : ∀ j (x : Dir ι → Time),
      (x (some j) = 0 → h j (pack x) < 0) ∧ (x (some j) = 1 → 0 < h j (pack x)))
    (free : ∀ p, (∀ j, h j p = 0) → p ∉ A ∪ B) :
    Winding.Total (fun n => ∃ p : Strip ι,
      JoinedIn {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B} p (shift n p)) 1 := by
  let U := {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B}
  let W (n : ℤ) := ∃ p : Strip ι, JoinedIn U p (shift n p)
  have negWind (n : ℤ) : W n → W (-n) := by
    rintro ⟨p,hp⟩
    refine ⟨shift n p,?_⟩
    rw [shift_add,add_neg_cancel,shift_zero]
    exact hp.symm
  by_contra no
  obtain ⟨m,hm,div⟩ := Winding.common_divisor negWind no
  let d := m.toNat
  have hd : (d : ℤ) = m := by unfold d; omega
  letI : Fact (1 < d) := ⟨by omega⟩
  have dvd : ∀ n, W n → (d : ℤ) ∣ n := by rw [hd]; exact div
  have period (n : ℤ) (p : Strip ι) (hp : p ∈ U) : shift n p ∈ U := by
    simpa only [U,shift,mem_setOf_eq,wrap_add] using hp
  obtain ⟨k,jump,join⟩ := labels_mod period dvd
  let g : Dir ι → (Dir ι → Time) → ZMod d
    | none => fun x => k (lift (pack x))
    | some j => fun x => color (h j (pack x))
  have faces (x y : Dir ι → Time) (a : x none = 0) (b : y none = 1)
      (eq : ∀ j, j ≠ none → x j = y j) :
      pack x = (0,(pack x).2) ∧ pack y = (1,(pack x).2) := by
    refine ⟨Prod.ext a rfl,Prod.ext b (Prod.ext (eq _ (by simp)).symm ?_)⟩
    funext j
    exact (eq _ (by simp)).symm
  apply Oriented.seam_cube g none
  · rintro (_|j) ne x
    · contradiction
    exact ⟨fun e => if_pos ((walls j x).1 e),
      fun e => if_neg (not_lt.mpr ((walls j x).2 e).le)⟩
  · intro x y a b eq
    have e : lift (pack y) = shift 1 (lift (pack x)) := by
      obtain ⟨ex,ey⟩ := faces x y a b eq
      conv_lhs => rw [ey]
      conv_rhs => rw [ex]
      simp [lift,shift]
    change k (lift (pack y)) = k (lift (pack x)) + 1
    rw [e,jump]
  · rintro x y a b eq (_|j) ne
    · contradiction
    obtain ⟨ex,ey⟩ := faces x y a b eq
    change color (d := d) (h j (pack y)) = color (h j (pack x))
    exact congrArg (color (d := d)) (((congrArg (h j) ey).trans (seam j _).symm).trans
      (congrArg (h j) ex.symm))
  · intro x
    by_cases zero : ∀ j, h j (pack x) = 0
    · let V := pack ⁻¹' (A ∪ B)ᶜ
      have op : IsOpen V := (ha.union hb).isOpen_compl.preimage pack_cont
      have hx : x ∈ V := free _ zero
      have c : Continuous (lift ∘ pack (ι := ι)) :=
        (continuous_fst.subtype_val.prodMk continuous_snd).comp pack_cont
      refine ⟨none,?_⟩
      filter_upwards [Grid.local_join op hx] with y hy
      exact (join _ _ ((hy.map c.continuousOn).mono (image_subset_iff.mpr (fun p hp => up sa sb _ hp)))).symm
    · obtain ⟨j,hj⟩ := not_forall.mp zero
      exact ⟨some j,color_local (d := d) ((cont j).comp pack_cont) hj⟩

end Many

variable [Fintype ι]

/-- Disjointness on the common zero set forces a finite family of paths
in the lifted complement with signed translation numbers summing to one. -/
theorem many_separator {A B : Set (Sq ι)} (ha : IsClosed A) (hb : IsClosed B)
    (sa : Seam A) (sb : Seam B)
    (low : ∀ x u, (x,0,u) ∈ A) (high : ∀ x u, (x,1,u) ∈ B)
    (f : ι → Sq ι → ℝ) (cf : ∀ i, Continuous (f i))
    (ef : ∀ i y, f i (0,y) = f i (1,y))
    (neg : ∀ i p, p.2.2 i = 0 → f i p < 0)
    (pos : ∀ i p, p.2.2 i = 1 → 0 < f i p)
    (dis : ∀ p ∈ A ∩ B, ¬ ∀ i, f i p = 0) :
    Winding.Total (fun n => ∃ p : Strip ι,
      JoinedIn {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B} p (shift n p)) 1 := by
  let Z := {p | ∀ i, f i p = 0}
  have cz : IsClosed Z := by
    rw [show Z = ⋂ i, {p | f i p = 0} by ext; simp [Z]]
    exact isClosed_iInter fun i => isClosed_eq (cf i) continuous_const
  have sz : Seam Z := fun y => forall_congr' fun i => by rw [ef i y]
  let L := (A ∩ Z) ∪ {p : Sq ι | p.2.1 = 0}
  let R := (B ∩ Z) ∪ {p : Sq ι | p.2.1 = 1}
  have cl : IsClosed L := (ha.inter cz).union (isClosed_eq continuous_snd.fst continuous_const)
  have cr : IsClosed R := (hb.inter cz).union (isClosed_eq continuous_snd.fst continuous_const)
  have sl : Seam L := fun y => or_congr (and_congr (sa y) (sz y)) Iff.rfl
  have sr : Seam R := fun y => or_congr (and_congr (sb y) (sz y)) Iff.rfl
  have sep : Disjoint L R := by
    apply disjoint_left.mpr
    rintro ⟨x,y,u⟩ (⟨a,z⟩|lo) (⟨b,zz⟩|hi)
    · exact dis _ ⟨a,b⟩ z
    · change y = 1 at hi
      subst y
      exact dis _ ⟨a,high x u⟩ z
    · change y = 0 at lo
      subst y
      exact dis _ ⟨low x u,b⟩ zz
    · exact zero_ne_one ((show y = 0 from lo).symm.trans hi)
  obtain ⟨d,cd,ed,dl,dr⟩ := coloring cl cr sl sr sep
  let h : Option ι → Sq ι → ℝ := fun j => Option.elim j d f
  apply Many.winding ha hb sa sb h
  · rintro (_|i)
    · exact cd
    exact cf i
  · rintro (_|i)
    · exact ed
    exact ef i
  · rintro (_|i) x
    · exact ⟨fun e => dl _ (Or.inr e),fun e => dr _ (Or.inr e)⟩
    exact ⟨neg i (pack x),pos i (pack x)⟩
  · intro p all
    have z : p ∈ Z := fun i => all (some i)
    have e : d p = 0 := all none
    rintro (a|b)
    · exact (dl p (Or.inl ⟨a,z⟩)).ne e
    · exact (dr p (Or.inl ⟨b,z⟩)).ne e.symm

end
end Tame.Ray.Box
end

/-! ## WindingTransfer -/
section

/-! An ambient isotopy to the round circle gives a homeomorphism of pairs. -/
namespace Tame
open Set Ray.Box
noncomputable section

def HomeomorphicCircle (S : Set Space) : Prop :=
  ∃ H : Space ≃ₜ Space, H '' S = roundCircle

theorem IsUnknot.homeomorphic {S : Set Space} (h : IsUnknot S) : HomeomorphicCircle S := by
  obtain ⟨G,_,_,_,e⟩ := h
  exact ⟨_,e⟩

end
end Tame
end

/-! ## ManyHits -/
section

/-!
# Simultaneous counted contacts with any finite family of face conditions

The mesh yields signed walks in the entire auxiliary cube. Each walk
has one real longitude and one path in the product of auxiliary intervals.
Its lift and contraction are those used for the two-coordinate theorem.
-/
namespace Tame.Ray.Box
open Set Metric
noncomputable section

/-- The ray perturbation and every scalar equation may depend jointly on
the anchor, the gap, and all of the finite auxiliary coordinates. -/
def HitsAt (K : Knot) (ι : Type) (ρ τ σ : ℝ) : Prop :=
  ∀ R : Base τ × (ι → Time) → ℝ → Space, Continuous R.uncurry →
  (∀ d u, R (topEdge d,u) = R (bottom d,u)) →
  (∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ) →
  ∀ F : ι → Base τ × (ι → Time) → ℝ, (∀ i, Continuous (F i)) →
  (∀ i d u, F i (topEdge d,u) = F i (bottom d,u)) →
  (∀ i p, p.2 i = 0 → F i p < 0) → (∀ i p, p.2 i = 1 → 0 < F i p) →
  ∃ (p : Base τ × (ι → Time)) (a b : Time) (r s : ℝ),
    (∀ i, F i p = 0) ∧ (p.1,a) ∈ red τ ∧ (p.1,b) ∈ blue τ ∧
    r ∈ Icc 0 (lastStation K) ∧ s ∈ Icc 0 (lastStation K) ∧
    R p r = travel K (p.1,a) ∧ R p s = travel K (p.1,b) ∧
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 r ∧
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) p.1 s

def ManyHits (K : Knot) (ι : Type) [Fintype ι] : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ ∃ τ σ : ℝ, Margins K ρ τ σ ∧ HitsAt K ι ρ τ σ

variable {ι : Type} [Fintype ι]
variable (K : Knot) {τ ρ σ : ℝ} {f : Base τ → ℝ}
variable {R : Base τ × (ι → Time) → ℝ → Space}

/-- Failure at the common zero produces a finite signed family. -/
theorem many_escapes_of_no_overlap (m : Margins K ρ τ σ) (hs : ρ < 1/10)
    (hf : IsCutoff (range K.curve) (secant K) ρ f)
    (ef : ∀ d, f (topEdge d) = f (bottom d))
    (cR : Continuous R.uncurry) (eR : ∀ d u, R (topEdge d,u) = R (bottom d,u))
    (hclose : ∀ p, ∀ t ∈ Icc 0 (lastStation K), dist (R p t) (secant K p.1 t) ≤ σ)
    (F : ι → Base τ × (ι → Time) → ℝ) (cF : ∀ i, Continuous (F i))
    (eF : ∀ i d u, F i (topEdge d,u) = F i (bottom d,u))
    (neg : ∀ i p, p.2 i = 0 → F i p < 0) (pos : ∀ i p, p.2 i = 1 → 0 < F i p)
    (dis : ¬ ∃ p, p ∈ marks K (red τ) R f ∩ marks K (blue τ) R f ∧ ∀ i, F i p = 0) :
    Winding.Total (RayEscape K ρ) 1 := by
  have width : 0 ≤ 1-2*τ := by linarith [m.tau_small]
  let height (y : Time) : Icc τ (1-τ) := ⟨τ+(1-2*τ)*y.val,
    le_add_of_nonneg_right (mul_nonneg width y.property.1),
    by linarith [mul_le_of_le_one_right width y.property.2]⟩
  have ch : Continuous height :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let base (p : Sq ι) : Base τ × (ι → Time) := ((p.1,height p.2.1),p.2.2)
  have cb : Continuous base :=
    (continuous_fst.prodMk (ch.comp continuous_snd.fst)).prodMk continuous_snd.snd
  let A := base ⁻¹' marks K (blue τ) R f ∪ {p : Sq ι | p.2.1 = 0}
  let B := base ⁻¹' marks K (red τ) R f ∪ {p : Sq ι | p.2.1 = 1}
  have ha : IsClosed A := ((marks_closed K blue_closed hf cR).preimage cb).union
    (isClosed_eq continuous_snd.fst continuous_const)
  have hb : IsClosed B := ((marks_closed K red_closed hf cR).preimage cb).union
    (isClosed_eq continuous_snd.fst continuous_const)
  have per (u : ι → Time) (d) : slice R u (topEdge d) = slice R u (bottom d) := eR d u
  have sa : Seam A := fun y => or_congr
    (marked_periodic K ef (per y.2) (C := blue τ) (height y.1) (fun _ => Iff.rfl)) Iff.rfl
  have sb : Seam B := fun y => or_congr
    (marked_periodic K ef (per y.2) (C := red τ) (height y.1) (fun _ => Iff.rfl)) Iff.rfl
  have hd : ∀ p ∈ A ∩ B, ¬ ∀ i, F i (base p) = 0 := by
    rintro p ⟨blueHit|lo,redHit|hi⟩ zeros
    · exact dis ⟨base p,⟨redHit,blueHit⟩,zeros⟩
    · change p.2.1 = 1 at hi
      obtain ⟨_,_,a,ha,_⟩ := (marked_iff K (C := blue τ) (R := slice R p.2.2)
        (f := f) (z := (base p).1)).mp blueHit
      have htop : (base p).1.2.val = 1 - τ := by simp [base,height,hi]; ring
      change (base p).1.2.val + 2*τ ≤ a.val ∧ a.val + 2*τ ≤ 1 at ha
      linarith [m.tau_pos]
    · change p.2.1 = 0 at lo
      obtain ⟨_,_,a,ha,_⟩ := (marked_iff K (C := red τ) (R := slice R p.2.2)
        (f := f) (z := (base p).1)).mp redHit
      have hbot : (base p).1.2.val = τ := by simp [base,height,lo]
      change 2*τ ≤ a.val ∧ a.val + 2*τ ≤ (base p).1.2.val at ha
      linarith [m.tau_pos]
    · exact zero_ne_one ((show p.2.1 = 0 from lo).symm.trans hi)
  obtain ⟨ns,paths,one⟩ := many_separator ha hb sa sb (fun _ _ => Or.inr rfl)
    (fun _ _ => Or.inr rfl) (fun i p => F i (base p)) (fun i => (cF i).comp cb)
    (fun i y => (eF i (height y.1) y.2).symm) (fun i p => neg i (base p))
    (fun i p => pos i (base p)) hd
  refine ⟨ns,?_,one⟩
  intro n hn
  obtain ⟨p,γ,hγ⟩ := paths n hn
  let a (t : Time) := (γ t).1
  let d (t : Time) := height (γ t).2.1
  let v (t : Time) := (γ t).2.2
  have ea : a 1 = a 0 + n := by unfold a; erw [γ.target,γ.source]; rfl
  have ed : d 1 = d 0 := by unfold d; erw [γ.target,γ.source]; rfl
  have ev : v 1 = v 0 := by unfold v; erw [γ.target,γ.source]; rfl
  apply rayEscape_of_path K m hs hf ef cR eR hclose γ.continuous.fst
    (ch.comp γ.continuous.snd.fst) γ.continuous.snd.snd ea ed ev
  intro x hit
  exact hγ x (hit.elim (fun r => Or.inr (Or.inl r)) (fun b => Or.inl (Or.inl b)))

end
end Tame.Ray.Box
end

/-! ## PathRays -/
section

/-! A third scalar is imposed on the path parameter. The rays
are chosen independently before imposing any of the three constraints. -/
namespace Tame.Ray.Box
open Set
noncomputable section

abbrev PathCube (τ : ℝ) := Base τ × (Option Bool → Time)
def dropTime {τ : ℝ} (z : PathCube τ) : FrameBase τ :=
  (z.1,fun i => z.2 (some i))
def pathTime {τ : ℝ} (z : PathCube τ) : Time := z.2 none

end
end Tame.Ray.Box
end

/-! ## TestContinuum -/
section

/-! A compact connected family in the physical four-point frame space.
Project before taking components so a discontinuous choice of one of
several possible hits cannot split up a base. -/
namespace Tame.Ray.Split
open Set Box
noncomputable section

abbrev StageFrame := Time × (Fin 4 → Space)
def projectTest (K : Knot) {τ : ℝ} (w : ℝ) (y : Time × TestPoint τ) : StageFrame :=
  (y.1,vertices K w y.2.1)

end
end Tame.Ray.Split
end

/-! ## WideReach -/
section

/-! The same choice of width gives opposite face signs for the path argument
and bounds all physical gaps for solutions at any other width. -/
namespace Tame.Ray.Box
open Set
noncomputable section

/-- Any admissible weighted increase in the level interval forces the
physical gap into the box of width parameter w. -/
def Captures (K : Knot) (τ lo hi w : ℝ) : Prop :=
  ∀ {v : ℝ} (hv : 0 < v) (hv' : v < 1/2) (x : FrameBase τ) (i : Bool) (c : ℝ),
    c ∈ Icc (3/4 : ℝ) (5/4) → growth K hv hv' x i * c ∈ Icc lo hi → gap v x i ∈ Icc w (1-w)

end
end Tame.Ray.Box

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section

end
end Tame.Ray.Split
end

/-! ## RearDefs -/
section

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

def GoodRear (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : Prop :=
  (∀ j, vertices K w x j ∈ through K (wz K hw hs x)) → through K (wz K hw hs x) ∉ rationalLines K

def RearCuttable (hw : 0 < w) (hs : w < 1/2) (S : Set (FrameBase τ)) : Prop :=
  ∃ F : ℕ → Set (FrameBase τ),
    (∀ i, IsCompact (F i) ∧ IsTotallyDisconnected (F i) ∧ ∀ x ∈ F i, GoodRear K hw hs x) ∧
    ∀ T ⊆ S, (∀ i x, x ∈ T → x ∉ F i) → IsTotallyDisconnected T

end
end Tame.Ray.Box
end

/-! ## FullCover -/
section

/-! The kernel and grid argument on the actual six lifted times.
We keep the two hits when finding the compact family and project to the
four base coordinates only when choosing the two multipliers. -/
namespace Tame.Ray.Box
open Set Topology Split
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

theorem rear_grid {A : Set (FrameBase τ)}
    (comp : ∀ x ∈ A, CompletedForward K hw hs x)
    (act : ∀ x ∈ A, ∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x)))
    (hc : IsCompact A) (i : FramePair) (e : interior (pairClock w i '' A) = ∅) :
    RearCuttable K hw hs A := by
  letI : Countable (rationalLines K) := (countable_range _).to_subtype
  let D (l : rationalLines K) := K.activeTimes l.val
  have cl (l : rationalLines K) : IsClosed l.val := by
    obtain ⟨L,q,rfl⟩ := l
    exact axisLine_closed _ _
  obtain ⟨F,hF,thin⟩ := slicing_avoiding A _ _ hc (clock_continuous w i.val.1)
    (clock_continuous w i.val.2) e (light_fiber comp act i) D
    (fun _ => isClosed_frontier) (fun l => K.activeTimes_interior (cl l))
  refine ⟨F,fun n => ⟨(hF n).1,(hF n).2.1,?_⟩,thin⟩
  intro x hx _ bad
  let l : rationalLines K := ⟨_,bad⟩
  have mem (j) : clock w x j ∈ D l := by
    change clock w x j ∈ K.activeTimes (through K (wz K hw hs x))
    rw [← K.curve_mem_activeImage_iff,clock_vertices]
    exact act x ((hF n).2.2.1 hx) j
  rcases (hF n).2.2.2 x hx with h|h
  · exact h l (mem _)
  exact h l (mem _)

theorem full_cover {S : Set (FullBase τ)} (hc : IsCompact S)
    (comp : ∀ z ∈ S, ForwardTuple K hw hs z)
    (act : ∀ z ∈ S, ∀ j, vertices K w z.1 j ∈ K.activeImage (through K (wz K hw hs z.1)))
    (flat : ∀ z ∈ S, ¬ FlatFrame K w z.1)
    (no : ¬ OpenPairs K) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ A ∈ C, IsCompact A ∧ RearCuttable K hw hs A) ∧ Prod.fst '' S ⊆ ⋃₀ C := by
  rcases projection_kernel S (fun i => pairClock w i ∘ Prod.fst) hc
      (fun i => (pairClock_continuous w i).comp continuous_fst) with
    ⟨C,cc,hc',cover⟩|⟨B,sub,_,ne,openPairs⟩
  · refine ⟨(fun A => Prod.fst '' A) '' C,cc.image _,?_,?_⟩
    · rintro _ ⟨A,ha,rfl⟩
      obtain ⟨sub,ca,i,e⟩ := hc' A ha
      have ci := ca.image continuous_fst
      refine ⟨ci,rear_grid ?_ ?_ ci i ?_⟩
      · rintro x ⟨z,hz,rfl⟩
        exact (comp z (sub hz)).forget
      · rintro x ⟨z,hz,rfl⟩
        exact act z (sub hz)
      · rw [← image_comp]
        exact e
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨A,ha,az⟩ := mem_sUnion.mp (cover hz)
      exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ ha,mem_image_of_mem Prod.fst az⟩
  exact (no ⟨τ,w,hw,hs,B,ne,openPairs,fun x h => comp x (sub h),
    fun x h => flat x (sub h)⟩).elim

theorem all_collinear_pieces (K : Knot) (hw : 0 < w) (hs : w < 1/2)
    (no : ¬ OpenPairs K) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ A ∈ C, IsCompact A ∧ RearCuttable K hw hs A) ∧
      ∀ x : FrameBase τ, CompletedForward K hw hs x →
        (∀ j, vertices K w x j ∈ K.activeImage (through K (wz K hw hs x))) →
        ¬ FlatFrame K w x → x ∈ ⋃₀ C := by
  obtain ⟨F,cF,memF⟩ := tuple_pieces (τ := τ) K hw hs
  choose G cG memG using fun j => active_line_pieces (τ := τ) K hw hs j
  let I := ℕ × (Fin 4 → ℕ)
  let S (i : I) := F i.1 ∩ {z : FullBase τ | ∀ j, z.1 ∈ G j (i.2 j)} ∩
    {z | ¬ FlatFrame K w z.1}
  have cs (i) : IsCompact (S i) := by
    have cg : IsClosed {z : FullBase τ | ∀ j, z.1 ∈ G j (i.2 j)} := by
      rw [setOf_forall]
      exact isClosed_iInter fun j => (cG _ _).preimage continuous_fst
    exact ((cF i.1).inter_right cg).inter_right
      ((isOpen_flat K τ w).isClosed_compl.preimage continuous_fst)
  choose C cc good cover using fun i => full_cover (K := K) (hw := hw) (hs := hs) (cs i)
    (fun z h => (memF z).mpr ⟨i.1,h.1.1⟩)
    (fun z h j => (memG j z.1).mpr ⟨_,h.1.2 j⟩) (fun _ h => h.2) no
  refine ⟨⋃ i, C i,countable_iUnion cc,?_,?_⟩
  · intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    exact good i A hi
  rintro x ⟨a,b,ord,width,sep,on,ah⟩ act flat
  obtain ⟨n,hn⟩ := (memF (x,a,b)).mp ⟨ord,width,sep,on,ah⟩
  choose g hg using fun j => (memG j x).mp (act j)
  obtain ⟨A,ha,xa⟩ := mem_sUnion.mp (cover (n,g) ⟨(x,a,b),⟨⟨hn,hg⟩,flat⟩,rfl⟩)
  exact mem_sUnion.mpr ⟨A,mem_iUnion.mpr ⟨_,ha⟩,xa⟩

end
end Tame.Ray.Box
end

/-! ## RearKey -/
section

/-!
We retain both starting q-coordinates modulo one, both increases,
and the line. Away from collinearity we also keep the vertices scaled by
its total distance to the rear line. Thus all frame data are recovered
on a half-turn unless the whole frame lies on a rationally listed line.
-/
namespace Tame.Ray.Box.Rear
open Set Topology Metric
noncomputable section
variable (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2)

abbrev Data := (Space → ℝ) × (ℝ × (Fin 4 → Space)) × (Space × ℝ) × (Space × ℝ)

def freeMark (z : FrameBase τ × LineParam) : ℝ :=
  ∑ j, lineCode (through K z.2) (vertices K 0 z.1 j)

def freePair (z : FrameBase τ × LineParam) (i : Bool) :=
  (K.curve (lineCoordinate K.curve (through K z.2) (start z.1 i)),
    increase K z.2 (start z.1 i) (z.1.2 i).val)

def freeKey (z : FrameBase τ × LineParam) : Data :=
  (lineCode (through K z.2),
    (freeMark K z, freeMark K z •
      vertices K 0 z.1),
    freePair K z false, freePair K z true)

theorem freeKey_cont : Continuous (freeKey K (τ := τ)) := by
  have ca : Continuous (fun z : FrameBase τ × LineParam => K.curve z.2.1.val) :=
    K.continuous.comp continuous_snd.fst.subtype_val
  have cv : Continuous (fun z : FrameBase τ × LineParam => z.2.2.val) :=
    continuous_snd.snd.subtype_val
  have nz (z : FrameBase τ × LineParam) : z.2.2.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  have cl := lineCode_continuous ca cv nz
  have cm : Continuous (freeMark K (τ := τ)) := by
    unfold freeMark
    apply continuous_finsetSum
    intro j _
    exact lineCode_eval_continuous ca cv nz
      ((continuous_apply j).comp ((vertices_continuous K 0).comp continuous_fst))
  have cp (i : Bool) : Continuous (fun z : FrameBase τ × LineParam => freePair K z i) := by
    have st : Continuous (fun z : FrameBase τ × LineParam => start z.1 i) :=
      (start_continuous i).comp continuous_fst
    have g : Continuous (fun z : FrameBase τ × LineParam => (z.1.2 i).val) :=
      ((continuous_apply i).comp continuous_fst.snd).subtype_val
    have q := (line_normalization K)
    have a := q.comp (continuous_snd.prodMk st)
    exact (K.continuous.comp a).prodMk ((q.comp (continuous_snd.prodMk (st.add g))).sub a)
  exact cl.prodMk ((cm.prodMk (cm.smul ((vertices_continuous K 0).comp continuous_fst))).prodMk
    ((cp false).prodMk (cp true)))

theorem freeMark_zero (z : FrameBase τ × LineParam) :
    freeMark K z = 0 ↔ ∀ j, vertices K 0 z.1 j ∈ through K z.2 := by
  have hn (j) : 0 ≤ lineCode (through K z.2) (vertices K 0 z.1 j) := Metric.infDist_nonneg
  unfold freeMark
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)]
  simp only [Finset.mem_univ,true_implies,lineCode,
    (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _),through]

def physicalFrame (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : FrameBase τ :=
  (x.1,fun i => ⟨gap w x i, hw.le.trans (gap_mem hs x i).1,
    (gap_mem hs x i).2.trans (sub_le_self _ hw.le)⟩)

theorem physical_vertices (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :
    vertices K 0 (physicalFrame hw hs x) = vertices K w x := by
  simp [vertices,gap,physicalFrame]

def key (x : FrameBase τ) : Data :=
  freeKey K (physicalFrame hw hs x,wz K hw hs x)

def mark (x : FrameBase τ) := (key K hw hs x).2.1.1

theorem key_cont : Continuous (key K hw hs (τ := τ)) := by
  let g := fun q : FrameBase τ × Time =>
    freeKey K (physicalFrame hw hs q.1,q.2,unitChord K hw hs q.1)
  apply continuous_wrap (g := g) (start_continuous true)
  · have cf : Continuous (physicalFrame hw hs (τ := τ)) := continuous_fst.prodMk
      (continuous_pi fun i => (gap_continuous w i).subtype_mk _)
    exact (freeKey_cont K).comp ((cf.comp continuous_fst).prodMk
      (continuous_snd.prodMk ((unitChord_continuous K hw hs).comp continuous_fst)))
  intro x
  have e : K.curve 0 = K.curve 1 := by simpa using (K.periodic 0).symm
  simp [g,freeKey,freeMark,freePair,increase,through,e]

theorem mark_cont : Continuous (mark K hw hs (τ := τ)) :=
  (key_cont K hw hs).snd.fst.fst

theorem mark_zero (x : FrameBase τ) :
    mark K hw hs x = 0 ↔ ∀ j, vertices K w x j ∈ through K (wz K hw hs x) := by
  rw [← physical_vertices K hw hs x]
  exact freeMark_zero K _

theorem key_seam (d : Icc τ (1-τ)) (u : Bool → Time) :
    key K hw hs (topEdge d,u) = key K hw hs (bottom d,u) := by
  have cp (i) : freePair K (physicalFrame hw hs (topEdge d,u),wz K hw hs (topEdge d,u)) i =
      freePair K (physicalFrame hw hs (bottom d,u),wz K hw hs (bottom d,u)) i := by
    apply Prod.ext
    · change K.curve (lineCoordinate K.curve (through K (wz K hw hs (topEdge d,u))) (start (topEdge d,u) i)) = _
      rw [wz_seam,start_seam,line_add_one,K.periodic]
      rfl
    exact growth_seam K hw hs d u i
  simp only [key,freeKey,cp]
  simp only [freeMark,physical_vertices,vertices_seam,wz_seam]

def half (τ : ℝ) (i : Bool) : Set (FrameBase τ) :=
  if i then {x | x.1.1.val ≤ 1/2} else {x | 1/2 ≤ x.1.1.val}

theorem closedHalf (τ : ℝ) (i : Bool) : IsClosed (half τ i) := by
  cases i
  · exact isClosed_le continuous_const continuous_fst.fst.subtype_val
  · exact isClosed_le continuous_fst.fst.subtype_val continuous_const

/-- Restrict a thin set of frames to half a turn before passing to
coordinates which recover each frame there. -/
theorem thin_half_image {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {A : Set (FrameBase τ)} {f : FrameBase τ → Y} (b : Bool)
    (c : IsCompact A) (t : IsTotallyDisconnected A)
    (cf : Continuous f) (inj : InjOn f (A ∩ half τ b)) :
    IsCompact (f '' (A ∩ half τ b)) ∧ IsTotallyDisconnected (f '' (A ∩ half τ b)) := by
  let E := A ∩ half τ b
  have ce : IsCompact E := c.inter_right (closedHalf τ b)
  letI : CompactSpace E := isCompact_iff_compactSpace.mp ce
  have cE : Continuous (E.domRestrict f) := cf.comp continuous_subtype_val
  have emb := cE.isClosedEmbedding (fun x y e => Subtype.ext (inj x.property y.property e))
  refine ⟨ce.image cf,?_⟩
  rw [← range_domRestrict,emb.isEmbedding.isTotallyDisconnected_range,
    totallyDisconnectedSpace_subtype_iff]
  exact fun _ sub => t _ (sub.trans inter_subset_left)

theorem strictQ (l : LineParam) (good : through K l ∉ rationalLines K) :
    StrictMono (lineCoordinate K.curve (through K l)) := by
  obtain ⟨_,_,mono,eq⟩ := lineCoordinate_properties K.continuous
    (axisLine_closed (K.curve l.1) l.2) (axisLine_nonempty _ _) (off_axis K _ _ (unit_dir l))
  intro a b ab
  exact (mono ab.le).lt_of_ne (fun e => good (rational_of_arc K l ab ((eq a b ab).mp e)))

theorem within (f : ℝ → ℝ) (hf : StrictMono f) (shift : ∀ t, f (t+1) = f t + 1)
    {a b : ℝ} (ab : a < b+1) (ba : b < a+1) (e : K.curve (f a) = K.curve (f b)) : a = b := by
  exact hf.injective (knot_eq_of_close K e ((shift b) ▸ hf ab) ((shift a) ▸ hf ba))

theorem half_cover (x : FrameBase τ) : ∃ b, x ∈ half τ b :=
  (le_total x.1.1.val (1/2)).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)

private theorem frame_eq (ht : 0 < τ) {i : Bool} {x y : FrameBase τ}
    (hx : x ∈ half τ i) (hy : y ∈ half τ i)
    (f : ℝ → ℝ) (hf : StrictMono f) (shift : ∀ t, f (t+1) = f t + 1)
    (same : ∀ b, K.curve (f (start x b)) = K.curve (f (start y b)) ∧
      (start x b = start y b →
        K.curve (f (start x b + gap w x b)) = K.curve (f (start y b + gap w y b))))
    (hw : 0 < w) (hs : w < 1/2) : x = y := by
  have near : x.1.1.val < y.1.1.val + 1 ∧ y.1.1.val < x.1.1.val + 1 := by
    cases i <;> simp only [half, Bool.false_eq_true,if_false,if_true,mem_setOf_eq] at hx hy <;>
      constructor <;> linarith [x.1.1.property.1,x.1.1.property.2,y.1.1.property.1,y.1.1.property.2]
  have u : x.1.1.val = y.1.1.val := within K f hf shift near.1 near.2 (same false).1
  have v : x.1.1.val + x.1.2.val = y.1.1.val + y.1.2.val :=
    within K f hf shift (by linarith [x.1.2.property.2,y.1.2.property.1])
      (by linarith [y.1.2.property.2,x.1.2.property.1]) (same true).1
  refine Prod.ext (Prod.ext (Subtype.ext u) (Subtype.ext (by linarith))) ?_
  funext j
  have base : start x j = start y j := by cases j; exact u; exact v
  have tip := (same j).2 base
  rw [base] at tip
  have eq := within K f hf shift (by linarith [(gap_mem hs x j).2,(gap_mem hs y j).1])
    (by linarith [(gap_mem hs y j).2,(gap_mem hs x j).1]) tip
  have g : gap w x j = gap w y j := add_left_cancel eq
  exact Subtype.ext (mul_left_cancel₀ (show 1-2*w ≠ 0 by linarith) (add_left_cancel g))

theorem vertices_inj_half (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2) (b : Bool) :
    InjOn (vertices K w) (half τ b) := by
  intro x hx y hy eq
  refine frame_eq K ht hx hy id strictMono_id (fun _ => rfl) ?_ hw hs
  intro j
  cases j
  · exact ⟨congrFun eq 0,fun _ => congrFun eq 1⟩
  exact ⟨congrFun eq 2,fun _ => congrFun eq 3⟩

theorem recover (ht : 0 < τ) (i : Bool) {x y : FrameBase τ} (hx : x ∈ half τ i)
    (hy : y ∈ half τ i) (good : GoodRear K hw hs x)
    (eq : key K hw hs x = key K hw hs y) : x = y := by
  obtain ⟨line,eq'⟩ := Prod.mk.inj eq
  obtain ⟨me,pe⟩ := Prod.mk.inj eq'
  obtain ⟨m,raw⟩ := Prod.mk.inj me
  by_cases zero : mark K hw hs x = 0
  · have same := lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
      (axisLine_closed _ _) (axisLine_nonempty _ _) line
    let f := lineCoordinate K.curve (through K (wz K hw hs x))
    have mono : StrictMono f := strictQ K _ (good ((mark_zero K hw hs x).mp zero))
    have fe (b : Bool) : K.curve (f (start x b)) = K.curve (f (start y b)) ∧
        f (start x b + gap w x b) - f (start x b) =
        f (start y b + gap w y b) - f (start y b) := by
      have p : freePair K (physicalFrame hw hs x,wz K hw hs x) b =
          freePair K (physicalFrame hw hs y,wz K hw hs y) b := by
        cases b
        · exact (Prod.mk.inj pe).1
        · exact (Prod.mk.inj pe).2
      simp only [freePair,increase] at p
      rw [← show through K (wz K hw hs x) = through K (wz K hw hs y) from same] at p
      exact Prod.mk.inj p
    refine frame_eq K ht hx hy f mono (line_add_one K _) ?_ hw hs
    intro i
    have h := (fe i).2
    refine ⟨(fe i).1,?_⟩
    intro st
    rw [st] at h ⊢
    exact congrArg K.curve (sub_left_inj.mp h)
  simp only [← m,physical_vertices] at raw
  exact vertices_inj_half K ht hw hs i hx hy (smul_right_injective _ zero raw)

end
end Tame.Ray.Box.Rear
end

/-! ## AuxAmbientSlices -/
section

/-!
# The one- and two-active-frame slices after choosing the weights

Adjoin singleton contacts at rational times to the list.  After excluding
three active clocks for this larger list, every frame with two active clocks
has both remaining clocks irrational.  With only one active clock, cutting
at rational times of the other three therefore suffices.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

def withGrid (L : Set (Set Space)) : Set (Set Space) :=
  L ∪ range (fun r : ℚ => {K.curve r})

theorem withGrid_countable {L : Set (Set Space)} (c : L.Countable) :
    (withGrid K L).Countable := c.union (countable_range _)

theorem withGrid_closed {L : Set (Set Space)} (c : ∀ P ∈ L, IsClosed P) :
    ∀ P ∈ withGrid K L, IsClosed P := by
  rintro P (h|⟨r,rfl⟩)
  · exact c P h
  · exact isClosed_singleton

theorem point_active (t : ℝ) : K.curve t ∈ K.activeImage {K.curve t} := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq isClosed_singleton]
  refine ⟨rfl,?_⟩
  intro h
  obtain ⟨s,ts,st,e⟩ := (eventually_mem_nhdsWithin.and
    ((gt_mem_nhds (lt_add_one t) |>.and (mem_interior_iff_mem_nhds.mp h)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t)))).exists
  exact knot_distinct K ts st (show K.curve s = K.curve t from e).symm

/-- No three distinct clocks are active for any three members of this list. -/
def SparseClocks (w : ℝ) (L : Set (Set Space)) (T : Set (FrameBase τ)) : Prop :=
  ∀ x ∈ T, ∀ j : Fin 4, ¬ ∀ k, k ≠ j →
    ∃ P ∈ withGrid K L, vertices K w x k ∈ K.activeImage P

theorem SparseClocks.third {L : Set (Set Space)} {T : Set (FrameBase τ)}
    (h : SparseClocks K w L T) {x} (hx : x ∈ T)
    {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {P Q R} (p : P ∈ withGrid K L) (q : Q ∈ withGrid K L) (r : R ∈ withGrid K L)
    (hi : vertices K w x i ∈ K.activeImage P) (hj : vertices K w x j ∈ K.activeImage Q)
    (hk : vertices K w x k ∈ K.activeImage R) : False := by
  have all : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ d : Fin 4, ∀ u, u ≠ d → u = a ∨ u = b ∨ u = c := by decide
  obtain ⟨d,hd⟩ := all i j k ij ik jk
  apply h x hx d
  intro u hu
  rcases hd u hu with rfl|rfl|rfl
  · exact ⟨P,p,hi⟩
  · exact ⟨Q,q,hj⟩
  · exact ⟨R,r,hk⟩

theorem rational_active {x : FrameBase τ} {i} {r : ℚ} (e : clock w x i = (r : ℝ)) :
    vertices K w x i ∈ K.activeImage {K.curve r} := by
  rw [← clock_vertices,e]
  exact point_active K _

theorem sparse_two {L : Set (Set Space)} {T : Set (FrameBase τ)}
    (hs : w < 1/2) (h : SparseClocks K w L T)
    (c : ∀ P ∈ L, IsClosed P) {i j : Fin 4} (ij : i ≠ j)
    {P Q} (p : P ∈ withGrid K L) (q : Q ∈ withGrid K L) :
    IsTotallyDisconnected {x ∈ T | vertices K w x i ∈ K.activeImage P ∧
      vertices K w x j ∈ K.activeImage Q} := by
  apply disconnected_clocks hs
  intro k
  by_cases ki : k = i
  · subst k
    exact fixed_clock K (withGrid_closed K c P p) i fun _ hz => hz.2.1
  by_cases kj : k = j
  · subst k
    exact fixed_clock K (withGrid_closed K c Q q) j fun _ hz => hz.2.2
  apply irrational_clock
  rintro x ⟨hx,hi,hj⟩ r e
  exact h.third K hx ij (Ne.symm ki) (Ne.symm kj) p q (Or.inr ⟨r,rfl⟩) hi hj (rational_active K e)

end
end Tame.Ray.Box
end

/-! ## RearPlanePieces -/
section

/-!
# Restricting the active-frame exclusions to noncollinear frames

Exhaust the complement of the zero set of the rear mark. On each
closed piece with three specified contacts, cut just the remaining
clock at rational values. Every cut and every set avoiding the cuts
then has totally disconnected projections to all four clocks.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

theorem rear_sparse_pieces (hw : 0 < w) (hs : w < 1/2)
    (L : Set (Set Space)) (count : L.Countable) (closed : ∀ P ∈ L, IsClosed P) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ S ∈ C, IsCompact S ∧ RearCuttable K hw hs S) ∧
      ∀ x : FrameBase τ, (¬ ∀ j, vertices K w x j ∈ through K (wz K hw hs x)) →
        (∀ S ∈ C, x ∉ S) → ∀ j : Fin 4, ¬ ∀ k, k ≠ j →
          ∃ P ∈ withGrid K L, vertices K w x k ∈ K.activeImage P := by
  have cl := isClosed_eq (Rear.mark_cont (τ := τ) K hw hs) (continuous_const (y := (0:ℝ)))
  obtain ⟨B,cB,inc,cover,_⟩ := cl.isOpen_compl.exists_iUnion_isClosed
  let M := withGrid K L
  let _ : Countable M := (withGrid_countable K count).to_subtype
  let D (p : ℕ × Fin 4 × (Fin 4 → M)) :=
    B p.1 ∩ {x | ∀ k, k ≠ p.2.1 → vertices K w x k ∈ K.activeImage (p.2.2 k).val}
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨⟨n,j,P⟩,rfl⟩
    let S := D (n,j,P)
    have cs : IsCompact S := by
      apply (cB n).isCompact.inter_right
      rw [ofPred_forall]
      refine isClosed_iInter fun k => ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => (K.activeImage_compact _).isClosed.preimage
        ((continuous_apply k).comp (vertices_continuous K w))
    have thin {T : Set (FrameBase τ)} (sub : T ⊆ S)
        (h : IsTotallyDisconnected ((fun z => clock w z j) '' T)) : IsTotallyDisconnected T := by
      apply disconnected_clocks hs
      intro k
      by_cases e : k = j
      · exact e.symm ▸ h
      exact fixed_clock K (withGrid_closed K closed _ (P k).property) k
        fun _ hx => (sub hx).2 k e
    obtain ⟨q,sur⟩ := exists_surjective_nat ℚ
    refine ⟨cs,fun m => {x ∈ S | clock w x j = (q m : ℝ)},fun m =>
      ⟨cs.inter_right (isClosed_eq (clock_continuous w j) continuous_const),
        thin (fun _ h => h.1) ?_,?_⟩,?_⟩
    · exact fixed_clock K (isClosed_singleton (x := K.curve (q m))) j
        fun _ hx => rational_active K hx.2
    · exact fun x hx on => (inc n hx.1.1 ((Rear.mark_zero K hw hs x).mpr on)).elim
    intro T sub avoid
    apply thin sub
    apply irrational_clock
    rintro x hx r e
    obtain ⟨m,rfl⟩ := sur r
    exact avoid m x hx ⟨sub hx,e⟩
  intro x off avoid j hit
  have mem : x ∈ ⋃ n, B n := by
    rw [cover]
    exact fun e => off ((Rear.mark_zero K hw hs x).mp e)
  obtain ⟨n,hn⟩ := mem_iUnion.mp mem
  let _ : Nonempty M := ⟨⟨_,Or.inr ⟨0,rfl⟩⟩⟩
  have choices (k : Fin 4) (ne : k ≠ j) : ∃ P : M, vertices K w x k ∈ K.activeImage P.val := by
    obtain ⟨P,hP,m⟩ := hit k ne
    exact ⟨⟨P,hP⟩,m⟩
  choose! P hP using choices
  exact avoid _ (mem_range_self (n,j,P)) ⟨hn,hP⟩

end
end Tame.Ray.Box
end

/-! ## FrameAlternatives -/
section

/-! A level test selects a real frame on the knot. Rank one forces
all four parameters into planar neighborhoods, with no straight arc on
the line. At rank two, at least two parameters have planar neighborhoods. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

def CollinearFrame (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :=
  ∀ j, vertices K w x j ∈ through K (wz K hw hs x)

def Selected (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : Prop :=
  GoodRear K hw hs x ∧ (CompletedForward K hw hs x → FlatFrame K w x) ∧
    (¬ CollinearFrame K hw hs x → ∀ j : Fin 4, ¬ ∀ k, k ≠ j →
      ∃ P ∈ withGrid K (Support.planes K), vertices K w x k ∈ K.activeImage P)

theorem selection_pieces (K : Knot) (hw : 0 < w) (hs : w < 1/2)
    (no : ¬ OpenPairs K) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ A ∈ C, IsCompact A ∧ RearCuttable K hw hs A) ∧
      ∀ x : FrameBase τ, GoodRear K hw hs x →
        (∀ i ∈ C, x ∉ i) → Selected K hw hs x := by
  obtain ⟨C,cc,hc,cov⟩ := all_collinear_pieces (τ := τ) K hw hs no
  obtain ⟨D,cd,hd,thin⟩ := rear_sparse_pieces (τ := τ) K hw hs _
    (Support.countable_planes K) (fun _ => listed_closed)
  refine ⟨C ∪ D,cc.union cd,fun A h => h.elim (hc A) (hd A),?_⟩
  intro x g avoid
  refine ⟨g,?_,fun off => thin x off (fun i hi => avoid i (Or.inr hi))⟩
  · intro comp
    by_contra flat
    have on := comp.on_line
    have free : ∀ a b : ℝ, a < b → ∃ u ∈ Icc a b, K.curve u ∉ through K (wz K hw hs x) := by
      intro a b ab
      by_contra! bad
      exact g on (rational_of_arc K _ ab bad)
    obtain ⟨i,hi,xi⟩ := mem_sUnion.mp (cov x comp
      (fun j => active_of_thin K (axisLine_closed _ _) free (vertices_mem K w x j) (on j)) flat)
    exact avoid i (Or.inl hi) xi

variable {a b : Time} {p u v : ℝ} {X Y : Point}

theorem fitted_plane (fit : Fit K (orderedTimes hw hs x a b) p u v X Y)
    (no : ¬ Minor.HasCertificate K) (cf : ¬ CollinearFrame K hw hs x) :
    ∃ P ∈ Support.planes K, ∀ i, K.curve (orderedTimes hw hs x a b i) ∈ P := by
  apply (fit.alternative.resolve_left no).resolve_left
  intro line
  apply cf
  intro j
  rw [ordered_rearLine K hw hs x a b,common_line fit.order fit.width line,
    ← six_frame K hw hs x a b j]
  exact line _

theorem all_on_frame_line (fit : Fit K (orderedTimes hw hs x a b) p u v X Y)
    (line : CollinearFrame K hw hs x) :
    ∀ i, K.curve (orderedTimes hw hs x a b i) ∈ through K (wz K hw hs x) := by
  let P := K.curve ∘ orderedTimes hw hs x a b
  intro i
  change P i ∈ _
  rw [← frame_image P fit.red fit.blue i]
  exact frameMap_mem _ _ _ _ _ (Submodule.span ℝ {(wz K hw hs x).2.val}) _ _
    (line 0) (line 1) (line 2) (line 3)

end
end Tame.Ray.Box
end

/-! ## RankFrame -/
section

/-!
# The affine map of a noncollinear frame has rank at least two

The four model vertices are sent exactly to the actual four vertices.
Any line containing the affine image would therefore be the line WZ.
Point-to-line distance varies continuously because W and Z are distinct.
-/
namespace Tame.Ray.Box
open Set Topology Lift Model
noncomputable section

def modelLinear : Point →ₗ[ℝ] Space where
  toFun := toSpace
  map_add' := by intro x y; ext i; fin_cases i <;> rfl
  map_smul' := by intro c x; ext i; fin_cases i <;> rfl

def evalFrame (v : Fin 4 → Space) (p : ℝ) : Point →ᵃ[ℝ] Space :=
  (frameMap (v 0) (v 1) (v 2) (v 3) p).comp modelLinear.toAffineMap

theorem evalFrame_apply (v : Fin 4 → Space) (p : ℝ) (q : Point) :
    evalFrame v p q = frameMap (v 0) (v 1) (v 2) (v 3) p (toSpace q) := rfl

theorem continuous_evalFrame (p : ℝ) :
    Continuous (fun z : (Fin 4 → Space) × Point => evalFrame z.1 p z.2) := by
  simp_rw [evalFrame_apply,frameMap_apply]
  fun_prop

theorem vertex_mem_evalFrame (v : Fin 4 → Space) (p : ℝ) (j : Fin 4) :
    v j ∈ range (evalFrame v p) := by
  let Q (k : Fin 6) := vertex p 0 0 k
  have m (k : Fin 6) : evalFrame v p (Q k) = framePoints (v 0) (v 1) (v 2) (v 3) p 0 0 k :=
    frameMap_projection _ _ _ _ _ _ _ _
  fin_cases j
  · exact ⟨_,m 4⟩
  · exact ⟨_,m 1⟩
  · exact ⟨_,m 3⟩
  · exact ⟨_,m 2⟩

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

theorem rank_evalFrame (p : ℝ) (off : ¬ CollinearFrame K hw hs x) :
    ∀ P v, ¬ range (evalFrame (vertices K w x) p) ⊆ axisLine P v := by
  intro P v sub
  have on (i : Fin 4) : vertices K w x i ∈ axisLine P v := sub (vertex_mem_evalFrame _ _ _)
  have nz : vertices K w x 2 ≠ vertices K w x 3 :=
    (sub_ne_zero.mp (chord_ne K hw hs x)).symm
  apply off
  intro i
  rw [wz_line]
  change vertices K w x i ∈ axisLine (vertices K w x 2) (vertices K w x 3 - vertices K w x 2)
  rw [chord_line (on 2) (on 3) nz]
  exact on i

end
end Tame.Ray.Box
end

/-! ## Nominal -/
section

/-! The two unperturbed model points, and the common parametrization of
both ray intervals by unit time. -/
namespace Tame.Ray.Box
open Set Lift Split
noncomputable section

def nominal (c μ : ℝ) (κ : Time) (i : Bool) (v : Fin 4 → Space) (r : ℝ) : Model.Point :=
  if i then Model.D μ κ.val (station c (v 0) (v 1) (v 2) κ.val r)
  else Model.V μ κ.val (station c (v 0) (v 1) (v 2) (1-κ.val) r)

theorem continuous_nominal {c : ℝ} (hc : 0 < c) (μ : ℝ) (κ : Time) (i : Bool) :
    Continuous (fun z : (Fin 4 → Space) × ℝ => nominal c μ κ i z.1 z.2) := by
  have hv (j : Fin 4) : Continuous (fun z : (Fin 4 → Space) × ℝ => z.1 j) :=
    (continuous_apply j).comp continuous_fst
  have st (k : ℝ) : Continuous (fun z : (Fin 4 → Space) × ℝ =>
      station c (z.1 0) (z.1 1) (z.1 2) k z.2) :=
    continuous_const.add (continuous_snd.div
      (continuous_const.max (vector_cont (hv 0) (hv 1) (hv 2) continuous_const).norm)
      (fun _ => (lt_of_lt_of_le hc (le_max_left _ _)).ne'))
  cases i
  · have v : Continuous (Model.V μ κ.val) := by unfold Model.V Model.ξ; fun_prop
    exact v.comp (st (1-κ.val))
  · have d : Continuous (Model.D μ κ.val) := by unfold Model.D Model.ξ; fun_prop
    exact d.comp (st κ.val)

def rescale (K : Knot) (r : ℝ) : Time :=
  ⟨max 0 (min 1 (r / lastStation K)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_rescale (K : Knot) : Continuous (rescale K) :=
  (continuous_const.max (continuous_const.min (continuous_id.div_const _))).subtype_mk _

theorem rescale_spec (K : Knot) {r : ℝ} (hr : r ∈ Icc 0 (lastStation K)) :
    (rescale K r).val * lastStation K = r := by
  have hl : 0 < lastStation K := by
    unfold lastStation
    linarith [Metric.diam_nonneg (s := range K.curve)]
  dsimp only [rescale]
  rw [min_eq_right ((div_le_one hl).mpr hr.2), max_eq_right (div_nonneg hr.1 hl.le),
    div_mul_cancel₀ _ hl.ne']

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {σ c p μ r s : ℝ}
    {κ a b : Time} {E : Errors τ} {x : FrameBase τ}

theorem nominal_red (R : Realized K hw hs σ c p μ κ E x a b r s) :
    evalFrame (vertices K w x) p (nominal c μ κ false (vertices K w x) r + E false x r) =
      K.curve (orderedTimes hw hs x a b 2) := R.fit.red

theorem nominal_blue (R : Realized K hw hs σ c p μ κ E x a b r s) :
    evalFrame (vertices K w x) p (nominal c μ κ true (vertices K w x) s + E true x s) =
      K.curve (orderedTimes hw hs x a b 5) := R.fit.blue

end
end Tame.Ray.Box
end

/-! ## ApproxPath -/
section

/-! Uniform approximation of a path in a space where the allowed set
is dense and each ball can be traversed inside that set. The parameter
is preserved up to the given uniform tolerance. -/
namespace Tame
open Set Metric Topology
noncomputable section

variable {E : Type*} [MetricSpace E]

theorem path_approximation (D : Set E) (dense : Dense D)
    (localJoin : ∀ x r, ∀ a ∈ ball x r ∩ D, ∀ b ∈ ball x r ∩ D,
      JoinedIn (ball x r ∩ D) a b) (f : C(Time,E)) {ε : ℝ} (he : 0 < ε) :
    ∃ g : C(Time,E), dist g f < ε ∧ ∀ t, g t ∈ D := by
  let V (i : Time) := f ⁻¹' ball (f i) (ε/4)
  have op (i) : IsOpen (V i) := isOpen_ball.preimage f.continuous
  have cv : univ ⊆ ⋃ i, V i := by
    intro i _
    exact mem_iUnion.mpr ⟨i,mem_ball_self (show (0:ℝ) < ε / 4 by positivity)⟩
  obtain ⟨t,t0,mono,⟨n,hn⟩,cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval op cv
  choose q near good using fun u : Time =>
    Metric.dense_iff.mp dense (f u) (ε/4) (by positivity)
  have goal (m : ℕ) : ∃ g : Time → E, Continuous g ∧ g (t m) = q (t m) ∧
      ∀ u ≤ t m, dist (g u) (f u) < ε ∧ g u ∈ D := by
    induction m with
    | zero =>
      refine ⟨fun _ => q 0,continuous_const,by rw [t0],?_⟩
      intro u le
      rw [t0] at le
      have eq : u = 0 := le_antisymm le (unitInterval.nonneg u)
      subst u
      exact ⟨(mem_ball.mp (near 0)).trans (show ε / 4 < ε by linarith),good _⟩
    | succ m ih =>
      obtain ⟨g,cg,eg,bg⟩ := ih
      have le := mono (Nat.le_succ m)
      rcases le.eq_or_lt with e|lt
      · rw [← e]
        exact ⟨g,cg,eg,bg⟩
      obtain ⟨i,hi⟩ := cover m
      have close (u : Time) (hu : u ∈ Icc (t m) (t (m+1))) :
          dist (f u) (f i) < ε/4 := hi hu
      have mem (u) (hu : u ∈ Icc (t m) (t (m+1))) :
          q u ∈ ball (f i) (ε/2) ∩ D :=
        ⟨mem_ball.mpr ((dist_triangle _ (f u) _).trans_lt (show dist (q u) (f u) + dist (f u) (f i) < ε / 2 by linarith [mem_ball.mp (near u),close u hu])),good _⟩
      obtain ⟨γ,inside⟩ := localJoin (f i) (ε/2) _ (mem _ ⟨le_rfl,le⟩) _ (mem _ ⟨le,le_rfl⟩)
      let a (u : Time) := (u.val - (t m).val) / ((t (m+1)).val - (t m).val)
      have ca : Continuous a := (continuous_subtype_val.sub continuous_const).div_const _
      have first : a (t m) = 0 := by simp [a]
      have last : a (t (m+1)) = 1 := div_self (sub_ne_zero.mpr (ne_of_gt lt))
      let k (u : Time) := if u ≤ t m then g u else γ.extend (a u)
      have ck : Continuous k := cg.if_le (γ.continuous_extend.comp ca)
        continuous_id continuous_const (by
          intro u e
          change u = t m at e
          subst u
          simp [first,eg])
      refine ⟨k,ck,by simp [k,not_le.mpr lt,last],?_⟩
      intro u up
      unfold k
      split_ifs with h
      · exact bg u h
      have sub : range γ.extend ⊆ ball (f i) (ε/2) ∩ D := by
        rw [Path.extend_range]
        exact range_subset_iff.mpr inside
      obtain ⟨bound,ok⟩ := sub (mem_range_self (a u))
      rw [mem_ball] at bound
      have b := close u ⟨(not_le.mp h).le,up⟩
      rw [dist_comm] at b
      exact ⟨(dist_triangle _ (f i) _).trans_lt (by linarith),ok⟩
  obtain ⟨g,cg,_,bg⟩ := goal n
  rw [hn n le_rfl] at bg
  exact ⟨⟨g,cg⟩,(ContinuousMap.dist_lt_iff he).mpr (fun u => (bg u u.property.2).1),
    fun u => (bg u u.property.2).2⟩

end
end Tame
end

/-! ## SquareCrossing -/
section

/-!
# Crossing a square while avoiding a totally disconnected compact set

The first color marks the points reachable from the lower left in the
complement.  It is locally constant away from the forbidden set.  The
second color uses a continuous height whose middle level misses that set.
The walls on all four sides force a cell where both colors vary.
-/
namespace Tame
open Set Filter Topology
noncomputable section

private theorem two_walls (g : Bool → (Bool → Time) → ZMod 2)
    (wall : ∀ i x, (x i = 0 → g i x = 1) ∧ (x i = 1 → g i x = 0))
    (loc : ∀ x : Bool → Time, ∃ i, ∀ᶠ y in 𝓝 x, g i y = g i x) : False := by
  obtain ⟨N,t,ht,hn,cell⟩ := Grid.mesh g loc
  let f (i : Bool) (p : Grid.Pt Bool) := g i (t ∘ p)
  let l := [false,true]
  have all (i : Bool) : i ∈ l := by cases i <;> simp [l]
  have walls : Oriented.Walls N f l := by
    intro i _ p
    exact ⟨fun h => (wall i _).1 ((congrArg t h).trans ht),
      fun h => (wall i _).2 ((congrArg t h).trans hn)⟩
  apply Oriented.degree_one (show l.Nodup by decide) walls
  rw [← Oriented.total_zero (d := 2) N l.toFinset]
  apply Oriented.total_congr
  intro p
  obtain ⟨i,hi⟩ := cell p
  apply Oriented.vol_zero f _ _ _ (all i)
  intro q h _
  exact hi q fun j => h j (List.mem_toFinset.mpr (all j))

private theorem vertical_side (A : Set (Time × Time)) (a : Time)
    (side : ∀ t, (a,t) ∉ A) (t : Time) : JoinedIn Aᶜ (a,0) (a,t) := by
  let u (s : Time) := Icc.convexComb (0:Time) t s
  have cu : Continuous u := by unfold u Icc.convexComb; fun_prop
  have h : JoinedIn univ (0:Time) t :=
    ⟨⟨⟨u,cu⟩,by simp [u],by simp [u]⟩,fun _ => mem_univ _⟩
  apply (h.map (show Continuous (fun s : Time => (a,s)) from
    continuous_const.prodMk continuous_id).continuousOn).mono
  rintro _ ⟨s,_,rfl⟩
  exact side s

theorem square_crossing (A : Set (Time × Time)) (hc : IsCompact A)
    (hd : IsTotallyDisconnected A)
    (sides : ∀ t : Time, ((0:Time),t) ∉ A ∧ ((1:Time),t) ∉ A) :
    JoinedIn Aᶜ ((0:Time),(0:Time)) ((1:Time),(0:Time)) := by
  classical
  by_contra no
  obtain ⟨f,bound,avoid⟩ := avoid_levels (fun z : Time × Time => z.2.val)
    continuous_snd.subtype_val (L := fun _ : Unit => 1/2) (fun _ => by norm_num)
    (fun _ : Unit => A) (fun _ => hc) (fun _ => hd)
  let v (x : Bool → Time) := (x false,x true)
  have cv : Continuous v := (continuous_apply false).prodMk (continuous_apply true)
  let height (x : Bool → Time) := (x true).val * f (v x)
  have ch : Continuous height :=
    (continuous_apply true).subtype_val.mul (f.continuous.comp cv)
  let reached (x : Bool → Time) := JoinedIn Aᶜ ((0:Time),(0:Time)) (v x)
  let g (i : Bool) (x : Bool → Time) : ZMod 2 :=
    if i then (if height x < 1/2 then 1 else 0) else (if reached x then 1 else 0)
  apply two_walls g
  · intro i x
    cases i
    · have left (e : x false = 0) : reached x := by
        change JoinedIn _ _ (x false,x true)
        rw [e]
        exact vertical_side A 0 (fun t => (sides t).1) _
      have right (e : x false = 1) : ¬ reached x := by
        intro h
        change JoinedIn _ _ (x false,x true) at h
        rw [e] at h
        exact no (h.trans (vertical_side A 1 (fun t => (sides t).2) _).symm)
      exact ⟨fun h => if_pos (left h),fun h => if_neg (right h)⟩
    · constructor
      · intro e
        simp only [g,if_true]
        apply if_pos
        change (x true).val * f (v x) < 1/2
        rw [e]
        norm_num
      intro e
      simp only [g,if_true]
      apply if_neg
      change ¬ (x true).val * f (v x) < 1/2
      rw [e,Set.Icc.coe_one,one_mul]
      linarith [(bound (v x)).1]
  intro x
  by_cases h : v x ∈ A
  · refine ⟨true,?_⟩
    have ne : height x ≠ 1/2 := avoid () (v x) h
    rcases lt_or_gt_of_ne ne with l|l
    · filter_upwards [ch.continuousAt.eventually (eventually_lt_nhds l)] with y hy
      simp only [g,if_true,if_pos hy,if_pos l]
    filter_upwards [ch.continuousAt.eventually (eventually_gt_nhds l)] with y hy
    simp only [g,if_true,if_neg (not_lt.mpr hy.le),if_neg (not_lt.mpr l.le)]
  refine ⟨false,?_⟩
  have op : IsOpen (v ⁻¹' Aᶜ) := hc.isClosed.isOpen_compl.preimage cv
  filter_upwards [Grid.local_join op (show x ∈ v ⁻¹' Aᶜ from h)] with y hy
  have both : JoinedIn Aᶜ (v x) (v y) := (hy.map cv.continuousOn).mono (image_preimage_subset _ _)
  have iff : reached y ↔ reached x :=
    ⟨fun p => p.trans both.symm,fun p => p.trans both⟩
  simp [g,iff]

end
end Tame
end

/-! ## PlaneAvoid -/
section

/-!
# Paths past a compact totally disconnected planar set

An arbitrarily narrow parallelogram over the chord has its two short
sides in the complement of the obstacle. Convexity puts the whole
parallelogram in the domain. Pulling back to its parameter square
preserves total disconnectedness, by injectivity.
-/
namespace Tame
open Set Topology Filter
noncomputable section

private theorem transverse_axis {x y : ℝ × ℝ} (h : x ≠ y) :
    ∃ w : ℝ × ℝ, ∀ a b c d : ℝ,
      a • (y-x) + b • w = c • (y-x) + d • w → a = c ∧ b = d := by
  by_cases hx : x.1 = y.1
  · have hy : y.2 - x.2 ≠ 0 := sub_ne_zero.mpr (fun e => h (Prod.ext hx e.symm))
    refine ⟨(1,0), fun a b c d e => ?_⟩
    rw [Prod.ext_iff] at e
    change a * (y.1-x.1) + b * 1 = c * (y.1-x.1) + d * 1 ∧
      a * (y.2-x.2) + b * 0 = c * (y.2-x.2) + d * 0 at e
    simp only [hx,sub_self,mul_zero,mul_one,zero_add,add_zero] at e
    exact ⟨mul_right_cancel₀ hy e.2,e.1⟩
  · refine ⟨(0,1), fun a b c d e => ?_⟩
    rw [Prod.ext_iff] at e
    change a * (y.1-x.1) + b * 0 = c * (y.1-x.1) + d * 0 ∧
      a * (y.2-x.2) + b * 1 = c * (y.2-x.2) + d * 1 at e
    simp only [mul_zero,mul_one,add_zero] at e
    have eq : a = c := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hx)) e.1
    subst c
    exact ⟨rfl,add_left_cancel e.2⟩

theorem plane_join
    {U A : Set (ℝ × ℝ)} (op : IsOpen U) (cv : Convex ℝ U) (hc : IsCompact A)
    (hd : IsTotallyDisconnected A) {x y : ℝ × ℝ} (hx : x ∈ U \ A) (hy : y ∈ U \ A) :
    JoinedIn (U \ A) x y := by
  by_cases h : x = y
  · subst y
    exact JoinedIn.refl hx
  obtain ⟨w,hw⟩ := transverse_axis h
  have avoid : IsOpen (U \ A) := op.sdiff hc.isClosed
  have near (q : ℝ × ℝ) (hq : q ∈ U \ A) :
      ∀ᶠ r : ℝ in 𝓝 0, q + r • w ∈ U \ A := by
    have c : Continuous (fun r : ℝ => q + r • w) := by fun_prop
    exact c.continuousAt.eventually (avoid.mem_nhds (by simpa using hq))
  obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp ((near x hx).and (near y hy))
  let z (t : Time) := ((r/2)*t.val) • w
  have ends (t : Time) : x + z t ∈ U \ A ∧ y + z t ∈ U \ A := by
    apply good
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) t.property.1)]
    nlinarith [t.property.2]
  let f (p : Time × Time) := x + (p.1.val • (y - x) + z p.2)
  have cf : Continuous f := by unfold f z; fun_prop
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    obtain ⟨ac,bd⟩ := hw a ((r/2)*b.val) c ((r/2)*d.val) (add_left_cancel eq)
    exact Prod.ext (Subtype.ext ac)
      (Subtype.ext (mul_left_cancel₀ (by positivity : r/2 ≠ 0) bd))
  have left (t : Time) : f (0,t) = x + z t := by simp [f]
  have right (t : Time) : f (1,t) = y + z t := by simp [f]; abel
  have inside (p : Time × Time) : f p ∈ U := by
    have eq : f p = (1-p.1.val) • (x + z p.2) + p.1.val • (y + z p.2) := by
      unfold f
      module
    rw [eq]
    exact cv (ends p.2).1.1 (ends p.2).2.1 (sub_nonneg.mpr p.1.property.2) p.1.property.1
      (sub_add_cancel _ _)
  have td : IsTotallyDisconnected (f ⁻¹' A) := by
    intro B sub conn a ha b hb
    apply inj
    exact hd (f '' B) (image_subset_iff.mpr sub) (conn.image f cf.continuousOn)
      (mem_image_of_mem f ha) (mem_image_of_mem f hb)
  have sides (t : Time) : (0,t) ∉ f ⁻¹' A ∧ (1,t) ∉ f ⁻¹' A := by
    rw [mem_preimage,mem_preimage,left,right]
    exact ⟨(ends t).1.2,(ends t).2.2⟩
  have path := (square_crossing _ (hc.isClosed.preimage cf).isCompact td sides).map cf.continuousOn
  rw [left,right,show z 0 = 0 by simp [z],add_zero,add_zero] at path
  apply path.mono
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨inside p,hp⟩

end
end Tame
end

/-! ## AffineAvoid -/
section

/-!
# Avoiding the inverse image of a compact totally disconnected set

If the two endpoints have distinct images, choose a two-dimensional
slice through them on which the affine map is injective. Cutting this
slice with a ball keeps the forbidden part compact. In the same-image
case the entire segment between the endpoints is free.
-/
namespace Tame
open Set Metric Topology
noncomputable section

def sliceMap (x y z : Model.Point) : (ℝ × ℝ) →ᵃ[ℝ] Model.Point :=
  ((LinearMap.fst ℝ ℝ ℝ).smulRight (y-x) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (z-x)).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) x

private theorem slice_image (F : Model.Point →ᵃ[ℝ] Space) (x y z : Model.Point)
    (q : ℝ × ℝ) :
    F (sliceMap x y z q) = q.1 • (F y - F x) + q.2 • (F z - F x) + F x := by
  change F ((q.1 • (y-x) + q.2 • (z-x)) +ᵥ x) = _
  rw [F.map_vadd,vadd_eq_add,map_add,map_smul,map_smul,
    show F.linear (y-x) = F y - F x from F.linearMap_vsub y x,
    show F.linear (z-x) = F z - F x from F.linearMap_vsub z x]

private theorem inj_slice (F : Model.Point →ᵃ[ℝ] Space) {x y z : Model.Point}
    (diff : F x ≠ F y) (off : F z ∉ Ray.axisLine (F x) (F y - F x)) :
    Function.Injective (F ∘ sliceMap x y z) := by
  intro p q h
  simp only [Function.comp_apply,slice_image,add_left_inj] at h
  have e : (p.2-q.2) • (F z - F x) = (q.1-p.1) • (F y - F x) := by
    rw [sub_smul,sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, h, add_comm])
  have snd : p.2 = q.2 := by
    by_contra neg
    apply off
    apply Submodule.mem_span_singleton.mpr
    exact ⟨(p.2-q.2)⁻¹ * (q.1-p.1),by rw [mul_smul,← e,inv_smul_smul₀ (sub_ne_zero.mpr neg)]⟩
  rw [snd] at h
  exact Prod.ext ((smul_left_injective ℝ (sub_ne_zero.mpr diff.symm)) (add_right_cancel h)) snd

theorem affine_join
    {U : Set Model.Point} {A : Set Space} (F : Model.Point →ᵃ[ℝ] Space)
    (rank : ∀ P v, ¬ Set.range F ⊆ Ray.axisLine P v)
    (op : IsOpen U) (cv : Convex ℝ U) (hc : IsCompact A) (hd : IsTotallyDisconnected A)
    {x y : Model.Point} (hx : x ∈ U \ (F ⁻¹' A)) (hy : y ∈ U \ (F ⁻¹' A)) :
    JoinedIn (U \ (F ⁻¹' A)) x y := by
  by_cases eq : F x = F y
  · let V := U ∩ F ⁻¹' {F x}
    have convex : Convex ℝ V := cv.inter (Convex.affine_preimage F (convex_singleton _))
    have mx : x ∈ V := ⟨hx.1,rfl⟩
    have my : y ∈ V := ⟨hy.1,eq.symm⟩
    apply ((convex.isPathConnected ⟨x,mx⟩).joinedIn _ mx _ my).mono
    rintro z ⟨hz,h⟩
    exact ⟨hz,fun ha => hx.2 (show F x ∈ A from (show F z = F x from h) ▸ (show F z ∈ A from ha))⟩
  obtain ⟨_,⟨z,rfl⟩,off⟩ := Set.not_subset.mp (rank (F x) (F y - F x))
  let j := sliceMap x y z
  have cj : Continuous j := j.continuous_of_finiteDimensional
  have cf : Continuous (F ∘ j) := F.continuous_of_finiteDimensional.comp cj
  let V := j ⁻¹' U ∩ ball 0 2
  let B := (F ∘ j) ⁻¹' A ∩ closedBall 0 2
  have ov : IsOpen V := (op.preimage cj).inter isOpen_ball
  have cv' : Convex ℝ V := (cv.affine_preimage j).inter (convex_ball _ _)
  have cb : IsCompact B := (isCompact_closedBall _ _).inter_left (hc.isClosed.preimage cf)
  have db : IsTotallyDisconnected B := by
    apply isTotallyDisconnected_of_image cf.continuousOn (inj_slice F eq off)
    exact fun T sub => hd T (sub.trans (image_subset_iff.mpr (fun _ h => h.1)))
  have ax : j (0,0) = x := by
    change (0:ℝ) • (y-x) + (0:ℝ) • (z-x) + x = x
    simp
  have ay : j (1,0) = y := by
    change (1:ℝ) • (y-x) + (0:ℝ) • (z-x) + x = y
    simp
  have keep {q : ℝ × ℝ} (inside : q ∈ ball 0 2) (free : j q ∈ U \ (F ⁻¹' A)) :
      q ∈ V \ B := ⟨⟨free.1,inside⟩,fun bad => free.2 bad.1⟩
  have left : ((0,0) : ℝ × ℝ) ∈ V \ B :=
    keep (by norm_num [mem_ball,dist_zero_right,Prod.norm_def]) (by rw [ax]; exact hx)
  have right : ((1,0) : ℝ × ℝ) ∈ V \ B :=
    keep (by norm_num [mem_ball,dist_zero_right,Prod.norm_def]) (by rw [ay]; exact hy)
  have lift := (plane_join ov cv' cb db left right).map cj.continuousOn
  rw [ax,ay] at lift
  apply lift.mono
  rintro _ ⟨q,⟨⟨hu,hb⟩,free⟩,rfl⟩
  exact ⟨hu,fun ha => free ⟨ha,ball_subset_closedBall hb⟩⟩

theorem dense_compl_affine {A : Set Space} (F : Model.Point →ᵃ[ℝ] Space)
    (rank : ∀ P v, ¬ Set.range F ⊆ Ray.axisLine P v)
    (_hc : IsCompact A) (hd : IsTotallyDisconnected A) : Dense (F ⁻¹' A)ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro U op ⟨x,hx⟩
  obtain ⟨_,⟨y,rfl⟩,off⟩ := Set.not_subset.mp (rank (F x) 0)
  have diff : F y ≠ F x := fun eq => off (by rw [eq]; simp [Ray.axisLine])
  let g : ℝ → Model.Point := fun t => t • (y-x) + x
  have cg : Continuous g := (continuous_id.smul continuous_const).add continuous_const
  have z : g 0 = x := by simp [g]
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (cg.continuousAt (x := 0) (op.mem_nhds (show g 0 ∈ U by rwa [z])))
  have conn : IsPreconnected ((F ∘ g) '' Ioo a b) := isPreconnected_Ioo.image (F ∘ g)
    (F.continuous_of_finiteDimensional.comp cg).continuousOn
  by_contra bad
  have inc : (F ∘ g) '' Ioo a b ⊆ A := by
    rintro _ ⟨t,ht,rfl⟩
    exact by_contra (fun exc => bad ⟨g t,sub ht,exc⟩)
  obtain ⟨u,hu,hb'⟩ := exists_between hb
  have e : F (g u) = F (g 0) := hd _ inc conn
    (mem_image_of_mem _ (show u ∈ Ioo a b from ⟨ha.trans hu,hb'⟩))
    (mem_image_of_mem _ (show (0:ℝ) ∈ Ioo a b from ⟨ha,hb⟩))
  rw [z] at e
  change F (u • (y-x) +ᵥ x) = F x at e
  rw [F.map_vadd,vadd_eq_add,map_smul,
    show F.linear (y-x) = F y - F x from F.linearMap_vsub _ _,add_eq_right] at e
  exact (smul_ne_zero hu.ne' (sub_ne_zero.mpr diff)) e

end
end Tame
end

/-! ## PathRelation -/
section

namespace Tame.Ray.Box
open Set Topology Metric Model
noncomputable section

abbrev PathSpace := C(Time,Point)
abbrev Frame := Fin 4 → Space

def Clear (p : ℝ) (b : Frame → Time → Point) (A : Set Space) : Set (Frame × PathSpace) :=
  {z | ∀ t : Time, evalFrame z.1 p (b z.1 t + z.2 t) ∉ A}

theorem continuous_evalFrame_at {X : Type*} [TopologicalSpace X]
    (p : ℝ) {v : X → Frame} {q : X → Point} (cv : Continuous v) (cq : Continuous q) :
    Continuous (fun x => evalFrame (v x) p (q x)) :=
  by
    simp_rw [evalFrame_apply,Lift.frameMap_apply]
    fun_prop

set_option maxHeartbeats 700000 in
theorem clear_open (p : ℝ) {b : Frame → Time → Point} (cb : Continuous b.uncurry)
    {A : Set Space} (hc : IsCompact A) : IsOpen (Clear p b A) := by
  let J (z : (Frame × PathSpace) × Time) :=
    evalFrame z.1.1 p (b z.1.1 z.2 + z.1.2 z.2)
  have ev : Continuous (fun z : (Frame × PathSpace) × Time => z.1.2 z.2) :=
    continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)
  have beg : Continuous (fun z : (Frame × PathSpace) × Time => b z.1.1 z.2) :=
    cb.comp (continuous_fst.fst.prodMk continuous_snd)
  have cv : Continuous (fun z : (Frame × PathSpace) × Time => z.1.1) := continuous_fst.fst
  have cq : Continuous (fun z : (Frame × PathSpace) × Time =>
      b z.1.1 z.2 + z.1.2 z.2) := beg.add ev
  have cj : Continuous J := continuous_evalFrame_at p cv cq
  have eq : Clear p b A = (Prod.fst '' (J ⁻¹' A))ᶜ := by
    ext z
    exact ⟨fun h ⟨⟨y,t⟩,hy,e⟩ => by change y = z at e; subst y; exact h t hy,
      fun h t e => h ⟨(z,t),e,rfl⟩⟩
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ (hc.isClosed.preimage cj)).isOpen_compl

theorem clear_dense (p : ℝ) {b : Frame → Time → Point} (cb : Continuous b.uncurry)
    {A : Set Space} (hc : IsCompact A) (hd : IsTotallyDisconnected A)
    (v : Frame) (rank : ∀ P n, ¬ range (evalFrame v p) ⊆ axisLine P n) :
    Dense {g : PathSpace | (v,g) ∈ Clear p b A} := by
  let f : PathSpace := ⟨b v, cb.comp (continuous_const.prodMk continuous_id)⟩
  apply Metric.dense_iff.mpr
  intro g r hr
  obtain ⟨k,near,good⟩ := path_approximation _ (dense_compl_affine _ rank hc hd)
    (fun y s _ ha _ hb => affine_join _ rank isOpen_ball (convex_ball y s) hc hd ha hb)
    (f+g) hr
  refine ⟨k-f,mem_ball.mpr ?_,?_⟩
  · rw [dist_eq_norm,sub_sub,← dist_eq_norm]
    exact near
  intro t
  change evalFrame v p (f t + (k t - f t)) ∉ A
  rw [add_sub_cancel]
  exact good t

variable (K : Knot) {τ w : ℝ}

set_option maxHeartbeats 1200000 in
theorem miss_paths (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (p : ℝ) {b : Frame → Time → Point} (cb : Continuous b.uncurry)
    {ν : ℝ} (hν : 0 < ν)
    (D : Set (Set (FrameBase τ) × Set Space)) (count : D.Countable)
    (small : ∀ a ∈ D, IsCompact a.1 ∧ IsTotallyDisconnected a.1 ∧
      (∀ x ∈ a.1, ¬ CollinearFrame K hw hs x) ∧ a.2 ∈ Support.planes K) :
    ∃ e : C(FrameBase τ,PathSpace),
      (∀ d u, e (topEdge d,u) = e (bottom d,u)) ∧
      (∀ x t, ‖e x t‖ < ν) ∧
      ∀ a ∈ D, ∀ x ∈ a.1, (vertices K w x,e x) ∈ Clear p b (K.activeImage a.2) := by
  let k := vertices K w (τ := τ)
  have ck : Continuous k := vertices_continuous K w
  let B := range k
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_range ck)
  let π : FrameBase τ → B := rangeFactorization k
  have cπ : Continuous π := ck.subtype_mk _
  letI : Countable D := count.to_subtype
  let I := ↥D × Bool
  let S (j : I) := j.1.val.1 ∩ Rear.half τ j.2
  let P (j : I) := {z : B × PathSpace | (z.1.val,z.2) ∈ Clear p b (K.activeImage j.1.val.2)}
  have thin (j : I) : IsCompact (π '' S j) ∧ IsTotallyDisconnected (π '' S j) := by
    obtain ⟨sc,td,_⟩ := small _ j.1.property
    refine Rear.thin_half_image j.2 sc td cπ ?_
    intro x hx y hy e
    exact Rear.vertices_inj_half K ht hw hs j.2 hx.2 hy.2 (congrArg Subtype.val e)
  have op (j : I) : IsOpen (P j) := (clear_open p cb (K.activeImage_compact _)).preimage
    (continuous_fst.subtype_val.prodMk continuous_snd)
  have den (j : I) : ∀ z ∈ π '' S j, Dense {g : PathSpace | (z,g) ∈ P j} := by
    rintro _ ⟨x,hx,rfl⟩
    have h := (small _ j.1.property).2.2
    exact clear_dense p cb (K.activeImage_compact _) (K.activeImage_totallyDisconnected
      (listed_closed h.2)) _ (rank_evalFrame p (h.1 x hx.1))
  have all := dense_families (fun j => π '' S j) P (fun j => (thin j).1) (fun j => (thin j).2) op den
  obtain ⟨g,near,miss⟩ := Metric.dense_iff.mp all 0 ν hν
  refine ⟨⟨g ∘ π,g.continuous.comp cπ⟩,?_,?_,?_⟩
  · intro d u
    have eq : π (topEdge d,u) = π (bottom d,u) :=
      Subtype.ext (vertices_seam K w d u)
    exact congrArg g eq
  · intro x t
    have bd := (ContinuousMap.dist_lt_iff hν).mp (mem_ball.mp near) (π x)
    have val := (ContinuousMap.dist_lt_iff hν).mp bd t
    simpa only [ContinuousMap.zero_apply,dist_zero_right] using! val
  intro a ha x hx
  obtain ⟨i,hi⟩ := Rear.half_cover x
  exact miss (⟨a,ha⟩,i) (π x) ⟨x,⟨hx,hi⟩,rfl⟩

end
end Tame.Ray.Box
end

/-! ## PhysicalKey -/
section

/-!
# Rear data in physical coordinates

Keep the four vertices themselves, scaled by the total distance to the
line. This is the same key for every presentation of a frame. Allow
the line to be prescribed independently, even when two vertices merge.
-/
namespace Tame.Ray.Box.Rear
open Set Metric
noncomputable section

variable (K : Knot) {τ w : ℝ}

theorem physicalKey_compact (τ : ℝ) :
    ∃ B : Set Data, IsCompact B ∧
      ∀ (w : ℝ) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ),
        key K hw hs x ∈ B := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨range (freeKey K (τ := τ)), isCompact_range (freeKey_cont K),?_⟩
  intro w hw hs x
  exact ⟨(physicalFrame hw hs x,wz K hw hs x),rfl⟩

theorem physicalKey_eq {w' : ℝ}
    (hw : 0 < w) (hs : w < 1/2) (hw' : 0 < w') (hs' : w' < 1/2)
    {x y : FrameBase τ} (base : x.1 = y.1) (g : ∀ i, gap w x i = gap w' y i) :
    key K hw hs x = key K hw' hs' y := by
  have f : physicalFrame hw hs x = physicalFrame hw' hs' y :=
    Prod.ext base (funext fun i => Subtype.ext (g i))
  have s : start x true = start y true := by simp only [start,base]
  have e : chord K w x = chord K w' y := by rw [chord,chord,s,g]
  have l : wz K hw hs x = wz K hw' hs' y := by
    refine Prod.ext (congrArg wrap s) (Subtype.ext ?_)
    change ‖chord K w x‖⁻¹ • chord K w x = ‖chord K w' y‖⁻¹ • chord K w' y
    rw [e]
  rw [key,key,f,l]

end
end Tame.Ray.Box.Rear
end

/-! ## RearMany -/
section

/-! Read both unweighted increases directly from the common physical data. -/
namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

namespace Rear

def readGap (i : Bool) (d : Data) : ℝ :=
  if i then d.2.2.2.2 else d.2.2.1.2

theorem readGap_cont (i : Bool) : Continuous (readGap i) := by
  cases i
  · exact continuous_snd.snd.fst.snd
  · exact continuous_snd.snd.snd.snd

theorem readGap_key (i : Bool) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :
    readGap i (key K hw hs x) = growth K hw hs x i := by
  cases i <;> rfl

end Rear

end
end Tame.Ray.Box
end

/-! ## HitDefs -/
section

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

/-- A single color can be continuously perturbed to miss the indicated
active hits on every member of a countable family of thin sets of frames. -/
def MissPossible (K : Knot) {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (ν : ℝ)
    (Hit : (FrameBase τ → ℝ → Model.Point) → Set Space → Set (FrameBase τ)) : Prop :=
  ∀ D : Set (Set (FrameBase τ) × Set Space), D.Countable →
    (∀ a ∈ D, IsCompact a.1 ∧ IsTotallyDisconnected a.1 ∧
      (∀ x ∈ a.1, ¬ CollinearFrame K hw hs x) ∧ a.2 ∈ Support.planes K) →
    ∃ E : FrameBase τ → ℝ → Model.Point, Continuous E.uncurry ∧
      (∀ d u, E (topEdge d,u) = E (bottom d,u)) ∧
      (∀ x, ∀ r ∈ Icc 0 (lastStation K), ‖E x r‖ < ν) ∧
      (∀ P ∈ Support.planes K, IsClosed (Hit E P)) ∧ ∀ a ∈ D, ∀ x ∈ a.1, x ∉ Hit E a.2

end
end Tame.Ray.Box
end

/-! ## MissActive -/
section

/-! Model displacements are chosen over the four physical vertices.
The perturbation has the prescribed bound on the whole station interval,
is seam compatible, and is never applied to the knot. -/
namespace Tame.Ray.Box
open Set Topology Split Model
noncomputable section
variable (K : Knot) {τ w c ν : ℝ}

def pathHit (w c p μ : ℝ) (κ : Time) (i : Bool)
    (E : FrameBase τ → ℝ → Point) (P : Set Space) : Set (FrameBase τ) :=
  {x | ∃ r ∈ Icc 0 (lastStation K),
    evalFrame (vertices K w x) p (nominal c μ κ i (vertices K w x) r + E x r) ∈ K.activeImage P}

theorem pathHit_closed (w : ℝ) (hc : 0 < c) (p μ : ℝ) (κ : Time) (i : Bool)
    {E : FrameBase τ → ℝ → Point} (ce : Continuous E.uncurry) (P : Set Space) :
    IsClosed (pathHit K w c p μ κ i E P) := by
  let J := Icc (0:ℝ) (lastStation K)
  let v := vertices K (τ := τ) w
  let U (z : FrameBase τ × J) :=
    evalFrame (v z.1) p (nominal c μ κ i (v z.1) z.2.val + E z.1 z.2.val)
  have cv : Continuous (fun z : FrameBase τ × J => v z.1) :=
    (vertices_continuous K w).comp continuous_fst
  have cr : Continuous (fun z : FrameBase τ × J => z.2.val) := continuous_snd.subtype_val
  have n := (continuous_nominal hc μ κ i).comp (cv.prodMk cr)
  have e : Continuous (fun z : FrameBase τ × J => E z.1 z.2.val) :=
    ce.comp (continuous_fst.prodMk cr)
  have cq : Continuous (fun z : FrameBase τ × J =>
      nominal c μ κ i (v z.1) z.2.val + E z.1 z.2.val) := n.add e
  have cu : Continuous U := continuous_evalFrame_at p cv cq
  have eq : pathHit K w c p μ κ i E P = Prod.fst '' (U ⁻¹' K.activeImage P) := by
    ext x
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨(x,⟨r,hr⟩),h,rfl⟩
    rintro ⟨⟨x,r⟩,h,rfl⟩
    exact ⟨_,r.property,h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ((K.activeImage_compact P).isClosed.preimage cu)

theorem pathHit_possible (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hν : 0 < ν) (hc : 0 < c) (p μ : ℝ) (κ : Time) (i : Bool) :
    MissPossible (τ := τ) K hw hs ν (pathHit K w c p μ κ i) := by
  intro D count small
  let b (v : Frame) (t : Time) := nominal c μ κ i v (t.val * lastStation K)
  have cb : Continuous b.uncurry := by
    have g : Continuous (fun q : Frame × Time => (q.1,q.2.val * lastStation K)) :=
      continuous_fst.prodMk (continuous_snd.subtype_val.mul continuous_const)
    simpa only [Function.uncurry,b,Function.comp_def] using! (continuous_nominal hc μ κ i).comp g
  obtain ⟨e,se,be,off⟩ := miss_paths K ht hw hs p cb hν D count small
  let E (x : FrameBase τ) (r : ℝ) := e x (rescale K r)
  have ce : Continuous E.uncurry := by
    have g : Continuous (fun q : FrameBase τ × ℝ => (e q.1,rescale K q.2)) :=
      (e.continuous.comp continuous_fst).prodMk ((continuous_rescale K).comp continuous_snd)
    simpa only [Function.uncurry,E,Function.comp_def] using! continuous_eval.comp g
  refine ⟨E,ce,?_,fun x r _ => be x _,fun P _ => pathHit_closed K w hc p μ κ i ce P,?_⟩
  · intro d u
    funext r
    unfold E
    rw [se]
  rintro a ha x hx ⟨r,hr,hit⟩
  apply off a ha x hx (rescale K r)
  change evalFrame (vertices K w x) p
    (nominal c μ κ i (vertices K w x) ((rescale K r).val * lastStation K) + E x r) ∈ _
  rw [rescale_spec K hr]
  exact hit

end
end Tame.Ray.Box
end

/-! ## HitSelection -/
section

/-! Avoid all pairs consisting of a listed contact and any second
active clock, including a rational time. Above one listed contact a
red hit then forces all other clocks off the rational grid. These
remaining compact sets and the original pairs admit one blue choice. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

/-- Keep the two possible nonzero columns in model order throughout. -/
def SparseHits (K : Knot) {τ : ℝ} (w : ℝ) (x : FrameBase τ)
    (P : Set Space) (R B : Prop) : Prop :=
  ∃ i j : Fin 6, i ≠ j ∧
    (∀ k, vertices K w x k ∈ K.activeImage P →
      cyclicIndex (frameIndex k) = i ∨ cyclicIndex (frameIndex k) = j) ∧
    (R → 0 = i ∨ 0 = j) ∧ (B → 5 = i ∨ 5 = j)

def SparseSix (K : Knot) (t : Fin 6 → ℝ) (P : Set Space) : Prop :=
  ∃ i j : Fin 6, i ≠ j ∧ ∀ k, K.curve (t (modelToCyclic k)) ∈ K.activeImage P → k = i ∨ k = j

theorem SparseHits.on_six {K : Knot} {τ w : ℝ} {x : FrameBase τ} {P : Set Space} {R B : Prop}
    (h : SparseHits K w x P R B) (hw : 0 < w) (hs : w < 1/2) (a b : Time)
    (red : K.curve (orderedTimes hw hs x a b 2) ∈ K.activeImage P → R)
    (blue : K.curve (orderedTimes hw hs x a b 5) ∈ K.activeImage P → B) :
    SparseSix K (orderedTimes hw hs x a b) P := by
  obtain ⟨i,j,ne,frame,r,s⟩ := h
  refine ⟨i,j,ne,?_⟩
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨fun hk => r (red hk),frame 1,frame 3,frame 2,frame 0,fun hk => s (blue hk)⟩

set_option maxHeartbeats 1200000 in
theorem choose_hits (K : Knot) {τ w ν : ℝ} (hw : 0 < w) (hs : w < 1/2)
    (Hit : Bool → (FrameBase τ → ℝ → Model.Point) → Set Space → Set (FrameBase τ))
    (possible : ∀ i, MissPossible K hw hs ν (Hit i))
    {L : Bool → ℝ} {C : Bool → FrameBase τ → ℝ} (cc : ∀ i, Continuous (C i))
    (sel : ∀ x, (∀ i, growth K hw hs x i * C i x = L i) → Selected K hw hs x) :
    ∃ E : Errors τ, (∀ i, Continuous (E i).uncurry) ∧
      (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) ∧
      (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) ∧
      ∀ x, (∀ i, growth K hw hs x i * C i x = L i) → ¬ CollinearFrame K hw hs x →
        ∀ P ∈ Support.planes K,
        SparseHits K w x P (x ∈ Hit false (E false) P) (x ∈ Hit true (E true) P) := by
  have op : IsOpen {x : FrameBase τ | Rear.mark K hw hs x ≠ 0} :=
    isOpen_ne_fun (Rear.mark_cont K hw hs) continuous_const
  obtain ⟨S,cS,sub,cover,_⟩ := op.exists_iUnion_isClosed
  let T (n : ℕ) := S n ∩ {x | ∀ i, growth K hw hs x i * C i x = L i}
  have compact (n) : IsCompact (T n) := by
    unfold T
    rw [ofPred_forall]
    exact ((cS n).inter (isClosed_iInter fun i =>
      isClosed_eq ((growth_continuous K hw hs i).mul (cc i)) continuous_const)).isCompact
  have noncol {n x} (m : x ∈ T n) : ¬ CollinearFrame K hw hs x :=
    fun h => sub n m.1 ((Rear.mark_zero K hw hs x).mpr h)
  have sparse (n) : SparseClocks K w (Support.planes K) (T n) :=
    fun x h => (sel x h.2).2.2 (noncol h)
  let _ : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  let J := ℕ × Support.planes K × Fin 4
  let A (j : J) := {x ∈ T j.1 | vertices K w x j.2.2 ∈ K.activeImage j.2.1.val}
  let M := withGrid K (Support.planes K)
  let _ : Countable M := (withGrid_countable K (Support.countable_planes K)).to_subtype
  let I := ℕ × Support.planes K × FramePair × M
  let B (i : I) := {x ∈ T i.1 |
    vertices K w x i.2.2.1.val.1 ∈ K.activeImage i.2.1.val ∧
    vertices K w x i.2.2.1.val.2 ∈ K.activeImage i.2.2.2.val}
  have closed (P : Set Space) (k : Fin 4) : IsClosed {x : FrameBase τ |
      vertices K w x k ∈ K.activeImage P} :=
    (K.activeImage_compact _).isClosed.preimage ((continuous_apply k).comp (vertices_continuous K w))
  let targets (Y : Set (FrameBase τ) × Set Space) :=
    IsCompact Y.1 ∧ IsTotallyDisconnected Y.1 ∧ (∀ x ∈ Y.1, ¬ CollinearFrame K hw hs x) ∧
      Y.2 ∈ Support.planes K
  let D (i : I) := (B i,i.2.1.val)
  have dgood (i) : targets (D i) := by
    exact ⟨(compact i.1).inter_right ((closed _ _).inter (closed _ _)),
      sparse_two K hs (sparse i.1) (fun _ => listed_closed) i.2.2.1.property (Or.inl i.2.1.property)
        i.2.2.2.property,fun _ hx => noncol hx.1,i.2.1.property⟩
  obtain ⟨r,cr,sr,br,cl,off⟩ := possible false (range D)
    (countable_range D) (by rintro _ ⟨i,rfl⟩; exact dgood i)
  let H (j : J) := (A j ∩ Hit false r j.2.1.val,j.2.1.val)
  have bg : ∀ y ∈ range D ∪ range H, targets y := by
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact dgood i
    refine ⟨((compact j.1).inter_right (closed _ _)).inter_right (cl _ j.2.1.property),
      disconnected_clocks hs ?_,fun _ hx => noncol hx.1.1,j.2.1.property⟩
    intro k
    by_cases e : j.2.2 = k
    · subst k
      exact fixed_clock K (listed_closed j.2.1.property) _ fun _ h => h.1.2
    apply irrational_clock
    rintro x ⟨⟨hx,hp⟩,hit⟩ t ht
    let i : I := (j.1,j.2.1,⟨(j.2.2,k),e⟩,⟨_,Or.inr ⟨t,rfl⟩⟩)
    exact off (D i) (mem_range_self i) x ⟨hx,hp,rational_active K ht⟩ hit
  obtain ⟨b,cb,sb,bb,_,avoid⟩ := possible true (range D ∪ range H)
    ((countable_range D).union (countable_range H)) bg
  refine ⟨fun i => if i then b else r,?_,?_,?_,?_⟩
  · intro i; cases i; exact cr; exact cb
  · intro i; cases i; exact sr; exact sb
  · intro i; cases i; exact br; exact bb
  intro x eq offLine P hp
  have mem : x ∈ ⋃ n, S n := by
    rw [cover]
    exact fun h => offLine ((Rear.mark_zero K hw hs x).mp h)
  obtain ⟨n,hn⟩ := mem_iUnion.mp mem
  have xu : x ∈ T n := ⟨hn,eq⟩
  have p : P ∈ M := Or.inl hp
  let F := fun k => vertices K w x k ∈ K.activeImage P
  let col := fun k => cyclicIndex (frameIndex k)
  by_cases one : ∃ j, F j
  case neg =>
    exact ⟨0,5,by decide,fun j hj => (one ⟨j,hj⟩).elim,fun _ => .inl rfl,fun _ => .inr rfl⟩
  obtain ⟨j,hj⟩ := one
  by_cases two : ∃ k, j ≠ k ∧ F k
  · obtain ⟨k,jk,hk⟩ := two
    let i : I := (n,⟨P,hp⟩,⟨(j,k),jk⟩,⟨P,p⟩)
    have mem : x ∈ B i := ⟨xu,hj,hk⟩
    have inj : Function.Injective frameIndex := by decide
    refine ⟨col j,col k,cyclicIndex_bijective.1.ne (inj.ne jk),?_,
      fun hit => (off (D i) (mem_range_self _) x mem hit).elim,
      fun hit => (avoid (D i) (Or.inl (mem_range_self _)) x mem hit).elim⟩
    intro l hl
    by_cases jl : j = l
    · exact .inl (congrArg col jl.symm)
    by_cases kl : k = l
    · exact .inr (congrArg col kl.symm)
    exact ((sparse n).third K xu jk jl kl p p p hj hk hl).elim
  have only (k) (hk : F k) : col k = col j :=
    congrArg col (by_contra fun ne => two ⟨k,Ne.symm ne,hk⟩)
  have free : ∀ j : Fin 4, col j ≠ 0 ∧ col j ≠ 5 := by decide
  by_cases hr : x ∈ Hit false r P
  · let z : J := (n,⟨P,hp⟩,j)
    exact ⟨col j,0,(free j).1,fun k h => .inl (only k h),fun _ => .inr rfl,
      fun hit => (avoid (H z) (Or.inr (mem_range_self _)) x ⟨⟨xu,hj⟩,hr⟩ hit).elim⟩
  exact ⟨col j,5,(free j).2,fun k h => .inl (only k h),fun hit => (hr hit).elim,fun _ => .inr rfl⟩

end
end Tame.Ray.Box
end

/-! ## PlaneUnique -/
section

/-!
# Uniqueness of the plane on a selected frame

The chord WZ and one point off its line determine the plane. For a
collinear frame, the extra point can be taken in a shared planar arc
because the rear line carries no straight subarc.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

private theorem ker_of_three {A B C : Space} (nz : B - A ≠ 0)
    (off : C ∉ axisLine A (B - A)) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (hn : H ≠ 0)
    (a : H A = d) (b : H B = d) (c : H C = d) :
    Submodule.span ℝ {B - A, C - A} = H.ker := by
  exact Arc.plane_basis hn (by simp [a,b]) (by simp [a,c]) nz off

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

private theorem plane_of_wz {C : Space} (off : C ∉ through K (wz K hw hs x))
    (H G : Space →ₗ[ℝ] ℝ) (d e : ℝ) (hn : H ≠ 0) (gn : G ≠ 0)
    (h : ∀ j, H (vertices K w x j) = d) (g : ∀ j, G (vertices K w x j) = e)
    (hc : H C = d) (gc : G C = e) : {y | H y = d} = {y | G y = e} := by
  let V := vertices K w x
  have nz : V 3 - V 2 ≠ 0 := chord_ne K hw hs x
  rw [wz_line] at off
  have eq : H.ker = G.ker :=
    (ker_of_three nz off H d hn (h 2) (h 3) hc).symm.trans
      (ker_of_three nz off G e gn (g 2) (g 3) gc)
  ext y
  have iff : y - C ∈ H.ker ↔ y - C ∈ G.ker := by rw [eq]
  simpa only [LinearMap.mem_ker,map_sub,hc,gc,sub_eq_zero] using! iff

theorem frame_unique (off : ¬ CollinearFrame K hw hs x)
    (H G : Space →ₗ[ℝ] ℝ) (d e : ℝ) (hn : H ≠ 0) (gn : G ≠ 0)
    (h : ∀ j, H (vertices K w x j) = d) (g : ∀ j, G (vertices K w x j) = e) :
    {y | H y = d} = {y | G y = e} := by
  unfold CollinearFrame at off
  obtain ⟨j,hj⟩ := not_forall.mp off
  exact plane_of_wz hj H G d e hn gn h g (h j) (g j)

theorem flat_unique_at (good : GoodRear K hw hs x) (line : CollinearFrame K hw hs x)
    (H G : Space →ₗ[ℝ] ℝ) (d e : ℝ) (hn : H ≠ 0) (gn : G ≠ 0)
    (h : ∀ j, H (vertices K w x j) = d) (g : ∀ j, G (vertices K w x j) = e)
    (j : Fin 4) (hi : clock w x j ∈ interior (K.curve ⁻¹' {y | H y = d}))
    (gi : clock w x j ∈ interior (K.curve ⁻¹' {y | G y = e})) :
    {y | H y = d} = {y | G y = e} := by
  obtain ⟨a,b,⟨lo,up⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hi) (mem_interior_iff_mem_nhds.mp gi))
  obtain ⟨u,inside,lt⟩ := exists_between up
  by_contra ne
  apply good line
  apply rational_of_arc K _ inside
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := sub (show t ∈ Ioo a b from ⟨lo.trans_le ht.1,ht.2.trans_lt lt⟩)
  by_contra off
  exact ne (plane_of_wz off H G d e hn gn h g ht₁ ht₂)

end
end Tame.Ray.Box
end

/-! ## FlatListed -/
section

/-! A planar neighborhood at the rear chord gives a plane on the
countable support list whenever its line contains no straight subarc. -/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

private theorem spans_with_normal {A B C n : Space} (nz : B - A ≠ 0)
    (off : C ∉ axisLine A (B - A)) (H : Space →ₗ[ℝ] ℝ) (d : ℝ)
    (a : H A = d) (b : H B = d) (c : H C = d) (hn : H n = 1) :
    Submodule.span ℝ {B - A, C - A, n} = ⊤ := by
  refine Arc.span_with_normal (H := H) (n := n) (u := B-A) (v := C-A)
    (hn.trans_ne one_ne_zero) (by simp [a,b]) (by simp [a,c]) nz off ?_ ?_ ?_
  all_goals exact Submodule.subset_span (by simp)

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

def Carries (K : Knot) (w : ℝ) (x : FrameBase τ) (P : Set Space) : Prop :=
  ∀ j, vertices K w x j ∈ P

/-- Two distinct frame vertices determine the whole line of a completed
collinear frame, so every plane containing them carries the frame. -/
theorem line_in_plane_of_two (co : CompletedForward K hw hs x)
    {P : Set Space} (p : P ∈ Support.planes K) {i j : Fin 4} (ij : i ≠ j)
    (a : vertices K w x i ∈ P) (b : vertices K w x j ∈ P) : Carries K w x P := by
  obtain ⟨H,d,t,n,rfl,_⟩ := p
  exact co.same_height ij H.toLinearMap (d := d) a b

/-- The chord endpoints and a nearby point off their line give three
noncollinear local contacts with the same plane. -/
theorem listed_of_collinear (good : GoodRear K hw hs x) (cf : CollinearFrame K hw hs x)
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (hn : H ≠ 0)
    (h : ∀ j, clock w x j ∈ interior (K.curve ⁻¹' {y | H y = d})) :
    {y | H y = d} ∈ Support.planes K := by
  let P := {y | H y = d}
  obtain ⟨a,b,⟨lo,up⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds (h 2))
  obtain ⟨u,inside,lt⟩ := exists_between up
  obtain ⟨s,hs',off⟩ : ∃ s ∈ Icc (clock w x 2) u, K.curve s ∉ through K (wz K hw hs x) := by
    by_contra! all
    exact good cf (rational_of_arc K _ inside all)
  have hi : s ∈ interior (K.curve ⁻¹' P) := sub ⟨lo.trans_le hs'.1,hs'.2.trans_lt lt⟩
  let t : Fin 3 → ℝ := ![clock w x 2,clock w x 3,s]
  have ht (i) : t i ∈ interior (K.curve ⁻¹' P) := by
    fin_cases i
    · exact h 2
    · exact h 3
    · exact hi
  have eq (i) : H (K.curve (t i)) = d :=
    (show t i ∈ K.curve ⁻¹' P from interior_subset (ht i))
  obtain ⟨n,unit⟩ := surjective_of_ne_zero_of_finrank_eq_one (K := ℝ) (by simp) hn 1
  refine ⟨LinearMap.toContinuousLinearMap H,d,t,n,rfl,unit,?_,eq,?_⟩
  · rw [wz_line] at off
    exact spans_with_normal (chord_ne K hw hs x) off H d (eq 0) (eq 1) (eq 2) unit
  intro i
  left
  filter_upwards [mem_interior_iff_mem_nhds.mp (ht i)] with u hu
  exact (show H (K.curve u) = d from hu).ge


end
end Tame.Ray.Box
end

/-! ## SparsePlane -/
section

/-! In the collinear case the four frame points have planar
neighborhoods, so only the two hits can be active. In the remaining
case we use the hit exclusions for the selected support plane. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

def SparsePlane (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∃ P ∈ Support.planes K, (∀ i, K.curve (t i) ∈ P) ∧ SparseSix K t P

theorem Selected.sparsePlane {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {x : FrameBase τ} {a b : Time} {p u v : ℝ} {X Y : Point} (sel : Selected K hw hs x)
    (fit : Fit K (orderedTimes hw hs x a b) p u v X Y) (ahead : AheadHits K x a b)
    (no : ¬ Minor.HasCertificate K) (sp : ¬ CollinearFrame K hw hs x →
      ∀ P ∈ Support.planes K, SparseSix K (orderedTimes hw hs x a b) P) :
    SparsePlane K (orderedTimes hw hs x a b) := by
  by_cases cf : CollinearFrame K hw hs x
  · have line := all_on_frame_line fit cf
    have co : CompletedForward K hw hs x := ⟨a,b,fit.order,fit.width,fit.separated,line,ahead⟩
    obtain ⟨H,d,hn,inside⟩ := sel.2.1 co
    have e (j : Fin 4) : H (vertices K w x j) = d := by
      rw [← clock_vertices]
      exact (show clock w x j ∈ K.curve ⁻¹' {y | H y = d} from interior_subset (inside j))
    refine ⟨_,listed_of_collinear sel.1 cf hn inside,?_,?_⟩
    · exact fun i => (height_on_line (cf 0) (cf 1) (co.distinct.ne (by decide)) H
        ((e 1).trans (e 0).symm) (line i)).trans (e 0)
    have closed : IsClosed {y | H y = d} :=
      isClosed_eq H.continuous_of_finiteDimensional continuous_const
    have inactive (i) : vertices K w x i ∉ K.activeImage {y | H y = d} := by
      rw [← clock_vertices,K.curve_mem_activeImage_iff,K.activeTimes_eq closed]
      exact fun e => e.2 (inside i)
    have low : SparseHits K w x {y | H y = d} True True :=
      ⟨0,5,by decide,fun i hi => (inactive i hi).elim,fun _ => .inl rfl,fun _ => .inr rfl⟩
    exact low.on_six hw hs a b (fun _ => trivial) (fun _ => trivial)
  obtain ⟨P,hp,on⟩ := fitted_plane fit no cf
  exact ⟨P,hp,on,sp cf P hp⟩

end
end Tame.Ray.Box
end

/-! ## LevelSelection -/
section

/-! Both path changes are made on the same box, after selecting
the two weights. Only the level of this particular box is needed. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

variable (K : Knot) {τ w ν σ c : ℝ}

theorem level_selection (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hν : 0 < ν) (hc : 0 < c) (p μ : ℝ) (κ : Time)
    (no : ¬ Minor.HasCertificate K)
    {L : Bool → ℝ} {C : Bool → FrameBase τ → ℝ}
    (cc : ∀ i, Continuous (C i))
    (sel : ∀ x, (∀ i, growth K hw hs x i * C i x = L i) → Selected K hw hs x) :
    ∃ E : Errors τ, (∀ i, Continuous (E i).uncurry) ∧
      (∀ i d u, E i (topEdge d,u) = E i (bottom d,u)) ∧
      (∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖E i x r‖ < ν) ∧
      ∀ x, (∀ i, growth K hw hs x i * C i x = L i) →
        ∀ a b r s, Realized K hw hs σ c p μ κ E x a b r s → AheadHits K x a b →
          SparsePlane K (orderedTimes hw hs x a b) := by
  obtain ⟨E,ce,se,be,avoid⟩ := choose_hits K hw hs (pathHit K w c p μ κ)
    (pathHit_possible K ht hw hs hν hc p μ κ) cc sel
  refine ⟨E,ce,se,be,?_⟩
  intro x eq a b r s R ahead
  apply (sel x eq).sparsePlane R.fit ahead no
  intro off P hp
  apply (avoid x eq off P hp).on_six hw hs a b
  · intro mem
    refine ⟨r,R.redRange,?_⟩
    rw [nominal_red R]
    exact mem
  intro mem
  refine ⟨s,R.blueRange,?_⟩
  rw [nominal_blue R]
  exact mem

end
end Tame.Ray.Box
end

/-! ## FixedBase -/
section

/-! The six sampled times vary continuously across the frame box. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}

def timesOf (hw : 0 < w) (hs : w < 1/2) (z : TestPoint τ) :=
  orderedTimes hw hs z.1 z.2.1 z.2.2.1

theorem timesOf_cont (hw : 0 < w) (hs : w < 1/2) :
    Continuous (timesOf (τ := τ) hw hs) := by
  let forget : TestPoint τ → FullBase τ := fun z => (z.1,z.2.1,z.2.2.1)
  have cont : Continuous forget :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)
  exact continuous_pi fun i => (time_continuous hw hs i).comp cont

theorem carries_of_six {z : TestPoint τ} {P : Set Space}
    (on : ∀ i, K.curve (timesOf hw hs z i) ∈ P) : Carries K w z.1 P := by
  intro j
  rw [← six_frame K hw hs z.1 z.2.1 z.2.2.1 j]
  exact on (frameIndex j)

end
end Tame.Ray.Box
end

/-! ## SquarePin -/
section

/-! Pinning on a whole square of levels. It suffices that the test
at a single chosen pair admits finitely many planes. The path and the
connected family may depend on the finite set of tests. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {lo hi : ℝ}

abbrev PairLevel := Bool → ℝ
def levelsIn (lo hi : ℝ) : Set PairLevel := {q | ∀ i, q i ∈ Icc lo hi}

end
end Tame.Ray.Box
end

/-! ## GridFrames -/
section

/-!
A plane through the four vertices can be ambiguous when they are collinear.
On our horizontal and vertical tests, two active contacts in a listed plane
are excluded. Thus at least three clocks are interior in each candidate plane.
Two candidates share a planar arc and must coincide. Two interior clocks also
prevent an uncovered collinear frame from approaching a covered one.
-/
namespace Tame.Ray.Box
open Set Topology Filter Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

abbrev FourPoints := Fin 4 → Space

def InPlane (P : Set Space) : Set FourPoints := {v | ∀ j, v j ∈ P}

theorem plane_of_listed {P : Set Space} (hp : P ∈ Support.planes K) :
    ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧ P = {y | H y = d} := by
  obtain ⟨H,d,s,n,rfl,hn,_⟩ := hp
  refine ⟨H.toLinearMap,d,?_,rfl⟩
  intro h
  have m : H.toLinearMap n = 1 := hn
  simp [h] at m

def AtMostOne (K : Knot) (v : FourPoints) : Prop :=
  ∀ P ∈ Support.planes K, ∀ i j, i ≠ j → v i ∈ K.activeImage P → v j ∉ K.activeImage P

theorem AtMostOne.interior_except {P : Set Space} (one : AtMostOne K (vertices K w x))
    (hp : P ∈ Support.planes K) (on : Carries K w x P) :
    ∃ i : Fin 4, ∀ j, j ≠ i → clock w x j ∈ interior (K.curve ⁻¹' P) := by
  have except : ∃ i : Fin 4, ∀ j, j ≠ i → vertices K w x j ∉ K.activeImage P := by
    by_cases h : ∃ i, vertices K w x i ∈ K.activeImage P
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j ne => one P hp i j ne.symm hi⟩
    exact ⟨0,fun j _ hj => h ⟨j,hj⟩⟩
  obtain ⟨i,hi⟩ := except
  refine ⟨i,?_⟩
  intro j ne
  by_contra h
  apply hi j ne
  rw [← clock_vertices,K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed hp)]
  refine ⟨?_,h⟩
  rw [mem_preimage, clock_vertices]
  exact on j

theorem unique_carrier (good : GoodRear K hw hs x)
    (one : CollinearFrame K hw hs x → AtMostOne K (vertices K w x))
    {P Q : Set Space} (p : P ∈ Support.planes K) (q : Q ∈ Support.planes K)
    (a : Carries K w x P) (b : Carries K w x Q) : P = Q := by
  obtain ⟨H,d,hn,rfl⟩ := plane_of_listed p
  obtain ⟨G,e,gn,rfl⟩ := plane_of_listed q
  by_cases cf : CollinearFrame K hw hs x
  · obtain ⟨i,hi⟩ := (one cf).interior_except p a
    obtain ⟨j,hj⟩ := (one cf).interior_except q b
    obtain ⟨k,ki,kj⟩ := (show ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j by decide) i j
    exact flat_unique_at good cf H G d e hn gn a b k (hi k ki) (hj k kj)
  exact frame_unique cf H G d e hn gn a b

private theorem collinear_transfer {y : FrameBase τ} (e : vertices K w x = vertices K w y)
    (cf : CollinearFrame K hw hs x) : CollinearFrame K hw hs y := by
  intro i
  rw [wz_line]
  change vertices K w y i ∈ axisLine (vertices K w y 2) (vertices K w y 3 - vertices K w y 2)
  rw [← e]
  have h := cf i
  rw [wz_line] at h
  exact h

def TwoInterior (K : Knot) (w : ℝ) (x : FrameBase τ) : Prop :=
  ∃ P ∈ Support.planes K, ∃ i j : Fin 4, i ≠ j ∧
    clock w x i ∈ interior (K.curve ⁻¹' P) ∧ clock w x j ∈ interior (K.curve ⁻¹' P)

theorem two_interior_open (K : Knot) (w τ : ℝ) :
    IsOpen {x : FrameBase τ | TwoInterior K w x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨P,p,i,j,ij,hi,hj⟩
  have a : ∀ᶠ y : FrameBase τ in 𝓝 x, clock w y i ∈ interior (K.curve ⁻¹' P) :=
    (clock_continuous w i).continuousAt (isOpen_interior.mem_nhds hi)
  have b : ∀ᶠ y : FrameBase τ in 𝓝 x, clock w y j ∈ interior (K.curve ⁻¹' P) :=
    (clock_continuous w j).continuousAt (isOpen_interior.mem_nhds hj)
  filter_upwards [a,b] with y hy hz
  exact ⟨P,p,i,j,ij,hy,hz⟩

theorem AtMostOne.two_interior {P : Set Space} (one : AtMostOne K (vertices K w x))
    (p : P ∈ Support.planes K) (a : Carries K w x P) : TwoInterior K w x := by
  obtain ⟨k,hk⟩ := one.interior_except p a
  obtain ⟨i,j,ij,ik,jk⟩ := (show ∀ k : Fin 4, ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) k
  exact ⟨P,p,i,j,ij,hk i ik,hk j jk⟩

def Covered (K : Knot) : Set FourPoints := ⋃ P : Support.planes K, InPlane P.val

theorem covered_iff {v : FourPoints} :
    v ∈ Covered K ↔ ∃ P ∈ Support.planes K, ∀ j, v j ∈ P := by
  constructor
  · intro hv
    obtain ⟨P,hP⟩ := mem_iUnion.mp hv
    exact ⟨_,P.property,hP⟩
  rintro ⟨P,p,on⟩
  exact mem_iUnion.mpr ⟨⟨P,p⟩,on⟩

/-- Only the projected vertices need form a continuum. A lift of the continuum
across the seam of the parametrizing square is unnecessary. -/
theorem uncovered_closed {V : Set FourPoints} (cv : IsCompact V)
    (on : ∀ v ∈ V, ∃ x : FrameBase τ, vertices K w x = v ∧
      (¬ CollinearFrame K hw hs x → v ∈ Covered K) ∧
      (CollinearFrame K hw hs x → CompletedForward K hw hs x ∧ AtMostOne K v)) :
    IsClosed (V \ Covered K) := by
  let B : Set (FrameBase τ) := (vertices K w ⁻¹' V) ∩ {x | Rear.mark K hw hs x = 0} ∩
    {x | TwoInterior K w x}ᶜ
  have cb : IsCompact B :=
    (((cv.isClosed.preimage (vertices_continuous K w)).inter
      (isClosed_eq (Rear.mark_cont K hw hs) continuous_const)).inter
        (two_interior_open K w τ).isClosed_compl).isCompact
  suffices V \ Covered K = vertices K w '' B from
    this.symm ▸ (cb.image (vertices_continuous K w)).isClosed
  ext v
  constructor
  · rintro ⟨hv,notin⟩
    obtain ⟨x,rfl,off,line⟩ := on v hv
    have cf : CollinearFrame K hw hs x := Classical.byContradiction fun h => notin (off h)
    refine ⟨x,⟨⟨hv,(Rear.mark_zero K hw hs x).mpr cf⟩,?_⟩,rfl⟩
    rintro ⟨P,p,i,j,ij,hi,hj⟩
    apply notin
    apply covered_iff.mpr
    refine ⟨P,p,line_in_plane_of_two (line cf).1 p ij ?_ ?_⟩
    · rw [← clock_vertices]
      exact (show clock w x i ∈ K.curve ⁻¹' P from interior_subset hi)
    rw [← clock_vertices]
    exact (show clock w x j ∈ K.curve ⁻¹' P from interior_subset hj)
  rintro ⟨x,⟨⟨hv,zero⟩,no⟩,rfl⟩
  refine ⟨hv,?_⟩
  intro hit
  obtain ⟨P,p,a⟩ := covered_iff.mp hit
  obtain ⟨y,e,_,line⟩ := on _ hv
  have cf : CollinearFrame K hw hs x := (Rear.mark_zero K hw hs x).mp zero
  exact no (AtMostOne.two_interior (x := x) (line (collinear_transfer e.symm cf)).2 p a)

theorem across_grid_frames {V : Set FourPoints} (cv : IsCompact V) (conn : IsConnected V)
    (anchor : ∃ v ∈ V, v ∈ Covered K)
    (on : ∀ v ∈ V, ∃ x : FrameBase τ, vertices K w x = v ∧ GoodRear K hw hs x ∧
      (¬ CollinearFrame K hw hs x → v ∈ Covered K) ∧
      (CollinearFrame K hw hs x → CompletedForward K hw hs x ∧ AtMostOne K v)) :
    ∃ P ∈ Support.planes K, ∀ v ∈ V, ∀ j, v j ∈ P := by
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  have closed (P : Support.planes K) : IsClosed (InPlane P.val) := by
    unfold InPlane
    rw [setOf_forall]
    exact isClosed_iInter fun j => (listed_closed P.property).preimage (continuous_apply j)
  have bad : IsClosed (V \ Covered K) := by
    apply uncovered_closed (τ := τ) (hw := hw) (hs := hs) cv
    intro v hv
    obtain ⟨x,e,_,h⟩ := on v hv
    exact ⟨x,e,h⟩
  have uniq : ∀ v ∈ V, ∀ P Q : Support.planes K, v ∈ InPlane P.val → v ∈ InPlane Q.val → P = Q := by
    intro v hv P Q p q
    obtain ⟨x,rfl,g,_,line⟩ := on v hv
    exact Subtype.ext (unique_carrier g (fun cf => (line cf).2) P.property Q.property p q)
  -- The anchor rules out the single closed piece of uncovered frames.
  let F : Option (Support.planes K) → Set FourPoints
    | none => V \ Covered K
    | some P => InPlane P.val
  have dis : ∀ v ∈ V, ∀ i j, v ∈ F i → v ∈ F j → i = j := by
    rintro v hv (_|i) (_|j) a b
    · rfl
    · exact (a.2 (mem_iUnion.mpr ⟨j,b⟩)).elim
    · exact (b.2 (mem_iUnion.mpr ⟨i,a⟩)).elim
    exact congrArg some (uniq _ hv _ _ a b)
  have cover (v) (hv : v ∈ V) : ∃ i, v ∈ F i := by
    by_cases mem : v ∈ Covered K
    · obtain ⟨P,a⟩ := mem_iUnion.mp mem
      exact ⟨some P,a⟩
    exact ⟨none,hv,mem⟩
  obtain ⟨_|P,sub⟩ := Continuation.one_closed_piece cv conn F
    (by rintro (_|P); exact bad; exact closed P) dis cover
  · obtain ⟨v,hv,a⟩ := anchor
    exact ((sub hv).2 a).elim
  exact ⟨_,P.property,fun _ hv => sub hv⟩

end
end Tame.Ray.Box
end

/-! ## VertexHalf -/
section

/-! The first clock belongs to one of two closed half intervals.
Both the rear observations and the four physical vertices determine a
frame on each half of the sets used below. -/
namespace Tame.Ray.Box.Rear
open Set Topology
noncomputable section

theorem thin_cover {τ : ℝ} {ι Y : Type*} [Countable ι] [TopologicalSpace Y] [T2Space Y]
    {f : FrameBase τ → Y} (c : Continuous f)
    (A : ι → Set (FrameBase τ)) (small : ∀ i, IsCompact (A i) ∧ IsTotallyDisconnected (A i))
    (inj : ∀ i b, InjOn f (A i ∩ half τ b)) :
    ∃ D : Set (Set Y), D.Countable ∧
      (∀ B ∈ D, IsCompact B ∧ IsTotallyDisconnected B) ∧
      ∀ i x, x ∈ A i → f x ∈ ⋃₀ D := by
  let F (p : ι × Bool) := f '' (A p.1 ∩ half τ p.2)
  refine ⟨range F, countable_range F, ?_, ?_⟩
  · rintro _ ⟨⟨i,b⟩, rfl⟩
    exact thin_half_image b (small i).1 (small i).2 c (inj i b)
  intro i x hx
  obtain ⟨b,hb⟩ := half_cover x
  exact mem_sUnion.mpr ⟨F (i,b), mem_range_self _, x, ⟨hx,hb⟩, rfl⟩

end
end Tame.Ray.Box.Rear
end

end
