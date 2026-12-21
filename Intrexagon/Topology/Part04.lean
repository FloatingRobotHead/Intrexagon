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
public import Intrexagon.Topology.Part03

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## FlatLimitFinal -/
section

/-!
# Two-sided anchors and a rear crossing at a collinear diagonal

The sole extra choice is the countable exclusion list made before the
array is extracted. No geometric regularity of the knot is assumed.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {f : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

theorem Coherent.flat_bracket_of (c : Coherent A E rev P r v u)
    (h : FlatGeometry A P (longitudinal r.A r.W r.Z p) u f l D X) :
    ∃ w g ep en, FlatBracket A P u w g ep en l D X := by
  let U := longitudinal r.A r.W r.Z p
  have fix : P = r.A + r.a • U := r.fixed_position c.fixed
  obtain ⟨_,cv,cg,cp⟩ := c.contacts
  have coord (a : ℝ) : D (r.A + a • U - P) = a-r.a ∧ X (r.A + a • U - P) = 0 := by
    rw [fix,add_sub_add_left_eq_sub]
    simp only [map_sub,map_smul,smul_eq_mul,show D U = 1 from h.norm,
      show X U = 0 from h.lateral,mul_one,mul_zero,sub_zero,and_self]
  have va : 0 < D (K.curve (u 1)-P) := by
    rw [cv,(coord _).1]
    exact sub_pos.mpr r.order.2.1
  have vb : D (K.curve (u 1)-P) < D (K.curve (u 4)-P) := by
    rw [cv,cg,(coord _).1,(coord _).1]
    exact sub_lt_sub_right r.order.2.2 _
  have ordered : FiveOrder ![u 0,u 1,f,u 4,u 5] := by
    have g := c.gaps
    exact c.insert_rear g.2.2.2.2 g.1 g.2.1 g.2.2.2.1 f h.lift
  exact h.bracket ordered cp (by rw [cv]; exact (coord _).2)
    (by rw [cg]; exact (coord _).2) va vb


end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## ApproachDeviation -/
section

/-!
# An open condition on independently moving contacts

At a collinear limit choose an anchor on either side of the limiting
line. If two nearby admissible contacts have unequal slopes, one of
the two fixed anchors gives strict pentagons along a sequence tending
to the limiting pair. Thus absence of a trefoil forces equality on
the whole neighborhood of admissible pairs.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {w g ep en e : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

private theorem FlatBracket.side (h : FlatBracket A P u w g ep en l D X)
    (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K)
    (plane : P ∈ A.P) (pos : Access K E 1 P) (hi : K.curve e ∈ A.I)
    (order : ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), ∀ f ∈ uIcc w g,
      FiveOrder ![e,q.1,f,q.2,u 5]) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), ¬ (K.curve q.1 ∈ A.P ∧ K.curve q.2 ∈ A.P ∧
      (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) ∧
      0 < (slope D X P (K.curve q.1) - slope D X P (K.curve q.2)) * X (K.curve e-P)) := by
  have cross := h.axis.deviation_point (H := E.H) (d := E.d) (e := e)
    (F := 𝓝 (u 1,u 4)) (p := fun _ => u 5) (fun _ => h.fixed)
    h.ax h.bx h.va h.vb (continuous_fst.tendsto _) (continuous_snd.tendsto _)
  have out := A.pin.left.outside A.pin.right mix.distinct hi
  filter_upwards [order,cross] with i ord hit
  rintro ⟨onA,onB,signs,dev⟩
  obtain ⟨f,hf,blocked⟩ := hit dev
  exact no (blocked (mix.signed_five (ord f hf) (h.rear f hf)
    (A.pin.left.on_plane hi) onA onB (h.fixed.symm ▸ plane) (h.fixed.symm ▸ pos)
    (Or.inl out) signs))

theorem Coherent.flat_slopes (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K) (h : FlatBracket A P u w g ep en l D X) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), 0 < D (K.curve q.1-P) ∧ 0 < D (K.curve q.2-P) ∧
      (K.curve q.1 ∈ A.P → K.curve q.2 ∈ A.P →
       (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) →
       slope D X P (K.curve q.1) = slope D X P (K.curve q.2)) := by
  have side₁ := h.side mix no c.planeP c.pos h.pos.1
    (h.order.mono fun _ ord f hf => (ord f hf).1)
  have side₂ := h.side mix no c.planeP c.pos h.neg.1
    (h.order.mono fun _ ord f hf => (ord f hf).2)
  have ct : Continuous (fun a => D (K.curve a-P)) :=
    D.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  filter_upwards [side₁,side₂,
    ((ct.comp continuous_fst).tendsto (u 1,u 4)).eventually_const_lt h.va,
    ((ct.comp continuous_snd).tendsto (u 1,u 4)).eventually_const_lt (h.va.trans h.vb)]
    with q hp hn ha hb
  refine ⟨ha,hb,?_⟩
  intro onA onB sig
  apply le_antisymm
  · exact le_of_not_gt fun lt => hp ⟨onA,onB,sig,mul_pos (sub_pos.mpr lt) h.pos.2⟩
  exact le_of_not_gt fun lt => hn ⟨onA,onB,sig,mul_pos_of_neg_of_neg (sub_neg.mpr lt) h.neg.2⟩

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## JUnlocked -/
section

/-!
# Why a neighborhood of equal slopes is impossible

The active member of a pair may be kept fixed. First replace the other
member by its axial limit, then move that same member off the axis inside
its planar neighborhood. The active member would have to give both slopes.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {w g ep en : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

theorem Coherent.unlocked (c : Coherent A E rev P r v u)
    (h : FlatBracket A P u w g ep en l D X)
    (solo : ∀ n, (Access K E (-1) (z n).V ∧ (z n).G ∉ K.activeImage A.P) ∨
      (Access K E 1 (z n).G ∧ (z n).V ∉ K.activeImage A.P)) :
    ¬ ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), 0 < D (K.curve q.1-P) ∧ 0 < D (K.curve q.2-P) ∧
      (K.curve q.1 ∈ A.P → K.curve q.2 ∈ A.P →
        (Access K E (-1) (K.curve q.1) ∨ Access K E 1 (K.curve q.2)) →
        slope D X P (K.curve q.1) = slope D X P (K.curve q.2)) := by
  intro lock
  rw [nhds_prod_eq] at lock
  obtain ⟨B,hb,C,hc,rect⟩ := mem_prod_iff.mp lock
  have hp := listed_closed A.pin.listed
  have on₁ (i) : K.curve (v i 1) ∈ A.P := by rw [c.q]; exact (c.on _).1
  have on₄ (i) : K.curve (v i 4) ∈ A.P := by rw [c.g]; exact (c.on _).2
  have cv (j) := tendsto_pi_nhds.mp c.cv j
  have first : K.curve (u 1) ∈ A.P := hp.mem_of_tendsto
    ((K.continuous.tendsto _).comp (cv 1)) (Eventually.of_forall on₁)
  have last : K.curve (u 4) ∈ A.P := hp.mem_of_tendsto
    ((K.continuous.tendsto _).comp (cv 4)) (Eventually.of_forall on₄)
  have z₁ : slope D X P (K.curve (u 1)) = 0 := by rw [ScaleArray.Sweep.slope,h.ax,zero_div]
  have z₄ : slope D X P (K.curve (u 4)) = 0 := by rw [ScaleArray.Sweep.slope,h.bx,zero_div]
  have axial {a : ℝ} (mem : K.curve a ∈ A.P) (pos : 0 < D (K.curve a - P))
      (zero : slope D X P (K.curve a) = 0) : K.curve a ∈ through K l :=
    h.line _ mem ((div_eq_zero_iff.mp zero).resolve_right pos.ne')
  obtain ⟨i,bi,ci⟩ := (((cv 1).eventually (interior_mem_nhds.mpr hb)).and
    ((cv 4).eventually (interior_mem_nhds.mpr hc))).exists
  have b : v i 1 ∈ B := interior_subset bi
  have d : v i 4 ∈ C := interior_subset ci
  have signs := solo (r.φ i)
  rw [← c.q i,← c.g i] at signs
  rcases signs with ⟨neg,inactive⟩|⟨pos,inactive⟩
  · have eq := (rect (show (v i 1,u 4) ∈ B ×ˢ C from ⟨b,mem_of_mem_nhds hc⟩)).2.2
      (on₁ i) last (Or.inl neg)
    obtain ⟨a,⟨inside,off⟩,ca⟩ := ((inactive_movable hp (on₄ i) inactive h.good).and_eventually
      (mem_interior_iff_mem_nhds.mp ci : ∀ᶠ a in 𝓝 (v i 4), a ∈ C)).exists
    have data := rect (show (v i 1,a) ∈ B ×ˢ C from ⟨b,ca⟩)
    have mem : K.curve a ∈ A.P := (show a ∈ K.curve ⁻¹' A.P from interior_subset inside)
    exact off (axial mem data.2.1 ((data.2.2 (on₁ i) mem (Or.inl neg)).symm.trans (eq.trans z₄)))
  have eq := (rect (show (u 1,v i 4) ∈ B ×ˢ C from ⟨mem_of_mem_nhds hb,d⟩)).2.2
    first (on₄ i) (Or.inr pos)
  obtain ⟨a,⟨inside,off⟩,ba⟩ := ((inactive_movable hp (on₁ i) inactive h.good).and_eventually
    (mem_interior_iff_mem_nhds.mp bi : ∀ᶠ a in 𝓝 (v i 1), a ∈ B)).exists
  have data := rect (show (a,v i 4) ∈ B ×ˢ C from ⟨ba,d⟩)
  have mem : K.curve a ∈ A.P := (show a ∈ K.curve ⁻¹' A.P from interior_subset inside)
  exact off (axial mem data.1 ((data.2.2 mem (on₄ i) (Or.inr pos)).trans (eq.symm.trans z₁)))

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepRawPair -/
section

/-!
# Pairing independently chosen red and blue records

Use the first frame representative for both hits. The blue station
equation is transferred by periodicity; its progress and parameter gap
are unchanged. The new intercolor station gap comes from CrossSpacing.
-/
namespace Tame.Ray.Split
open Box Set
noncomputable section
variable {K : Knot} {τ w ρ σ c η p μ : ℝ} {hw : 0 < w} {hs : w < 1/2}
  {κ : Time} {E : Errors τ} {C : Bool → FrameBase τ → ℝ} {level : Bool → ℝ}

def splicePair (z w : TestPoint τ) : TestPoint τ :=
  (z.1,z.2.1,w.2.2.1,z.2.2.2.1,w.2.2.2.2)

theorem raw_splice (ht : 0 < τ) (he : 0 < η) (spacing : CrossSpacing K ρ τ σ η)
    {z v : TestPoint τ}
    (hz : z ∈ RawTest K hw hs ρ σ c η p μ κ E C level)
    (hv : v ∈ RawTest K hw hs ρ σ c η p μ κ E C level)
    (h₁ : first K z.1.1 = first K v.1.1) (h₂ : second K z.1.1 = second K v.1.1)
    (rays : pair K hw hs c η p μ κ E true z.1 = pair K hw hs c η p μ κ E true v.1) :
    splicePair z v ∈ RawTest K hw hs ρ σ c η p μ κ E C level := by
  obtain ⟨x,a,b,r,s⟩ := z
  obtain ⟨y,a',b',r',s'⟩ := v
  change first K x.1 = first K y.1 at h₁
  change second K x.1 = second K y.1 at h₂
  change pair K hw hs c η p μ κ E true x = pair K hw hs c η p μ κ E true y at rays
  obtain ⟨eq,travel_eq,prog⟩ := splice_chord ht h₁ h₂
  obtain ⟨levels,gaps,_,hr,_,red,_,pr,_⟩ := hz
  obtain ⟨_,gaps',_,_,hs',_,blue,_,ps⟩ := hv
  have hit : pair K hw hs c η p μ κ E true x s' = travel K (x.1,b') := by
    rw [rays,travel_eq]
    exact blue
  have good : Gaps x.1 a b' σ :=
    ⟨gaps.1,gaps.2.1,by rw [eq]; exact gaps'.2.2.1,gaps'.2.2.2⟩
  have prog' : ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) x.1 s' := by
    rw [prog]
    exact ps
  refine ⟨levels,good,?_,hr,hs',red,hit,pr,prog'⟩
  apply spacing x.1 a b' r s' good hr.1 hs'.1 pr prog'
  · change pair K hw hs c η p μ κ E false x r = travel K (x.1,a) at red
    rw [← red]
    exact close he _ _ _ _ _ _ _ _ _ _ _
  rw [← hit]
  exact close he _ _ _ _ _ _ _ _ _ _ _

end
end Tame.Ray.Split
end

/-! ## SweepSplice -/
section

/-!
# A pinned scale array closed under interchanging hits

The construction retains the error tolerance and a station separation
for any two counted hits. The two representatives at the seam have the
same rays. Consequently every combination of the recorded colors at one
base is a record, with exactly its original signs on the curve.
-/
namespace Tame.Ray.Box
open Set Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

namespace ConeTest
variable (D : ConeTest K)

theorem side_of_curve {P : Set Space} (E : PlaneEquation P) {i j : Fin 6} {z w : D.S}
    (eq : K.curve (D.time z.val i) = K.curve (D.time w.val j)) (s : ℝ) :
    D.side E.H E.d z.val i s ↔ D.side E.H E.d w.val j s :=
  splice_sign eq (fun v => s * (E.H v - E.d))

private theorem frame_curve {z w : D.S} (eq : D.base z = D.base w)
    (i : Fin 6) (h₀ : i ≠ 0) (h₅ : i ≠ 5) :
    K.curve (D.time z.val i) = K.curve (D.time w.val i) := by
  have e : vertices K D.w z.val.1 = vertices K D.w w.val.1 := congrArg Subtype.val eq
  fin_cases i
  · exact False.elim (h₀ rfl)
  · exact congrFun e 1
  · exact congrFun e 3
  · exact congrFun e 2
  · exact congrFun e 0
  exact False.elim (h₅ rfl)

private theorem splice_time_first (z : TestPoint D.τ) :
    D.time z 0 = z.1.1.1.val + z.2.1.val := rfl

private theorem splice_time_last (z : TestPoint D.τ) :
    D.time z 5 = z.1.1.1.val + z.2.2.1.val := rfl

private theorem choose_pair
    (seam : ∀ j d u, D.E j (topEdge d,u) = D.E j (bottom d,u))
    (spacing : CrossSpacing K D.ρ D.τ D.σ D.η)
    (z w : D.S) (eq : D.base z = D.base w) :
    ∃ q : D.S, D.base q = D.base z ∧
      D.value false q.val = D.value false z.val ∧ D.value true q.val = D.value true w.val ∧
      K.curve (D.time q.val 0) = K.curve (D.time z.val 0) ∧
      K.curve (D.time q.val 5) = K.curve (D.time w.val 5) := by
  have e : vertices K D.w z.val.1 = vertices K D.w w.val.1 := congrArg Subtype.val eq
  have h₁ : first K z.val.1.1 = first K w.val.1.1 := congrFun e 0
  have h₂ : second K z.val.1.1 = second K w.val.1.1 := congrFun e 2
  have valid : splicePair z.val w.val ∈ D.S := raw_splice (z := z.val) (v := w.val)
    (hw := D.hw) (hs := D.hs) (c := D.c) (p := D.p) (μ := D.μ) (κ := D.κ)
    (E := D.E) (C := D.C) (level := D.level) D.ht D.he spacing z.property w.property
    h₁ h₂ (D.rayAt_vertices true seam e)
  refine ⟨⟨splicePair z.val w.val,valid⟩,Subtype.ext rfl,rfl,rfl,?_,?_⟩
  · rw [D.splice_time_first,D.splice_time_first]
    rfl
  rw [D.splice_time_last,D.splice_time_last]
  exact splice_shift (K := K) (x := z.val.1.1.1.val) (y := w.val.1.1.1.val) h₁ w.val.2.2.1.val

end ConeTest
namespace ScaleArray
open ConeTest

theorem spliced_of_spacing {A : ScaleArray K L} (seam : A.Seamed)
    (spacing : ∀ m n k, let D := A.test m n k
                        CrossSpacing K D.ρ D.τ D.σ D.η) : A.Spliced := by
  intro m n k E rev z w eq
  let D := A.test m n k
  cases rev
  · obtain ⟨q,hq,_,t,h₀,h₅⟩ := D.choose_pair (seam m n k) (spacing m n k) w z eq.symm
    have base := hq.trans eq.symm
    refine ⟨q,base,t,h₀,?_⟩
    intro i hi
    by_cases top : i = 5
    · subst i
      exact D.side_of_curve E h₅
    exact D.side_of_curve E (D.frame_curve base i hi top)
  obtain ⟨q,hq,f,_,h₀,h₅⟩ := D.choose_pair (seam m n k) (spacing m n k) z w eq
  refine ⟨q,hq,f,h₅,?_⟩
  intro i hi
  by_cases bot : i = 0
  · subst i
    exact D.side_of_curve E h₀
  exact D.side_of_curve E (D.frame_curve hq i bot hi)

end ScaleArray
end
end Tame.Ray.Box
end

/-! ## JDistinct -/
section

/-!
# The two distinct planar components give an intrexagon

The countable exclusions are chosen before the array. In a mixed arm
the paired scales force a collinear limiting frame. Such a limit gives two
anchors on opposite sides and hence equality of slopes on a neighborhood,
which is impossible for a record with just one active position.
-/
namespace Tame.Ray.Box
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem ScaleArray.same_of_failure (seam : A.Seamed) (splice : A.Spliced)
    (rate : A.Dyadic) (inc : FlatLimit.exclusions K ⊆ L) (no : ¬ Minor.HasCertificate K) :
    A.I = A.J := by
  by_contra ne
  obtain ⟨E,rev,x,y,t,h⟩ := Mixed.persistent_of_distinct A seam no ne
  obtain ⟨d,hd,long⟩ := longitudinal_bound A
  obtain ⟨m,samples,lift,bound⟩ :=
    ((h.samples seam splice no).and ((Mixed.Sweep.rows h).and long)).exists
  choose k p z sample acc using samples
  obtain ⟨v,row⟩ := lift k p z sample
  let Z (n) := reading A rev (p n) (z n)
  have valid (n) : Valid (A.p m) rev d A.margin A.upper (A.μ m n) (Z n) :=
    valid_reading A rev (p n) (z n) (bound _ _ _) (acc n) (sample n).base
      (sample n).station (sample n).before (sample n).after
  apply no
  apply row.finish h.mixed rate
  intro φ mono
  obtain ⟨r,u,c⟩ := row.extract hd mono valid
  by_cases dep : transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)}
  · let s : Limit (A.p m) rev (A.μ m) Z := ⟨φ ∘ r.φ,mono.comp r.mono,r.A,r.W,r.Z,r.a,r.v,r.g,
      r.ca,r.cw,r.cz,r.nonzero,r.order,r.tracks⟩
    obtain ⟨_,l,eq,away,good⟩ := s.flat_line (p := p) (z := z) dep
    obtain ⟨oi,oj⟩ := h.arm.outside t h.interior
    obtain ⟨f,D,X,b⟩ := c.flat_geometry h.mem_endpoints oi oj dep eq (fun a => away (inc a)) good
    obtain ⟨w,g,ep,en,test⟩ := c.flat_bracket_of b
    exact (c.unlocked test (fun n => (sample (φ n)).single) (c.flat_slopes h.mixed no test)).elim
  refine ⟨r,u,c,dep,?_⟩
  filter_upwards [(tendsto_pi_nhds.mp c.cv 0).eventually (c.flat h.mixed no dep)] with i hi
  have line := hi (row.data _).first
  rw [c.a] at line
  rw [← neg_sub]
  exact Submodule.neg_mem _ line

end
end Tame.Ray.Box
end

/-! ## CommonLoop -/
section

/-!
# Transferring the unknot by a single loop

The auxiliary loop may be anywhere in space and need not meet the knot.
Conjugating its unknot isotopy by the ambient chart relates its image to
the chart image of the round circle.
-/
namespace Tame
open Set

theorem PreservesRound.of_common_loop {H : Space ≃ₜ Space} {S : Set Space}
    (hS : IsUnknot S) (hHS : IsUnknot (H '' S)) : PreservesRound H :=
  (AmbientIsotopic.conjugate hS H).symm.trans hHS

end Tame
end

/-! ## PositiveBase -/
section

/-!
# Excluding negative ordinary coordinates over a positive mixed hit

If the mixed hit is nearer and admits a positive departure, every
column other than its own axis must be nonnegative. This conclusion
transfers to all records with the same four frame vertices and the same
ordinary hit, regardless of the new distance of the mixed hit.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot}

theorem side_iff_access (D : ConeTest K) {P : Set Space} (F : PlaneEquation P)
    (z : D.S) (i : Fin 6) (s : ℝ) :
    D.side F.H F.d z.val i s ↔ Access K F s (K.curve (D.time z.val i)) := by
  rw [access_curve]
  exact mem_closure_iff_frequently

end
end Tame.Ray.Box.Mixed
end

/-! ## CommonArc -/
section

/-!
# The two possible orders in a common planar section

Along the common arc, the order of the two frames leaves only
three angular labels for an active contact.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {P I : Set Space} {t : Fin 6 → ℝ} {L : Set (Set Space)}
    {A : ScaleArray K L} {m n k : ℕ}

/-- The direction is chosen so the four frame points occur in the
order W,Z,A,U after reading the frame in that direction. -/
def Band (K : Knot) (I : Set Space) (t : Fin 6 → ℝ) (rev : Bool) : Prop :=
  if rev then ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ I
  else ∀ s ∈ Icc (t 3) (t 1 + 1), K.curve s ∈ I

private theorem flat (hp : IsClosed P) (hi : SectionInterval K P I)
    {a b x : ℝ} (arc : ∀ s ∈ Icc a b, K.curve s ∈ I) (l : a < x) (r : x < b) :
    K.curve x ∉ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp]
  intro h
  apply h.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [lt_mem_nhds l,gt_mem_nhds r] with s ls sr
  exact hi.on_plane (arc s ⟨ls.le,sr.le⟩)

theorem labels (hp : IsClosed P) (hi : SectionInterval K P I) (ord : StrictMono t)
    (len : t 5 < t 0 + 1) {rev : Bool} (band : Band K I t rev) {i : Fin 6}
    (act : K.curve (t (modelToCyclic i)) ∈ K.activeImage P) :
    if rev then i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3 else i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5 := by
  cases rev
  · change ∀ s ∈ Icc (t 3) (t 1 + 1), K.curve s ∈ I at band
    have au := ord (by decide : (0 : Fin 6) < 1)
    have zd := ord (by decide : (4 : Fin 6) < 5)
    have wz := ord (by decide : (3 : Fin 6) < 4)
    have right := add_lt_add_left au 1
    have z := flat hp hi band wz (zd.trans (len.trans right))
    have d := flat hp hi band (wz.trans zd) (len.trans right)
    have a := flat hp hi band (wz.trans (zd.trans len)) right
    rw [K.periodic] at a
    exact ⟨by rintro rfl; exact z act, by rintro rfl; exact a act, by rintro rfl; exact d act⟩
  · change ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ I at band
    have middle (j) (l : (0 : Fin 6) < modelToCyclic j) (r : modelToCyclic j < 4) : i ≠ j := by
      rintro rfl
      exact flat hp hi band (ord l) (ord r) act
    exact ⟨middle 0 (by decide) (by decide), middle 1 (by decide) (by decide),
      middle 3 (by decide) (by decide)⟩

end
end Tame.Ray.Box.Common
end

/-! ## ArcContacts -/
section

/-!
# Endpoint contacts for a planar arc

Give the fixed endpoint a small positive weight. By compactness the strict
station inequalities persist at every zero of the weighted coordinate.
Choose a zero accessible from the positive side of the interval.
-/
namespace Tame.Arc
open Set Filter Topology

private theorem accessible_zero {r s : ℝ} {x : ℝ → ℝ} (cx : Continuous x)
    (pr : 0 < x r) (ns : x s < 0) :
    ∃ z ∈ uIoo r s, x z = 0 ∧ z ∈ closure {t | t ∈ uIoo r s ∧ 0 < x t} := by
  obtain ⟨z,hz,u,v⟩ := isPreconnected_closed_iff.mp isPreconnected_uIcc
    (closure {t | 0 < x t}) {t | x t ≤ 0} isClosed_closure (isClosed_le cx continuous_const)
    (fun t _ => (lt_or_ge 0 (x t)).imp (fun p => subset_closure p) id)
    ⟨r,left_mem_uIcc,subset_closure pr⟩ ⟨s,right_mem_uIcc,ns.le⟩
  have e : x z = 0 := le_antisymm v (closure_minimal
    (preimage_mono (f := x) Ioi_subset_Ici_self) (isClosed_Ici.preimage cx) u)
  have a : r ≠ z := fun eq => pr.ne' (eq.symm ▸ e)
  have b : s ≠ z := fun eq => ns.ne (eq.symm ▸ e)
  have i : z ∈ uIoo r s := by
    rcases mem_uIcc.mp hz with h|h
    · exact mem_uIoo_of_lt (h.1.lt_of_ne a) (h.2.lt_of_ne b.symm)
    exact mem_uIoo_of_gt (h.1.lt_of_ne b) (h.2.lt_of_ne a.symm)
  exact ⟨z,i,e,(show IsOpen (uIoo r s) from isOpen_Ioo).inter_closure ⟨i,u⟩⟩

theorem contacts_unordered {r s m : ℝ} (x f : ℝ → ℝ) (cx : Continuous x) (cf : Continuous f)
    (pr : 0 < x r) (ns : x s < 0)
    (ends : ∀ z ∈ uIcc r s, x z = 0 →
      0 < f z ∧ f z < m)
    (w g : ℝ) :
    ∃ z ∈ uIoo r s, ∃ β : ℝ, 0 < β ∧ β < 1 ∧ (1-β)*x z + β*g = 0 ∧
      0 < (1-β)*f z + β*w ∧ (1-β)*f z + β*w < m ∧ f z < m ∧
      (g = 0 → z ∈ closure {z' | z' ∈ uIoo r s ∧ 0 < x z'}) := by
  let X (b t : ℝ) := (1-b)*x t + b*g
  let F (b t : ℝ) := (1-b)*f t + b*w
  have a : Continuous (fun p : ℝ × ℝ => X p.1 p.2) := by unfold X; fun_prop
  have b : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by unfold F; fun_prop
  have good : ∀ᶠ β in 𝓝 (0:ℝ), ∀ z ∈ uIcc r s, X β z = 0 →
      0 < F β z ∧ F β z < m ∧ f z < m := by
    apply eventually_on_uIcc tendsto_const_nhds tendsto_const_nhds
    intro z hz
    rw [← nhds_prod_eq]
    by_cases e : x z = 0
    · obtain ⟨l,h⟩ := ends z hz e
      have d := (cf.comp continuous_snd).tendsto ((0:ℝ),z)
      have k := b.tendsto ((0:ℝ),z)
      filter_upwards [k.eventually_const_lt (show 0 < F 0 z by simpa [F] using l),
        k.eventually_lt_const (show F 0 z < m by simpa [F] using h),
        d.eventually_lt_const h] with p u v y _
      exact ⟨u,v,y⟩
    filter_upwards [(a.tendsto ((0:ℝ),z)).eventually_ne (by simpa [X] using e)] with p u v
    exact (u v).elim
  have t (z) : Tendsto (fun β => X β z) (𝓝[>] 0) (𝓝 (x z)) := by
    have ct : Continuous (fun β => X β z) := by unfold X; fun_prop
    simpa [X] using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have signs := ((t r).eventually_const_lt pr).and ((t s).eventually_lt_const ns)
  have small : ∀ᶠ β : ℝ in 𝓝[>] 0, β ∈ Ioo 0 1 :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  obtain ⟨β,⟨p,k⟩,⟨q,l⟩,hβ⟩ := (small.and (signs.and (good.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨z,i,h,j⟩ := accessible_zero (x := X β) (by unfold X; fun_prop) q l
  obtain ⟨l₁,l₂,l₃⟩ := hβ z (uIoo_subset_uIcc_self i) h
  refine ⟨z,i,β,p,k,h,l₁,l₂,l₃,fun e => closure_mono ?_ j⟩
  rintro y ⟨hy,v⟩
  refine ⟨hy,pos_of_mul_pos_right ?_ (sub_pos.mpr k).le⟩
  simpa [X,e] using v

end Tame.Arc
end

/-! ## ArcOff -/
section

/-!
# Transverse motion when the endpoint is off the axis

Subtract the station and transverse components of H so that the resulting
form vanishes on V−A and W−A while retaining its value on the normal.
The crossing relation then forces the form to vanish on Z−A.
-/
namespace Tame.Arc

theorem off {A V Z W n : Space} {H X F : Space →ₗ[ℝ] ℝ} {y β : ℝ}
    (b1 : β < 1) (cross : (1-y) • A + y • V = (1-β) • Z + β • W)
    (fv : F (V-A) = 1) (xv : X (V-A) = 0) (xw : X (W-A) ≠ 0)
    (fn : F n = 0) (xn : X n = 0) (hn : H n = 1) :
    ∃ M : Space →ₗ[ℝ] ℝ, M n = 1 ∧ M (Z-A) = 0 ∧ M (W-A) = 0 ∧ M (V-A) = 0 := by
  let N := H - H (V-A) • F
  let M := N - (N (W-A) / X (W-A)) • X
  have nv : N (V-A) = 0 := by
    simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, fv, smul_eq_mul, mul_one, sub_self]
  have mv : M (V-A) = 0 := by
    simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, nv, xv, smul_zero, sub_zero]
  have mw : M (W-A) = 0 := by
    simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ xw, sub_self]
  have mn : M n = 1 := by
    simp only [M, N, LinearMap.sub_apply, LinearMap.smul_apply, hn, fn, xn, smul_zero, sub_zero]
  have rel : y • (V-A) = (1-β) • (Z-A) + β • (W-A) := by
    calc
      _ = (1-y) • A + y • V - A := by module
      _ = _ := by rw [cross]; module
  have mz : M (Z-A) = 0 := by
    have h := congrArg M rel
    rw [map_smul, mv, smul_zero, map_add, map_smul, map_smul, mw, smul_zero,
      add_zero, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_pos.mpr b1).ne'
  exact ⟨M,mn,mz,mw,mv⟩

end Tame.Arc
end

/-! ## ArcSpan -/
section

/-!
# Full dimension at a piercing

A lies off the plane of T,S,Z. Within that plane F separates Z from
the line TS. The signed row of S puts all three
independent differences in the frame used by the triangle test.
-/
namespace Tame.Arc
open Triangle

theorem full_span {A T S Z W : Space} {H F G : Space →ₗ[ℝ] ℝ} {d e : ℝ}
    (ha : H A ≠ d) (ht : H T = d) (hs : H S = d) (hz : H Z = d)
    (ft : F T = e) (fs : F S = e) (fz : F Z ≠ e) (gt : G S ≠ G T)
    {r : Coeff} (nr : Normal r) (ev : point A T Z W r = S) :
    Submodule.span ℝ {T-A,Z-A,W-A} = ⊤ := by
  let M := Submodule.span ℝ {T-A,Z-A,W-A}
  have t : T-A ∈ M := Submodule.subset_span (by simp)
  have u : Z-A ∈ M := Submodule.subset_span (by simp)
  have srel : S-A ∈ M := by
    rw [← ev,point_sub _ _ _ _ nr]
    exact Submodule.mem_span_triple.mpr ⟨_,_,_,rfl⟩
  have ne : S-T ≠ 0 := sub_ne_zero.mpr fun h => gt (congrArg G h)
  have sep : Z-T ∉ Submodule.span ℝ {S-T} :=
    off_span F (by simp [fs,ft]) (by rw [map_sub,ft]; exact sub_ne_zero.mpr fz)
  exact span_with_normal (H := H) (by rw [map_sub,ht]; exact sub_ne_zero.mpr ha.symm)
    (by simp [hs,ht]) (by simp [hz,ht]) ne sep t
    (by simpa using M.sub_mem srel t) (by simpa using M.sub_mem u t)

end Tame.Arc
end

/-! ## ArcWeights -/
section

/-!
# Positive weights for a chord piercing the lifted triangle

An intersection at station m lies strictly inside the edge from y to 1.
Increase the third vertex's weight from zero, retaining a strict intersection
with the chord in the planar projection. The height equations now determine
two endpoint heights of opposite signs.
-/
namespace Tame.Arc
open Filter Topology

theorem weights {y m β g w a b : ℝ}
    (hy : 0 < y) (ym : y < m) (hm : m < 1) (pb : 0 < β)
    (pa : 0 < a) (nb : b < 0) :
    ∃ q r l j u v : ℝ, 0 < q ∧ q < 1 ∧ 0 < r ∧ 0 < l ∧ 0 < j ∧ 0 < u ∧ v < 0 ∧
      r + l + j = 1 ∧ (1-y)*u + y*v = β ∧ r*β + l + j*v = 0 ∧
      m = r*y + l*w + j ∧ (1-q)*a + q*b = l*g := by
  let q (l : ℝ) := (a-l*g)/(a-b)
  let j (l : ℝ) := (m - y - l*(w-y))/(1-y)
  let r (l : ℝ) := 1-l-j l
  have ab : 0 < a-b := sub_pos.mpr (nb.trans pa)
  have dy : 0 < 1-y := sub_pos.mpr (ym.trans hm)
  have eq (l : ℝ) : q l * (a-b) = a-l*g := div_mul_cancel₀ _ ab.ne'
  have ej (l : ℝ) : j l * (1-y) = m - y - l*(w-y) :=
    div_mul_cancel₀ _ dy.ne'
  have q0 : 0 < q 0 := div_pos (by simpa using pa) ab
  have q1 : q 0 < 1 := (div_lt_one ab).mpr (by linarith only [nb])
  have j0 : j 0 = (m-y)/(1-y) := by simp only [j,zero_mul,sub_zero]
  have pj : 0 < j 0 := j0.symm ▸ div_pos (sub_pos.mpr ym) dy
  have pr : 0 < r 0 := by
    simp only [r,j0,sub_zero]
    exact sub_pos.mpr ((div_lt_one dy).mpr (sub_lt_sub_right hm y))
  have cq : Continuous q := (continuous_const.sub (continuous_id.mul continuous_const)).div_const _
  have cj : Continuous j := (continuous_const.sub (continuous_id.mul continuous_const)).div_const _
  have cr : Continuous r := (continuous_const.sub continuous_id).sub cj
  have ok : ∀ᶠ l in 𝓝 (0:ℝ), 0 < q l ∧ q l < 1 ∧ 0 < r l ∧ 0 < j l :=
    ((cq.tendsto 0).eventually_const_lt q0).and
      (((cq.tendsto 0).eventually_lt_const q1).and
        (((cr.tendsto 0).eventually_const_lt pr).and ((cj.tendsto 0).eventually_const_lt pj)))
  obtain ⟨l,⟨ql,qu,rl,jl⟩,hl⟩ := ((ok.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  change 0 < l at hl
  let v := -(r l*β+l)/j l
  let u := (β-y*v)/(1-y)
  have nv : v < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos (mul_pos rl pb) hl)) jl
  have pu : 0 < u := div_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg hy nv).trans pb)) dy
  refine ⟨q l,r l,l,j l,u,v,ql,qu,rl,hl,jl,pu,nv,?_,?_,?_,?_,?_⟩
  · dsimp [r]; ring
  · rw [mul_comm (1-y), show u*(1-y) = β-y*v from div_mul_cancel₀ _ dy.ne', sub_add_cancel]
  · rw [mul_comm (j l), show v*j l = -(r l*β+l) from div_mul_cancel₀ _ jl.ne', add_neg_cancel]
  · dsimp only [r]
    linear_combination -(ej l)
  · linear_combination -(eq l)

end Tame.Arc
end

/-! ## MoveTip -/
section

/-!
# Resolving a crossing by moving the first vertex

Move the first vertex by a small multiple of the given normal.
The same signed height test as for motion of the opposite edge
allows any sufficiently small step of the indicated sign.
-/
namespace Tame.Arc
open Triangle Filter Topology

theorem move_tip {A T S Z W V n : Space}
    (span : Submodule.span ℝ {T-A,Z-A,W-A} = ⊤)
    (good : markerReady (coeff A T Z W S) (coeff A T Z W V))
    {H : Space →ₗ[ℝ] ℝ} (hn : H n = 1)
    (hz : H (Z-A) = 0) (hw : H (W-A) = 0) (hv : H (V-A) = 0)
    {δ : ℝ} (pd : 0 < δ) :
    ∃ x : ℝ, 0 < δ+x ∧ Minor.Certified ![A+x • n,T,S,Z,W,V] := by
  have ht : H (T-A) ≠ 0 := by
    intro h
    have mem : n ∈ Submodule.span ℝ {T-A,Z-A,W-A} := by rw [span]; exact Submodule.mem_top
    obtain ⟨i,k,b,e⟩ := Submodule.mem_span_triple.mp mem
    exact zero_ne_one (by simpa only [←e,map_add,map_smul,h,hz,hw,smul_zero,add_zero] using hn)
  let x (t : ℝ) := -t * H (T-A)
  have cx : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    simpa [x] using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Set.Ioi 0))).neg.mul_const (H (T-A))
  have ca : Tendsto (fun t => A + x t • n) (𝓝[>] 0) (𝓝 A) := by
    simpa only [zero_smul,add_zero] using (cx.smul_const n).const_add A
  have test := triangle_resolution span good ca tendsto_const_nhds H (H A)
    (sub_eq_zero.mp (by rwa [←map_sub])) (sub_eq_zero.mp (by rwa [←map_sub]))
  have dx : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < δ + x t :=
    (cx.const_add δ).eventually_const_lt (by simpa using pd)
  obtain ⟨t,pt,dp,resolve⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (dx.and test)).exists
  refine ⟨x t,dp,resolve (.inr ⟨sub_eq_zero.mp (by rwa [←map_sub]),?_⟩)⟩
  rw [map_add,map_smul,hn,smul_eq_mul,mul_one,add_sub_cancel_left,← map_sub]
  exact (show H (T-A) * x t = -(t * H (T-A)^2) by unfold x; ring).trans_lt
    (neg_neg_of_pos (mul_pos pt (sq_pos_of_ne_zero ht)))

end Tame.Arc
end

/-! ## ArcLift -/
section

/-!
# Lifting a crossing on a planar arc

The weight β of W in the crossing is free if W lies on the axis.
Otherwise the projection determines it. Assign unit height to W in
both cases. The two remaining heights solve the same two linear
equations, one for the crossing and one for the piercing.
-/
namespace Tame.Arc
open Set
noncomputable section

private theorem intersections {U T S Z W V n : Space} {H F X : Space →ₗ[ℝ] ℝ}
    (sep : ∀ a b : Space, F a = F b → X a = X b → H a = H b → a = b)
    {d : ℝ} (hu : H U = d) (ht : H T = d) (hs : H S = d)
    (hz : H Z = d) (hw : H W = d) (hv : H V = d)
    (hn : H n = 1) (fn : F n = 0) (xn : X n = 0)
    (fv : F (V-U) = 1) (xv : X (V-U) = 0)
    {β y q r l j a b : ℝ}
    (cy : (1-β)*F (Z-U) + β*F (W-U) = y)
    (cx : (1-β)*X (Z-U) + β*X (W-U) = 0)
    (sum : r+l+j=1) (height : (1-y)*a+y*b=β) (zero : r*β+l+j*b=0)
    (pf : (1-q)*F (T-U)+q*F (S-U)=r*y+l*F (W-U)+j)
    (px : (1-q)*X (T-U)+q*X (S-U)=l*X (W-U)) :
    (1-y) • (U+a • n) + y • (V+b • n) = (1-β) • Z + β • (W+n) ∧
    (1-q) • T + q • S = r • ((1-β) • Z + β • (W+n)) + l • (W+n) + j • (V+b • n) := by
  -- Subtract the coordinate at U from every vertex. Both weight sums are one.
  let A := U + a • n
  let B := V + b • n
  let C := W + n
  let Q := (1-β) • Z + β • C
  have pair (L : Space →ₗ[ℝ] ℝ) (k : ℝ)
      (l₁ : (1-y)*L (A-U) + y*L (B-U) = k)
      (l₂ : (1-β)*L (Z-U) + β*L (C-U) = k)
      (l₃ : (1-q)*L (T-U) + q*L (S-U) =
        r*k + l*L (C-U) + j*L (B-U)) :
      L ((1-y) • A + y • B) = L Q ∧
      L ((1-q) • T + q • S) = L (r • Q + l • C + j • B) := by
    have e : L (Q-U) = k := (Triangle.chord_coord L U Z C β).trans l₂
    constructor <;> apply (sub_left_inj (a := L U)).mp <;> rw [← map_sub,← map_sub]
    · exact ((Triangle.chord_coord L U A B y).trans l₁).trans e.symm
    rw [Triangle.chord_coord,Triangle.triangle_coord _ _ _ _ _ sum,e,l₃]
  simp only [map_sub] at fv xv cy cx pf px
  have ff := pair F y (by simp [A,B,fn,fv]) (by simpa [C,fn] using cy) (by simpa [C,B,fn,fv] using pf)
  have xx := pair X 0 (by simp [A,B,xn,xv]) (by simpa [C,xn] using cx) (by simpa [C,B,xn,xv] using px)
  have hh := pair H β (by simpa [A,B,hu,hv,hn] using height) (by simp [C,hz,hw,hu,hn])
    (by simpa [B,C,ht,hs,hv,hw,hu,hn] using zero.symm)
  exact ⟨sep _ _ ff.1 xx.1 hh.1,sep _ _ ff.2 xx.2 hh.2⟩

/-- An off-axis endpoint allows a change of the height at U. For an
on-axis endpoint, the contact Z moves on the original arc instead. -/
theorem lifted {U T S W V n : Space} {H F X : Space →ₗ[ℝ] ℝ}
    {f : ℝ → Space} {z : ℝ} {J : Set ℝ} (cf : Continuous f) (zj : z ∈ J)
    (sep : ∀ a b : Space, F a = F b → X a = X b → H a = H b → a = b)
    {d : ℝ} (hu : H U = d) (ht : H T = d) (hs : H S = d)
    (hz : H (f z) = d) (hw : H W = d) (hv : H V = d)
    (hn : H n = 1) (fn : F n = 0) (xn : X n = 0)
    (fv : F (V-U) = 1) (xv : X (V-U) = 0)
    (pt : 0 < X (T-U)) (ns : X (S-U) < 0)
    {m β y : ℝ} (st : F (T-U) = m) (ss : F (S-U) = m) (sz : F (f z-U) < m)
    (hy : 0 < y) (ym : y < m) (hm : m < 1) (pb : 0 < β) (b1 : β < 1)
    (cy : (1-β)*F (f z-U) + β*F (W-U) = y)
    (cx : (1-β)*X (f z-U) + β*X (W-U) = 0)
    (approach : X (W-U) = 0 → z ∈ closure {i | i ∈ J ∧ 0 < X (f i-U)}) :
    ∃ a b : ℝ, 0 < a ∧ b < 0 ∧ ∃ z' ∈ J,
      Minor.Certified ![U+a • n,T,S,f z',W+n,V+b • n] := by
  obtain ⟨q,r,l,j,a,b,pq,q1,pr,pl,pj,pa,nb,sum,height,zero,pf,px⟩ :=
    weights (g := X (W-U)) (w := F (W-U)) hy ym hm pb pt ns
  obtain ⟨cr,pi⟩ := intersections sep hu ht hs hz hw hv hn fn xn fv xv cy cx sum height zero
    (by rw [st,ss,← add_mul,sub_add_cancel,one_mul,pf]) px
  obtain ⟨v,d',core,nv,nd,zv,zd,ev,ed⟩ :=
    Triangle.crossing_rows hy (ym.trans hm) pb b1 pq pr pl pj sum cr pi
  rw [map_sub] at st ss sz
  have eT := sub_eq_iff_eq_add.mp st
  have eS := sub_eq_iff_eq_add.mp ss
  have eZ := (sub_lt_iff_lt_add.mp sz).ne
  rw [map_sub] at pt ns
  have ga := ((sub_neg.mp ns).trans (sub_pos.mp pt)).ne
  have ha : H (U+a • n) ≠ d := by simp [hu,hn,pa.ne']
  have span := full_span ha ht hs hz eT eS eZ ga nv ev
  have good : Triangle.markerReady
      (Triangle.coeff (U+a • n) T (f z) (W+n) S)
      (Triangle.coeff (U+a • n) T (f z) (W+n) (V+b • n)) := by
    rw [Triangle.coeff_unique span nv ev,Triangle.coeff_unique span nd ed]
    exact Triangle.ready_of_height core (zv.symm ▸ div_pos (sub_pos.mpr q1) pq) zd
  have xt : 0 < X (T-(U+a • n)) := by simpa [map_sub,xn] using pt
  have way : X (W+n-(U+a • n)) = X (W-U) := by simp [map_sub,xn]
  have VX : X (V+b • n-(U+a • n)) = 0 := by simpa [map_sub,xn] using xv
  by_cases on : X (W-U) = 0
  · have access : z ∈ closure {i | i ∈ J ∧ 0 < X (T-(U+a • n))*X (f i-(U+a • n))} := by
      refine closure_mono ?_ (approach on)
      rintro i ⟨hi,pi⟩
      exact ⟨hi,mul_pos xt (by simpa [map_sub,xn] using pi)⟩
    exact ⟨a,b,pa,nb,Directions.resolve_crossing span good X VX (way.trans on) cf rfl access⟩
  · have VF : F (V+b • n-(U+a • n)) = 1 := by simpa [map_sub,fn] using fv
    obtain ⟨_,mn,mz,mw,mv⟩ := off b1 cr VF VX (way ▸ on : X (W+n-(U+a • n)) ≠ 0) fn xn hn
    obtain ⟨h,hh,hex⟩ := move_tip span good mn mz mw mv pa
    exact ⟨a+h,b,hh,nb,z,zj,by rwa [add_smul,←add_assoc]⟩

end
end Tame.Arc
end

/-! ## ArcRealize -/
section

/-!
# Realizing the lifted arc in either traversal order

The crossing test reads the vertices as U,T,S,Z,W,V.  In forward
parameter order this list starts at W and runs backwards. In the other
orientation it starts at V and runs forwards. All three nonzero heights
are realized on the original curve after one common rescaling.
-/

namespace Tame
open Filter Topology
noncomputable section

namespace Arc

/-- Realize two positive and one negative endpoint heights at the six
original parameter neighborhoods. The other three points stay planar. -/
theorem realize {K : Knot} {w z s t u v : ℝ}
    (ord : (w < z ∧ z < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w+1) ∨
      (v < u ∧ u < t ∧ t < s ∧ s < z ∧ z < w ∧ w < v+1))
    (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (n : Space) (hn : H n = 1)
    (hw : H (K.curve w) = d) (hz : H (K.curve z) = d) (hs : H (K.curve s) = d)
    (ht : H (K.curve t) = d) (hu : H (K.curve u) = d) (hv : H (K.curve v) = d)
    (pw : ∃ᶠ x in 𝓝 w, d < H (K.curve x)) (pu : ∃ᶠ x in 𝓝 u, d < H (K.curve x))
    (nv : ∃ᶠ x in 𝓝 v, H (K.curve x) < d) {a b : ℝ} (pa : 0 < a) (nb : b < 0)
    (hex : Minor.Certified ![K.curve u + a • n,K.curve t,K.curve s,K.curve z,
      K.curve w + n,K.curve v + b • n]) : Minor.HasCertificate K := by
  let τ := ![u,t,s,z,w,v]
  let h := ![a,0,0,0,1,b]
  let p := fun i => K.curve (τ i) + h i • n
  let P := ![K.curve u + a • n,K.curve t,K.curve s,K.curve z,K.curve w + n,K.curve v + b • n]
  have fixed {t} (ht : H (K.curve t) = d) :
      K.curve t + (0:ℝ) • n = K.curve t ∧ H (K.curve t) = d ∧
      ((0:ℝ) ≠ 0 → ∃ᶠ x in 𝓝 t, 0 < (H (K.curve x) - d) * (0:ℝ)) :=
    ⟨by simp,ht,fun h => (h rfl).elim⟩
  have data : ∀ i, p i = P i ∧ H (K.curve (τ i)) = d ∧
      (h i ≠ 0 → ∃ᶠ x in 𝓝 (τ i), 0 < (H (K.curve x) - d) * h i) := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨⟨rfl,hu,fun _ => pu.mono fun _ lt => mul_pos (sub_pos.mpr lt) pa⟩,
      fixed ht,fixed hs,fixed hz,
      ⟨congrArg (K.curve w + ·) (one_smul ℝ n),hw,fun _ =>
        pw.mono fun _ lt => mul_pos (sub_pos.mpr lt) one_pos⟩,
      rfl,hv,fun _ => nv.mono fun _ lt => mul_pos_of_neg_of_neg (sub_neg.mpr lt) nb⟩
  have lifted : Minor.Certified p := by
    rw [show p = P from funext fun i => (data i).1]
    exact hex
  have use_order (φ : Fin 6 → Fin 6) (asc : StrictMono (τ ∘ φ))
      (len : τ (φ 5) < τ (φ 0) + 1) (knot : Minor.Certified (p ∘ φ)) :
      Minor.HasCertificate K :=
    Realization.realize_lift K (τ ∘ φ) asc len H d n hn (fun i => (data (φ i)).2.1) (h ∘ φ)
      (fun i => (data (φ i)).2.2) knot
  rcases ord with ⟨wz,zs,st,tu,uv,vw⟩ | ⟨vu,ut,ts,sz,zw,wv⟩
  · exact use_order (fun i => -i+4) (six_increasing wz zs st tu uv) vw (lifted.rotate 4).reverse
  · exact use_order (fun i => i+5) (six_increasing vu ut ts sz zw) wv (lifted.rotate 5)

end Arc
end
end Tame
end

/-! ## ArcReplacement -/
section

/-!
# Replacing an endpoint along a planar arc

Take the station to be constant on the chord ST. The bounds hold
at every contact of the arc RS with the axis. There may be a whole
interval of contacts and arbitrarily many components.
-/
namespace Tame.Arc
open Set Filter Topology
noncomputable section

def Across (w r s t u v : ℝ) : Prop :=
  (w < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w+1) ∨
  (v < u ∧ u < t ∧ t < s ∧ s < r ∧ r < w ∧ w < v+1)

theorem Across.between {w r s t u v : ℝ} (h : Across w r s t u v) :
    t ∈ uIcc w u ∧ s ∈ uIcc w u ∧ uIoo r s ⊆ uIcc w u ∧
    ∀ z ∈ uIoo r s, Across w z s t u v := by
  rcases h with ⟨wr,rs,st,tu,uv,vw⟩ | ⟨vu,ut,ts,sr,rw,wv⟩
  · have ws := wr.trans rs
    have su := st.trans tu
    rw [uIoo_of_lt rs,uIcc_of_le (ws.trans su).le]
    exact ⟨⟨(ws.trans st).le,tu.le⟩,⟨ws.le,su.le⟩,
      fun i hi => ⟨(wr.trans hi.1).le,(hi.2.trans (st.trans tu)).le⟩,
      fun z hz => Or.inl ⟨wr.trans hz.1,hz.2,st,tu,uv,vw⟩⟩
  · have us := ut.trans ts
    have sw := sr.trans rw
    rw [uIoo_comm r s,uIoo_of_lt sr,uIcc_of_ge (us.trans sw).le]
    exact ⟨⟨ut.le,(ts.trans sw).le⟩,⟨us.le,sw.le⟩,
      fun i hi => ⟨((ut.trans ts).trans hi.1).le,(hi.2.trans rw).le⟩,
      fun z hz => Or.inr ⟨vu,ut,ts,hz.1,hz.2.trans rw,wv⟩⟩

def coord (K : Knot) (L : Space →ₗ[ℝ] ℝ) (u t : ℝ) : ℝ :=
  L (K.curve t - K.curve u)

theorem coord_continuous (K : Knot) (L : Space →ₗ[ℝ] ℝ) (u : ℝ) :
    Continuous (coord K L u) :=
  L.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)

/-- The two endpoints of the planar arc admit positive departures, and the
outside point V admits negative departures. Reversing the normal reverses
all three signs. F measures station and X measures the side of UV. -/
structure Ends (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d w u v : ℝ) : Prop where
  planar : ∀ i ∈ uIcc w u, H (K.curve i) = d
  planeV : H (K.curve v) = d
  posW : ∃ᶠ i in 𝓝 w, d < H (K.curve i)
  posU : ∃ᶠ i in 𝓝 u, d < H (K.curve i)
  negV : ∃ᶠ i in 𝓝 v, H (K.curve i) < d

theorem replacement {K : Knot} {H X F : Space →ₗ[ℝ] ℝ} {d w u v r s t m : ℝ}
    (ends : Ends K H d w u v) (ord : Across w r s t u v)
    (fv : coord K F u v = 1) (xv : coord K X u v = 0)
    (pr : 0 < coord K X u r) (ns : coord K X u s < 0)
    (pt : 0 < coord K X u t) (hm : m < 1)
    (ct : coord K F u t = m) (cs : coord K F u s = m)
    (contact : ∀ z ∈ uIcc r s, coord K X u z = 0 → 0 < coord K F u z ∧ coord K F u z < m) :
    Minor.HasCertificate K := by
  let x := coord K X u
  let f := coord K F u
  obtain ⟨ht,hs,sub,order⟩ := ord.between
  obtain ⟨z,hz,β,pb,b1,cx,hy,ym,sz,ap⟩ := contacts_unordered x f
    (coord_continuous K X u) (coord_continuous K F u) pr ns contact (f w) (x w)
  have hu := ends.planar u right_mem_uIcc
  have hw := ends.planar w left_mem_uIcc
  have hn : H ≠ 0 := by
    intro zero
    obtain ⟨i,hi⟩ := ends.posU.exists
    rw [zero,LinearMap.zero_apply] at hu hi
    exact hi.ne hu.symm
  have hv : H (K.curve v - K.curve u) = 0 := by rw [map_sub,ends.planeV,hu,sub_self]
  have ht' : H (K.curve t - K.curve u) = 0 := by rw [map_sub,ends.planar t ht,hu,sub_self]
  obtain ⟨n,hn',xn,fn,sep⟩ := axes (X := X) (F := F) hn hv ht' xv pt fv
  obtain ⟨a,b,pa,nb,z',hz',hex⟩ := lifted (f := K.curve) (J := uIoo r s)
    K.continuous hz sep hu (ends.planar t ht) (ends.planar s hs)
    (ends.planar z (sub hz)) hw ends.planeV hn' fn xn fv xv pt ns ct cs sz
    hy ym hm pb b1 rfl cx ap
  exact realize (w := w) (z := z') (s := s) (t := t) (u := u) (v := v)
    (order z' hz') H d n hn' hw (ends.planar z' (sub hz')) (ends.planar s hs)
    (ends.planar t ht) hu ends.planeV ends.posW ends.posU ends.negV pa nb hex

end
end Tame.Arc
end

/-! ## CanonicalSection -/
section

/-!
# A full lift of a section with positive departures at both ends

Cut the parameter circle at one off-plane point. Inside the resulting
closed turn the section has a first and a last occurrence. Every lift
between them stays in the section, and every point has such a lift.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

structure FullArc (K : Knot) (P I : Set Space) (E : PlaneEquation P) (a b : ℝ) : Prop where
  lt : a < b
  short : b < a+1
  arc : ∀ s ∈ Icc a b, K.curve s ∈ I
  cover : ∀ t, K.curve t ∈ I → ∃ u ∈ Icc a b, K.curve u = K.curve t
  start : ∃ᶠ s in 𝓝 a, E.d < E.H (K.curve s)
  stop : ∃ᶠ s in 𝓝 b, E.d < E.H (K.curve s)

/-- Lift the whole section with both departure signs on its chosen side. -/
theorem canonical (A : ScaleArray K L) (E : PlaneEquation A.P)
    (both : ∀ r, ArmEnd K E.H E.d A.I r) :
    ∃ a b, FullArc K A.P A.I E a b := by
  obtain ⟨_,_,_,_,_,sg,_⟩ := A.both 0 E 1 one_ne_zero
  rw [side_iff_access,access_curve] at sg
  obtain ⟨x,hx⟩ := sg.exists
  have off : K.curve x ∉ A.I := by
    intro on
    have p := A.pin.left.on_plane on
    rw [E.plane] at p
    change E.H (K.curve x) = E.d at p
    simp [p] at hx
  obtain ⟨a,b,xa,ab,bx,eq,start,stop⟩ :=
    A.pin.left.cuts (listed_closed A.pin.listed) off (both false) (both true)
  refine ⟨a,b,ab,bx.trans (add_lt_add_left xa 1),?_,?_,
    start.mono fun _ h => h.2, stop.mono fun _ h => h.2⟩
  · exact fun s hs => eq.symm ▸ mem_image_of_mem _ hs
  intro t ht
  rw [eq] at ht
  exact ht

end
end Tame.Ray.Box.Common
end

/-! ## FullArcOrder -/
section

/-!
# One choice of the two endpoints for all the records

The positive endpoint U is the actual end of the lifted planar interval.
The first frame point R is strictly interior since the other two signed
points have used up the active positions. Lift V into the complementary gap.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {P I : Set Space} {E : PlaneEquation P} {a b u r s t v : ℝ}
    {rev : Bool}

theorem FullArc.terminal (h : FullArc K P I E a b) (sec : SectionInterval K P I)
    (hu : K.curve u ∈ I) (inc : Incoming K E.H E.d u (!rev)) :
    K.curve (if rev then a else b) = K.curve u := by
  obtain ⟨y,⟨ay,yb⟩,eq⟩ := h.cover u hu
  have pos := (inc.shift eq.symm).1
  rw [show u+(y-u) = y by ring] at pos
  have on (x) (hx : x ∈ Icc a b) : E.H (K.curve x) = E.d := by
    have p := sec.on_plane (h.arc _ hx)
    rw [E.plane] at p
    exact p
  cases rev
  · rcases yb.eq_or_lt with e|lt
    · subst y; exact eq
    obtain ⟨x,⟨xy,up⟩,xb⟩ := (pos.and_eventually (gt_mem_nhds lt)).exists
    exact (up.ne' (on x ⟨ay.trans (show y < x from xy).le,xb.le⟩)).elim
  rcases ay.eq_or_lt with e|lt
  · subst y; exact eq
  obtain ⟨x,⟨xy,up⟩,ax⟩ := (pos.and_eventually (lt_mem_nhds lt)).exists
  exact (up.ne' (on x ⟨ax.le,(show x < y from xy).le.trans yb⟩)).elim

private theorem FullArc.interior (h : FullArc K P I E a b) (sec : SectionInterval K P I)
    (hr : K.curve r ∈ I) (inactive : K.curve r ∉ K.activeImage P)
    (win : (b-1 < r ∧ r < b) ∨ (a < r ∧ r < a+1)) : r ∈ Ioo a b := by
  obtain ⟨y,⟨ay,yb⟩,eq⟩ := h.cover r hr
  have short := h.short
  have e := knot_eq_of_close K eq (by rcases win with h|h <;> linarith)
    (by rcases win with h|h <;> linarith)
  subst y
  have bad (pos : ∃ᶠ x in 𝓝 r, E.d < E.H (K.curve x)) : False :=
    inactive ((active_iff_access (E := E) (sec.on_plane hr) (mem_range_self _)).mpr
      (.inl (access_curve.mpr (by simpa using pos))))
  refine ⟨ay.lt_of_ne ?_,yb.lt_of_ne ?_⟩
  · rintro rfl
    exact bad h.start
  rintro rfl
  exact bad h.stop

def initialTime (rev : Bool) (a b : ℝ) := if rev then b else a
def finalTime (rev : Bool) (a b : ℝ) := if rev then a else b

theorem FullArc.across (h : FullArc K P I E a b) (sec : SectionInterval K P I)
    (hr : K.curve r ∈ I) (inactive : K.curve r ∉ K.activeImage P)
    (per : ∀ l, K.curve (l + (finalTime rev a b - u)) = K.curve l)
    (out : K.curve v ∉ I) (plane : K.curve v ∈ P) (neg : Access K E (-1) (K.curve v))
    (ord : if rev then v < u ∧ u < t ∧ t < s ∧ s < r ∧ r < v+1
           else r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < r+1) :
    let d := finalTime rev a b - u
    Arc.Ends K E.H E.d (initialTime rev a b) (finalTime rev a b) (v+d) ∧
    Arc.Across (initialTime rev a b) (r+d) (s+d) (t+d) (finalTime rev a b) (v+d) := by
  intro d
  have on (z) (hz : z ∈ Icc a b) : E.H (K.curve z) = E.d := by
    have p := sec.on_plane (h.arc _ hz)
    rw [E.plane] at p
    exact p
  have iv : K.curve (v+d) ∉ I := by rwa [per]
  have ir : K.curve (r+d) ∈ I := by rwa [per]
  have ia : K.curve (r+d) ∉ K.activeImage P := by rwa [per]
  have vOn : E.H (K.curve (v+d)) = E.d := by rw [per]; rw [E.plane] at plane; exact plane
  have vNeg : ∃ᶠ z in 𝓝 (v+d), E.H (K.curve z) < E.d := by
    rw [← per v] at neg
    simpa [access_curve] using neg
  constructor
  · cases rev
    · exact ⟨by rw [show uIcc (initialTime false a b) (finalTime false a b) = Icc a b from
          uIcc_of_le h.lt.le]; exact on,vOn,h.start,h.stop,vNeg⟩
    exact ⟨by rw [show uIcc (initialTime true a b) (finalTime true a b) = Icc a b from
          uIcc_of_ge h.lt.le]; exact on,vOn,h.stop,h.start,vNeg⟩
  have eq : u+d = finalTime rev a b := add_sub_cancel _ _
  cases rev
  · change u+d = b at eq
    change r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < r+1 at ord
    have inside := h.interior sec ir ia (Or.inl ⟨by linarith,by linarith⟩)
    have lt : v+d < a+1 := by
      by_contra! bad
      apply iv
      rw [← K.periodic.sub_eq (v+d)]
      exact h.arc _ ⟨by linarith,by linarith [inside.2]⟩
    exact Or.inl ⟨inside.1,by linarith,by linarith,show t+d < b by linarith,
      show b < v+d by linarith,lt⟩
  change u+d = a at eq
  change v < u ∧ u < t ∧ t < s ∧ s < r ∧ r < v+1 at ord
  have inside := h.interior sec ir ia (Or.inr ⟨by linarith,by linarith⟩)
  have lt : b < v+d+1 := by
    by_contra! bad
    apply iv
    rw [← K.periodic (v+d)]
    exact h.arc _ ⟨by linarith [inside.1],bad⟩
  exact Or.inr ⟨show v+d < a by linarith,show a < t+d by linarith,by linarith,
    by linarith,inside.2,lt⟩

end
end Tame.Ray.Box.Common
end

/-! ## CommonOrder -/
section

/-!
# The order on the lifted section

The two frame starts lift continuously into the full section interval.
Their difference never vanishes, so its sign is fixed on a component.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {P I : Set Space} {E : PlaneEquation P} {a b : ℝ}
    {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}

private theorem FullArc.between (h : FullArc K P I E a b) {p q : Icc a b} {s t : ℝ}
    (e : K.curve p = K.curve s) (f : K.curve q = K.curve t) (pq : p ≤ q)
    (st : s < t) (ts : t < s + 1) : ∀ r ∈ Icc s t, K.curve r ∈ I := by
  have per := period_of_curve_eq e.symm
  have short := h.short
  have eq : t + (p.val-s) = q.val :=
    knot_eq_of_close K ((per t).trans f.symm)
      (by linarith only [ts,show p.val ≤ q.val from pq])
      (by linarith only [st,short,p.property.1,q.property.2])
  rintro r ⟨l,u⟩
  rw [← per r]
  exact h.arc _ ⟨by linarith only [l,p.property.1],by linarith only [u,eq,q.property.2]⟩

theorem fixed_order (same : A.I = A.J) {F : PlaneEquation A.P}
    (h : FullArc K A.P A.I F a b)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k))) :
    ∃ rev : Bool, ∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      Band K A.I (A.clock6 z) rev := by
  let D := A.test m n k
  let C := connectedComponent (A.b (cell m n k))
  letI : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponent
  have order (u : D.S) : A.clock6 u 0 < A.clock6 u 3 ∧ A.clock6 u 3 < A.clock6 u 0 + 1 := by
    obtain ⟨a,b,c,d,e⟩ := A.clock_order u
    exact ⟨a.trans b,c.trans (d.trans e)⟩
  have lift (v : C) : ∃ p q : Icc a b, K.curve p = v.val.val 0 ∧
      K.curve q = v.val.val 2 ∧ p ≠ q := by
    obtain ⟨v,hv⟩ := v
    obtain ⟨z,rfl⟩ : ∃ z : D.S, D.base z = v := by
      rcases v.property with ⟨_,⟨w,hw,rfl⟩,e⟩
      exact ⟨⟨w,hw⟩,Subtype.ext e⟩
    obtain ⟨l,_,r,_⟩ := A.pin.ends _ _ hv
    rw [← same] at r
    let t := A.clock6 z
    obtain ⟨p,hp,ep⟩ := h.cover (t 0) l
    obtain ⟨q,hq,eq⟩ := h.cover (t 3) r
    refine ⟨⟨p,hp⟩,⟨q,hq⟩,ep,eq,?_⟩
    exact fun e => knot_distinct K (order z).1 (order z).2
      (ep.symm.trans ((congrArg K.curve (congrArg Subtype.val e)).trans eq))
  choose p q ep eq ne using lift
  have inj : Function.Injective (fun u : Icc a b => K.curve u) := by
    intro u v e
    exact Subtype.ext (knot_eq_of_close K e
      (u.property.2.trans_lt (h.short.trans_le (add_le_add_left v.property.1 1)))
      (v.property.2.trans_lt (h.short.trans_le (add_le_add_left u.property.1 1))))
  have emb := ((K.continuous.comp continuous_subtype_val).isClosedEmbedding inj).isEmbedding
  have cont (i : Fin 4) : Continuous (fun v : C => v.val.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  have cp : Continuous p := emb.continuous_iff.mpr ((cont 0).congr fun v => (ep v).symm)
  have cq : Continuous q := emb.continuous_iff.mpr ((cont 2).congr fun v => (eq v).symm)
  by_contra! bad
  obtain ⟨z,hz,fail⟩ := bad false
  obtain ⟨w,hw,fail'⟩ := bad true
  have front : p ⟨D.base z,hz⟩ ≤ q ⟨D.base z,hz⟩ := by
    by_contra! lt
    let t := A.clock6 z
    have e : K.curve (p ⟨D.base z,hz⟩) = K.curve (t 0 + 1) :=
      (ep _).trans (K.periodic _).symm
    have arc := h.between (s := t 3) (eq _) e lt.le (order z).2 (add_lt_add_left (order z).1 1)
    apply fail
    rintro s ⟨l,r⟩
    rcases le_total s (t 0 + 1) with u|u
    · exact arc s ⟨l,u⟩
    rw [← K.periodic.sub_eq s]
    exact (trim _ hz).1 false _ ⟨le_sub_iff_add_le.mpr u,sub_le_iff_le_add.mpr r⟩
  have rear : q ⟨D.base w,hw⟩ ≤ p ⟨D.base w,hw⟩ := by
    by_contra! lt
    let t := A.clock6 w
    have arc := h.between (s := t 0) (t := t 3) (ep _) (eq _) lt.le (order w).1 (order w).2
    apply fail'
    rintro s ⟨l,r⟩
    rcases le_total s (t 3) with u|u
    · exact arc s ⟨l,u⟩
    rw [same]
    exact (trim _ hw).1 true s ⟨u,r⟩
  obtain ⟨v,e⟩ := intermediate_value_univ₂ cp cq front rear
  exact ne v e

end
end Tame.Ray.Box.Common
end

/-! ## CommonRecord -/
section

/-!
# The two actual signed records in the one-sided case

With the normal positive at both ends, absence of a negative departure
at either end forces the ordered pair 01 or 45, according to the order
on the component. The corresponding hit lies outside the section. A
positive marker lies strictly between that hit and the far frame arc.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
  {E : PlaneEquation A.P}

/-- A test carries actual signed contacts and a positive marker.
Times are those of the record, including the uncollapsed front arc. -/
def Marked (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (z : (A.test m n k).S) : Prop :=
  let t := A.clock6 z
  let u := if rev then t 0 else t 1
  let v := if rev then t 5 else t 2
  let r := if rev then t 4 else t 3
  A.Signed E (if rev then -1 else 1) (if rev then 1 else -1)
    (if rev then 4 else 0) (if rev then 5 else 1) z ∧
    (∃ s ∈ uIoo v r, E.d < E.H (K.curve s)) ∧
    K.curve r ∉ K.activeImage A.P ∧ K.curve u ∈ A.I ∧
    Incoming K E.H E.d u (!rev) ∧ K.curve v ∉ A.I ∧ K.curve v ∈ A.P ∧
    Access K E (-1) (K.curve v)

theorem no_negative (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r)
    {s : ℝ} (neg : Access K E (-1) (K.curve s)) : K.curve s ∉ A.I := by
  intro inI
  have pos := arm_end_nonneg (listed_closed A.pin.listed) E A.pin.left
    (only false) (only true) s inI
  obtain ⟨u,hu,le⟩ := ((access_curve.mp neg).and_eventually pos).exists
  exact le.not_gt (by simpa using hu)

theorem marked_test (same : A.I = A.J) {a b : ℝ} (full : FullArc K A.P A.I E a b)
    (both : ∀ r, ArmEnd K E.H E.d A.I r)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k))) :
    ∃ rev, ∃ z : (A.test m n k).S, Marked A E rev z := by
  obtain ⟨rev,bands⟩ := fixed_order same full trim
  obtain ⟨z,hz,i,j,lt,si,sj,ai,aj⟩ :=
    A.both (cell m n k) E (if rev then -1 else 1) (by split <;> norm_num)
  let t := A.clock6 z
  have fit := ((A.control.marked _).reg.real z.val z.property).fit
  have ord : StrictMono t := fit.order
  have len : t 5 < t 0 + 1 := fit.width
  have lab (i : Fin 6) := labels (listed_closed A.pin.listed) A.pin.left ord len
    (bands z hz) (i := i)
  have li := lab i ai
  have lj := lab j aj
  obtain ⟨on,sp⟩ := (A.pin.universal _ E).1 z hz
  have inactive := sp.excludes lt.ne ai aj
  obtain ⟨a,u,w,p⟩ := A.pin.ends _ _ hz
  rw [← same] at w p
  have au := ord (by decide : (0 : Fin 6) < 1)
  have flat (s) (hs : s ∈ Icc (t 0) (t 1)) : E.H (K.curve s) = E.d := by
    have h := A.pin.left.on_plane ((trim _ hz).1 false s hs)
    rw [E.plane] at h
    exact h
  refine ⟨rev,z,?_⟩
  cases rev <;> simp only [Bool.false_eq_true,↓reduceIte,neg_neg] at li lj si sj
  · have nj : j ≠ 3 := by
      rintro rfl
      rw [side_iff_access] at sj
      exact no_negative only (s := t 3) (by simpa [Model.orient] using! sj) w
    have pair : ∀ i j : Fin 6, i < j → (i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5) →
        (j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 5) → j ≠ 3 → i = 0 ∧ j = 1 := by decide
    obtain ⟨rfl,rfl⟩ := pair i j lt li lj nj
    have neg : Access K E (-1) (K.curve (t 2)) := by
      rw [side_iff_access] at si
      simpa [Model.orient] using! si
    have off := no_negative only neg
    have vw := ord (by decide : (2 : Fin 6) < 3)
    obtain ⟨q,vq,qw⟩ := exists_between vw
    have wv := ((ord (by decide : (3 : Fin 6) < 5)).trans len).trans
      (add_lt_add_left (ord (by decide : (0 : Fin 6) < 2)) 1)
    refine ⟨⟨hz,lt,si,sj⟩,(both false _ q _ ⟨vq,qw,wv⟩ off w).1,
      inactive 3 (by decide) (by decide),u,?_,off,on 2,neg⟩
    rw [side_iff_access,access_curve] at sj
    refine (sj.and_eventually (lt_mem_nhds au)).mono fun s h => ?_
    have up : E.d < E.H (K.curve s) := by simpa [Model.orient] using h.1
    exact ⟨lt_of_not_ge fun bad => up.ne' (flat s ⟨h.2.le,bad⟩),up⟩
  have ni : i ≠ 2 := by
    rintro rfl
    rw [side_iff_access] at si
    exact no_negative only (s := t 4) (by simpa [Model.orient] using! si) p
  have pair : ∀ i j : Fin 6, i < j → (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3) →
      (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 3) → i ≠ 2 → i = 4 ∧ j = 5 := by decide
  obtain ⟨rfl,rfl⟩ := pair i j lt li lj ni
  have neg : Access K E (-1) (K.curve (t 5)) := by
    rw [side_iff_access] at sj
    simpa [Model.orient] using! sj
  have off := no_negative only neg
  obtain ⟨q,zq,qd⟩ := exists_between (ord (by decide : (4 : Fin 6) < 5))
  have dz := len.trans (add_lt_add_left (ord (by decide : (0 : Fin 6) < 4)) 1)
  refine ⟨⟨hz,lt,si,sj⟩,(both true _ q _ ⟨zq,qd,dz⟩ off p).1,
    inactive 4 (by decide) (by decide),a,?_,off,on 5,neg⟩
  rw [side_iff_access,access_curve] at si
  refine (si.and_eventually (gt_mem_nhds au)).mono fun s h => ?_
  have up : E.d < E.H (K.curve s) := by simpa [Model.orient] using h.1
  exact ⟨lt_of_not_ge fun bad => up.ne' (flat s ⟨bad,h.2.le⟩),up⟩

end
end Tame.Ray.Box.Common
end

/-! ## CommonFar -/
section

/-! In a common section the marked contact cannot be nearer. Its two
departure signs would exclude its own positive marker. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle ScaleArray
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P}

/-- Pass to a limiting signed record, keeping the two labels specified
by the direction of the marked component. -/
theorem marked_tail (rev : Bool) (P : ∀ k, (A.test m n k).S → Prop)
    (pass : ∀ c : A.Cluster m n E (if rev then -1 else 1) (if rev then 1 else -1),
      c.i = (if rev then 4 else 0) → c.j = (if rev then 5 else 1) →
      ∀ᶠ k in atTop, Marked A E rev (c.z (c.φ k)) → P (c.φ k) (c.z (c.φ k))) :
    ∀ᶠ k in atTop, ∀ z, Marked A E rev z → P k z := by
  filter_upwards [A.signed_tail m n E _ _ _ _ (fun k z => Marked A E rev z → P k z) pass]
    with k ok z h
  exact ok z h.1 h

theorem not_near (rev : Bool)
    (c : A.Cluster m n E (if rev then -1 else 1) (if rev then 1 else -1))
    (ei : c.i = (if rev then 4 else 0)) (ej : c.j = (if rev then 5 else 1))
    (ht : c.lateTrim) (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (no : ¬ Minor.HasCertificate K) :
    ∀ᶠ k in atTop, ¬ Marked A E rev (c.z (c.φ k)) := by
  filter_upwards [c.late_arm ht rev pen no E] with k bound h
  have signs (v) (s : c.Reads rev v) :
      TestSigns false (fun t => E.H (K.curve t)) E.d v := by
    unfold Cluster.Reads at s
    rw [ei,ej] at s
    have sg : (∃ᶠ x in 𝓝 (v 1), 0 < (1 * (-1)) * (E.H (K.curve x) - E.d)) ∧
        (∃ᶠ x in 𝓝 (v 0), 0 < (-1 * (-1)) * (E.H (K.curve x) - E.d)) := by
      cases rev <;> exact s
    exact Or.inl ⟨by simpa using sg.1,Or.inl (by simpa using sg.2)⟩
  let t := A.clock6 (c.z (c.φ k))
  have bad := bound false signs
  obtain ⟨s,hs,up⟩ := h.2.1
  apply up.not_ge (bad s _)
  cases rev
  · change s ∈ uIoo (t 2 + 0) (t 3 + 0)
    rw [add_zero,add_zero]; exact hs
  change s ∈ uIoo (t 5 + 0) (t 4 + 0)
  rw [add_zero,add_zero]; exact hs

end
end Tame.Ray.Box.Common
end

/-! ## FullArcMarked -/
section

/-! Lift the rebuilt pentagon directly. The front contact determines
the translation, and the negative contact goes into the complementary gap. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool} {m n k : ℕ} {z : (A.test m n k).S}

def projected (rev : Bool) (t : Fin 6 → ℝ) :=
  if rev then fiveTimes (t ∘ fiveProjection 4 5) false else fiveTimes (t ∘ fiveProjection 0 1) true

def outsideTime (rev : Bool) (p : Fin 5 → ℝ) := if rev then p 4 - 1 else p 4 + 1

def liftedTime (rev : Bool) (u : ℝ) (p : Fin 5 → ℝ) (j : Fin 5) :=
  (if j = 4 then outsideTime rev p else p j) + (u - p 0)

theorem Marked.lifted (h : Marked A E rev z) (same : A.I = A.J)
    (full : FullArc K A.P A.I E a b) {p : Fin 5 → ℝ}
    (ord : Triangle.InOrder (!rev) p)
    (left : p 0 = projected rev (A.clock6 z) 0) (right : p 4 = projected rev (A.clock6 z) 4)
    (on : K.curve (p 3) ∈ A.J)
    (safe : K.curve (projected rev (A.clock6 z) 3) ∉ K.activeImage A.P →
      K.curve (p 3) ∉ K.activeImage A.P) :
    let u := finalTime rev a b
    let w := initialTime rev a b
    let x := liftedTime rev u p
    Arc.Ends K E.H E.d w u (x 4) ∧ Arc.Across w (x 3) (x 2) (x 1) u (x 4) ∧
      K.curve u = K.curve (p 0) ∧ ∀ j, K.curve (x j) = K.curve (p j) := by
  intro u w x
  obtain ⟨ia,hu,inc,out,plane,neg⟩ := h.2.2
  have e := full.terminal A.pin.left hu inc
  have eu : K.curve u = K.curve (p 0) := by
    rw [left]
    cases rev <;> simp only [projected,Bool.false_eq_true,↓reduceIte,curve_fiveTimes] <;> exact e
  have ev : K.curve (outsideTime rev p) = K.curve (p 4) := by
    unfold outsideTime
    split
    · exact K.periodic.sub_eq _
    exact K.periodic _
  have per := period_of_curve_eq eu.symm
  have inactive := safe (by
    cases rev <;> simp only [projected,Bool.false_eq_true,↓reduceIte,curve_fiveTimes] <;> exact ia)
  rw [← same] at on
  have rear : K.curve (outsideTime rev p) ∉ A.I ∧ K.curve (outsideTime rev p) ∈ A.P ∧
      Access K E (-1) (K.curve (outsideTime rev p)) := by
    rw [ev,right]
    cases rev <;> simp only [projected,Bool.false_eq_true,↓reduceIte,curve_fiveTimes] <;>
      exact ⟨out,plane,neg⟩
  have ord' : if rev then outsideTime rev p < p 0 ∧ p 0 < p 1 ∧ p 1 < p 2 ∧
      p 2 < p 3 ∧ p 3 < outsideTime rev p + 1
      else p 3 < p 2 ∧ p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < outsideTime rev p ∧
        outsideTime rev p < p 3 + 1 := by
    cases rev
    · have anti : StrictAnti p := ord.1
      have r := anti (show (0 : Fin 5) < 1 by decide)
      have span := ord.2
      exact ⟨anti (by decide),anti (by decide),r,span,add_lt_add_left (anti (by decide : (3:Fin 5) < 4)) _⟩
    have mono : StrictMono p := ord.1
    have r := mono (show (0 : Fin 5) < 1 by decide)
    have span := ord.2
    exact ⟨sub_lt_iff_lt_add.mpr span,r,mono (by decide),mono (by decide),
      by change p 3 < p 4 - 1 + 1; rw [sub_add_cancel]; exact mono (by decide)⟩
  have lift := full.across A.pin.left on inactive per rear.1 rear.2.1 rear.2.2 ord'
  refine ⟨lift.1,lift.2,eu,fun j => ?_⟩
  unfold x liftedTime
  rw [per]
  split
  · subst j; exact ev
  rfl

end
end Tame.Ray.Box.Common
end

/-! ## CommonFarRear -/
section

/-! If the limiting front point is active on a collinear line,
the two rear frame points lie in the interior of their section.
Thus a small perturbation of either time stays in the section. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle Rear
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b)

theorem active_front (label : c.i = 4 ∨ c.j = 1) :
    K.curve (c.t 0) ∈ K.activeImage A.P := by
  rcases label with hi|hj
  · have h := side_active (listed_closed A.pin.listed) E (c.on_plane _) c.limiting_signs.2.1
    rw [hi] at h
    exact h
  have h := side_active (listed_closed A.pin.listed) E (c.on_plane _) c.limiting_signs.2.2
  rw [hj] at h
  rw [← c.collapse]
  exact h

theorem exceptional_rear (label : c.i = 4 ∨ c.j = 1) (exc : c.exception) :
    (∀ᶠ s in 𝓝 (c.t 3), K.curve s ∈ A.J) ∧
    (∀ᶠ s in 𝓝 (c.t 4), K.curve s ∈ A.J) := by
  have act : vertices K 0 c.x 0 ∈ K.activeImage A.P := by
    rw [c.frame_points]
    exact active_front c label
  have safe (j : Fin 4) (diff : vertices K 0 c.x 0 ≠ vertices K 0 c.x j) :
      vertices K 0 c.x j ∉ K.activeImage A.P := by
    have on (i) : vertices K 0 c.x i ∈ A.P := by rw [c.frame_points]; exact c.on_plane _
    rcases exc.2.crosses _ A.pin.listed 0 j diff (on _) (on _) with left|right
    · exact False.elim (left.inactive (by rw [clock_vertices]; exact act))
    rw [←clock_vertices]
    exact right.inactive
  have near {t : ℝ} (hit : K.curve t ∈ A.J) (off : K.curve t ∉ K.activeImage A.P) :
      ∀ᶠ s in 𝓝 t, K.curve s ∈ A.J := by
    exact A.pin.right.near hit (flat_of_inactive E.closed (A.pin.right.on_plane hit) off)
  obtain ⟨h02,h23,h34,h45,h50⟩ := c.order
  have w := safe 2 (by rw [c.frame_points,c.frame_points]
                       exact knot_distinct K (h02.trans h23) (h34.trans (h45.trans h50)))
  have z := safe 3 (by rw [c.frame_points,c.frame_points]
                       exact knot_distinct K ((h02.trans h23).trans h34) (h45.trans h50))
  rw [c.frame_points] at w z
  exact ⟨near c.right_end w,near c.right_tip z⟩

end
end Tame.Ray.Box.Common
end

/-! ## CommonNarrowRear -/
section

/-! A version of fixed recovery that keeps both rear frame points
in their component. At rank two the actual projected times already
work, even if one of their limits is a section endpoint. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b)

theorem narrow_rear {B₀ : ℝ} (label : c.i = 4 ∨ c.j = 1) (ht : c.lateTrim)
    (rev : Bool) (pen : Narrow (K.curve (fiveTimes c.t rev 0)) (K.curve (fiveTimes c.t rev 1)) (K.curve (fiveTimes c.t rev 2)) (K.curve (fiveTimes c.t rev 3)) (K.curve (fiveTimes c.t rev 4)) B₀)
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 (fiveTimes c.t rev)) :
    ∀ᶠ k in atTop, ∃ v ∈ U, c.Keeps rev v (c.actualFive rev k) ∧
      ScaleArray.Cluster.Rebuilt (K := K) E rev v ∧
      K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J ∧
      (K.curve (c.actualFive rev k 3) ∉ K.activeImage A.P → K.curve (v 3) ∉ K.activeImage A.P) ∧
      Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) B₀ := by
  let p := fiveTimes c.t rev
  by_cases exc : c.exception
  · obtain ⟨hw,hz⟩ := exceptional_rear c label exc
    have near : ∀ᶠ v in 𝓝 p, K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J ∧ K.curve (v 3) ∉ K.activeImage A.P := by
      have w : ∀ᶠ s in 𝓝 (p 2), K.curve s ∈ A.J := by
        cases rev
        · change ∀ᶠ s in 𝓝 (c.t 3 + 0), K.curve s ∈ A.J
          rwa [add_zero]
        change ∀ᶠ s in 𝓝 (c.t 4 + 0), K.curve s ∈ A.J
        rwa [add_zero]
      have z : ∀ᶠ s in 𝓝 (p 3), K.curve s ∈ A.J := by
        cases rev
        · change ∀ᶠ s in 𝓝 (c.t 4 + 0), K.curve s ∈ A.J
          rwa [add_zero]
        change ∀ᶠ s in 𝓝 (c.t 3 + 0), K.curve s ∈ A.J
        rwa [add_zero]
      have zi : ∀ᶠ s in 𝓝 (p 3), K.curve s ∈ A.J ∧ K.curve s ∉ K.activeImage A.P := by
        filter_upwards [eventually_eventually_nhds.mpr z] with s hs
        refine ⟨hs.self_of_nhds,?_⟩
        rw [K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed A.pin.listed)]
        exact fun h => h.2 (mem_interior_iff_mem_nhds.mpr
          (hs.mono fun _ hh => A.pin.right.on_plane hh))
      exact (((continuous_apply 2).tendsto p).eventually w).and
        (((continuous_apply 3).tendsto p).eventually zi)
    filter_upwards [c.narrow_fixed ht rev pen _ (inter_mem hu near)] with k hk
    obtain ⟨v,⟨inU,inside⟩,keep,recov,bd⟩ := hk
    exact ⟨v,inU,keep,recov,inside.1,inside.2.1,fun _ => inside.2.2,bd⟩
  let M := K.curve (c.t 0) + E.n
  have off : E.H M ≠ E.d := by
    have start : E.H (K.curve (c.t 0)) = E.d := by
      have h := c.on_plane 0
      rw [E.plane] at h
      exact h
    simp [M,start,E.normalized]
  have strict : NarrowAt (K.curve ∘ p) M B₀ :=
    ⟨pen,(c.rank_two (rev:=rev) E.plane off ⟨pen.choose⟩ exc).2⟩
  have cv : Tendsto (fun k => K.curve ∘ c.actualFive rev k) atTop (𝓝 (K.curve ∘ p)) :=
    tendsto_pi_nhds.mpr fun j =>
      (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp (c.actual_conv rev) j)
  filter_upwards [(c.actual_conv rev).eventually (eventually_mem_set.mpr hu),
    (c.actual_conv rev).eventually (c.in_order rev),cv.eventually (strict.open_in_plane off)]
    with k hk ord good
  have pl := c.actual_plane E rev k
  have st : NarrowAt (K.curve ∘ c.actualFive rev k) M B₀ := good pl
  have w := (A.pin.ends _ _ (c.signed k).1).2.2
  refine ⟨_,hk,⟨rfl,rfl⟩,⟨ord,pl,fun _ away => st.strict.new_marker pl away⟩,?_,?_,id,st.1⟩
  all_goals
    simp only [ScaleArray.Cluster.actualFive,curve_fiveTimes]
    cases rev <;> first | exact w.1 | exact w.2

end
end Tame.Ray.Box.Common
end

/-! ## CommonNarrow -/
section

/-! Recover the actual marked records, retaining U and V exactly,
with both rear times in the original section. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Triangle ScaleArray
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b ε : ℝ}

theorem far_narrow (ready : A.Ready m) (no : ¬ Minor.HasCertificate K) (n : ℕ)
    (E : PlaneEquation A.P) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ rev (z : (A.test m n k).S), Marked A E rev z →
      A.mark z (!rev) < A.mark z rev ∧
      let q := if rev then A.projectFive z false 4 5 else A.projectFive z true 0 1
      ∃ v, dist v q < ε ∧ v 0 = q 0 ∧ v 4 = q 4 ∧
        Cluster.Rebuilt (K := K) E (!rev) v ∧ K.curve (v 2) ∈ A.J ∧ K.curve (v 3) ∈ A.J ∧
          (K.curve (q 3) ∉ K.activeImage A.P → K.curve (v 3) ∉ K.activeImage A.P) ∧
          Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) (A.narrowBound m) := by
  refine eventually_all.mpr fun rev => ?_
  apply marked_tail rev
  intro c ei ej
  obtain ⟨ht,pic⟩ := ready n c
  obtain ⟨r,station,pen⟩ := pic
  by_cases eq : r = rev
  · subst r
    filter_upwards [not_near rev c ei ej ht ⟨pen.choose⟩ no] with k miss h
    exact (miss h).elim
  have er : r = !rev := by cases r <;> cases rev <;> simp_all only [Bool.not_true,Bool.not_false]
  subst r
  have label : c.i = 4 ∨ c.j = 1 := by rw [ei,ej]; cases rev <;> decide
  let p := fiveTimes c.t (!rev)
  let U := Metric.ball p (ε/2)
  have hu : U ∈ 𝓝 p := Metric.ball_mem_nhds _ (half_pos he)
  filter_upwards [narrow_rear c label ht (!rev) pen U hu,
    (c.actual_conv (!rev)).eventually (eventually_mem_set.mpr hu),c.station_gap_late station]
    with k recov near gap _
  rw [Bool.not_not] at gap
  refine ⟨(lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap,?_⟩
  obtain ⟨v,vin,⟨vi,vj⟩,reb,w,z⟩ := recov
  have d : dist v (c.actualFive (!rev) k) < ε :=
    (dist_triangle_right _ _ p).trans_lt ((add_lt_add (Metric.mem_ball.mp vin)
      (Metric.mem_ball.mp near)).trans_eq (add_halves _))
  unfold Cluster.actualFive at vi vj d z
  rw [ei,ej] at vi vj d z
  cases rev
  · exact ⟨v,d,vj,vi,reb,w,z⟩
  exact ⟨v,d,vi,vj,reb,w,z⟩

end
end Tame.Ray.Box.Common
end

/-! ## FullArcSequence -/
section

/-! A single sequence preserves the direction, the exact signed positions,
the original clocks and the rebuilt pentagons. The choices of the
recovery radius and middle scale are made before the inner index. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool}

structure Stage (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    {m k : ℕ} (z : (A.test m 0 k).S) (v : Fin 5 → ℝ) : Prop where
  marked : Marked A E rev z
  far : A.mark z (!rev) < A.mark z rev
  precise : accurate A m 0 k
  gap : |A.clock6 z 1 - A.clock6 z 0| < A.p m
  near : dist v (projected rev (A.clock6 z)) < A.p m
  front : v 0 = projected rev (A.clock6 z) 0
  last : v 4 = projected rev (A.clock6 z) 4
  rebuilt : ScaleArray.Cluster.Rebuilt (K := K) E (!rev) v
  rear : K.curve (v 3) ∈ A.J
  safe : K.curve (projected rev (A.clock6 z) 3) ∉ K.activeImage A.P →
    K.curve (v 3) ∉ K.activeImage A.P
  narrow : Triangle.Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2))
    (K.curve (v 3)) (K.curve (v 4)) (A.narrowBound m)

structure Track (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (m k : ℕ → ℕ) (z : ∀ i, (A.test (m i) 0 (k i)).S)
    (x : ℕ → Fin 5 → ℝ) (q : Fin 6 → ℝ) : Prop where
  mono : StrictMono m
  stage : ∀ i, Stage A E rev (z i) (x i)
  clock : Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q)
  blue : q 4 < q 5

theorem track_of_marks (same : A.I = A.J) (no : ¬ Minor.HasCertificate K)
    {a b : ℝ} (full : FullArc K A.P A.I E a b)
    (both : ∀ r, ArmEnd K E.H E.d A.I r)
    (only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) :
    ∃ (m k : ℕ → ℕ) (rev : Bool) (z : ∀ i, (A.test (m i) 0 (k i)).S)
      (x : ℕ → Fin 5 → ℝ) (q : Fin 6 → ℝ),
      Track A E rev m k z x q := by
  obtain ⟨ε,he,late⟩ := A.control.blue_margin
  have many : ∃ᶠ m in atTop, ∃ rev : Bool, ∃ (k : ℕ) (z : (A.test m 0 k).S) (x : Fin 5 → ℝ),
      Stage A E rev z x ∧ ε ≤ A.clock6 z 5 - A.clock6 z 4 := by
    apply Eventually.frequently
    filter_upwards [A.separate,A.ready] with m trim ready
    have pos := (A.sizes m 0).1
    obtain ⟨k,pass,recov,acc,gap⟩ :=
      ((trim 0).and ((far_narrow ready no 0 E pos).and
        ((row_accurate A m 0).and (A.gap_zero m 0 _ pos)))).exists
    obtain ⟨rev,z,h⟩ := marked_test same full both only pass
    obtain ⟨lt,v,near,front,last,reb,_,rear,safe,bd⟩ := recov rev z h
    have d := late _ z
    refine ⟨rev,k,z,v,⟨h,lt,acc,?_,near,front,last,reb,rear,safe,bd⟩,d⟩
    let D := A.test m 0 k
    change |z.val.1.1.1.val + (Split.offset D.hw D.hs z.val.1 false).val -
      z.val.1.1.1.val| < A.p m
    rw [add_sub_cancel_left,abs_of_nonneg (Split.offset D.hw D.hs z.val.1 false).property.1]
    exact gap z
  obtain ⟨rev,sub⟩ := frequently_exists.mp many
  obtain ⟨m,mono,ok⟩ := extraction_of_frequently_atTop sub
  choose k z x stage using ok
  have bound (i : ℕ) := A.clock_bounds (z i)
  obtain ⟨q,_,ψ,mon,cv⟩ := isCompact_Icc.tendsto_subseq bound
  have gap : ε ≤ q 5 - q 4 := by
    apply ge_of_tendsto' ((tendsto_pi_nhds.mp cv 5).sub (tendsto_pi_nhds.mp cv 4))
    exact fun i => (stage _).2
  exact ⟨m ∘ ψ,k ∘ ψ,rev,fun i => z (ψ i),x ∘ ψ,q,
    mono.comp mon,fun i => (stage _).1,cv,sub_pos.mp (he.trans_le gap)⟩

end
end Tame.Ray.Box.Common
end

/-! ## FullArcRay -/
section

/-!
# Actual limiting hits of a single far record

The station factors have a common positive margin above one and from
each other. Extract just these two scalars. The longitudinal direction
converges to the unperturbed secant, and the transverse term and the
recording error both tend to zero.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

private theorem ray_agreement {t : ℕ → Fin 6 → ℝ} {q : Fin 6 → ℝ}
    {p μ s : ℕ → ℝ} {d : ℝ} {j : Bool}
    (ct : Tendsto t atTop (𝓝 q)) (cp : Tendsto p atTop (𝓝 0))
    (cm : Tendsto μ atTop (𝓝 0)) (cs : Tendsto s atTop (𝓝 d))
    (approx : ∀ i, ‖hit K (t i) j - ideal (K.curve (t i 0)) (K.curve (t i 3))
        (K.curve (t i 4)) j (p i) (μ i) (s i)‖ ≤ μ i ^ 2) :
    hit K q j = K.curve (q 0) + d • (K.curve (q 3)-K.curve (q 0)) := by
  let X (i) := hit K (t i) j
  let Y (i) := ideal (K.curve (t i 0)) (K.curve (t i 3)) (K.curve (t i 4)) j (p i) (μ i) (s i)
  have c (l) : Tendsto (fun i => K.curve (t i l)) atTop (𝓝 (K.curve (q l))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp ct l)
  have cx : Tendsto X atTop (𝓝 (hit K q j)) := c (if j then 5 else 2)
  have cu : Tendsto (fun i => longitudinal (K.curve (t i 0)) (K.curve (t i 3))
      (K.curve (t i 4)) (p i)) atTop (𝓝 (K.curve (q 3)-K.curve (q 0))) := by
    simpa only [sub_zero,one_smul,zero_smul,add_zero] using!
      ((((tendsto_const_nhds (x := (1:ℝ))).sub cp).smul (c 3)).add (cp.smul (c 4))).sub (c 0)
  have cv : Tendsto (fun i => transverse (K.curve (t i 3)) (K.curve (t i 4)) j) atTop
      (𝓝 (transverse (K.curve (q 3)) (K.curve (q 4)) j)) := by
    cases j
    · exact ((c 4).sub (c 3)).neg
    exact (c 4).sub (c 3)
  have lat : Tendsto (fun i => Model.ξ (μ i) (s i)) atTop (𝓝 0) := by
    simpa [Model.ξ] using (cm.mul cs).sub ((cm.mul (cs.sub_const 1)).div_const 4)
  have cy : Tendsto Y atTop (𝓝 (K.curve (q 0) + d • (K.curve (q 3)-K.curve (q 0)))) := by
    simpa only [zero_smul,sub_zero] using! ((c 0).add (cs.smul cu)).sub (lat.smul cv)
  have err : Tendsto (fun i => X i - Y i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun i => norm_nonneg _) approx (by simpa using cm.pow 2)
  exact sub_eq_zero.mp (tendsto_nhds_unique (cx.sub cy) err)

theorem ray_limits {m k : ℕ → ℕ} (hm : Tendsto m atTop atTop) {rev : Bool}
    {z : ∀ i, (A.test (m i) 0 (k i)).S}
    (acc : ∀ i, accurate A (m i) 0 (k i))
    (far : ∀ i, A.mark (z i) (!rev) < A.mark (z i) rev)
    {q : Fin 6 → ℝ} (cv : Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q)) :
    ∃ d b : ℝ, 1 < d ∧ d < b ∧ K.curve (q 3) ≠ K.curve (q 0) ∧
      hit K q (!rev) = K.curve (q 0) + d • (K.curve (q 3)-K.curve (q 0)) ∧
      hit K q rev = K.curve (q 0) + b • (K.curve (q 3)-K.curve (q 0)) := by
  let t (i) := A.clock6 (z i)
  let s (i) (j : Bool) := stationFactor (A.R 0).c (K.curve (t i 0)) (K.curve (t i 3))
    (A.mark (z i) j)
  have cp : Tendsto (fun i => A.p (m i)) atTop (𝓝 0) := A.p_zero.comp hm
  have cm : Tendsto (fun i => A.μ (m i) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze cp (fun i => (A.sizes (m i) 0).2.2.1.le) ?_
    intro i
    obtain ⟨_,_,pos,lt,_⟩ := A.sizes (m i) 0
    linarith only [pos,lt]
  have c (j) : Tendsto (fun i => K.curve (t i j)) atTop (𝓝 (K.curve (q j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp cv j)
  have cu : Tendsto (fun i => longitudinal (K.curve (t i 0)) (K.curve (t i 3))
      (K.curve (t i 4)) (A.p (m i))) atTop (𝓝 (K.curve (q 3)-K.curve (q 0))) := by
    simpa only [sub_zero,one_smul,zero_smul,add_zero] using!
      ((((tendsto_const_nhds (x := (1:ℝ))).sub cp).smul (c 3)).add (cp.smul (c 4))).sub (c 0)
  obtain ⟨δ,positive,long⟩ := longitudinal_bound A
  have lower : δ ≤ ‖K.curve (q 3)-K.curve (q 0)‖ := by
    apply ge_of_tendsto cu.norm
    filter_upwards [hm.eventually long] with i hi
    exact hi 0 (k i) (z i)
  have ne := sub_ne_zero.mp (norm_pos_iff.mp (positive.trans_le lower))
  let B := Icc (1+A.margin) A.upper
  have mem (i) : (s i (!rev),s i rev) ∈ B ×ˢ B :=
    ⟨factor_bound A (z i) (!rev),factor_bound A (z i) rev⟩
  obtain ⟨⟨d,b⟩,hd,φ,mono,lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun i => (s i (!rev),s i rev)) mem
  have cd : Tendsto (fun i => s (φ i) (!rev)) atTop (𝓝 d) := lim.fst_nhds
  have cb : Tendsto (fun i => s (φ i) rev) atTop (𝓝 b) := lim.snd_nhds
  have gap (i) : s i (!rev) + A.margin ≤ s i rev := by
    have g := factor_gap A (z i) (!rev) (by simpa using far i)
    simp only [Bool.not_not] at g
    exact g
  have db := le_of_tendsto_of_tendsto' (cd.add_const A.margin) cb (fun i => gap (φ i))
  have eq (j : Bool) (r : ℝ) (cs : Tendsto (fun i => s (φ i) j) atTop (𝓝 r)) :
      hit K q j = K.curve (q 0) + r • (K.curve (q 3)-K.curve (q 0)) :=
    ray_agreement (cv.comp mono.tendsto_atTop) (cp.comp mono.tendsto_atTop)
      (cm.comp mono.tendsto_atTop) cs (fun i => acc (φ i) (z (φ i)) j)
  exact ⟨d,b,(lt_add_of_pos_right _ A.margin_pos).trans_le hd.1.1,
    (lt_add_of_pos_right _ A.margin_pos).trans_le db,ne,eq _ _ cd,eq _ _ cb⟩

end
end Tame.Ray.Box.Common
end

/-! ## FullArcRear -/
section

/-!
# Straightness of the limiting rear interval

Only a nondegenerate limiting rear interval needs a line.
Its growth vanishes by the uniform estimate on the same two clocks.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Metric Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem rear_line {m k : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {z : ∀ i, (A.test (m i) 0 (k i)).S} {q : Fin 6 → ℝ}
    (cv : Tendsto (fun i => A.clock6 (z i)) atTop (𝓝 q)) :
    q 3 ≤ q 4 ∧ (q 3 < q 4 → ∃ l : LineParam,
      ∀ s ∈ Icc (q 3) (q 4), K.curve s ∈ through K l) := by
  have le : q 3 ≤ q 4 := by
    apply le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp cv 3) (tendsto_pi_nhds.mp cv 4)
    exact fun i => (A.clock_order (z i)).2.2.1.le
  refine ⟨le,fun lt => ?_⟩
  have small : Tendsto (fun i => 2 * rate A.H (m i)) atTop (𝓝 0) := by
    simpa using ((rate_tendsto A.H).comp hm).const_mul 2
  obtain ⟨l,h⟩ := ScaleArray.rear_growth_limit (tendsto_pi_nhds.mp cv 3)
    (tendsto_pi_nhds.mp cv 4) small (fun i => A.rear_growth (z i))
  exact ⟨l,by simpa only [add_sub_cancel] using arc_of_zero (sub_pos.mpr lt) (abs_nonpos_iff.mp h)⟩

end
end Tame.Ray.Box.Common
end

/-! ## FullArcLimit -/
section

/-! Only the original six clocks require compactness. The rebuilt
pentagons converge to the projection by the prescribed error bound,
and translating them to a fixed turn is continuous. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 5 → ℝ} {q : Fin 6 → ℝ}

theorem Track.straight (h : Track A E rev m k z x q) :
    q 3 ≤ q 4 ∧ (q 3 < q 4 → ∃ l : LineParam,
      ∀ s ∈ Icc (q 3) (q 4), K.curve s ∈ through K l) :=
  rear_line h.mono.tendsto_atTop h.clock

theorem Track.collapsed (h : Track A E rev m k z x q) : q 1 = q 0 := by
  have gap : Tendsto (fun i => |A.clock6 (z i) 1 - A.clock6 (z i) 0|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun i => (h.stage i).gap.le)
      (A.p_zero.comp h.mono.tendsto_atTop)
  have c := tendsto_pi_nhds.mp h.clock
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique ((c 1).sub (c 0)).abs gap))

theorem Track.recovery (h : Track A E rev m k z x q) :
    Tendsto x atTop (𝓝 (projected rev q)) := by
  have pc : Continuous (projected rev) := by
    unfold projected
    cases rev <;> simp only [Bool.false_eq_true,↓reduceIte]
    · exact (fiveTimes_continuous true).comp (continuous_pi fun i => continuous_apply _)
    exact (fiveTimes_continuous false).comp (continuous_pi fun i => continuous_apply _)
  apply ((pc.tendsto _).comp h.clock).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (A.p_zero.comp h.mono.tendsto_atTop)
  rw [dist_comm]
  exact (h.stage i).near.le

theorem Track.lift_limit (h : Track A E rev m k z x q) (u : ℝ) (j : Fin 5) :
    Tendsto (fun i => liftedTime rev u (x i) j) atTop (𝓝 (liftedTime rev u (projected rev q) j)) := by
  have c := tendsto_pi_nhds.mp h.recovery
  unfold liftedTime
  refine Tendsto.add ?_ (tendsto_const_nhds.sub (c 0))
  by_cases l : j = 4
  · simp only [l,↓reduceIte,outsideTime]
    cases rev
    · exact (c 4).add_const 1
    exact (c 4).sub_const 1
  simpa only [l,↓reduceIte] using c j

end
end Tame.Ray.Box.Common
end

/-! ## ArcSide -/
section

/-! A spanning pentagon forces its rear contact off the tip axis. -/
namespace Tame.Triangle
open Set

theorem Narrow.off {U T S R V M Y : Space} {B d : ℝ} {H X : Space →ₗ[ℝ] ℝ}
    (n : Narrow U T S R V B) (frame : Submodule.span ℝ {M-U,S-U,R-U} = ⊤)
    (off : H M ≠ d) (hu : H U = d) (hs : H S = d) (hr : H R = d)
    (hy : H Y = 0) (xy : X Y = 1) (xv : X (V-U) = 0) : X (S-U) ≠ 0 := by
  intro xs
  obtain ⟨m,_⟩ := n
  have e := (m.transverse xv).1
  rw [xs,mul_zero,neg_zero] at e
  have xr := (mul_eq_zero.mp e).resolve_left m.core.2.1.1.ne'
  let F := (H M - d) • X - X (M-U) • H
  have sub : Submodule.span ℝ {M-U,S-U,R-U} ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    intro W hW
    change F W = 0
    rcases hW with (rfl|rfl|rfl) <;>
      simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,
        smul_eq_mul,xs,xr,map_sub H,hu,hs,hr] <;> ring
  rw [frame] at sub
  have bad : F Y = 0 := sub (Submodule.mem_top)
  simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,xy,hy,mul_one,
    mul_zero,sub_zero] at bad
  exact off (sub_eq_zero.mp bad)

end Tame.Triangle
end

/-! ## FullArcRecovered -/
section

/-! The same translation places all three movable vertices and
retains the transverse condition at the middle one. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool} {m k : ℕ}
    {z : (A.test m 0 k).S} {x : Fin 5 → ℝ}

theorem Stage.recovered (h : Stage A E rev z x)
    (same : A.I = A.J) (full : FullArc K A.P A.I E a b) :
    let w := initialTime rev a b
    let u := finalTime rev a b
    let g := liftedTime rev u x
    Arc.Ends K E.H E.d w u (g 4) ∧ Arc.Across w (g 3) (g 2) (g 1) u (g 4) ∧
    K.curve u = K.curve (x 0) ∧ (∀ j, K.curve (g j) = K.curve (x j)) ∧
    Triangle.Narrow (K.curve u) (K.curve (g 1)) (K.curve (g 2)) (K.curve (g 3))
      (K.curve (g 4)) (A.narrowBound m) ∧
    ∀ (X : Space →ₗ[ℝ] ℝ) (Y : Space), E.H Y = 0 → X Y = 1 →
      X (K.curve (g 4)-K.curve u) = 0 → X (K.curve (g 2)-K.curve u) ≠ 0 := by
  intro w u g
  obtain ⟨_,pl,st⟩ := h.rebuilt
  obtain ⟨ends,order,eu,eq⟩ := h.marked.lifted same full h.rebuilt.1 h.front h.last h.rear h.safe
  refine ⟨ends,order,eu,eq,?_,?_⟩
  · unfold g u
    rw [eu,eq,eq,eq,eq]
    exact h.narrow
  intro X Y hy xy xv
  let M := K.curve (x 0) + E.n
  have off : E.H M ≠ E.d := by simp [M,pl,E.normalized]
  unfold g u at xv ⊢
  rw [eq,eu] at xv ⊢
  exact h.narrow.off (st M off).2 off (pl 0) (pl 2) (pl 3) hy xy xv

end
end Tame.Ray.Box.Common
end

/-! ## ArcSegmentLift -/
section

/-! Both rear parameters undergo the same translation. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {q : Fin 6 → ℝ} {rev : Bool} {u : ℝ}

theorem segment_lift (le : q 3 ≤ q 4)
    (front : K.curve u = K.curve (projected rev q 0)) :
    let y := liftedTime rev u (projected rev q)
    ∀ t ∈ uIcc (y 3) (y 2), ∃ s ∈ Icc (q 3) (q 4), K.curve t = K.curve s := by
  intro y t ht
  let d := u - projected rev q 0
  refine ⟨t - d,?_,((period_of_curve_eq front.symm).sub_eq t).symm⟩
  change t ∈ uIcc (projected rev q 3 + d) (projected rev q 2 + d) at ht
  rw [← preimage_sub_const_uIcc,mem_preimage] at ht
  cases rev
  · change t-d ∈ uIcc (q 3+0) (q 4+0) at ht
    rwa [add_zero,add_zero,uIcc_of_le le] at ht
  change t-d ∈ uIcc (q 4+0) (q 3+0) at ht
  rwa [add_zero,add_zero,uIcc_of_ge le] at ht

end
end Tame.Ray.Box.Common
end

/-! ## ArcMoving -/
section

/-!
# Normalizing the moving secants from two fixed coordinates

If V varies, the station functional is rescaled to give it value one.
A shear then makes the transverse functional vanish at V. Both changes
tend to the identity in the given normalization at the limiting point.
-/
namespace Tame.Arc
open Set Filter Topology

theorem moving_axes {K : Knot} {u v₀ : ℝ} {v : ℕ → ℝ} {F₀ X₀ : Space →L[ℝ] ℝ}
    (cv : Tendsto v atTop (𝓝 v₀)) (fv : F₀ (K.curve v₀ - K.curve u) = 1)
    (xv : X₀ (K.curve v₀ - K.curve u) = 0) :
    let F := fun i => (F₀ (K.curve (v i) - K.curve u))⁻¹ • F₀
    let X := fun i => X₀ - X₀ (K.curve (v i) - K.curve u) • F i
    Tendsto F atTop (𝓝 F₀) ∧ Tendsto X atTop (𝓝 X₀) ∧
      ∀ᶠ i in atTop, F i (K.curve (v i)-K.curve u) = 1 ∧ X i (K.curve (v i)-K.curve u) = 0 := by
  intro F X
  let P := fun i => K.curve (v i) - K.curve u
  have cp : Tendsto P atTop (𝓝 (K.curve v₀ - K.curve u)) :=
    ((K.continuous.tendsto _).comp cv).sub_const _
  have f : Tendsto (fun i => F₀ (P i)) atTop (𝓝 1) := by
    rw [← fv]
    exact (F₀.continuous.tendsto _).comp cp
  have x : Tendsto (fun i => X₀ (P i)) atTop (𝓝 0) := by
    rw [← xv]
    exact (X₀.continuous.tendsto _).comp cp
  have cF : Tendsto F atTop (𝓝 F₀) := by
    have k : Tendsto (fun _ : ℕ => F₀) atTop (𝓝 F₀) := tendsto_const_nhds
    simpa only [inv_one,one_smul] using (f.inv₀ one_ne_zero).smul k
  have cX : Tendsto X atTop (𝓝 X₀) := by
    have k : Tendsto (fun _ : ℕ => X₀) atTop (𝓝 X₀) := tendsto_const_nhds
    simpa only [zero_smul,sub_zero] using k.sub (x.smul cF)
  refine ⟨cF,cX,?_⟩
  filter_upwards [f.eventually_ne one_ne_zero] with i hi
  have f1 : F i (P i) = 1 := inv_mul_cancel₀ hi
  change F i (P i) = 1 ∧ X₀ (P i) - X₀ (P i) * F i (P i) = 0
  simp only [f1,mul_one,sub_self,and_self]

end Tame.Arc
end

/-! ## ArcNarrow -/
section

/-!
# Locating the crossing directly from a narrow marker

The minor divided by the tip coefficient gives the weight of S
relative to T. It goes to zero independently of the side of S.
Normalize the transverse coordinate only at the final index.
-/
namespace Tame.Arc
open Set Filter Topology

private theorem moving_coord (K : Knot) (u : ℝ)
    {L : ℕ → Space →L[ℝ] ℝ} {L₀ : Space →L[ℝ] ℝ} (cL : Tendsto L atTop (𝓝 L₀))
    (z : ℝ) :
    Tendsto (fun p : ℕ × ℝ => L p.1 (K.curve p.2 - K.curve u)) (atTop ×ˢ 𝓝 z)
      (𝓝 (L₀ (K.curve z - K.curve u))) := by
  have ev : Continuous (fun q : (Space →L[ℝ] ℝ) × Space => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (ev.tendsto _).comp ((cL.comp tendsto_fst).prodMk_nhds
    (((K.continuous.tendsto z).comp tendsto_snd).sub_const (K.curve u)))

theorem moving_unsigned {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d w u : ℝ}
    {r s t v : ℕ → ℝ} {r₀ s₀ t₀ v₀ : ℝ} {X₀ F₀ : Space →L[ℝ] ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀))
    (ct : Tendsto t atTop (𝓝 t₀)) (cv : Tendsto v atTop (𝓝 v₀))
    (fv : F₀ (K.curve v₀ - K.curve u) = 1) (xv : X₀ (K.curve v₀ - K.curve u) = 0)
    (ht : F₀ (K.curve t₀-K.curve u) < 1)
    (ok : ∀ z ∈ uIcc r₀ s₀, X₀ (K.curve z-K.curve u) = 0 →
      0 < F₀ (K.curve z-K.curve u) ∧ F₀ (K.curve z-K.curve u) < F₀ (K.curve t₀-K.curve u))
    (ends : ∀ i, Ends K H d w u (v i))
    (ord : ∀ i, Across w (r i) (s i) (t i) u (v i))
    {B : ℕ → ℝ} (small : Tendsto B atTop (𝓝 0))
    (narrow : ∀ i, Triangle.Narrow (K.curve u) (K.curve (t i)) (K.curve (s i))
      (K.curve (r i)) (K.curve (v i)) (B i)) :
    let F := fun i => (F₀ (K.curve (v i) - K.curve u))⁻¹ • F₀
    let X := fun i => X₀ - X₀ (K.curve (v i) - K.curve u) • F i
    (∀ᶠ i in atTop, X i (K.curve (s i)-K.curve u) ≠ 0) → Minor.HasCertificate K := by
  intro F X nonzero
  obtain ⟨cF,cX,axes⟩ := moving_axes (K := K) (u := u) cv fv xv
  choose D lt using narrow
  let a (i) := ((D i).v.2.1*(D i).d.2.2.1 - (D i).v.2.2.1*(D i).d.2.1)/(D i).d.2.1
  have ap (i) : 0 < a i := div_pos (sub_pos.mpr (D i).core.2.2.1) (D i).core.2.1.1
  have ca : Tendsto a atTop (𝓝 0) := squeeze_zero (fun i => (ap i).le)
    (fun i => ((div_lt_iff₀ (D i).core.2.1.1).mpr (lt i)).le) small
  let x (i : ℕ) (z : ℝ) : ℝ := X i (K.curve z - K.curve u)
  let f (i : ℕ) (z : ℝ) : ℝ := F i (K.curve z - K.curve u)
  let m (i : ℕ) : ℝ := (f i (t i) + a i * f i (s i)) / (1 + a i)
  have cT := (moving_coord K u cF t₀).comp (tendsto_id.prodMk ct)
  have cS := (moving_coord K u cF s₀).comp (tendsto_id.prodMk cs)
  have cm : Tendsto m atTop (𝓝 (F₀ (K.curve t₀ - K.curve u))) := by
    simpa only [m,f,F,Function.comp_def,id_eq,Pi.div_def,zero_mul,add_zero,div_one] using
      (cT.add (ca.mul cS)).div (ca.const_add 1) (by simp)
  have bound := late_contacts (x := x) (f := f) cr cs cm
    (moving_coord K u cX) (moving_coord K u cF) ok
  obtain ⟨i,contact,hm,⟨q,z⟩,off⟩ :=
    (bound.and ((cm.eventually_lt_const ht).and (axes.and nonzero))).exists
  let Y := -(x i (s i))⁻¹ • (X i).toLinearMap
  have ys : coord K Y u (s i) = -1 := by
    change -(x i (s i))⁻¹ * x i (s i) = -1
    rw [neg_mul,inv_mul_cancel₀ off]
  have yv : coord K Y u (v i) = 0 := by
    change -(x i (s i))⁻¹ * X i (K.curve (v i) - K.curve u) = 0
    rw [z,mul_zero]
  obtain ⟨g,h⟩ := (D i).transverse (X := Y) yv
  change (D i).d.2.1 * coord K Y u (r i) = -(_ * coord K Y u (s i)) at g
  change (D i).d.2.1 * coord K Y u (t i) = -(_ * coord K Y u (s i)) at h
  rw [ys,mul_neg_one,neg_neg] at g h
  have yp : 0 < coord K Y u (r i) := by
    apply pos_of_mul_pos_right _ (D i).core.2.1.1.le
    rw [g]
    exact (D i).core.2.1.2.1
  have yt : coord K Y u (t i) = a i :=
    (eq_div_iff (D i).core.2.1.1.ne').mpr ((mul_comm _ _).trans h)
  -- With Y(S) = -1 and Y(T) = a, this shear makes ST a level chord.
  let R := (F i).toLinearMap - (m i - f i (s i)) • Y
  have axis (b) : coord K R u b = f i b - (m i - f i (s i)) * coord K Y u b := rfl
  refine replacement (K := K) (u := u) (v := v i) (r := r i) (s := s i) (t := t i)
    (m := m i) (X := Y) (F := R) (ends i) (ord i) ?_ yv yp
    (ys.trans_lt (by norm_num)) ((ap i).trans_eq yt.symm) hm ?_ ?_ ?_
  · rw [axis,yv,mul_zero,sub_zero]
    exact q
  · rw [axis,yt]
    have e : m i * (1 + a i) = f i (t i) + a i * f i (s i) :=
      div_mul_cancel₀ _ (ne_of_gt (add_pos one_pos (ap i)))
    linear_combination -e
  · rw [axis,ys,mul_neg_one,sub_neg_eq_add,add_sub_cancel]
  intro b hb eq
  rw [axis,eq,mul_zero,sub_zero]
  change -(x i (s i))⁻¹ * x i b = 0 at eq
  exact contact b hb ((mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr (inv_ne_zero off)))

end Tame.Arc
end

/-! ## RearStation -/
section

/-! A straight limiting rear interval cannot leave the open station
range between the front point and the near hit. Any second point of
the interval on the axis puts the entire interval on it, so leaving
the range would repeat a point of the knot within one turn. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 5 → ℝ} {q : Fin 6 → ℝ}

private theorem rear_constant {l : LineParam} {B C : Space}
    (on : B ∈ through K l) (endpt : C ∈ through K l) (ne : B ≠ C)
    (F : Space →ₗ[ℝ] ℝ) (eq : F B = F C) :
    ∀ R ∈ through K l, F R = F B := by
  intro R hr
  have line : axisLine B (C-B) = through K l :=
    chord_line (A := K.curve l.1) (V := l.2) on endpt ne
  rw [← line] at hr
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hr
  apply sub_eq_zero.mp
  rw [← map_sub,← ht,map_smul,map_sub,eq,sub_self,smul_zero]

theorem Track.gaps (h : Track A E rev m k z x q) :
    q 0 < q 2 ∧ q 2 < q 3 ∧ q 5 < q 0 + 1 := by
  have step (i : ℕ) :
      let t := A.clock6 (z i)
      (A.R 0).σ ≤ t 2 - t 0 ∧ (A.R 0).σ ≤ t 3 - t 2 ∧ (A.R 0).σ ≤ t 0 + 1 - t 5 := by
    rw [← (A.control.common (cell (m i) 0 (k i))).2.1]
    obtain ⟨h₁,h₂,_,h₄⟩ := ((A.control.marked _).reg.real (z i).val (z i).property).gaps
    refine ⟨?_,?_,?_⟩ <;> dsimp [ScaleArray.clock6,timesOf,Split.orderedTimes,Split.six] <;> linarith
  have c (j) := tendsto_pi_nhds.mp h.clock j
  have hp := A.control.pos.2.1
  exact ⟨sub_pos.mp (hp.trans_le (ge_of_tendsto' ((c 2).sub (c 0)) fun i => (step i).1)),
    sub_pos.mp (hp.trans_le (ge_of_tendsto' ((c 3).sub (c 2)) fun i => (step i).2.1)),
    sub_pos.mp (hp.trans_le (ge_of_tendsto' (((c 0).add_const 1).sub (c 5))
      fun i => (step i).2.2))⟩

theorem Track.rear_stations (h : Track A E rev m k z x q)
    {F X : Space →ₗ[ℝ] ℝ}
    (fv : F (hit K q rev-K.curve (q 0)) = 1)
    (xv : X (hit K q rev-K.curve (q 0)) = 0)
    (sep : ∀ R ∈ A.P, ∀ S ∈ A.P, F R = F S → X R = X S → R = S) :
    F (hit K q (!rev)-K.curve (q 0)) < 1 ∧
    ∀ s ∈ Icc (q 3) (q 4), X (K.curve s - K.curve (q 0)) = 0 →
      F (K.curve s - K.curve (q 0)) ∈
        Ioo 0 (F (hit K q (!rev)-K.curve (q 0))) := by
  let U := K.curve (q 0)
  let W := K.curve (q 3)
  let T := hit K q (!rev)
  have cv (j) : Tendsto (fun i => K.curve (A.clock6 (z i) j)) atTop (𝓝 (K.curve (q j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp h.clock j)
  have plane (j) : K.curve (q j) ∈ A.P := by
    apply (listed_closed A.pin.listed).mem_of_tendsto (cv j)
    refine Eventually.of_forall (fun i => ?_)
    have base : (A.test (m i) 0 (k i)).base (z i) ∈ connectedComponent (A.b (cell (m i) 0 (k i))) := by
      have mark := (h.stage i).marked
      cases rev <;> exact mark.1.1
    exact ((A.pin.universal _ E).1 (z i) base).1 j
  obtain ⟨d,f,hd,hf,_,td,vf⟩ := ray_limits (z := z) h.mono.tendsto_atTop
    (fun i => (h.stage i).precise) (fun i => (h.stage i).far) h.clock
  have eqT : T = K.curve (q (if rev then 2 else 5)) := by cases rev <;> rfl
  have hitT : T ∈ A.P := eqT.symm ▸ plane _
  have hitU : U ∈ A.P := plane 0
  have fp := zero_lt_one.trans (hd.trans hf)
  change F (hit K q rev-U) = 1 at fv
  change X (hit K q rev-U) = 0 at xv
  change hit K q rev = U + f • (W-U) at vf
  change T = U + d • (W-U) at td
  rw [vf,add_sub_cancel_left,map_smul,smul_eq_mul] at fv xv
  have fw : 0 < F (W-U) := pos_of_mul_pos_right (fv.trans_gt zero_lt_one) fp.le
  constructor
  · change F (T-U) < 1
    rw [td,add_sub_cancel_left,map_smul,smul_eq_mul]
    exact (mul_lt_mul_of_pos_right hf fw).trans_eq fv
  have xw : X (W-U) = 0 := (mul_eq_zero.mp xv).resolve_left fp.ne'
  have xt : X (T-U) = 0 := by rw [td,add_sub_cancel_left,map_smul,xw,smul_zero]
  have ft : F (W-U) < F (T-U) := by
    rw [td,add_sub_cancel_left,map_smul,smul_eq_mul]
    exact lt_mul_of_one_lt_left fw hd
  obtain ⟨lo,mid,hi⟩ := h.gaps
  obtain ⟨le,straight⟩ := h.straight
  have distinct (s) (hs : s ∈ Icc (q 3) (q 4)) : K.curve s ≠ U ∧ K.curve s ≠ T := by
    have a := (lo.trans mid).trans_le hs.1
    have b := hs.2.trans_lt h.blue
    rw [eqT]
    refine ⟨(knot_distinct K a (b.trans hi)).symm,?_⟩
    cases rev
    · exact knot_distinct K b (hi.trans (add_lt_add_left a _))
    exact (knot_distinct K (mid.trans_le hs.1) (by linarith)).symm
  intro s hs zero
  change F (K.curve s-U) ∈ Ioo 0 (F (T-U))
  change X (K.curve s-U) = 0 at zero
  rcases hs.1.eq_or_lt with eq|lt
  · rw [← eq]; exact ⟨fw,ft⟩
  obtain ⟨l,line⟩ := straight (lt.trans_le hs.2)
  have w := line _ ⟨le_rfl,le⟩
  have z' := line _ ⟨le,le_rfl⟩
  have ne (r) (hr : q 3 < r) (rb : r ≤ q 4) : W ≠ K.curve r :=
    knot_distinct K hr (by linarith [h.blue])
  have eqH (j) : E.H (K.curve (q j)) = E.d := by
    have mem := plane j
    rw [E.plane] at mem
    exact mem
  have onH := rear_constant w z' (ne _ (lt.trans_le hs.2) le_rfl) E.H
    ((eqH 3).trans (eqH 4).symm)
  rw [map_sub,sub_eq_zero] at xw zero xt
  have onX := rear_constant w (line _ hs) (ne _ lt hs.2) X (xw.trans zero.symm)
  have exclude (t) (ht : t ∈ Icc (q 3) s) :
      F (K.curve t-U) ≠ 0 ∧ F (K.curve t-U) ≠ F (T-U) := by
    have ht' : t ∈ Icc (q 3) (q 4) := ⟨ht.1,ht.2.trans hs.2⟩
    have mem : K.curve t ∈ A.P := by
      rw [E.plane]; exact (onH _ (line _ ht')).trans (eqH 3)
    have axial := (onX _ (line _ ht')).trans xw
    rw [map_sub,map_sub]
    exact ⟨fun eq => (distinct _ ht').1 (sep _ mem _ hitU (sub_eq_zero.mp eq) axial),
      fun eq => (distinct _ ht').2 (sep _ mem _ hitT (sub_left_inj.mp eq) (axial.trans xt.symm))⟩
  have cf : Continuous (fun t => F (K.curve t-U)) :=
    F.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  constructor
  · by_contra! bad
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' lt.le cf.continuousOn (show (0:ℝ) ∈
      Icc (F (K.curve s-U)) (F (K.curve (q 3)-U)) from ⟨bad,fw.le⟩)
    exact (exclude _ ht).1 eq
  by_contra! bad
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc lt.le cf.continuousOn (show F (T-U) ∈
    Icc (F (K.curve (q 3)-U)) (F (K.curve s-U)) from ⟨ft.le,bad⟩)
  exact (exclude _ ht).2 eq

end
end Tame.Ray.Box.Common
end

/-! ## FullArcFinish -/
section

/-! The far negative hit forces a trefoil. The strict comparison covers
all contacts of the limiting arc, even a whole interval of contacts. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology Mixed ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {a b : ℝ} {rev : Bool}
    {m k : ℕ → ℕ} {z : ∀ i, (A.test (m i) 0 (k i)).S}
    {x : ℕ → Fin 5 → ℝ} {q : Fin 6 → ℝ}

theorem Track.trefoil (h : Track A E rev m k z x q)
    (same : A.I = A.J) (full : FullArc K A.P A.I E a b) : Minor.HasCertificate K := by
  let u := finalTime rev a b
  let w := initialTime rev a b
  let p := projected rev q
  let y := liftedTime rev u p
  let g (j : Fin 5) (i : ℕ) := liftedTime rev u (x i) j
  let U := K.curve u
  let V := K.curve (y 4)
  let T := K.curve (y 1)
  have data (i) := (h.stage i).recovered same full
  have ends (i) : Arc.Ends K E.H E.d w u (g 4 i) := (data i).1
  have c (j) : Tendsto (g j) atTop (𝓝 (y j)) := h.lift_limit u j
  have cp (j) := (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp h.recovery j)
  have front : U = K.curve (p 0) :=
    tendsto_nhds_unique tendsto_const_nhds ((cp 0).congr fun i => (data i).2.2.1.symm)
  have image (j) : K.curve (y j) = K.curve (p j) :=
    tendsto_nhds_unique ((K.continuous.tendsto _).comp (c j))
      ((cp j).congr fun i => ((data i).2.2.2.1 j).symm)
  have eu : U = K.curve (q 0) := by
    rw [front]
    cases rev
    · change K.curve (q 1 + 1) = _
      rw [K.periodic,h.collapsed]
    change K.curve (q 0 + 0) = _
    rw [add_zero]
  have ev : V = hit K q rev := by
    unfold V; rw [image]
    cases rev <;> change K.curve (_ + (0:ℝ)) = _ <;> rw [add_zero] <;> rfl
  have et : T = hit K q (!rev) := by
    unfold T; rw [image]
    cases rev <;> change K.curve (_ + (0:ℝ)) = _ <;> rw [add_zero] <;> rfl
  have hn : E.H ≠ 0 := by
    intro he
    have e := E.normalized
    rw [he,LinearMap.zero_apply] at e
    exact zero_ne_one e
  have on : E.H V = E.d := by
    have lim := ((E.H.continuous_of_finiteDimensional.comp K.continuous).tendsto _).comp (c 4)
    exact tendsto_nhds_unique lim (tendsto_const_nhds.congr fun i => (ends i).planeV.symm)
  have hz : E.H (V-U) = 0 := by
    rw [map_sub,on,show E.H U = E.d from (ends 0).planar _ right_mem_uIcc,sub_self]
  have ne : V-U ≠ 0 := by
    rw [ev,eu]
    obtain ⟨lo,mid,hi⟩ := h.gaps
    have far := (mid.trans_le h.straight.1).trans h.blue
    apply sub_ne_zero.mpr
    cases rev
    · exact (knot_distinct K lo (far.trans hi)).symm
    exact (knot_distinct K (lo.trans far) hi).symm
  obtain ⟨F,X,fv,xv,Y,hy,fy,xy⟩ := Arc.normal_axes hn ne hz
  have sep : ∀ R ∈ A.P, ∀ S ∈ A.P, F R = F S → X R = X S → R = S := by
    intro R hr S hs fr xr
    rw [E.plane] at hr hs
    obtain ⟨_,_,_,_,sep⟩ := Arc.axes (F := F.toLinearMap) (X := X.toLinearMap) hn hz hy xv
      (show 0 < X Y by rw [xy]; exact zero_lt_one) fv
    exact sep R S fr xr ((show E.H R = E.d from hr).trans (show E.H S = E.d from hs).symm)
  have eq := h.rear_stations (F := F.toLinearMap) (X := X.toLinearMap)
    (by rw [← ev,← eu]; exact fv) (by rw [← ev,← eu]; exact xv) sep
  rw [← eu,← et] at eq
  have ok (t) (mem : t ∈ uIcc (y 3) (y 2)) (zero : X (K.curve t - U) = 0) :
      0 < F (K.curve t - U) ∧ F (K.curve t - U) < F (T-U) := by
    obtain ⟨s,hs,e⟩ := segment_lift h.straight.1 front t mem
    rw [e] at zero ⊢
    exact eq.2 s hs zero
  have small : Tendsto (fun i => A.narrowBound (m i)) atTop (𝓝 0) :=
    A.narrowBound_zero.comp h.mono.tendsto_atTop
  let F' (i) := (F (K.curve (g 4 i)-U))⁻¹ • F
  let X' (i) := X - X (K.curve (g 4 i)-U) • F' i
  refine Arc.moving_unsigned (K := K) (u := u) (w := w) (H := E.H) (d := E.d)
    (c 3) (c 2) (c 1) (c 4) fv xv eq.1 ok ends (fun i => (data i).2.1) small
    (fun i => (data i).2.2.2.2.1) ?_
  filter_upwards [(Arc.moving_axes (K := K) (u := u) (c 4) fv xv).2.2] with i axes
  have yn : X' i Y = 1 := by
    simp [X',F',fy,xy]
  exact (data i).2.2.2.2.2 (X' i).toLinearMap Y hy yn axes.2

end
end Tame.Ray.Box.Common
end

/-! ## OpposingFinish -/
section

/-! A section that survives the sweep must admit opposite end
signs. Only the one-sided case requires the full lifted arc. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem opposing_of_failure (same : A.I = A.J) (no : ¬ Minor.HasCertificate K) :
    ∃ F : PlaneEquation A.P, ArmEnd K F.H F.d A.I false ∧ ArmEnd K (-F.H) (-F.d) A.I true := by
  obtain ⟨F⟩ := plane_equation (K := K) ⟨A.P,A.pin.listed⟩
  have hp := listed_closed A.pin.listed
  obtain ⟨E,start⟩ : ∃ E : PlaneEquation A.P, ArmEnd K E.H E.d A.I false :=
    (arm_end_choice hp F A.pin.left false).elim (fun h => ⟨F,h⟩) (fun h => ⟨F.flip,h⟩)
  by_cases last : ArmEnd K (-E.H) (-E.d) A.I true
  · exact ⟨E,start,last⟩
  have stop := (arm_end_choice hp E A.pin.left true).resolve_right last
  by_cases first : ArmEnd K (-E.H) (-E.d) A.I false
  · exact ⟨E.flip,first,by simpa [PlaneEquation.flip] using stop⟩
  have both : ∀ r, ArmEnd K E.H E.d A.I r := Bool.forall_bool.mpr ⟨start,stop⟩
  have h : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r := Bool.forall_bool.mpr ⟨first,last⟩
  obtain ⟨a,b,full⟩ := canonical A E both
  obtain ⟨_,_,_,_,_,_,track⟩ := track_of_marks same no full both h
  exact (no (track.trefoil same full)).elim

end Tame.Ray.Box.Common
end

/-! ## ReflectFrame -/
section

/-!
# Realizing corrected heights by ray displacement

The frame coordinates used to compute the samples and levels stay fixed.
Only the affine evaluation at a sample uses the four corrected heights.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev Corrections := Fin 4 → Space → ℝ

def correctedFrame (n : Space) (r : Corrections) (v : FourPoints) : FourPoints :=
  fun i => v i + r i (v i) • n

def shiftFrame (n : Space) (r : Corrections) (i : Bool) (x : FrameBase D.τ) (s : ℝ) :=
  let v := vertices K D.w x
  let q := nominal D.c D.μ D.κ i v s + D.E i x s
  evalFrame (correctedFrame n r v) D.p q - evalFrame v D.p q

theorem shiftFrame_joint (n : Space) (i : Bool) :
    Continuous (fun t : (Fin 4 → ℝ) × FrameBase D.τ × ℝ =>
      D.shiftFrame n (fun j _ => t.1 j) i t.2.1 t.2.2) := by
  have cv : Continuous (fun t : (Fin 4 → ℝ) × FrameBase D.τ × ℝ => vertices K D.w t.2.1) :=
    (vertices_continuous K D.w).comp continuous_snd.fst
  have cq := ((continuous_nominal D.hc D.μ D.κ i).comp
    (cv.prodMk continuous_snd.snd)).add ((D.ce i).comp continuous_snd)
  have cw : Continuous (fun t : (Fin 4 → ℝ) × FrameBase D.τ × ℝ =>
      correctedFrame n (fun j _ => t.1 j) (vertices K D.w t.2.1)) :=
    continuous_pi fun j => ((continuous_apply j).comp cv).add
      (((continuous_apply j).comp continuous_fst).smul continuous_const)
  have result := ((continuous_evalFrame D.p).comp (cw.prodMk cq)).sub
    ((continuous_evalFrame D.p).comp (cv.prodMk cq))
  simpa only [Function.comp_def,Function.uncurry,Pi.sub_apply,Pi.add_apply,shiftFrame] using! result

theorem shiftFrame_cont (n : Space) {r : Corrections} (cr : ∀ i, Continuous (r i)) (i : Bool) :
    Continuous (D.shiftFrame n r i).uncurry := by
  have cv : Continuous fun t : FrameBase D.τ × ℝ => vertices K D.w t.1 :=
    (vertices_continuous K D.w).comp continuous_fst
  have ca : Continuous fun t : FrameBase D.τ × ℝ => fun j =>
      r j (vertices K D.w t.1 j) := continuous_pi fun j => (cr j).comp ((continuous_apply j).comp cv)
  simpa only [Function.comp_def,Function.uncurry,id_eq,shiftFrame,correctedFrame] using!
    (D.shiftFrame_joint n i).comp (ca.prodMk continuous_id)

theorem shiftFrame_seam (n : Space) (r : Corrections)
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u)) (i : Bool)
    (d : Icc D.τ (1-D.τ)) (u : Bool → Time) :
    D.shiftFrame n r i (topEdge d,u) = D.shiftFrame n r i (bottom d,u) := by
  funext s
  simp only [shiftFrame,vertices_seam,seam]

def adjustedRay (n : Space) (r : Corrections) (i : Bool) (x : FrameBase D.τ) (s : ℝ) :=
  pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x s + D.shiftFrame n r i x s

def addHeight (r : Corrections) : Fin 6 → Space → ℝ :=
  ![fun _ => 0,r 1,r 3,r 2,r 0,fun _ => 0]

def heights {P : Set Space} (A : PlaneEquation P) (r : Corrections) (z : TestPoint D.τ)
    (k : Fin 6) :=
  let y := K.curve (D.time z k)
  A.H y - A.d + addHeight r k y

def adjustedSix (n : Space) (r : Corrections) (z : TestPoint D.τ) : Fin 6 → Space :=
  let v := correctedFrame n r (vertices K D.w z.1)
  ![v 0,v 1,travel K (z.1.1,z.2.1),v 2,v 3,travel K (z.1.1,z.2.2.1)]

theorem heights_eq {P : Set Space} (A : PlaneEquation P) (r : Corrections)
    (z : TestPoint D.τ) (k : Fin 6) :
    A.H (D.adjustedSix A.n r z (modelToCyclic k)) - A.d = D.heights A r z k := by
  have eq : D.adjustedSix A.n r z (modelToCyclic k) = K.curve (D.time z k) +
      addHeight r k (K.curve (D.time z k)) • A.n := by
    fin_cases k
    · change travel K (z.1.1,z.2.1) = travel K (z.1.1,z.2.1) + (0:ℝ) • A.n
      rw [zero_smul,add_zero]
    · rfl
    · rfl
    · rfl
    · rfl
    change travel K (z.1.1,z.2.2.1) = travel K (z.1.1,z.2.2.1) + (0:ℝ) • A.n
    rw [zero_smul,add_zero]
  rw [eq,map_add,map_smul,smul_eq_mul,A.normalized,mul_one,add_sub_right_comm]
  rfl

theorem adjustedRay_eq {x : TestPoint D.τ} (real : D.Real x) (strict : D.strict x) :
    ∀ᶠ z in 𝓝 x, ∀ (n : Space) (r : Corrections) (i : Bool),
      D.adjustedRay n r i z.1 (D.value i z) =
        evalFrame (correctedFrame n r (vertices K D.w z.1)) D.p (D.sample i z) := by
  filter_upwards [StrictAt.eventually_pair strict D.ht D.hc D.he D.ce real]
    with z eq n r i
  cases i <;> simp only [adjustedRay,shiftFrame,value,sample,Bool.false_eq_true,if_false,
    if_true,eq.1,eq.2,add_sub_cancel]

end
end Tame.Ray.Box.ConeTest
end

/-! ## ReflectMix -/
section

/-!
# Incidence equations with corrected frame heights

Both colors use the same correction of the observed frame. The heights
at V and D are always those of the original knot.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift Displacement
noncomputable section
variable {K : Knot} (D : ConeTest K)

structure AdjustedHits (n : Space) (r : Corrections) (F : Field) (e : ℝ)
    (z : TestPoint D.τ) : Prop where
  red : D.adjustedRay n r false z.1 (D.value false z) -
    e • F false (vertices K D.w z.1,D.value false z) = travel K (z.1.1,z.2.1)
  blue : D.adjustedRay n r true z.1 (D.value true z) -
    e • F true (vertices K D.w z.1,D.value true z) = travel K (z.1.1,z.2.2.1)

theorem adjusted_mix {P : Set Space} (A : PlaneEquation P)
    {x : TestPoint D.τ} (real : D.Real x) (strict : D.strict x) :
    ∀ᶠ z in 𝓝 x, ∀ (r : Corrections) (F : Field) (e : ℝ), 0 < e →
      D.AdjustedHits A.n r F e z →
      mix (D.cols z) (fun k => D.heights A r z k / e) = D.target A.H F z := by
  filter_upwards [D.adjustedRay_eq real strict] with z heq r F e pe h
  obtain ⟨red,blue⟩ := h
  rw [heq] at red blue
  simpa only [D.heights_eq A] using
    D.mix_hits A.H A.d F (D.adjustedSix A.n r z) z pe.ne' red blue

end
end Tame.Ray.Box.ConeTest
end

/-! ## EqualTaperOriginal -/
section

/-! At zero auxiliary displacement a corrected record with all four
corrections zero already solves the original equations. -/
namespace Tame.Ray.Box.ConeTest
open Set Split Lift
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem original {F : Field} {z : TestPoint D.τ} {n : Space}
    {r : Space → ℝ} {G : Field} (hz : z ∈ D.shifted F 1)
    (hit : D.AdjustedHits n (fun _ => r) G 0 z)
    (zero : ∀ i, r (vertices K D.w z.1 i) = 0) : z ∈ D.S := by
  have eq : correctedFrame n (fun _ => r) (vertices K D.w z.1) = vertices K D.w z.1 := by
    funext i
    simp only [correctedFrame,zero,zero_smul,add_zero]
  have vanish (i s) : D.shiftFrame n (fun _ => r) i z.1 s = 0 := by
    simp only [shiftFrame,eq,sub_self]
  obtain ⟨lev,gap,sep,hr,hs,_,_,prog⟩ := hz
  obtain ⟨red,blue⟩ := hit
  simp only [adjustedRay,vanish,add_zero,zero_smul,sub_zero] at red blue
  exact ⟨lev,gap,sep,hr,hs,red,blue,prog⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## ReflectBound -/
section

/-!
# Uniform control over both station intervals

Compactness gives a single height tolerance for every frame and station
of the test. The bound is independent of the size of the neighborhoods
used to change the four heights.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

set_option maxHeartbeats 600000 in
theorem shiftFrame_small (n : Space) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : Corrections, (∀ j y, |r j y| < δ) →
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame n r i x s‖ < ε := by
  let L := (univ : Set (FrameBase D.τ)) ×ˢ Icc 0 (lastStation K)
  have compact : IsCompact L := isCompact_univ.prod isCompact_Icc
  have both (i : Bool) : ∀ᶠ a : Fin 4 → ℝ in 𝓝 0, ∀ y ∈ L,
      ‖D.shiftFrame n (fun j _ => a j) i y.1 y.2‖ < ε := by
    apply compact.eventually_forall_of_forall_eventually
    intro y _
    apply ((D.shiftFrame_joint n i).norm.tendsto (0,y)).eventually_lt_const
    have eq : correctedFrame n (fun _ _ => 0) (vertices K D.w y.1) = vertices K D.w y.1 := by
      funext j
      simp [correctedFrame]
    change ‖D.shiftFrame n (fun _ _ => 0) i y.1 y.2‖ < ε
    simpa only [shiftFrame,eq,sub_self,norm_zero] using pos
  have all := eventually_all.mpr both
  obtain ⟨δ,pδ,sub⟩ := Metric.mem_nhds_iff.mp all
  refine ⟨δ,pδ,?_⟩
  intro r small i x s hs
  let a := fun j => r j (vertices K D.w x j)
  have mem : a ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff pδ]
    intro j
    rw [Real.norm_eq_abs]
    exact small _ _
  exact sub mem i (x,s) ⟨mem_univ _,hs⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## EqualSignsSparse -/
section

/-!
# Exact vanishing for directed corrections

The corrections need only vanish on the common interval. At inactive
frame points, a whole parameter neighborhood lies in the same interval.
The corrected heights are therefore supported on the at most two
active indices of the original record.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Displacement
noncomputable section
variable {K : Knot} {P I : Set Space} {t : ℝ}
    (D : ConeTest K) {x : D.S}

theorem inactive_zero (E : PlaneEquation P) (sec : SectionInterval K P I)
    (inside : ∀ j, (D.base x).val j ∈ I)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) :
    ∀ᶠ z in 𝓝 x.val, ∀ i, K.curve (D.time x.val i) ∉ K.activeImage P →
      ∀ r : Space → ℝ, (∀ y ∈ I, r y = 0) → D.heights E (fun _ => r) z i = 0 := by
  let t := timesOf (τ := D.τ) D.hw D.hs
  have frame : ∀ᶠ z in 𝓝 x.val, ∀ j,
      K.curve (t x.val (frameIndex j)) ∉ K.activeImage P →
      K.curve (t z (frameIndex j)) ∈ I := by
    simp only [eventually_all]
    intro j off
    have m : K.curve (t x.val (frameIndex j)) ∈ I := by
      rw [show K.curve (t x.val (frameIndex j)) = (D.base x).val j from
        six_frame K D.hw D.hs x.val.1 x.val.2.1 x.val.2.2.1 j]
      exact inside j
    exact (((continuous_apply (frameIndex j)).comp (timesOf_cont D.hw D.hs)).tendsto _).eventually
      (sec.near m (flat_of_inactive E.closed (sec.on_plane m) off))
  filter_upwards [D.inactive_heights (x := x) E on,frame] with z h v i off r hr
  rw [heights,h i off,zero_add]
  fin_cases i
  · rfl
  · exact hr _ (v 1 off)
  · exact hr _ (v 3 off)
  · exact hr _ (v 2 off)
  · exact hr _ (v 0 off)
  rfl

theorem no_new_near (E : PlaneEquation P) (sec : SectionInterval K P I)
    (reg : D.Regular) (inside : ∀ j, (D.base x).val j ∈ I)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, ∀ r : Space → ℝ, (∀ y ∈ I, r y = 0) →
      D.AdjustedHits E.n (fun _ => r) (fun _ _ => 0) 1 z →
      ∀ i, D.heights E (fun _ => r) z i = 0 := by
  have real := reg.real _ x.property
  filter_upwards [D.adjusted_mix E real (reg.interior _ x.property),D.near_zero (x := x) real sp,
    D.inactive_zero E sec inside on] with z mixz rigid vanish r hr hit
  apply rigid _ (fun i off => vanish i off r hr)
  simpa only [div_one,target,map_zero,zero_div,Prod.mk_zero_zero] using mixz _ _ 1 one_pos hit

end
end Tame.Ray.Box.ConeTest
end

/-! ## EqualSignsNear -/
section

/-!
# Opposing signs exclude the second displacement

On one ordering of the common interval the second coordinate is
nonnegative. On the other ordering the first coordinate is nonpositive.
The same inequalities hold near the record at every positive amplitude.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Displacement
noncomputable section
variable {K : Knot} {P I : Set Space}
    (D : ConeTest K) {x : D.S}

def oppField (E : PlaneEquation P) : Field :=
  fun i y => ((if i then (-1:ℝ) else 1) * D.scale i y.1 y.2) • E.n

theorem oppField_cont (E : PlaneEquation P) (i : Bool) : Continuous (D.oppField E i) :=
  (continuous_const.mul (D.scale_cont i)).smul continuous_const

private theorem opp_target (E : PlaneEquation P) (x : D.S) :
    ∀ᶠ z in 𝓝 x.val, D.target E.H (D.oppField E) z = (1,-1) := by
  filter_upwards [((D.distAt_cont false).tendsto _).eventually_ne (D.distAt_ne _ x.property),
    ((D.distAt_cont true).tendsto _).eventually_ne (D.distAt_ne _ x.property)] with z a b
  apply Prod.ext
  · change E.H ((1 * D.distAt false z) • E.n) / D.distAt false z = 1
    rw [map_smul,smul_eq_mul,E.normalized,mul_one,one_mul,div_self a]
  change E.H ((-1 * D.distAt true z) • E.n) / D.distAt true z = -1
  rw [map_smul,smul_eq_mul,E.normalized,mul_one,mul_div_cancel_right₀ _ b]

def rawCols (z : TestPoint D.τ) :=
  Model.changed D.p (D.distAt false z) (D.distAt true z) (D.sample false z) (D.sample true z)

private theorem sectors_near (reg : D.Regular) (x : D.S) :
    ∀ᶠ z in 𝓝 x.val, Model.Sectors (D.rawCols z) := by
  refine Model.Sectors.stable (F := D.rawCols) (reg.real _ x.property).fit.sectors
    ?_ (fun _ => rfl) (fun _ => rfl)
  exact Model.changed_tendsto D.p ((D.distAt_cont false).tendsto _) ((D.distAt_cont true).tendsto _)
    ((D.sample_cont false).tendsto _) ((D.sample_cont true).tendsto _)
    (D.distAt_ne false x.property) (D.distAt_ne true x.property)

private theorem incompatible {f : Fin 6 → ℝ × ℝ} {h : Heights} (sec : Model.Sectors f)
    (hu : h 1 ≤ 0) (hz : h 2 ≤ 0) (hw : 0 ≤ h 3) (ha : 0 ≤ h 4)
    (flat : (h 2 = 0 ∧ h 4 = 0 ∧ h 5 = 0) ∨ (h 0 = 0 ∧ h 1 = 0 ∧ h 3 = 0)) :
    mix (fun i => Model.orient i • f i) h ≠ (1,-1) := by
  intro bad
  rcases flat with ⟨z,a,d⟩|⟨v,u,w⟩
  · have eq : Model.row (fun i => (f i).2) h = -1 := by
      rw [Model.row_sum]
      exact congrArg Prod.snd bad
    simp only [Model.row,sec.Vy,z,a,d,neg_zero,mul_zero,zero_mul,add_zero,sub_zero] at eq
    linarith only [eq,mul_nonpos_of_nonneg_of_nonpos sec.Uy.le hu,
      mul_nonneg (sec.first 3).2.1 hw]
  have eq : Model.row (fun i => (f i).1) h = 1 := by
    rw [Model.row_sum]
    exact congrArg Prod.fst bad
  simp only [Model.row,sec.Dx,v,u,w,mul_zero,zero_mul,add_zero,sub_zero] at eq
  linarith only [eq,mul_nonpos_of_nonneg_of_nonpos (sec.first 2).1 hz,
    mul_nonneg sec.Ax.le ha]

private theorem either_band {t : Fin 6 → ℝ} (hp : IsClosed P) (hi : SectionInterval K P I)
    (ord : StrictMono t) (len : t 5 < t 0 + 1)
    (front : ∀ s ∈ Icc (t 0) (t 1), K.curve s ∈ I)
    (rear : ∀ s ∈ Icc (t 3) (t 4), K.curve s ∈ I) :
    Common.Band K I t false ∨ Common.Band K I t true := by
  have au := ord (by decide : (0 : Fin 6) < 1)
  have wz := ord (by decide : (3 : Fin 6) < 4)
  have za := (ord (by decide : (4 : Fin 6) < 5)).trans len
  by_cases h : ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ I
  · exact Or.inr h
  push Not at h
  obtain ⟨x,⟨ax,xz⟩,off⟩ := h
  have ux : t 1 < x := lt_of_not_ge (fun h => off (front _ ⟨ax,h⟩))
  have xw : x < t 3 := lt_of_not_ge (fun h => off (rear _ ⟨h,xz⟩))
  have u : K.curve (t 1 + 1) ∈ I := by rw [K.periodic]; exact front _ ⟨au.le,le_rfl⟩
  have w := rear _ ⟨le_rfl,wz.le⟩
  have wu := (wz.trans za).trans (add_lt_add_left au 1)
  have b := hi.in_turn hp off w u ⟨xw,(wz.trans za).trans_le (add_le_add_left ax _)⟩
    ⟨xw.trans wu,add_lt_add_left ux 1⟩
  rw [uIcc_of_le wu.le] at b
  exact Or.inl b

theorem no_adjusted_near (E : PlaneEquation P) (sec : SectionInterval K P I)
    (reg : D.Regular) (inside : ∀ j, (D.base x).val j ∈ I)
    (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (arc : WithinIntervals K D.w x.val.1 I I)
    {r : Space → ℝ} (fix : ∀ y ∈ I, r y = 0)
    (signs : ∀ {t s}, t < s → (∀ u ∈ Icc t s, K.curve u ∈ I) →
      (∀ᶠ v in 𝓝 t, 0 ≤ E.H (K.curve v) - E.d + r (K.curve v)) ∧
      (∀ᶠ v in 𝓝 s, E.H (K.curve v) - E.d + r (K.curve v) ≤ 0)) :
    ∀ᶠ z in 𝓝 x.val, ∀ e : ℝ, 0 < e →
      ¬ D.AdjustedHits E.n (fun _ => r) (D.oppField E) e z := by
  let t := timesOf D.hw D.hs x.val
  have hp : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  have real := reg.real _ x.property
  have ord : StrictMono t := real.fit.order
  have au := ord (by decide : (0 : Fin 6) < 1)
  have wz := ord (by decide : (3 : Fin 6) < 4)
  have front : ∀ u ∈ Icc (t 0) (t 1), K.curve u ∈ I := arc false
  have rear : ∀ u ∈ Icc (t 3) (t 4), K.curve u ∈ I := arc true
  obtain ⟨startA,stopU⟩ := signs au front
  obtain ⟨startW,stopZ⟩ := signs wz rear
  have band := either_band hp sec ord real.fit.width front rear
  filter_upwards [D.adjusted_mix E real (reg.interior _ x.property),D.inactive_zero E sec inside on,
    D.sectors_near reg x,D.opp_target E x,
    ((D.time_cont 1).tendsto x.val).eventually stopU,((D.time_cont 2).tendsto x.val).eventually stopZ,
    ((D.time_cont 3).tendsto x.val).eventually startW,((D.time_cont 4).tendsto x.val).eventually startA]
    with z hit zero sector target u zz w a e he bad
  have eq := hit _ _ _ he bad
  rw [target] at eq
  let h (j : Fin 6) := D.heights E (fun _ => r) z j / e
  apply incompatible (h := h) sector (div_nonpos_of_nonpos_of_nonneg u he.le)
    (div_nonpos_of_nonpos_of_nonneg zz he.le) (div_nonneg w he.le) (div_nonneg a he.le) _ eq
  have vanish (j : Fin 6) (off : K.curve (D.time x.val j) ∉ K.activeImage P) : h j = 0 := by
    unfold h
    rw [zero _ off r fix,zero_div]
  rcases band with b|b
  · left
    have no (j) := @Common.labels K P I t hp sec ord real.fit.width false b j
    exact ⟨vanish 2 (fun p => (no 2 p).1 rfl),
      vanish 4 (fun p => (no 4 p).2.1 rfl),
      vanish 5 (fun p => (no 5 p).2.2 rfl)⟩
  right
  have no (j) := @Common.labels K P I t hp sec ord real.fit.width true b j
  exact ⟨vanish 0 (fun p => (no 0 p).1 rfl),
    vanish 1 (fun p => (no 1 p).2.1 rfl),
    vanish 3 (fun p => (no 3 p).2.2 rfl)⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## EqualSignsCompact -/
section

/-!
# Uniformity on the closed product of four section intervals

The compact set of station pairs is used twice. First, all sufficiently
small displacements over a fixed neighborhood obey the same vanishing
criterion. Then, for a fixed correction, the second displacement may
be chosen small enough on a whole compact support.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} {P I : Set Space} (D : ConeTest K)
  {X : Type} [TopologicalSpace X]

set_option maxHeartbeats 1000000 in
private theorem field_closed (G : X → Field)
    (cg : ∀ i, Continuous (fun t : X × FourPoints × ℝ => G t.1 i t.2)) :
    IsClosed {y : X × TestPoint D.τ | y.2 ∈ D.shifted (G y.1) 1} := by
  apply contact_closed K D.ht D.hw D.hs D.ρ D.σ D.C D.cc
    (z := fun y : X × TestPoint D.τ => y.2) continuous_snd
    (continuous_const (y := D.level)) (R := fun y => D.moved (G y.1) 1)
  intro i r hr
  have cp := pair_cont K D.hw D.hs D.p D.μ D.κ D.E D.ht D.hc D.η D.ce
  exact ((cp i).comp (continuous_snd.fst.prodMk hr)).sub
    ((continuous_const (y := (1:ℝ))).smul ((cg i).comp (continuous_fst.prodMk
      (((vertices_continuous K D.w).comp continuous_snd.fst).prodMk hr))))

theorem lift_near {S : Set FourPoints} (compact : IsCompact S)
    (T : Set (TestPoint D.τ))
    (near : ∀ x : D.S, (D.base x).val ∈ S → T ∈ 𝓝 x.val) :
    ∃ U : Set FourPoints, IsOpen U ∧ S ⊆ U ∧ ∃ δ > (0:ℝ),
      ∀ F : Field, (∀ i v s, s ∈ Icc 0 (lastStation K) → ‖F i (v,s)‖ ≤ δ) →
      ∀ z ∈ D.shifted F 1, vertices K D.w z.1 ∈ U → z ∈ T := by
  let B := Metric.closedBall (0 : Bool → Space) 1
  let G := fun d : Bool → Space => (fun i _ => d i : Field)
  let L := (B ×ˢ (testWindow K D.τ \ interior T)) ∩
    {p : (Bool → Space) × TestPoint D.τ | p.2 ∈ D.shifted (G p.1) 1}
  have cg : ∀ i, Continuous (fun t : (Bool → Space) × FourPoints × ℝ => G t.1 i t.2) :=
    fun i => (continuous_apply i).comp continuous_fst
  have cl : IsCompact L := ((isCompact_closedBall _ _).prod
    ((compact_testWindow K D.τ).diff isOpen_interior)).inter_right (D.field_closed G cg)
  let f := fun p : (Bool → Space) × TestPoint D.τ => (p.1, vertices K D.w p.2.1)
  have cf : Continuous f := continuous_fst.prodMk
    ((vertices_continuous K D.w).comp continuous_snd.fst)
  have miss : {(0 : Bool → Space)} ×ˢ S ⊆ (f '' L)ᶜ := by
    rintro ⟨d,v⟩ ⟨hd,hv⟩ ⟨⟨a,z⟩,⟨⟨_,_,out⟩,hit⟩,e⟩
    obtain rfl : d = 0 := hd
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have real : z ∈ D.S := by
      change z ∈ D.shifted (G 0) 1 at hit
      simpa only [G,Pi.zero_apply,shifted,contactSet,moved,smul_zero,sub_zero,ConeTest.S,RawTest] using hit
    exact out (mem_interior_iff_mem_nhds.mpr (near ⟨z,real⟩ hv))
  obtain ⟨W,U,op,ou,zero,sub,free⟩ := generalized_tube_lemma
    isCompact_singleton compact (cl.image cf).isClosed.isOpen_compl miss
  obtain ⟨d,hd,b⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (zero rfl))
  refine ⟨U,ou,sub,min 1 (d/2),by positivity,?_⟩
  intro F small z hz here
  let q := fun i => F i (vertices K D.w z.1,D.value i z)
  have hq : ‖q‖ ≤ min 1 (d/2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ min 1 (d/2))).mpr
    intro i
    apply small
    cases i
    · exact hz.2.2.2.1
    exact hz.2.2.2.2.1
  have vert : q ∈ W := b (by
    rw [Metric.mem_ball,dist_zero_right]
    exact hq.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd)))
  by_contra out
  apply free (a := f (q,z)) ⟨vert,here⟩
  have hit : z ∈ D.shifted (G q) 1 :=
    ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,hz.2.2.2.2.2⟩
  exact ⟨(q,z),⟨⟨by unfold B; rw [Metric.mem_closedBall,dist_zero_right];
                       exact hq.trans (min_le_left _ _),
      D.hit_window hz,fun h => out (interior_subset h)⟩,hit⟩,rfl⟩

theorem positive_near (F : ℝ → Field)
    (cf : ∀ i, Continuous (fun t : ℝ × FourPoints × ℝ => F t.1 i t.2))
    {Z : Set FourPoints} (closed : IsClosed Z)
    (near : ∀ x ∈ D.shifted (F 0) 1, vertices K D.w x.1 ∈ Z →
      ∀ᶠ z in 𝓝 x, ∀ e : ℝ, 0 < e → z ∉ D.shifted (F e) 1) :
    ∀ᶠ e : ℝ in 𝓝 0, 0 < e → ∀ z ∈ D.shifted (F e) 1, vertices K D.w z.1 ∉ Z := by
  by_contra bad
  rw [not_eventually] at bad
  push Not at bad
  let S := {e : ℝ | 0 < e ∧ ∃ z ∈ D.shifted (F e) 1, vertices K D.w z.1 ∈ Z}
  have clos : 0 ∈ closure S := mem_closure_iff_frequently.mpr bad
  obtain ⟨e,m,te⟩ := mem_closure_iff_seq_limit.mp clos
  choose z hit inside using fun n => (m n).2
  obtain ⟨x,_,φ,mono,tz⟩ := (compact_testWindow K D.τ).tendsto_subseq
    (x := z) (fun j => D.hit_window (hit j))
  have hx := (D.field_closed F cf).mem_of_tendsto
    ((te.comp mono.tendsto_atTop).prodMk_nhds tz)
    (Eventually.of_forall (fun j => hit (φ j)))
  have here : vertices K D.w x.1 ∈ Z := closed.mem_of_tendsto
    (((vertices_continuous K D.w).tendsto _).comp tz.fst_nhds)
    (Eventually.of_forall (fun j => inside (φ j)))
  obtain ⟨i,no⟩ := (tz.eventually (near x hx here)).exists
  exact no _ (m (φ i)).1 (hit (φ i))

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongField -/
section

/-!
# Continuous bounded physical displacements

A function on the frame parameters that agrees at the two copies of
the seam descends to the actual four vertices. Include the station in
the quotient, so the resulting function is jointly continuous. The
image of this compact domain is closed, and a radial retraction after
extension preserves the bound on the entire ambient space.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem physicalField (F : Bool → FrameBase D.τ → ℝ → Space)
    (seam : ∀ i d u, F i (topEdge d,u) = F i (bottom d,u))
    (cont : ∀ i, Continuous (F i).uncurry)
    {ε : ℝ} (he : 0 < ε)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖F i x s‖ ≤ ε) :
    ∃ G : Field, (∀ i, Continuous (G i)) ∧ (∀ i z, ‖G i z‖ ≤ ε) ∧
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = F i x s := by
  choose g cg eq using fun i => D.on_vertices (F i) (seam i) (cont i)
  have pos (i z) : 0 < max ε ‖g i z‖ := he.trans_le (le_max_left _ _)
  refine ⟨fun i z => (ε / max ε ‖g i z‖) • g i z,?_,?_,?_⟩
  · exact fun i => (continuous_const.div (continuous_const.max (cg i).norm)
      (fun z => (pos i z).ne')).smul (cg i)
  · intro i z
    rw [norm_smul_of_nonneg (div_pos he (pos i z)).le,div_mul_eq_mul_div,div_le_iff₀ (pos i z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) he.le
  intro i x s hs
  dsimp only
  rw [eq i x s hs,max_eq_left (bound i x s hs),div_self he.ne',one_smul]

theorem shiftField
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (n : Space) {r : Corrections} (cr : ∀ i, Continuous (r i))
    {ε : ℝ} (he : 0 < ε)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame n r i x s‖ ≤ ε) :
    ∃ G : Field, (∀ i, Continuous (G i)) ∧ (∀ i z, ‖G i z‖ ≤ ε) ∧
      ∀ i x, ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = D.shiftFrame n r i x s :=
  D.physicalField _ (D.shiftFrame_seam n r seam) (D.shiftFrame_cont n cr) he bound

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongFieldBasic -/
section

/-!
# Scaling a physical displacement and the four height corrections

The affine evaluation is linear in the vertex data. Thus multiplying
the displacement by a cutoff is the same as multiplying all four
height corrections and the extra ray displacement by that cutoff.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split Lift
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem correction_scaled (v : FourPoints) (p : ℝ) (q : Model.Point)
    (n : Space) (r : Corrections) (a : ℝ) :
    evalFrame (correctedFrame n (fun i x => a * r i x) v) p q - evalFrame v p q =
      a • (evalFrame (correctedFrame n r v) p q - evalFrame v p q) := by
  simp only [evalFrame_apply,frameMap_apply,correctedFrame,mul_smul,smul_sub,smul_add,smul_comm a]
  abel

theorem shiftFrame_scaled (n : Space) (r : Corrections) (a : ℝ) (i : Bool)
    (x : FrameBase D.τ) (s : ℝ) :
    D.shiftFrame n (fun j y => a * r j y) i x s = a • D.shiftFrame n r i x s :=
  correction_scaled _ _ _ n r a

def mixField (α : FourPoints → ℝ) (G H : Field) (e : ℝ) : Field :=
  fun i v => α v.1 • (e • H i v - G i v)

theorem mixField_hits {n : Space} {r : Corrections} {G F : Field}
    (eg : ∀ i (x : FrameBase D.τ), ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = D.shiftFrame n r i x s)
    (α : FourPoints → ℝ) (e : ℝ) (z : TestPoint D.τ) (hit : z ∈ D.shifted (mixField α G F e) 1) :
    D.AdjustedHits n (fun i y => α (vertices K D.w z.1) * r i y) F (α (vertices K D.w z.1)*e) z := by
  have eq (i : Bool) (s : ℝ) (hs : s ∈ Icc 0 (lastStation K)) :
      D.moved (mixField α G F e) 1 i z.1 s =
        D.adjustedRay n (fun j y => α (vertices K D.w z.1) * r j y) i z.1 s -
          (α (vertices K D.w z.1)*e) • F i (vertices K D.w z.1,s) := by
    unfold moved adjustedRay mixField
    rw [one_smul,eg _ _ _ hs,D.shiftFrame_scaled,smul_sub,mul_smul]
    abel
  obtain ⟨_,_,_,hr,hb,red,blue,_⟩ := hit
  exact ⟨(eq false _ hr).symm.trans red,(eq true _ hb).symm.trans blue⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## StrongFieldMix -/
section

/-!
# One continuous family combining the two displacements

The cutoff vanishes off a compact patch. It suffices to bound the
opposing ray field there, on the compact station interval.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split
noncomputable section
variable {K : Knot} {P : Set Space}
    {Z : Set FourPoints} {α : FourPoints → ℝ} {ε : ℝ}

private theorem mixField_bound {G H : Field} (he : 0 < ε)
    (small : ∀ i z, ‖G i z‖ ≤ ε/2) (ch : ∀ i, Continuous (H i)) (cz : IsCompact Z)
    (unit : ∀ v, α v ∈ Icc 0 1) (zero : ∀ v, v ∉ Z → α v = 0) (K : Knot) :
    ∃ C > 0, ∀ e : ℝ, |e| < C → ∀ i v s, s ∈ Icc 0 (lastStation K) →
      ‖mixField α G H e i (v,s)‖ ≤ ε := by
  have compact := cz.prod (isCompact_Icc (a := 0) (b := lastStation K))
  choose R pos bound using fun i => (compact.image (ch i)).isBounded.exists_pos_norm_le
  let M := max (R false) (R true)
  have hm : 0 < M := (pos false).trans_le (le_max_left _ _)
  refine ⟨(ε/2)/M,div_pos (half_pos he) hm,?_⟩
  intro e le i v s hs
  by_cases hv : v ∈ Z
  · have b : R i ≤ M := by
      cases i
      · exact le_max_left _ _
      exact le_max_right _ _
    have h : ‖e • H i (v,s)‖ ≤ ε/2 := by
      rw [norm_smul,Real.norm_eq_abs]
      have hb := (bound i _ (mem_image_of_mem _ (Set.mk_mem_prod hv hs))).trans b
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg e)).trans ((lt_div_iff₀ hm).mp le).le
    have sub := (norm_sub_le _ _).trans ((add_le_add h (small i (v,s))).trans_eq (add_halves ε))
    rw [mixField,norm_smul_of_nonneg (unit v).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unit v).2).trans sub
  simpa [mixField,zero v hv] using he.le

theorem combinedField (D : ConeTest K) (E : PlaneEquation P)
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (he : 0 < ε) {r : Space → ℝ} (cr : Continuous r)
    (bound : ∀ i x, ∀ s ∈ Icc 0 (lastStation K), ‖D.shiftFrame E.n (fun _ => r) i x s‖ ≤ ε/2)
    (ca : Continuous α) (cz : IsCompact Z) (unit : ∀ v, α v ∈ Icc 0 1) (zero : ∀ v, v ∉ Z → α v = 0) :
    ∃ F : ℝ → Field, (∀ i, Continuous (fun t : ℝ × FourPoints × ℝ => F t.1 i t.2)) ∧
      (∀ e i, Continuous (F e i)) ∧
      (∀ e z, z ∈ D.shifted (F e) 1 →
        D.AdjustedHits E.n (fun _ y => α (vertices K D.w z.1) * r y)
          (D.oppField E) (α (vertices K D.w z.1)*e) z) ∧
      (∀ i v, v ∉ Z → ∀ e s, F e i (v,s) = 0) ∧
      ∃ C > 0, ∀ e : ℝ, |e| < C → ∀ i v s, s ∈ Icc 0 (lastStation K) → ‖F e i (v,s)‖ ≤ ε := by
  obtain ⟨G,cg,small,eg⟩ := D.shiftField seam E.n (r := fun _ => r) (fun _ => cr) (half_pos he) bound
  have ch := D.oppField_cont E
  obtain ⟨C,hc,limit⟩ := mixField_bound (H := D.oppField E) he small ch cz unit zero K
  refine ⟨mixField α G (D.oppField E),?_,?_,D.mixField_hits eg α,?_,C,hc,limit⟩
  · intro i
    exact (ca.comp continuous_snd.fst).smul
      ((continuous_fst.smul ((ch i).comp continuous_snd)).sub ((cg i).comp continuous_snd))
  · intro e i
    exact (ca.comp continuous_fst).smul (((continuous_const (y := e)).smul (ch i)).sub (cg i))
  intro i v out e s
  simp only [mixField,zero v out,zero_smul]

end
end Tame.Ray.Box.ConeTest
end

/-! ## EqualSignsFinish -/
section

/-!
# The two displacements on a fixed patch

A hit at zero second amplitude forces every corrected height to vanish.
The cutoff is therefore one, and the four vertices belong to the
original section. The opposing displacement now excludes all positive
amplitudes in a neighborhood of this record.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} {P I V : Set Space} (D : ConeTest K)
    {U Z V₀ : Set FourPoints} {α : FourPoints → ℝ} {r : Space → ℝ}

def exactZone (E : PlaneEquation P) (I : Set Space) (V₀ : Set FourPoints) :
    Set (TestPoint D.τ) :=
  {z | vertices K D.w z.1 ∈ V₀ ∧ ∀ f : Space → ℝ, (∀ y ∈ I, f y = 0) →
    D.AdjustedHits E.n (fun _ => f) (fun _ _ => 0) 1 z →
    ∀ i, D.heights E (fun _ => f) z i = 0}

theorem patch_zero (E : PlaneEquation P) (patch : AnchorPatch D P I V V₀ U Z α)
    (fix : ∀ y ∈ I, r y = 0)
    (extra : ∀ y ∈ V, y ∈ range K.curve → y ∉ I → E.H y - E.d + r y ≠ 0)
    (out : ∀ y ∈ range K.curve, y ∉ V → r y = 0)
    {z : TestPoint D.τ} (here : vertices K D.w z.1 ∈ Z) (ok : z ∈ D.exactZone E I V₀)
    (hit : D.AdjustedHits E.n (fun _ y => α (vertices K D.w z.1) * r y)
      (D.oppField E) 0 z) : ∀ j, vertices K D.w z.1 j ∈ I := by
  let v := vertices K D.w z.1
  have zero := ok.2 (fun y => α v * r y) (fun y hy => by simp only [fix y hy,mul_zero])
    ⟨by simpa only [smul_zero,zero_smul] using hit.red,
     by simpa only [smul_zero,zero_smul] using hit.blue⟩
  have h (j : Fin 4) : E.H (v j) - E.d + α v * r (v j) = 0 := by
    fin_cases j
    · exact zero 4
    · exact zero 1
    · exact zero 3
    exact zero 2
  have ran (j : Fin 4) : v j ∈ range K.curve := by
    fin_cases j <;> exact mem_range_self _
  have inside (j : Fin 4) : v j ∈ V := by
    by_contra bad
    apply patch.clear v here j (ran j) bad
    rw [E.plane]
    exact sub_eq_zero.mp (by simpa only [out _ (ran j) bad,mul_zero,add_zero] using h j)
  intro j
  by_contra bad
  apply extra _ (inside j) (ran j) bad
  simpa only [patch.inside v ok.1 inside,one_mul] using h j

theorem eliminate_patch (E : PlaneEquation P) (patch : AnchorPatch D P I V V₀ U Z α)
    (sec : SectionInterval K P I) (reg : D.Regular)
    (records : ∀ x : D.S, (D.base x).val ∈ sectionBox I →
      WithinIntervals K D.w x.val.1 I I ∧ (∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) ∧
        SparseSix K (timesOf D.hw D.hs x.val) P)
    (ov : IsOpen V) (iv : I ⊆ V) (ov₀ : IsOpen V₀)
    (fix : ∀ y ∈ I, r y = 0)
    (extra : ∀ y ∈ V, y ∈ range K.curve → y ∉ I → E.H y - E.d + r y ≠ 0)
    (signs : ∀ {t s}, t < s → (∀ u ∈ Icc t s, K.curve u ∈ I) →
      (∀ᶠ v in 𝓝 t, 0 ≤ E.H (K.curve v) - E.d + r (K.curve v)) ∧
      (∀ᶠ v in 𝓝 s, E.H (K.curve v) - E.d + r (K.curve v) ≤ 0))
    (out : ∀ y ∈ range K.curve, y ∉ V → r y = 0)
    {F : ℝ → Field}
    (cf : ∀ i, Continuous (fun t : ℝ × FourPoints × ℝ => F t.1 i t.2))
    (hit : ∀ e z, z ∈ D.shifted (F e) 1 →
        D.AdjustedHits E.n (fun _ y => α (vertices K D.w z.1) * r y)
          (D.oppField E) (α (vertices K D.w z.1)*e) z)
    (ok : ∀ z ∈ D.shifted (F 0) 1, vertices K D.w z.1 ∈ U → z ∈ D.exactZone E I V₀) :
    ∀ᶠ e : ℝ in 𝓝 0, 0 < e → ∀ z ∈ D.shifted (F e) 1, vertices K D.w z.1 ∉ Z := by
  apply D.positive_near F cf patch.compact.isClosed
  intro x hx here
  have good := ok x hx (patch.sub here)
  have zero := hit 0 x hx
  rw [mul_zero] at zero
  have inside := D.patch_zero E patch fix extra out here good zero
  have real : x ∈ D.S := D.original hx zero (fun i => by simp only [fix _ (inside i),mul_zero])
  let w : D.S := ⟨x,real⟩
  obtain ⟨arc,on,_⟩ := records w inside
  have no := D.no_adjusted_near (x := w) E sec reg inside on arc fix @signs
  have cv : Continuous (fun z : TestPoint D.τ => vertices K D.w z.1) :=
    (vertices_continuous K D.w).comp continuous_fst
  have all : ∀ᶠ z in 𝓝 x, ∀ j, vertices K D.w z.1 j ∈ V :=
    eventually_all.mpr fun j =>
      (((continuous_apply j).comp cv).tendsto x).eventually
        (eventually_mem_set.mpr (ov.mem_nhds (iv (inside j))))
  filter_upwards [all,(cv.tendsto x).eventually (eventually_mem_set.mpr (ov₀.mem_nhds good.1)),
    no] with z hz near forbid e he bad
  apply forbid e he
  simpa only [patch.inside _ near hz, one_mul] using hit e z bad

end
end Tame.Ray.Box.ConeTest
end

/-! ## EqualTaperArc -/
section

/-!
# A strict correction on a short arc

Use the distance to the complementary arc, capped at half the budget,
as a lower bound on the height. At both cuts that bound is zero, so
the correction vanishes and extends by zero along the other arc.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Metric
noncomputable section
variable {K : Knot} {h : Space → ℝ} {a b x ε : ℝ}

theorem raise_arc (ch : Continuous h) (ab : a < b) (ba : b < a+1)
    (left : x = a ∧ h (K.curve a) = 0 ∧ 0 < h (K.curve b) ∨
      x = b ∧ h (K.curve b) = 0 ∧ 0 < h (K.curve a)) (pos : 0 < ε)
    (small : ∀ s ∈ Icc a b, |h (K.curve s)| < ε/2) :
    ∃ r : Space → ℝ, Continuous r ∧ (∀ y, |r y| < ε) ∧
      (∀ y ∈ K.curve '' Icc a b, y ≠ K.curve x → 0 < h y + r y) ∧
      (∀ y ∈ K.curve '' Icc b (a+1), r y = 0) := by
  classical
  let A := K.curve '' Icc a b
  let B := K.curve '' Icc b (a+1)
  have cb : IsClosed B := (isCompact_Icc.image K.continuous).isClosed
  have nb : B.Nonempty := (nonempty_Icc.mpr ba.le).image _
  let g (y : Space) := max (h y) (min (ε/2) (infDist y B))
  have cg : Continuous g := ch.max (continuous_const.min (continuous_infDist_pt B))
  have ends {y} (hy : y ∈ A) (gy : y ∈ B) :
      (y = K.curve x ∧ h y = 0) ∨ 0 < h y := by
    rcases arc_pair_ends K hy gy with rfl|rfl <;>
      rcases left with ⟨rfl,e,p⟩|⟨rfl,e,p⟩
    · exact .inl ⟨rfl,e⟩
    · exact .inr p
    · exact .inr p
    exact .inl ⟨rfl,e⟩
  have cover : range K.curve = A ∪ B := arc_pair_cover K ab ba
  have overlap (y) (hy : y ∈ A) (gy : y ∈ B) : g y = h y := by
    have nn : 0 ≤ h y := (ends hy gy).elim (fun p => p.2.ge) (fun p => p.le)
    exact max_eq_left ((min_le_right _ _).trans ((infDist_zero_of_mem gy).trans_le nn))
  let f := fun y => if y ∈ A then g y - h y else 0
  have onA (y) (hy : y ∈ A) : f y = g y - h y := if_pos hy
  have onB (y) (hy : y ∈ B) : f y = 0 := by
    by_cases t : y ∈ A
    · rw [onA y t,overlap y t hy,sub_self]
    exact if_neg t
  have cf : ContinuousOn f (range K.curve) := by
    rw [cover]
    have cA : ContinuousOn f A := (cg.sub ch).continuousOn.congr onA
    have cB : ContinuousOn f B := continuousOn_const.congr onB
    exact cA.union_of_isClosed cB (isCompact_Icc.image K.continuous).isClosed
      cb
  let m : C(↥(range K.curve),ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp cf⟩
  have bound (q : ↥(range K.curve)) : m q ∈ Ioo (-ε) ε := by
    change f q.val ∈ _
    rcases (show q.val ∈ A ∪ B from cover ▸ q.property) with l | r
    · rw [onA _ l]
      obtain ⟨s,hs,eq⟩ := l
      have tiny := small s hs
      rw [eq,abs_lt] at tiny
      have up : g q.val ≤ ε/2 := max_le tiny.2.le (min_le_left _ _)
      have down : h q.val ≤ g q.val := le_max_left _ _
      constructor <;> linarith
    rw [onB _ r]
    exact ⟨neg_lt_zero.mpr pos,pos⟩
  obtain ⟨r,br,eq⟩ := m.exists_extension_forall_mem_of_isClosedEmbedding bound
    ⟨0,neg_lt_zero.mpr pos,pos⟩ (knot_compact K).isClosed.isClosedEmbedding_subtypeVal
  have agree (y) (hy : y ∈ range K.curve) : r y = f y := congrFun eq ⟨y,hy⟩
  refine ⟨r,r.continuous,fun y => abs_lt.mpr (br y),?_,
    fun y hy => (agree y (image_subset_range _ _ hy)).trans (onB _ hy)⟩
  intro y hy ne
  rw [agree y (image_subset_range _ _ hy),onA _ hy,add_sub_cancel]
  by_cases gy : y ∈ B
  · rw [overlap _ hy gy]
    exact (ends hy gy).resolve_left fun h => ne h.1
  exact (lt_min (half_pos pos) ((cb.notMem_iff_infDist_pos nb).mp gy)).trans_le (le_max_right _ _)

end
end Tame.Ray.Box.Common
end

/-! ## EqualTaperCuts -/
section

/-! The common section has one lift between two prescribed cuts.
Choose the cuts inside short neighborhoods, so that only the two
added intervals have to be modified. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {P I : Set Space} {ε : ℝ}

theorem taper_cuts (hi : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (pos : 0 < ε) {S : Set Space} (op : IsOpen S) (sub : I ⊆ S) {x : ℝ} (off : K.curve x ∉ I) :
    ∃ l a b r, l < a ∧ a < b ∧ b < r ∧ r < l+1 ∧ I = K.curve '' Icc a b ∧
      K.curve '' Icc l r ⊆ S ∧
      0 < E.H (K.curve l) - E.d ∧ E.H (K.curve r) - E.d < 0 ∧
      (∀ s ∈ Icc l a, |E.H (K.curve s) - E.d| < ε) ∧
      (∀ s ∈ Icc b r, |E.H (K.curve s) - E.d| < ε) := by
  have cp : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  obtain ⟨a,b,xa,ab,bx,eq,start,stop⟩ := hi.cuts cp off ini term
  have ha : K.curve a ∈ I := eq.symm ▸ mem_image_of_mem _ (left_mem_Icc.mpr ab.le)
  have hb : K.curve b ∈ I := eq.symm ▸ mem_image_of_mem _ (right_mem_Icc.mpr ab.le)
  have near (y) (hy : K.curve y ∈ I) :
      ∀ᶠ s in 𝓝 y, |E.H (K.curve s) - E.d| < ε := by
    have pl := hi.on_plane hy
    rw [E.plane] at pl
    have c := ((E.H.continuous_of_finiteDimensional.comp K.continuous).sub (continuous_const
      (y := E.d))).abs
    exact (c.tendsto y).eventually_lt_const (by
      simpa [show E.H (K.curve y) = E.d from pl] using pos)
  have around (y) (hy : K.curve y ∈ I) := (near y hy).and
    (K.continuous.continuousAt (op.mem_nhds (sub hy)))
  obtain ⟨l₀,u,⟨la,au⟩,left⟩ := mem_nhds_iff_exists_Ioo_subset.mp (around _ ha)
  obtain ⟨w,r₀,⟨wb,br⟩,right⟩ := mem_nhds_iff_exists_Ioo_subset.mp (around _ hb)
  obtain ⟨l,⟨⟨xl,la'⟩,high⟩,ll⟩ := (start.and_eventually (lt_mem_nhds la)).exists
  obtain ⟨r,⟨⟨br',rx⟩,low⟩,rr⟩ := (stop.and_eventually (gt_mem_nhds br)).exists
  have L (y) (hy : y ∈ Icc l a) := left (show y ∈ Ioo l₀ u from ⟨ll.trans_le hy.1,hy.2.trans_lt au⟩)
  have R (y) (hy : y ∈ Icc b r) := right (show y ∈ Ioo w r₀ from ⟨wb.trans_le hy.1,hy.2.trans_lt rr⟩)
  refine ⟨l,a,b,r,la',ab,br',rx.trans (add_lt_add_left xl 1),eq,?_,sub_pos.mpr high,
    sub_neg.mpr (by simpa using low),fun y h => (L y h).1,fun y h => (R y h).1⟩
  rintro _ ⟨u,⟨lu,ur⟩,rfl⟩
  rcases le_total u a with ua|au
  · exact (L u ⟨lu,ua⟩).2
  rcases le_total b u with bu|ub
  · exact (R u ⟨bu,ur⟩).2
  exact sub (by rw [eq]; exact ⟨u,⟨au,ub⟩,rfl⟩)

end
end Tame.Ray.Box.Common
end

/-! ## EqualTaperSides -/
section

/-! Around each time in the section, a local lift gives nonnegative
heights on its left and nonpositive heights on its right. On any whole
interval in the section these signs therefore extend across its ends. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {l a b r : ℝ} {I : Set Space} {f : Space → ℝ}

theorem taper_sides (la : l < a) (br : b < r)
    (eq : I = K.curve '' Icc a b)
    (lo : ∀ s ∈ Icc l b, 0 ≤ f (K.curve s)) (hi : ∀ s ∈ Icc a r, f (K.curve s) ≤ 0) :
    ∀ {t s}, t < s → (∀ u ∈ Icc t s, K.curve u ∈ I) →
      (∀ᶠ v in 𝓝 t, 0 ≤ f (K.curve v)) ∧ (∀ᶠ v in 𝓝 s, f (K.curve v) ≤ 0) := by
  have near (t) (ht : K.curve t ∈ I) : ∀ᶠ v in 𝓝 t,
      (v ≤ t → 0 ≤ f (K.curve v)) ∧ (t ≤ v → f (K.curve v) ≤ 0) := by
    rw [eq] at ht
    obtain ⟨x,⟨ax,xb⟩,e⟩ := ht
    have c : Continuous (fun v : ℝ => x+(v-t)) :=
      continuous_const.add (continuous_id.sub continuous_const)
    have nb : Ioo l r ∈ 𝓝 (x+(t-t)) := by
      rw [sub_self,add_zero]
      exact Ioo_mem_nhds (la.trans_le ax) (xb.trans_lt br)
    filter_upwards [(c.tendsto t).eventually (eventually_mem_set.mpr nb)] with v hv
    have eqv : K.curve (x+(v-t)) = K.curve v := by rw [splice_shift e,add_sub_cancel]
    rw [← eqv]
    exact ⟨fun h => lo _ ⟨hv.1.le,(add_le_of_nonpos_right (sub_nonpos.mpr h)).trans xb⟩,
      fun h => hi _ ⟨ax.trans (le_add_of_nonneg_right (sub_nonneg.mpr h)),hv.2.le⟩⟩
  intro t s ts arc
  constructor
  · filter_upwards [near t (arc t (left_mem_Icc.mpr ts.le)),Iio_mem_nhds ts] with v sign hv
    rcases le_total v t with e|e
    · exact sign.1 e
    exact (near v (arc v ⟨e,hv.le⟩)).self_of_nhds.1 le_rfl
  filter_upwards [near s (arc s (right_mem_Icc.mpr ts.le)),Ioi_mem_nhds ts] with v sign hv
  rcases le_total s v with e|e
  · exact sign.2 e
  exact (near v (arc v ⟨hv.le,e⟩)).self_of_nhds.2 le_rfl

end
end Tame.Ray.Box.Common
end

/-! ## EqualTaperHeight -/
section

/-! Combine the strict changes on the two exterior arcs. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {l a b r ε : ℝ} {I : Set Space} {h : Space → ℝ}

theorem taper_height (ch : Continuous h) (zero : ∀ y ∈ I, h y = 0)
    (la : l < a) (ab : a < b) (br : b < r) (rl : r < l+1)
    (eq : I = K.curve '' Icc a b)
    (L : 0 < h (K.curve l)) (R : h (K.curve r) < 0) (pos : 0 < ε)
    (hl : ∀ s ∈ Icc l a, |h (K.curve s)| < ε/2/2)
    (hr : ∀ s ∈ Icc b r, |h (K.curve s)| < ε/2/2) :
    ∃ f : Space → ℝ, Continuous f ∧ (∀ y, |f y| < ε) ∧ (∀ y ∈ I, f y = 0) ∧
      (∀ s ∈ Icc l r, K.curve s ∉ I → h (K.curve s) + f (K.curve s) ≠ 0) ∧
      (∀ {t s}, t < s → (∀ u ∈ Icc t s, K.curve u ∈ I) →
        (∀ᶠ v in 𝓝 t, 0 ≤ h (K.curve v) + f (K.curve v)) ∧
        (∀ᶠ v in 𝓝 s, h (K.curve v) + f (K.curve v) ≤ 0)) ∧
      ∀ y ∈ K.curve '' Icc r (l+1), f y = 0 := by
  have on (s : ℝ) (hs : s ∈ Icc a b) : K.curve s ∈ I := by rw [eq]; exact ⟨s,hs,rfl⟩
  have za := zero _ (on a (left_mem_Icc.mpr ab.le))
  have zb := zero _ (on b (right_mem_Icc.mpr ab.le))
  have ar := ab.trans br
  have rb := rl.trans (add_lt_add_left (la.trans ab) 1)
  obtain ⟨p,cp,bp,posp,zp⟩ := raise_arc (x := a) ch la (ar.trans rl)
    (Or.inr ⟨rfl,za,L⟩) (half_pos pos) hl
  obtain ⟨n,cn,bn,posn,zn⟩ := raise_arc (x := b) ch.neg br rb
    (Or.inl ⟨rfl,by simp [zb],neg_pos.mpr R⟩) (half_pos pos)
    (fun t ht => by simpa only [Pi.neg_apply,abs_neg] using hr t ht)
  let f := fun y => p y - n y
  have before (t : ℝ) (lt : l ≤ t) (tb : t ≤ b) : n (K.curve t) = 0 :=
    zn _ ⟨t+1,⟨rl.le.trans (add_le_add_left lt 1),add_le_add_left tb 1⟩,K.periodic _⟩
  have after (t : ℝ) (at' : a ≤ t) (tr : t ≤ r) : p (K.curve t) = 0 :=
    zp _ ⟨t,⟨at',tr.trans rl.le⟩,rfl⟩
  have plane (t) (ht : t ∈ Icc a b) : f (K.curve t) = 0 := by
    simp only [f,before _ (la.le.trans ht.1) ht.2,after _ ht.1 (ht.2.trans br.le),sub_zero]
  have left (t) (lt : l ≤ t) (ta : t < a) : 0 < h (K.curve t) + f (K.curve t) := by
    unfold f
    rw [before t lt (ta.trans ab).le,sub_zero]
    exact posp _ ⟨t,⟨lt,ta.le⟩,rfl⟩ (knot_distinct K ta
      ((ar.trans rl).trans_le (add_le_add_left lt 1)))
  have right (t) (bt : b < t) (tr : t ≤ r) : h (K.curve t) + f (K.curve t) < 0 := by
    have npos := posn _ ⟨t,⟨bt.le,tr⟩,rfl⟩ (knot_distinct K bt (tr.trans_lt rb)).symm
    unfold f
    rw [after t (ab.trans bt).le tr,zero_sub,← sub_eq_add_neg,sub_neg]
    exact sub_pos.mp (by rw [sub_eq_add_neg,add_comm]; exact npos)
  have sides {t s : ℝ} (ts : t < s) := taper_sides (f := fun y => h y + f y) la br eq (by
    rintro t ⟨lt,tb⟩
    rcases lt_or_ge t a with ta|at'
    · exact (left _ lt ta).le
    simp only [zero _ (on t ⟨at',tb⟩),plane t ⟨at',tb⟩,add_zero,le_refl]) (by
    rintro t ⟨at',tr⟩
    rcases lt_or_ge b t with bt|tb
    · exact (right _ bt tr).le
    simp only [zero _ (on t ⟨at',tb⟩),plane t ⟨at',tb⟩,add_zero,le_refl]) ts
  refine ⟨f,cp.sub cn,fun y => (abs_sub _ _).trans_lt
    ((add_lt_add (bp y) (bn y)).trans_eq (add_halves ε)),?_,?_,
    @sides,?_⟩
  · rw [eq]
    rintro _ ⟨t,ht,rfl⟩
    exact plane t ht
  · rintro t ⟨lt,tr⟩ off
    rcases lt_or_ge t a with ta|at'
    · exact (left _ lt ta).ne'
    exact (right _ (lt_of_not_ge fun tb => off (on t ⟨at',tb⟩)) tr).ne
  rintro _ ⟨t,⟨rt,tl⟩,rfl⟩
  unfold f
  rw [zp _ ⟨t,⟨ar.le.trans rt,tl⟩,rfl⟩,zn _ ⟨t,⟨rt,tl.trans (add_le_add_left (la.trans ab).le 1)⟩,rfl⟩,sub_zero]

end
end Tame.Ray.Box.Common
end

/-! ## EqualTaper -/
section

/-!
# Strict heights in a small neighborhood of a common interval

Separate the closed arc between the cuts from the planar part of the
complementary arc. In the resulting neighborhood the only zeros on
the knot are on the original section, and its boundary misses all of them.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {P I : Set Space} {ε : ℝ}

theorem taper (hi : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (pos : 0 < ε) {S : Set Space} (op : IsOpen S) (sub : I ⊆ S) :
    ∃ V : Set Space, IsOpen V ∧ I ⊆ V ∧ closure V ⊆ S ∧
      ∃ r : Space → ℝ, Continuous r ∧ (∀ y, |r y| < ε) ∧ (∀ y ∈ I, r y = 0) ∧
        (∀ y ∈ V, y ∈ range K.curve → y ∉ I → E.H y - E.d + r y ≠ 0) ∧
        (∀ {t s}, t < s → (∀ u ∈ Icc t s, K.curve u ∈ I) →
          (∀ᶠ v in 𝓝 t, 0 ≤ E.H (K.curve v) - E.d + r (K.curve v)) ∧
          (∀ᶠ v in 𝓝 s, E.H (K.curve v) - E.d + r (K.curve v) ≤ 0)) ∧
        (∀ y ∈ range K.curve, y ∉ V → r y = 0) ∧
        (∀ y ∈ closure V, y ∈ range K.curve → y ∉ V → y ∉ P) := by
  have zero (y) (hy : y ∈ I) : E.H y - E.d = 0 := by
    have h := hi.on_plane hy
    rw [E.plane] at h
    exact sub_eq_zero.mpr h
  have cp : IsClosed P := by
    rw [E.plane]
    exact isClosed_eq E.H.continuous_of_finiteDimensional continuous_const
  by_cases full : ∀ x, K.curve x ∈ I
  · obtain ⟨V,ov,iv,cv⟩ := normal_exists_closure_subset (hi.isClosed cp) op sub
    have all : range K.curve ⊆ I := range_subset_iff.mpr full
    have h0 (t) := zero _ (full t)
    exact ⟨V,ov,iv,cv,fun _ => 0,continuous_const,fun _ => by simpa using pos,
      fun _ _ => rfl,fun _ _ h off => (off (all h)).elim,
      fun _ _ => ⟨Eventually.of_forall fun v => by simp [h0 v],
        Eventually.of_forall fun v => by simp [h0 v]⟩,
      fun _ _ _ => rfl,fun _ _ h out => (out (iv (all h))).elim⟩
  push Not at full
  obtain ⟨x,hx⟩ := full
  obtain ⟨l,a,b,r,la,ab,br,rl,eq,small,L,R,hl,hr⟩ :=
    taper_cuts hi E ini term (half_pos (half_pos pos)) op sub hx
  obtain ⟨f,cf,bf,fi,nz,signs,ext⟩ :=
    taper_height (E.H.continuous_of_finiteDimensional.sub continuous_const) zero
      la ab br rl eq L R pos hl hr
  -- Only the planar part of the complementary arc has to be avoided.
  let A := K.curve '' Icc l r
  let B := K.curve '' Icc r (l+1)
  have cover : range K.curve = A ∪ B := arc_pair_cover K (la.trans (ab.trans br)) rl
  have clear : A ⊆ (B ∩ P)ᶜ := by
    rintro y hy ⟨hb,hp⟩
    rw [E.plane] at hp
    rcases arc_pair_ends K hy hb with rfl | rfl
    · exact L.ne' (sub_eq_zero.mpr hp)
    exact R.ne (sub_eq_zero.mpr hp)
  obtain ⟨V,ov,av,cv⟩ := normal_exists_closure_subset
    (isCompact_Icc.image K.continuous).isClosed
    (op.inter (((isCompact_Icc.image K.continuous).isClosed.inter cp).isOpen_compl))
    (subset_inter small clear)
  have rest {y} (h : y ∈ range K.curve) (out : y ∉ V) : y ∈ B :=
    (cover.subset h).resolve_left (mt (@av y) out)
  refine ⟨V,ov,?_,cv.trans inter_subset_left,f,cf,bf,fi,?_,@signs,
    fun _ h out => ext _ (rest h out),fun _ hy h out on => (cv hy).2 ⟨rest h out,on⟩⟩
  · rw [eq]
    exact (image_mono (Icc_subset_Icc la.le br.le)).trans av
  intro y hy h out
  rcases cover.subset h with ⟨s,hs,rfl⟩|hb
  · exact nz _ hs out
  rw [ext _ hb,add_zero]
  exact fun he => (cv (subset_closure hy)).2 ⟨hb,E.plane.symm ▸ sub_eq_zero.mp he⟩

end
end Tame.Ray.Box.Common
end

/-! ## EqualSignsPatch -/
section

/-!
# Removing an equal section with opposite end signs

The first displacement changes only very short arcs next to the section.
After this change no new hits occur above the chosen patch. A second,
smaller displacement removes the old hits. The support is confined to
a prescribed open neighborhood and has saturated trace on the original
space of frames.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} {P I : Set Space}

set_option maxHeartbeats 1600000 in
theorem remove (D : ConeTest K) (marked : Marked D)
    (seam : ∀ i d u, D.E i (topEdge d,u) = D.E i (bottom d,u))
    (hp : P ∈ Support.planes K) (sec : SectionInterval K P I) (E : PlaneEquation P)
    (ini : ArmEnd K E.H E.d I false) (term : ArmEnd K (-E.H) (-E.d) I true)
    (records : ∀ x : D.S, (D.base x).val ∈ sectionBox I →
      WithinIntervals K D.w x.val.1 I I ∧ (∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P) ∧
        SparseSix K (timesOf D.hw D.hs x.val) P)
    {O : Set FourPoints} (op : IsOpen O) (sub : D.B ∩ sectionBox I ⊆ O) :
    ∃ Z, D.Removed Z ∧ D.B ∩ sectionBox I ⊆ interior Z ∧ Z ⊆ O := by
  have compact := sectionBox_compact sec (listed_closed hp)
  obtain ⟨A,ca,lv,ao⟩ := exists_compact_between (D.bcompact.inter_right compact.isClosed) op sub
  let V₀ := interior A
  have ov₀ : IsOpen V₀ := isOpen_interior
  have near (x : D.S) (inside : (D.base x).val ∈ sectionBox I) :
      D.exactZone E I V₀ ∈ 𝓝 x.val := by
    obtain ⟨_,on,sp⟩ := records x inside
    have cv : Continuous (fun z : TestPoint D.τ => vertices K D.w z.1) :=
      (vertices_continuous K D.w).comp continuous_fst
    exact inter_mem (cv.continuousAt.preimage_mem_nhds (ov₀.mem_nhds (lv ⟨(D.base x).property,inside⟩)))
      (D.no_new_near (x := x) E sec marked.reg inside on sp)
  obtain ⟨U,ou,lu,δ,pδ,safe⟩ := D.lift_near compact (D.exactZone E I V₀) near
  obtain ⟨S,os,is,choosePatch⟩ := marked.patch hp sec ou lu op ca ao lv
  have budget : 0 < min (D.η/2) δ := lt_min (half_pos D.he) pδ
  obtain ⟨d,pd,bound⟩ := D.shiftFrame_small E.n (half_pos budget)
  obtain ⟨V,ov,iv,vs,r,cr,small,fix,extra,signs,out,bdy⟩ :=
    Common.taper sec E ini term pd os is
  obtain ⟨Z,α,patch⟩ := choosePatch V ov iv vs bdy
  obtain ⟨F,cf,cont,hit,off,C,pc,low⟩ := D.combinedField E seam budget cr
    (fun i x s hs => (bound (fun _ => r) (fun _ => small) i x s hs).le)
    patch.cont patch.compact patch.unit patch.zero
  have init := safe (F 0) (fun i v s hs =>
    (low 0 (by simpa using pc) i v s hs).trans (min_le_right _ _))
  have no := D.eliminate_patch E patch sec marked.reg records ov iv ov₀ fix extra @signs out
    cf hit (fun z hz here => init z hz here.1)
  have smallE : ∀ᶠ e : ℝ in 𝓝 0, |e| < C :=
    (continuous_abs.tendsto (0:ℝ)).eventually_lt_const (by simpa using pc)
  obtain ⟨e,pos,sm,free⟩ := (eventually_mem_nhdsWithin.and
    ((smallE.and no).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  exact ⟨Z,⟨patch.compact,patch.saturated,
    F e,cont e,fun i v s hs => (low e sm i v s hs).trans (min_le_left _ _),
    fun i v h s => off i v h e s,free pos⟩,patch.covered,patch.sub.trans inter_subset_right⟩

end
end Tame.Ray.Box.ConeTest
end

/-! ## GeometryIntrexagon -/
section

/-!
# Three simultaneous hits force a determinant certificate

For every common component the scale argument identifies the two
section intervals and supplies opposing signs. On a sufficiently small
test the resulting single intervals can all be removed at once.
-/
namespace Tame
open Set Ray Ray.Box Ray.Split Ray.Box.ScaleArray

set_option maxHeartbeats 1800000 in
theorem certificate_of_hits {K : Knot} (hits : ManyHits K (Option Bool)) : Minor.HasCertificate K := by
  by_contra no
  obtain ⟨H,a,pos,small,ha,go⟩ :=
    fixed_series_spaced hits no (no_openPairs_continuous no)
  obtain ⟨q,p,μ,κ,safe,params,p0,μ0,ks,ms,ratios⟩ := triple_shapes_spaced ha
  obtain ⟨R,c,adj,periodic,spacing,model⟩ :=
    go (tripleLevels H) (array_injective pos) (array_inside pos)
      q safe (fun i => tripleLevels H i false) (fun i => (array_inside pos i false).1)
      (FlatLimit.exclusions K) (FlatLimit.countable_exclusions K)
  have bounds (m n : ℕ) : 0 < p m ∧ p m < 1/2 ∧ 0 < μ m n ∧ 2*μ m n < p m ∧
      0 < κ m n ∧ κ m n ≤ (μ m n)^2 ∧ μ m n ≤ (p m)^2 := by
    obtain ⟨hp,hm,hk⟩ := params m n 0
    have ok := safe (cell m n 0)
    unfold Shape.Safe at ok
    rw [hp,hm,hk] at ok
    exact ⟨ok.1.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1.1,ks m n,ms m n⟩
  have classify (P I J b) (pin : PinnedCone (tripleLevels H) R P I J b) :
      I = J ∧ ∃ E : PlaneEquation P, ArmEnd K E.H E.d I false ∧ ArmEnd K (-E.H) (-E.d) I true := by
    let A : ScaleArray K (FlatLimit.exclusions K) :=
      ⟨H,pos,small,R,P,I,J,b,c,pin,p,μ,κ,fun m n k => by
        obtain ⟨hp,hm,hk⟩ := model (cell m n k)
        obtain ⟨ep,em,ek⟩ := params m n k
        exact ⟨hp.trans ep,hm.trans em,(congrArg Subtype.val hk).trans ek⟩,
        bounds,p0,μ0,fun m n _ he => c.short_front pos small m n he,
        pin.trim c pos small,pin.signs c.toSeries⟩
    have seam : A.Seamed := fun m n k => periodic (cell m n k)
    have splice : A.Spliced := spliced_of_spacing seam (fun m n k => spacing (cell m n k))
    have same : A.I = A.J := ScaleArray.same_of_failure seam splice ratios (Set.Subset.refl _) no
    exact ⟨same,Common.opposing_of_failure same no⟩
  apply c.toSeries.obstruction (array_tiny pos) adj (fun _ _ _ _ pin => (classify _ _ _ _ pin).1)
  intro P I b pin
  obtain ⟨E,ini,term⟩ := (classify _ _ _ _ pin).2
  obtain ⟨δ,pδ,arcs⟩ := c.toSeries.arcs pin.listed pin.left pin.right
  refine ⟨δ,pδ,?_⟩
  intro m low O op sub
  apply (R m).remove (c.marked m) (periodic m) pin.listed pin.left E ini term _ op sub
  intro z hz
  exact ⟨arcs m low z ⟨hz 0,hz 1,hz 2,hz 3⟩,
    (c.marked m).all_on pin.listed z (fun i => pin.left.on_plane (hz i))⟩

end Tame
end

/-! ## Intrexagon.Outer -/
section

/-!
# Representatives of the knot in one period
-/
namespace Tame.Turn
open Set Function Topology Metric WeakSakuma WeakSakuma.Puncture
open scoped OnePoint
noncomputable section

def track (K : Knot) : Set (OnePoint Space) := OnePoint.some '' range K.curve

theorem represent (K : Knot) (a t : ℝ) :
    ∃ u ∈ Ico a (a+1), K.curve u = K.curve t := by
  refine ⟨t - (⌊t-a⌋:ℝ) * 1,?_,K.periodic.sub_int_mul_eq _⟩
  rw [mul_one]
  exact ⟨by linarith [Int.floor_le (t-a)],by linarith [Int.lt_floor_add_one (t-a)]⟩

end
end Tame.Turn
end

/-! ## Intrexagon.DoubleMetric -/
section

/-! # A compact metric on the double and its affine chart -/
namespace Tame.Double
open Set Function Topology Filter Metric WeakSakuma.Puncture
open scoped OnePoint
noncomputable section
open TopologicalSpace

abbrev Sphere := OnePoint Space

def charts (b : Bool) : Space → Sphere :=
  if b then involution 0 ∘ OnePoint.some else OnePoint.some

theorem charts_open (b : Bool) : IsOpenEmbedding (charts b) := by
  cases b
  · exact OnePoint.isOpenEmbedding_coe
  exact (involution 0).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

theorem metrizable : MetrizableSpace Sphere := by
  have : ∀ b : Bool, SecondCountableTopology ↥(range (charts b)) :=
    fun b => (charts_open b).isEmbedding.toHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology Sphere := by
    apply secondCountableTopology_of_countable_cover (fun b => (charts_open b).isOpen_range)
    apply eq_univ_of_forall
    intro x
    induction x using OnePoint.rec with
    | infty => exact mem_iUnion.mpr ⟨true,0,swap_self 0⟩
    | coe x => exact mem_iUnion.mpr ⟨false,x,rfl⟩
  exact metrizableSpace_of_t3_secondCountable _

/-- The choice is local so the original topology is used throughout. -/
@[instance_reducible] def metric : MetricSpace Sphere := @metrizableSpaceMetric Sphere _ metrizable

theorem restrict {H : Sphere ≃ₜ Sphere} (h : H ∞ = ∞) :
    ∃ G : Space ≃ₜ Space, ∀ x : Space, H x = (G x : Sphere) := by
  let R := range (OnePoint.some : Space → Sphere)
  have m : ∀ x, x ∈ R ↔ H x ∈ R := by
    intro x
    simp only [R,← OnePoint.compl_infty,mem_compl_iff,mem_singleton_iff]
    exact not_congr (H.injective.eq_iff' h).symm
  let G : Space ≃ₜ ↥R := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
  refine ⟨G.trans ((H.subtype m).trans G.symm),fun x => ?_⟩
  exact (congrArg Subtype.val (G.apply_symm_apply ((H.subtype m) (G x)))).symm

end
end Tame.Double
end

/-! ## Intrexagon.BrownHeight -/
section

/-! # Lifting a circle coordinate on the double
Use a straight contraction on each affine chart. The difference on the
punctured overlap is constant, so the two real coordinates can be glued. -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture

def Heights (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → T, Continuous f → ∃ a : X → ℝ, Continuous a ∧ ∀ x, modOne (a x) = f x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem affine_heights (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Heights V := by
  exact real_lift

theorem mod_sub {s t : ℝ} (e : modOne s = modOne t) : modOne (s-t) = 0 := by
  unfold modOne at *
  rw [AddCircle.coe_sub,e,sub_self]

theorem mod_sub_zero {s t : ℝ} (e : modOne t = 0) : modOne (s-t) = modOne s := by
  unfold modOne at *
  rw [AddCircle.coe_sub,e,sub_zero]

theorem double_heights [FiniteDimensional ℝ V] (dim : 1 < Module.finrank ℝ V) :
    Heights (OnePoint V) := by
  intro f c
  let J := involution (0:V) ∘ (OnePoint.some : V → OnePoint V)
  have op : IsOpenEmbedding J := (involution 0).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  obtain ⟨a,ca,la⟩ := affine_heights V _ (c.comp OnePoint.continuous_coe)
  obtain ⟨b,cb,lb⟩ := affine_heights V _ (c.comp op.continuous)
  have rank : 1 < Module.rank ℝ V := by rw [← Module.finrank_eq_rank]; exact_mod_cast dim
  have conn := isConnected_compl_singleton_of_one_lt_rank rank (0:V)
  let A := ({(0:V)} : Set V)ᶜ
  have ci : ContinuousOn (invAt (0:V)) A := by
    unfold invAt
    have di := (continuous_id.dist (continuous_const (y := (0:V)))).continuousOn (s := A)
    exact ((((di.inv₀ fun x h => dist_ne_zero.mpr h).pow 2).smul
      (continuous_id.sub continuous_const).continuousOn).add continuousOn_const)
  let d (x : V) := b x - a (invAt 0 x)
  have cd : ContinuousOn d A := cb.continuousOn.sub (ca.comp_continuousOn ci)
  have m (x : V) (u : x ∈ A) : modOne (d x) = 0 := by
    apply mod_sub
    rw [lb,la]
    exact congrArg f (swap_of_ne (show x ≠ 0 from u))
  obtain ⟨p,hp⟩ := conn.nonempty
  have same : EqOn d (fun _ => d p) A :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).eqOn_of_comp_eqOn conn.isPreconnected cd
      continuousOn_const (fun x u => (m x u).trans (m p hp).symm) hp rfl
  let g : OnePoint V → ℝ := fun z => z.elim (b 0 - d p) a
  have k (x : V) : g (J x) = b x - d p := by
    rcases eq_or_ne x 0 with e|n
    · rw [e,show J 0 = ∞ from swap_self _]
      rfl
    rw [show J x = ↑(invAt 0 x) from swap_of_ne n]
    change a (invAt 0 x) = _
    have l : b x - a (invAt 0 x) = d p := same n
    linarith
  have ct : Continuous (g ∘ J) := (cb.sub continuous_const).congr fun x => (k x).symm
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro z
    induction z using OnePoint.rec with
    | coe z => exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.mp (ca.continuousAt (x := z))
    | infty =>
      rw [← show J 0 = ∞ from swap_self _]
      exact op.continuousAt_iff.mp ct.continuousAt
  intro z
  induction z using OnePoint.rec with
  | coe z => exact la z
  | infty =>
    rw [← show J 0 = ∞ from swap_self _,k,mod_sub_zero (m p hp)]
    exact lb _

end
end Tame.Brown
end

/-! ## Intrexagon.BrownSeparate -/
section

/-! # Separation from a collar, using a single circle coordinate -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture
variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {g : A × I → X}

def middle (A : Type*) : Set (A × I) := {p | 0 < p.2.val ∧ p.2.val < 1}

structure Collar (g : A × I → X) : Prop where
  emb : IsClosedEmbedding g
  op : IsOpen (g '' middle A)

theorem on_image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {e : Z → X}
    {f : X → Y} (i : IsEmbedding e) (c : Continuous (f ∘ e)) : ContinuousOn f (range e) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact i.toHomeomorph.isQuotientMap.continuous_iff.mpr c

namespace Collar
open scoped Classical
variable (k : Collar g)

theorem phase (k : Collar g) :
    ∃ p : X → T, Continuous p ∧ (∀ z, p (g z) = modOne z.2.val) ∧
      ∀ x ∉ g '' middle A, p x = 0 := by
  let p (x : X) : T := if e : x ∈ range g then modOne e.choose.2.val else 0
  have l (z) : p (g z) = modOne z.2.val := by
    have m := mem_range_self (f := g) z
    simp only [p,dite_eq_left m,k.emb.injective m.choose_spec]
  have r (x) (n : x ∉ g '' middle A) : p x = 0 := by
    by_cases t : x ∈ range g
    · obtain ⟨z,rfl⟩ := t
      rw [l]
      have a : z ∉ middle A := fun u => n (mem_image_of_mem _ u)
      rcases z.2.property.1.eq_or_lt with b|b
      · rw [← b]; simp [modOne]
      have e := z.2.property.2.eq_or_lt.resolve_right fun h => a ⟨b,h⟩
      rw [e]; exact AddCircle.coe_period (1:ℝ)
    exact dite_eq_right t
  refine ⟨p,?_,l,r⟩
  have c : ContinuousOn p (range g) := on_image k.emb.isEmbedding
    ((modOne_cont.comp continuous_snd.subtype_val).congr (fun z => (l z).symm))
  have d : ContinuousOn p (g '' middle A)ᶜ :=
    continuousOn_const.congr fun x m => r _ m
  have all : range g ∪ (g '' middle A)ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    exact or_iff_not_imp_right.mpr fun h => image_subset_range _ _ (not_not.mp h)
  rw [← continuousOn_univ,← all]
  exact c.union_of_isClosed d k.emb.isClosed_range k.op.isClosed_compl

theorem separate [ConnectedSpace A] (k : Collar g) (h : Heights X) :
    ∃ t : X → ℝ, Continuous t ∧ (∀ z, t (g z) = z.2.val) ∧
      ∀ x ∉ g '' middle A, t x ≤ 0 ∨ 1 ≤ t x := by
  obtain ⟨p,c,l,r⟩ := k.phase
  obtain ⟨a,b,e⟩ := h p c
  let d (z : A × I) := a (g z) - z.2.val
  have cd : Continuous d := (b.comp k.emb.continuous).sub continuous_snd.subtype_val
  have z (u) : modOne (d u) = 0 := mod_sub ((e _).trans (l _))
  obtain ⟨u⟩ := (inferInstance : Nonempty (A × I))
  have same (v) : d v = d u := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp cd
    (fun w t => (z w).trans (z t).symm) _ _
  refine ⟨fun x => a x - d u,b.sub continuous_const,?_,?_⟩
  · intro v
    rw [← same v]
    unfold d; ring
  intro x m
  have q : modOne (a x - d u) = 0 := (mod_sub_zero (z u)).trans ((e x).trans (r x m))
  obtain ⟨n,i⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp q
  dsimp only
  rw [← i,zsmul_eq_mul,mul_one]
  rcases le_or_gt n 0 with s|s
  · exact Or.inl (by exact_mod_cast s)
  exact Or.inr (by exact_mod_cast (show (1:ℤ) ≤ n by omega))

end Collar
end
end Tame.Brown
end

/-! ## Intrexagon.BrownLift -/
section

/-! # Cancelling all but one exceptional fiber
We lift a shift on the base of a quotient map. Over every target value
with a nontrivial fiber this lift is given by a local homeomorphism.
Over a singleton fiber continuity follows from closedness alone. -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {F : X → Y} {H : Y ≃ₜ Y} {S : Set Y}

def Simple (F : X → Y) (z : Y) := ∀ x y, F x = z → F y = z → x = y

theorem Simple.lift {G : X → X} {x : X} (c : IsClosedMap F)
    (s : Simple F (F (G x))) (h : ContinuousAt (F ∘ G) x) : ContinuousAt G x := by
  intro U u
  obtain ⟨V,v,o,m⟩ := mem_nhds_iff.mp u
  have k : F (G x) ∉ F '' Vᶜ := by
    rintro ⟨y,i,e⟩
    exact i ((s _ _ rfl e) ▸ m)
  have t := h ((c _ o.isClosed_compl).isOpen_compl.mem_nhds k)
  rw [mem_map] at t ⊢
  refine mem_of_superset t ?_
  intro y n
  apply v
  by_contra l
  exact n (mem_image_of_mem F l)

structure Shift (F : X → Y) (H : Y ≃ₜ Y) (S : Set Y) where
  onto : Surjective F
  cont : Continuous F
  closed : IsClosedMap F
  single : ∀ z ∉ S, Simple F z
  model : Y → (X ≃ₜ X)
  match_fiber : ∀ z, H z ∈ S → ∀ x, F (model z x) = H z ↔ F x = z
  near : ∀ z, H z ∈ S → ∀ᶠ t in 𝓝 z,
    (H t ∈ S → model t = model z) ∧ ∀ x, F x = t → F (model z x) = H t

namespace Shift
variable (d : Shift F H S)
open scoped Classical

def up (x : X) : X :=
  if H (F x) ∈ S then d.model (F x) x else (d.onto (H (F x))).choose

theorem above (x : X) : F (d.up x) = H (F x) := by
  unfold up
  split
  next m => exact (d.match_fiber _ m x).mpr rfl
  exact (d.onto _).choose_spec

theorem onto_up : Surjective d.up := by
  intro y
  let z := H.symm (F y)
  have h : H z = F y := H.apply_symm_apply _
  by_cases m : H z ∈ S
  · let x := (d.model z).symm y
    have l : F x = z := (d.match_fiber _ m x).mp (by simp [x,h])
    exact ⟨x,by simp only [up,l,ite_eq_left m,x,Homeomorph.apply_symm_apply]⟩
  obtain ⟨x,e⟩ := d.onto z
  exact ⟨x,d.single _ m _ _ ((d.above x).trans (congrArg H e)) h.symm⟩

theorem only {x y : X} (e : d.up x = d.up y) (n : F x ∈ S → H (F x) ∈ S) : x = y := by
  have s : F x = F y := H.injective ((d.above x).symm.trans
    ((congrArg F e).trans (d.above y)))
  by_cases m : F x ∈ S
  · have t := n m
    simp only [up,← s,ite_eq_left t] at e
    exact (d.model _).injective e
  exact d.single _ m _ _ rfl s.symm

theorem cont_up : Continuous d.up := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases m : H (F x) ∈ S
  · apply ((d.model (F x)).continuous.continuousAt (x := x)).congr
    filter_upwards [(d.cont.tendsto x).eventually (d.near _ m)] with y t
    by_cases k : H (F y) ∈ S
    · simp only [up,ite_eq_left k,t.1 k]
    exact d.single _ k _ _ (t.2 _ rfl) (d.above y)
  apply Simple.lift d.closed
  · rw [d.above]
    exact d.single _ m
  have e : F ∘ d.up = H ∘ F := funext d.above
  rw [e]
  exact (H.continuous.comp d.cont).continuousAt

end Shift
end
end Tame.Brown
end

/-! ## Intrexagon.BrownRow -/
section

/-! # A locally finite row of copies of a two-fiber quotient -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

structure Pinch (f : V → V) (a b : V) (r : ℝ) : Prop where
  cont : Continuous f
  onto : Surjective f
  left : ‖a‖ < r
  right : ‖b‖ < r
  single : ∀ z, z ≠ a → z ≠ b → Simple f z
  fixes : ∀ x, r ≤ ‖x‖ → f x = x

omit [NormedSpace ℝ V] in
theorem Pinch.pos (p : Pinch f a b r) : 0 < r := (norm_nonneg _).trans_lt p.left

omit [NormedSpace ℝ V] in
theorem Pinch.stays (p : Pinch f a b r) (x : V) : ‖f x‖ < r ↔ ‖x‖ < r := by
  constructor
  · intro t
    by_contra! h
    exact h.not_gt (p.fixes _ h ▸ t)
  intro t
  by_contra! h
  have q : x = f x := p.single (f x) (fun e => (ne_of_gt (p.left.trans_le h)) (congrArg norm e))
    (fun e => (ne_of_gt (p.right.trans_le h)) (congrArg norm e)) _ _ rfl (p.fixes _ h)
  exact t.not_ge (q.symm ▸ h)

def node (v : V) (n : ℕ) : V := (n:ℝ) • v

theorem node_zero (v : V) : node v 0 = 0 := by simp [node]

theorem node_succ (v : V) (n : ℕ) : node v (n+1) = node v n + v := by
  simp [node,add_smul]

theorem separate (h : 4*r < ‖v‖) {m n : ℕ} (d : m ≠ n) :
    4*r < dist (node v m) (node v n) := by
  rw [dist_eq_norm,node,node,← sub_smul,norm_smul,Real.norm_eq_abs]
  apply h.trans_le
  apply le_mul_of_one_le_left (norm_nonneg _)
  rcases lt_or_gt_of_ne d with l|l
  · have q : (m:ℝ)+1 ≤ n := by exact_mod_cast l
    linarith [neg_le_abs ((m:ℝ)-n)]
  have q : (n:ℝ)+1 ≤ m := by exact_mod_cast l
  linarith [le_abs_self ((m:ℝ)-n)]

theorem unique_node (h : 4*r < ‖v‖) {m n : ℕ}
    (u : dist x (node v m) < 2*r) (w : dist x (node v n) < 2*r) : m = n := by
  by_contra e
  linarith [separate h e,dist_triangle_left (node v m) (node v n) x]

open scoped Classical

def row (f : V → V) (v : V) (r : ℝ) (x : V) :=
  if e : ∃ n, dist x (node v n) < 2*r then
    f (x - node v e.choose) + node v e.choose else x

namespace Pinch
variable (p : Pinch f a b r) (h : 4*r < ‖v‖)

include h in
theorem at_node (f : V → V) {n : ℕ} (u : dist x (node v n) < 2*r) :
    row f v r x = f (x - node v n) + node v n := by
  have e : ∃ n, dist x (node v n) < 2*r := ⟨n,u⟩
  rw [row,dite_eq_left e,unique_node h e.choose_spec u]

include p in
theorem outside (u : ∀ n, r ≤ dist x (node v n)) : row f v r x = x := by
  unfold row
  split
  next e =>
    rw [p.fixes _ (by rw [← dist_eq_norm]; exact u _),sub_add_cancel]
  rfl

include p h

theorem at_copy (n : ℕ) (w : ‖x‖ < r) :
    row f v r (x + node v n) = f x + node v n := by
  have t : dist (x + node v n) (node v n) < 2*r := by rw [dist_eq_norm,add_sub_cancel_right]; linarith [p.pos]
  rw [at_node h f t,add_sub_cancel_right]

theorem continuous : Continuous (row f v r) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases e : ∃ n, dist x (node v n) < 2*r
  · obtain ⟨n,u⟩ := e
    have t : Continuous (fun y => f (y - node v n) + node v n) :=
      (p.cont.comp (continuous_id.sub continuous_const)).add continuous_const
    apply t.continuousAt.congr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr u)] with y m
    exact (at_node h f (mem_ball.mp m)).symm
  push Not at e
  apply continuousAt_id.congr
  filter_upwards [ball_mem_nhds x p.pos] with y m
  symm
  apply p.outside
  intro n
  linarith [mem_ball.mp m,e n,dist_triangle_left x (node v n) y,dist_comm x y,dist_comm (node v n) y]

end Pinch
end
end Tame.Brown
end

/-! ## Intrexagon.BrownTiles -/
section

/-! # The fibers in every tile and properness at infinity -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}
namespace Pinch
variable (p : Pinch f a b r) (h : 4*r < ‖v‖)
include p h

theorem same (n : ℕ) : dist (row f v r x) (node v n) < r ↔ dist x (node v n) < r := by
  have act (m : ℕ) (e : dist x (node v m) < r) : dist (row f v r x) (node v m) < r := by
    rw [at_node h f (e.trans (by linarith [p.pos])),dist_eq_norm,add_sub_cancel_right,p.stays,
      ← dist_eq_norm]
    exact e
  refine ⟨fun e => ?_,act n⟩
  by_cases m : ∃ i, dist x (node v i) < r
  · obtain ⟨i,w⟩ := m
    have d : i = n := unique_node h ((act i w).trans (by linarith [p.pos]))
      (e.trans (by linarith [p.pos]))
    rwa [← d]
  push Not at m
  rwa [p.outside m] at e

theorem copies (n : ℕ) (k : ‖y‖ < r) :
    row f v r x = y + node v n ↔ ∃ u, ‖u‖ < r ∧ f u = y ∧ x = u + node v n := by
  constructor
  · intro e
    have d : dist x (node v n) < r :=
      (p.same h n).mp (by rw [e,dist_eq_norm,add_sub_cancel_right]; exact k)
    refine ⟨x - node v n,by rwa [← dist_eq_norm],?_,(sub_add_cancel _ _).symm⟩
    rw [at_node h f (d.trans (by linarith [p.pos]))] at e
    exact add_right_cancel e
  rintro ⟨u,l,w,rfl⟩
  rw [p.at_copy h _ l,w]

theorem surj : Surjective (row f v r) := by
  intro z
  by_cases e : ∃ n, dist z (node v n) < r
  · obtain ⟨n,w⟩ := e
    obtain ⟨u,m⟩ := p.onto (z-node v n)
    have l := (p.stays u).mp (by rwa [m,← dist_eq_norm])
    exact ⟨u + node v n,by rw [p.at_copy h n l,m,sub_add_cancel]⟩
  push Not at e
  exact ⟨z,p.outside e⟩

theorem single_row (z : V) (na : ∀ n, z ≠ a + node v n) (nb : ∀ n, z ≠ b + node v n) :
    Simple (row f v r) z := by
  intro x y e d
  by_cases j : ∃ n, dist z (node v n) < r
  · obtain ⟨n,w⟩ := j
    have m : ‖z - node v n‖ < r := by rwa [← dist_eq_norm]
    obtain ⟨u,_,i,rfl⟩ := (p.copies h n m).mp (e.trans (sub_add_cancel _ _).symm)
    obtain ⟨w,_,l,rfl⟩ := (p.copies h n m).mp (d.trans (sub_add_cancel _ _).symm)
    rw [p.single _ (fun c => na n (sub_eq_iff_eq_add.mp c))
      (fun c => nb n (sub_eq_iff_eq_add.mp c)) _ _ i l]
  push Not at j
  have away (u) (k : row f v r u = z) : u = z := by
    have q (n) : r ≤ dist u (node v n) := not_lt.mp
      (fun l => (j n).not_gt (k ▸ (p.same h n).mpr l))
    exact (p.outside q).symm.trans k
  exact (away x e).trans (away y d).symm

theorem bound (x : V) : dist (row f v r x) x < 2*r := by
  by_cases j : ∃ n, dist x (node v n) < r
  · obtain ⟨n,w⟩ := j
    exact lt_of_le_of_lt (dist_triangle_right _ _ (node v n))
      (by linarith [(p.same h n).mpr w])
  push Not at j
  rw [p.outside j,dist_self]
  linarith [p.pos]

theorem proper [ProperSpace V] : IsProperMap (row f v r) := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨p.continuous h,?_⟩
  rw [← cobounded_eq_cocompact,tendsto_norm_atTop_iff_cobounded.symm]
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (b+2*r))] with x w
  have u := p.bound h x
  rw [dist_comm,dist_eq_norm] at u
  change b ≤ ‖row f v r x‖
  linarith [norm_le_norm_sub_add x (row f v r x)]

end Pinch
end
end Tame.Brown
end

/-! ## Intrexagon.BrownShift -/
section

/-! # Shifting the first column and retaining the second -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

def columns (a b v : V) := {z | (∃ n, z = a + node v n) ∨ ∃ n, z = b + node v n}

structure Slide (a b v : V) (H : V ≃ₜ V) : Prop where
  first : ∀ n, ∀ᶠ z in 𝓝 (a + node v n), H z = z - v
  second : ∀ n, ∀ᶠ z in 𝓝 (b + node v n), H z = z

variable {H : V ≃ₜ V}
namespace Slide
variable (s : Slide a b v H)
include s

theorem stepA (n : ℕ) : H (a + node v (n+1)) = a + node v n := by
  rw [(s.first _).self_of_nhds,node_succ]
  abel

theorem stepB (n : ℕ) : H (b + node v n) = b + node v n := (s.second _).self_of_nhds

theorem backward (z : V) (e : H z ∈ columns a b v) :
    (∃ n, z = a + node v (n+1)) ∨ ∃ n, z = b + node v n := by
  rcases e with ⟨n,m⟩|⟨n,m⟩
  · exact Or.inl ⟨_,H.injective (m.trans (s.stepA n).symm)⟩
  exact Or.inr ⟨_,H.injective (m.trans (s.stepB n).symm)⟩

theorem moves {z : V} (m : z ∈ columns a b v) (e : z ≠ a) : H z ∈ columns a b v := by
  rcases m with ⟨n,rfl⟩|⟨n,rfl⟩
  · cases n with
    | zero => exact (e (by rw [node_zero,add_zero])).elim
    | succ n => exact Or.inl ⟨n,s.stepA n⟩
  exact Or.inr ⟨n,s.stepB n⟩
end Slide

namespace Pinch
variable (p : Pinch f a b r) (h : 4*r < ‖v‖) (s : Slide a b v H)
include p h

theorem next_tile {n : ℕ} (m : dist y (node v (n+1)) < r) :
    row f v r (x - v) = y - v ↔ row f v r x = y := by
  let t := y - node v (n+1)
  have k : ‖t‖ < r := by rwa [dist_eq_norm] at m
  have e : y = t + node v (n+1) := (sub_add_cancel _ _).symm
  have d : y - v = t + node v n := by rw [e,node_succ]; abel
  conv_lhs => rw [d,p.copies h n k]
  conv_rhs => rw [e,p.copies h _ k,node_succ]
  simp only [sub_eq_iff_eq_add,add_assoc]

include s

open scoped Classical
def localMove (v : V) (H : V ≃ₜ V) (z : V) :=
  if H z = z then Homeomorph.refl V else Homeomorph.subRight v

omit [NormedSpace ℝ V] s in
theorem v_ne : v ≠ 0 := norm_pos_iff.mp (by linarith [p.pos])

theorem local_formula (z : V) (m : H z ∈ columns a b v) :
    ∀ᶠ t in 𝓝 z, localMove v H t = localMove v H z ∧
      ∀ x, row f v r (localMove v H z x) = H t ↔ row f v r x = t := by
  rcases s.backward z m with ⟨n,rfl⟩|⟨n,rfl⟩
  · have neq (y) (e : H y = y - v) : H y ≠ y :=
      fun u => v_ne p h (sub_eq_self.mp (e.symm.trans u))
    have l : dist (a + node v (n+1)) (node v (n+1)) < r := by
      rw [dist_eq_norm,add_sub_cancel_right]
      exact p.left
    filter_upwards [s.first _,isOpen_ball.mem_nhds (mem_ball.mpr l)] with t e d
    simp only [localMove,ite_eq_right (neq _ e),ite_eq_right (neq _ (s.first _).self_of_nhds)]
    exact ⟨trivial,fun x => by rw [e]; exact p.next_tile h (mem_ball.mp d)⟩
  filter_upwards [s.second n] with t e
  simp only [localMove,ite_eq_left e,ite_eq_left (s.stepB n)]
  exact ⟨trivial,fun x => by rw [e]; rfl⟩

def liftData [ProperSpace V] (p : Pinch f a b r) (h : 4*r < ‖v‖) (s : Slide a b v H) :
    Shift (row f v r) H (columns a b v) where
  onto := p.surj h
  cont := p.continuous h
  closed := (p.proper h).isClosedMap
  single _ n := p.single_row h _ (fun i e => n (.inl ⟨i,e⟩)) (fun i e => n (.inr ⟨i,e⟩))
  model := localMove v H
  match_fiber z m := ((p.local_formula h s z m).self_of_nhds).2
  near z m := (p.local_formula h s z m).mono fun _ u =>
    ⟨fun _ => u.1,fun x e => (u.2 x).mpr e⟩

end Pinch
end
end Tame.Brown
end

/-! ## Intrexagon.BrownCancel -/
section

/-! # Cancelling the second exceptional fiber
The lift, followed by one translation, agrees with the original map
over a whole neighborhood of the first exceptional value. -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

structure Collapse (q f : V → V) (a : V) : Prop where
  proper : IsProperMap q
  onto : Surjective q
  single : ∀ y, y ≠ a → Simple q y
  near : ∀ᶠ y in 𝓝 a, ∀ x, q x = y ↔ f x = y

namespace Pinch
variable (p : Pinch f a b r) (h : 4*r < ‖v‖) {H : V ≃ₜ V} (s : Slide a b v H)
include p h

theorem initial (m : ‖y‖ < r) : row f v r x = y ↔ f x = y := by
  have l := p.copies (x := x) h 0 m
  simp only [node_zero,add_zero] at l
  rw [l]
  constructor
  · rintro ⟨u,_,e,rfl⟩; exact e
  exact fun e => ⟨x,(p.stays _).mp (by rwa [e]),e,rfl⟩

theorem before (m : ‖y‖ < r) : row f v r x = y - v ↔ x = y - v := by
  have e (n) : r ≤ dist (y - v) (node v n) := by
    have g : 4*r < dist (node v 0) (node v (n+1)) := separate h (by omega)
    rw [node_zero,dist_zero_left] at g
    rw [dist_eq_norm,sub_sub,add_comm v,← node_succ]
    linarith [norm_le_norm_sub_add (node v (n+1)) y,norm_sub_rev y (node v (n+1)),p.pos]
  constructor
  · intro t
    have w (n) : r ≤ dist x (node v n) :=
      not_lt.mp (fun k => (e n).not_gt (t ▸ (p.same h n).mpr k))
    exact (p.outside w).symm.trans t
  intro t
  rw [t,p.outside e]

include s

theorem cancel [ProperSpace V] : ∃ q, Collapse q f a := by
  let d := p.liftData h s
  let q := (Homeomorph.addRight v) ∘ d.up
  have co : Continuous d.up := d.cont_up
  have pr : IsProperMap d.up := by
    apply isProperMap_of_comp_of_t2 co (p.continuous h)
    rw [show row f v r ∘ d.up = H ∘ row f v r from funext d.above]
    exact H.isProperMap.comp (p.proper h)
  have near : ∀ᶠ z in 𝓝 a, ∀ x, q x = z ↔ f x = z := by
    have sh : ∀ᶠ z in 𝓝 a, H z = z - v := by simpa only [node_zero,add_zero] using s.first 0
    filter_upwards [sh,continuousAt_id.norm.eventually (gt_mem_nhds p.left)] with z u k x
    change ‖z‖ < r at k
    change d.up x + v = z ↔ f x = z
    rw [← eq_sub_iff_add_eq,← p.before h k,d.above,← u,H.injective.eq_iff,p.initial h k]
  refine ⟨q,⟨(Homeomorph.addRight v).isProperMap.comp pr,
    (Homeomorph.addRight v).surjective.comp d.onto_up,?_,near⟩⟩
  intro z ne x y e m
  apply d.only ((Homeomorph.addRight v).injective (e.trans m.symm))
  intro i
  apply s.moves i
  intro w
  exact ne (e.symm.trans ((near.self_of_nhds _).mpr ((p.initial h p.left).mp w)))

end Pinch
end
end Tame.Brown
end

/-! ## Intrexagon.BrownColumn -/
section

/-! # Separating the two columns by a linear coordinate -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

theorem slide_exists [FiniteDimensional ℝ V] (dim : 1 < Module.finrank ℝ V) (n : a ≠ b)
    (pr : 0 < r) : ∃ v : V, 4*r < ‖v‖ ∧ ∃ H, Slide a b v H := by
  obtain ⟨L,ne⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) n.symm
  have small : Module.finrank ℝ ℝ < Module.finrank ℝ V := by simpa using dim
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L.toLinearMap) small)
  change L w = 0 at hw
  have wp := norm_pos_iff.mpr nw
  let v := (5*r/‖w‖) • w
  have h : 4*r < ‖v‖ := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ wp.ne']
    linarith
  have lv : L v = 0 := by simp [v,hw]
  obtain ⟨B,⟨bB,cB⟩,A,⟨aA,cA⟩,d⟩ :=
    (disjoint_nhds_nhds.mpr ne).exists_mem_filter_basis (closed_nhds_basis _) (closed_nhds_basis _)
  obtain ⟨g,off,active,_⟩ := exists_continuous_zero_one_of_isClosed cB cA d
  let e (x) := -g (L x)
  have c : Continuous e := (g.continuous.comp L.continuous).neg
  have j (x : V) (t : ℝ) : e (x + t • v) = e x := by simp [e,lv]
  have limit (z : V) (i : ℕ) : Tendsto L (𝓝 (z + node v i)) (𝓝 (L z)) := by
    simpa only [node,map_add,map_smul,lv,smul_zero,add_zero] using
      L.continuous.tendsto (z + node v i)
  let H : V ≃ₜ V :=
    { toFun x := x + e x • v
      invFun x := x + (-e x) • v
      left_inv := by intro x; dsimp only; rw [j,neg_smul (e x)]; abel
      right_inv := by intro x; dsimp only; rw [j,neg_smul (e x)]; abel
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨v,h,H,?_,?_⟩
  · intro i
    filter_upwards [((limit a i).eventually (eventually_mem_set.mpr aA))] with x k
    change x + -g (L x) • v = x - v
    rw [show g (L x) = 1 from active k,neg_one_smul,sub_eq_add_neg]
  intro i
  filter_upwards [((limit b i).eventually (eventually_mem_set.mpr bB))] with x k
  change x + -g (L x) • v = x
  rw [show g (L x) = 0 from off k,neg_zero,zero_smul,add_zero]

theorem Pinch.collapse [ProperSpace V] (dim : 1 < Module.finrank ℝ V)
    (p : Pinch f a b r) (n : a ≠ b) : ∃ q, Collapse q f a := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨v,h,H,s⟩ := slide_exists dim n p.pos
  exact p.cancel h s

end
end Tame.Brown
end

/-! ## Intrexagon.BrownCompact -/
section

/-! # Returning to the compactified space
In a coordinate system identifying the two maps near infinity, the
two-fiber cancellation produces a map with just one exceptional value. -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure DoubleMap (f : X → Y) (a b : Y) : Prop where
  cont : Continuous f
  onto : Surjective f
  single : ∀ z, z ≠ a → z ≠ b → Simple f z

structure Resolved (q f : X → Y) (a : Y) : Prop where
  cont : Continuous q
  onto : Surjective q
  single : ∀ z, z ≠ a → Simple q z
  near : ∀ᶠ y in 𝓝 a, ∀ x, q x = y ↔ f x = y

theorem DoubleMap.swap {f : X → Y} {a b : Y} (d : DoubleMap f a b) :
    DoubleMap f b a := ⟨d.cont,d.onto,fun z u v => d.single z v u⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  {F : OnePoint V → OnePoint V} {a b : V}

omit [NormedSpace ℝ V] [ProperSpace V] in
theorem DoubleMap.cut (m : DoubleMap F ↑a ↑b) (id : ∀ᶠ x in 𝓝 ∞, F x = x) :
    ∃ (f : V → V) (r : ℝ), Pinch f a b r ∧ F = OnePoint.map f := by
  have top := id.self_of_nhds
  have ne (x : V) : (F x) ≠ ∞ := fun e => OnePoint.coe_ne_infty x
    (m.single _ (OnePoint.infty_ne_coe a) (OnePoint.infty_ne_coe b) _ _ e top)
  choose f val using fun x => OnePoint.ne_infty_iff_exists.mp (ne x)
  have c : Continuous f := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    ((m.cont.comp OnePoint.continuous_coe).congr fun x => (val x).symm)
  have s : Surjective f := by
    intro y
    obtain ⟨x,e⟩ := m.onto y
    induction x using OnePoint.rec with
    | infty => exact (OnePoint.infty_ne_coe y (top.symm.trans e)).elim
    | coe x => exact ⟨x,OnePoint.coe_injective ((val x).trans e)⟩
  have i (z) (u : z ≠ a) (w : z ≠ b) : Simple f z := by
    intro x y g k
    apply OnePoint.coe_injective
    exact m.single (z : OnePoint V) (mt (fun h => OnePoint.coe_injective h) u) (mt (fun h => OnePoint.coe_injective h) w)
      _ _ ((val x).symm.trans (congrArg OnePoint.some g))
      ((val y).symm.trans (congrArg OnePoint.some k))
  have t := (OnePoint.tendsto_coe_infty (X := V)).eventually id
  rw [coclosedCompact_eq_cocompact] at t
  obtain ⟨K,k,out⟩ := mem_cocompact.mp t
  obtain ⟨d,h⟩ := (isBounded_iff_subset_closedBall (0:V)).mp k.isBounded
  obtain ⟨r,rd,ra,rb⟩ : ∃ r : ℝ, d < r ∧ ‖a‖ < r ∧ ‖b‖ < r :=
    ⟨max d (max ‖a‖ ‖b‖) + 1,by grind,by grind,by grind⟩
  refine ⟨f,r,⟨c,s,ra,rb,i,?_⟩,?_⟩
  · intro x e
    have n : x ∉ K := fun j => (rd.trans_le e).not_ge (by simpa using h j)
    exact OnePoint.coe_injective ((val x).trans (out n))
  ext x
  induction x using OnePoint.rec with
  | infty => exact top
  | coe x => exact (val x).symm

omit [NormedSpace ℝ V] [ProperSpace V] in
theorem Collapse.extend {q f : V → V} (p : Collapse q f a) :
    Resolved (OnePoint.map q) (OnePoint.map f) ↑a := by
  refine ⟨OnePoint.continuous_map p.proper.continuous ?_,?_,?_,?_⟩
  · rw [coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp p.proper).2
  · intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨∞,rfl⟩
    | coe y =>
      obtain ⟨x,rfl⟩ := p.onto y
      exact ⟨x,rfl⟩
  · intro z e x y l r
    subst z
    induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
      simp only [OnePoint.map_infty,OnePoint.map_some,OnePoint.coe_eq_coe,
        ne_eq,OnePoint.coe_ne_infty,OnePoint.infty_ne_coe,not_false_eq_true] at e r ⊢
    exact p.single _ e _ _ rfl r
  rw [OnePoint.nhds_coe_eq,eventually_map]
  filter_upwards [p.near] with y h x
  induction x using OnePoint.rec with
  | infty => exact Iff.rfl
  | coe x => simp only [OnePoint.map_some,OnePoint.coe_eq_coe,h x]

theorem DoubleMap.affine (m : DoubleMap F ↑a ↑b) (id : ∀ᶠ x in 𝓝 ∞, F x = x)
    (dim : 1 < Module.finrank ℝ V) (n : a ≠ b) : ∃ q, Resolved q F ↑a := by
  obtain ⟨f,r,p,e⟩ := m.cut id
  obtain ⟨q,u⟩ := p.collapse dim n
  rw [e]
  exact ⟨_,u.extend⟩

end
end Tame.Brown
end

/-! ## Intrexagon.BrownGerm -/
section

/-! # Using a regular point as the point at infinity -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {a b : Y}

theorem DoubleMap.change {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (d : DoubleMap f a b) (e : U ≃ₜ X) (h : Y ≃ₜ V) :
    DoubleMap (h ∘ f ∘ e) (h a) (h b) :=
  ⟨h.continuous.comp (d.cont.comp e.continuous),h.surjective.comp (d.onto.comp e.surjective),
   fun z u v x y l r => e.injective <| d.single (h.symm z)
      (mt h.symm_apply_eq.mp u) (mt h.symm_apply_eq.mp v) _ _
        (h.eq_symm_apply.mpr l) (h.eq_symm_apply.mpr r)⟩

theorem Resolved.change {q : X → Y} {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (d : Resolved q f a) (e : U ≃ₜ X) (h : Y ≃ₜ V) :
    Resolved (h ∘ q ∘ e) (h ∘ f ∘ e) (h a) := by
  refine ⟨h.continuous.comp (d.cont.comp e.continuous),
    h.surjective.comp (d.onto.comp e.surjective),
    fun z u x y l r => e.injective <| d.single (h.symm z)
      (mt h.symm_apply_eq.mp u) _ _ (h.eq_symm_apply.mpr l) (h.eq_symm_apply.mpr r),?_⟩
  have t : Tendsto h.symm (𝓝 (h a)) (𝓝 a) := by
    simpa only [Homeomorph.symm_apply_apply] using h.symm.continuous.tendsto (h a)
  filter_upwards [t.eventually d.near] with y l x
  simp only [comp_apply,← h.eq_symm_apply,l (e x)]

theorem DoubleMap.resolve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (dim : 1 < Module.finrank ℝ V) (n : a ≠ b)
    (m : DoubleMap f a b) (e : OnePoint V ≃ₜ X) (h : Y ≃ₜ OnePoint V)
    (u : h a ≠ ∞) (v : h b ≠ ∞) (g : ∀ᶠ x in 𝓝 ∞, h (f (e x)) = x) :
    ∃ q, Resolved q f a := by
  obtain ⟨A,i⟩ := OnePoint.ne_infty_iff_exists.mp u
  obtain ⟨B,j⟩ := OnePoint.ne_infty_iff_exists.mp v
  have diff : A ≠ B := fun l => n (h.injective (i.symm.trans ((congrArg OnePoint.some l).trans j)))
  have p := m.change e h
  rw [← i,← j] at p
  obtain ⟨q,r⟩ := p.affine g dim diff
  rw [i] at r
  have b := r.change e.symm h.symm
  have z : h.symm ∘ (h ∘ f ∘ e) ∘ e.symm = f := by ext x; simp
  rw [z,h.symm_apply_apply] at b
  exact ⟨_,b⟩

end
end Tame.Brown
end

/-! ## Intrexagon.BrownMove -/
section

/-! # Moving the seam within the open collar -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {a b : Y}
variable [CompactSpace X] [T2Space X] [T2Space Y]

theorem DoubleMap.lift (d : DoubleMap f a b) (H : Y ≃ₜ Y)
    (u : ∀ᶠ y in 𝓝 a, H y = y) (v : ∀ᶠ y in 𝓝 b, H y = y) :
    ∃ L : X ≃ₜ X, ∀ x, f (L x) = H (f x) := by
  -- Here the local model at every exceptional value is the identity.
  let S := {z | ∀ᶠ t in 𝓝 z, H t = t}
  have fixed {z} (hz : H z ∈ S) : H z = z :=
    H.injective ((show ∀ᶠ t in 𝓝 (H z), H t = t from hz).self_of_nhds)
  let s : Shift f H S := {
    onto := d.onto
    cont := d.cont
    closed := d.cont.isClosedMap
    single := fun z hz => d.single z (fun e => hz (e.symm ▸ u)) (fun e => hz (e.symm ▸ v))
    model := fun _ => Homeomorph.refl X
    match_fiber := fun z m x => by rw [fixed m]; rfl
    near := by
      intro z m
      rw [fixed m] at m
      filter_upwards [show ∀ᶠ t in 𝓝 z, H t = t from m] with t e
      exact ⟨fun _ => rfl,fun _ h => h.trans e.symm⟩ }
  have i : Injective s.up := by
    intro x y e
    apply s.only e
    intro h
    rwa [show H (f x) = f x from (show ∀ᶠ t in 𝓝 (f x), H t = t from h).self_of_nhds]
  have c : Continuous (Equiv.ofBijective s.up ⟨i,s.onto_up⟩) := s.cont_up
  exact ⟨c.homeoOfEquivCompactToT2,s.above⟩

end
end Tame.Brown
end

/-! ## Intrexagon.BrownSew -/
section

/-! # Extending the prescribed matching of the middle sphere -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {a b : Y}
variable [CompactSpace X] [T2Space X] [T2Space Y] {U V : Set Y}

omit [T2Space Y] in
def Squeeze (a b : Y) (U : Set Y) : Prop :=
  ∀ D ∈ 𝓝 a, ∃ H : Y ≃ₜ Y, (∀ᶠ y in 𝓝 a, H y = y) ∧
    (∀ᶠ y in 𝓝 b, H y = y) ∧ MapsTo H U D

structure Half (q f : X → Y) (a : Y) (U : Set Y) : Prop where
  cont : Continuous q
  onto : Surjective q
  single : ∀ z, z ≠ a → Simple q z
  fixes : ∀ y ∈ U, ∀ x, q x = y ↔ f x = y

theorem DoubleMap.half (d : DoubleMap f a b) {q : X → Y}
    (u : Resolved q f a) (s : Squeeze a b U) : ∃ Q, Half Q f a U := by
  obtain ⟨H,g,h,n⟩ := s _ u.near
  obtain ⟨L,e⟩ := d.lift H g h
  refine ⟨H.symm ∘ q ∘ L,⟨H.symm.continuous.comp (u.cont.comp L.continuous),
    H.symm.surjective.comp (u.onto.comp L.surjective),?_,?_⟩⟩
  · intro z ne x y i j
    exact L.injective (u.single (H z) (fun w => ne (H.injective (w.trans g.self_of_nhds.symm)))
      _ _ (H.symm_apply_eq.mp i) (H.symm_apply_eq.mp j))
  intro y m x
  change H.symm (q (L x)) = y ↔ f x = y
  rw [H.symm_apply_eq,n m (L x),e,H.injective.eq_iff]

omit [T2Space X] in
theorem sew {A B : X → Y} (l : Half A f a U) (r : Half B f b V)
    (c : Continuous f) (k : IsClosed U) (j : IsClosed V)
    (e : U ∪ V = univ) (na : a ∉ V) (nb : b ∉ U) :
    ∃ H : X ≃ₜ Y, ∀ x, f x ∈ U ∩ V → H x = f x := by
  classical
  let G (x) := if f x ∈ U then B x else A x
  have i (x) (m : f x ∈ U) : G x = B x := ite_eq_left m
  have w (x) (m : f x ∈ V) : G x = A x := by
    by_cases t : f x ∈ U
    · rw [i x t,(r.fixes _ m x).mpr rfl,(l.fixes _ t x).mpr rfl]
    exact ite_eq_right t
  have cg : Continuous G := by
    have eq : f ⁻¹' U ∪ f ⁻¹' V = univ := by rw [← preimage_union,e,preimage_univ]
    rw [← continuousOn_univ,← eq]
    exact (r.cont.continuousOn.congr fun _ m => i _ m).union_of_isClosed
      (l.cont.continuousOn.congr fun _ m => w _ m) (k.preimage c) (j.preimage c)
  -- Above either closed half the fiber of G is the fiber of the map
  -- that resolves that pole. This gives existence and uniqueness together.
  have fiber {U V : Set Y} {a b : Y} {A B : X → Y} (l : Half A f a U) (r : Half B f b V)
      (cover : U ∪ V = univ) (outside : b ∉ U)
      (i : ∀ x, f x ∈ U → G x = B x) (w : ∀ x, f x ∈ V → G x = A x)
      (z : Y) (m : z ∈ U) : ∃! x, G x = z := by
    have eq (x) : G x = z ↔ B x = z := by
      by_cases t : f x ∈ U
      · rw [i x t]
      have u := (show f x ∈ U ∪ V by rw [cover]; trivial).resolve_left t
      rw [w x u,l.fixes _ m x,(r.fixes _ u x).mpr rfl]
    simp only [eq]
    obtain ⟨x,h⟩ := r.onto z
    exact ⟨x,h,fun y e => r.single _ (fun g => outside (g ▸ m)) _ _ e h⟩
  have bij : Bijective G := by
    apply (bijective_iff_existsUnique _).mpr
    intro z
    exact (show z ∈ U ∪ V by rw [e]; trivial).elim
      (fiber l r e nb i w z) (fiber r l ((union_comm _ _).trans e) na w i z)
  have cc : Continuous (Equiv.ofBijective G bij) := cg
  exact ⟨cc.homeoOfEquivCompactToT2,fun x m => (i x m.1).trans ((r.fixes _ m.2 x).mpr rfl)⟩

end
end Tame.Brown
end

/-! ## Intrexagon.BrownSqueeze -/
section

/-! # Rescaling the middle of a radial coordinate, fixing both ends -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}

def bend (r t : ℝ) := min t (max (r/2 + (r/2)*t) (r + (2-r)*(t-1)))

theorem bend_small (p : 0 < r) {t} (l : t ≤ r/2) (k : 0 ≤ t) : bend r t = t :=
  min_eq_left (le_max_of_le_left (by nlinarith))

theorem bend_far (l : r < 1) {t : ℝ} (k : 2 ≤ t) : bend r t = t :=
  min_eq_left (le_max_of_le_right (by nlinarith))

theorem bend_one (l : r < 1) : bend r 1 = r := by
  unfold bend
  rw [show r/2+r/2*1=r by ring,show r+(2-r)*(1-1)=r by ring,max_self,min_eq_right l.le]

theorem bend_cont (r : ℝ) : Continuous (bend r) := by unfold bend; fun_prop

theorem bend_strict (p : 0 < r) (l : r < 1) : StrictMono (bend r) :=
  fun x y xy => min_lt_min xy (max_lt_max (by nlinarith) (by nlinarith))

def adjust (r : ℝ) (x : V) := (bend r ‖x‖ / ‖x‖) • x

omit [NormedSpace ℝ V] in
theorem bend_zero (p : 0 < r) : bend r 0 = 0 := bend_small p (by positivity) le_rfl

theorem adjust_eq (e : bend r ‖x‖ = ‖x‖) : adjust r x = x := by
  rcases eq_or_ne x 0 with k|k
  · simp [k,adjust]
  rw [adjust,e,div_self (norm_ne_zero_iff.mpr k),one_smul]

theorem adjust_norm (p : 0 < r) (l : r < 1) (x : V) : ‖adjust r x‖ = bend r ‖x‖ := by
  rcases eq_or_ne x 0 with k|k
  · simp [k,adjust,bend_zero p]
  have a : 0 ≤ bend r ‖x‖ := (bend_zero p).symm.le.trans
    ((bend_strict p l).monotone (norm_nonneg _))
  rw [adjust,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr k)]

theorem adjust_cont (p : 0 < r) : Continuous (adjust r : V → V) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with k|k
  · subst x
    apply continuousAt_id.congr
    filter_upwards [ball_mem_nhds (0:V) (half_pos p)] with y m
    rw [mem_ball,dist_zero_right] at m
    exact (adjust_eq (bend_small p m.le (norm_nonneg _))).symm
  exact (((bend_cont r).comp continuous_norm).continuousAt.div continuousAt_id.norm
    (norm_ne_zero_iff.mpr k)).smul continuousAt_id

theorem adjust_bij (p : 0 < r) (l : r < 1) : Bijective (adjust r : V → V) := by
  constructor
  · intro x y e
    have t : ‖x‖ = ‖y‖ := (bend_strict p l).injective (by
      rw [← adjust_norm p l,← adjust_norm p l,e])
    by_cases n : ‖y‖ = 0
    · exact (norm_eq_zero.mp (t.trans n)).trans (norm_eq_zero.mp n).symm
    have pos : 0 < bend r ‖y‖ := (bend_zero p) ▸
      bend_strict p l ((norm_nonneg _).lt_of_ne (Ne.symm n))
    rw [adjust,adjust,t] at e
    have u := congrArg (fun z => (bend r ‖y‖ / ‖y‖)⁻¹ • z) e
    simpa only [inv_smul_smul₀ (div_ne_zero pos.ne' n)] using u
  intro z
  rcases eq_or_ne z 0 with k|k
  · exact ⟨z,by simp [k,adjust]⟩
  let R := max 2 ‖z‖
  have h : 2 ≤ R := le_max_left _ _
  have le : ‖z‖ ≤ R := le_max_right _ _
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (f := bend r) (by linarith : (0:ℝ) ≤ R)
    (bend_cont r).continuousOn (show ‖z‖ ∈ Icc (bend r 0) (bend r R) by
      rw [bend_zero p,bend_far l h]; exact ⟨norm_nonneg _,le⟩)
  have t0 : t ≠ 0 := fun u => norm_ne_zero_iff.mpr k (e.symm.trans (by rw [u,bend_zero p]))
  refine ⟨(t/‖z‖) • z,?_⟩
  have ne := norm_ne_zero_iff.mpr k
  have w : ‖(t/‖z‖) • z‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg ht.1 (norm_nonneg _)),div_mul_cancel₀ _ ne]
  rw [adjust,w,e,smul_smul,show ‖z‖/t * (t/‖z‖) = 1 by field_simp,one_smul]

end
end Tame.Brown
end

/-! ## Intrexagon.BrownPoles -/
section

/-! # The two complementary hemispheres in the one-point model -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → V} {a b v x y : V} {r : ℝ}
open WeakSakuma.Puncture

variable [ProperSpace V]

def north (V : Type*) [NormedAddCommGroup V] : Set (OnePoint V) :=
  OnePoint.some '' closedBall 0 1

def south (V : Type*) [NormedAddCommGroup V] : Set (OnePoint V) :=
  (OnePoint.some '' ball 0 1)ᶜ

theorem northClosed (V : Type*) [NormedAddCommGroup V] [ProperSpace V] :
    IsClosed (north V) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem southClosed (V : Type*) [NormedAddCommGroup V] :
    IsClosed (south V) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

theorem poles (V : Type*) [NormedAddCommGroup V] :
    north V ∪ south V = univ := by
  apply eq_univ_of_forall
  intro z
  by_cases e : z ∈ OnePoint.some '' ball (0:V) 1
  · exact Or.inl (image_mono ball_subset_closedBall e)
  exact Or.inr e

theorem squeezeN (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] :
    Squeeze (↑(0:V) : OnePoint V) ∞ (north V) := by
  intro D d
  obtain ⟨ε,e,k⟩ := Metric.mem_nhds_iff.mp
    ((OnePoint.continuous_coe (X := V)).tendsto 0 d)
  let r := min (ε/2) (1/2)
  have p : 0 < r := lt_min (half_pos e) (by norm_num)
  have l : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have j : r < ε := (min_le_left _ _).trans_lt (half_lt_self e)
  let g := OnePoint.map (adjust r : V → V)
  have t : ∀ᶠ x in 𝓝 (∞ : OnePoint V), g x = x := by
    apply OnePoint.hasBasis_nhds_infty.mem_iff.mpr
    refine ⟨closedBall 0 2,⟨isClosed_closedBall,isCompact_closedBall _ _⟩,?_⟩
    rintro z (⟨y,m,rfl⟩|h)
    · rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at m
      exact congrArg OnePoint.some (adjust_eq (bend_far l m.le))
    rw [show z = ∞ from h]
    rfl
  have c : Continuous g := by
    apply (OnePoint.continuous_iff g).mpr
    exact ⟨(OnePoint.tendsto_coe_infty (X := V)).congr'
      ((OnePoint.tendsto_coe_infty (X := V)).eventually (t.mono fun _ h => h.symm)),
      OnePoint.continuous_coe.comp (adjust_cont p)⟩
  have q : Bijective g := (Equiv.ofBijective _ (adjust_bij (V := V) p l)).optionCongr.bijective
  have cc : Continuous (Equiv.ofBijective g q) := c
  refine ⟨cc.homeoOfEquivCompactToT2,?_,t,?_⟩
  · change ∀ᶠ x in 𝓝 (↑(0:V) : OnePoint V), g x = x
    rw [OnePoint.nhds_coe_eq,eventually_map]
    filter_upwards [ball_mem_nhds (0:V) (half_pos p)] with y m
    rw [mem_ball,dist_zero_right] at m
    exact congrArg OnePoint.some (adjust_eq (bend_small p m.le (norm_nonneg _)))
  rintro _ ⟨x,m,rfl⟩
  rw [mem_closedBall,dist_zero_right] at m
  apply k (a := adjust r x)
  rw [mem_ball,dist_zero_right,adjust_norm p l]
  exact ((bend_strict p l).monotone m).trans_lt ((bend_one l).trans_lt j)

theorem squeezeS (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] :
    Squeeze (∞ : OnePoint V) ↑(0:V) (south V) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  let E := involution (0:V)
  have u : E ∞ = (↑(0:V) : OnePoint V) := rfl
  have w : E ↑(0:V) = ∞ := swap_self _
  intro D d
  have a : Tendsto E (𝓝 ∞) (𝓝 ↑(0:V)) := E.continuous.tendsto _
  have b : Tendsto E (𝓝 ↑(0:V)) (𝓝 ∞) := w ▸ E.continuous.tendsto ↑(0:V)
  have k : Tendsto E.symm (𝓝 ↑(0:V)) (𝓝 ∞) := by
    simpa only [← u,E.symm_apply_apply] using E.symm.continuous.tendsto (E ∞)
  obtain ⟨H,m,n,s⟩ := squeezeN V _ (k d)
  refine ⟨(E.trans H).trans E.symm,?_,?_,?_⟩
  · filter_upwards [a.eventually m] with z e
    simp only [Homeomorph.trans_apply,e,E.symm_apply_apply]
  · filter_upwards [b.eventually n] with z e
    simp only [Homeomorph.trans_apply,e,E.symm_apply_apply]
  intro z t
  apply s (x := E z)
  induction z using OnePoint.rec with
  | infty => exact mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  | coe z =>
    rw [south,mem_compl_iff,OnePoint.coe_injective.mem_set_image,mem_ball,dist_zero_right,not_lt] at t
    have ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le t)
    change swap (0:V) z ∈ OnePoint.some '' closedBall (0:V) 1
    rw [swap_of_ne ne,OnePoint.coe_injective.mem_set_image,mem_closedBall,dist_invAt,dist_zero_right]
    exact inv_le_one_of_one_le₀ t

end
end Tame.Brown
end

/-! ## Intrexagon.BrownMatch -/
section

/-! # A relative form of the two-fiber lemma for a sphere
A regular patch at one ordinary point suffices. The resulting ambient
homeomorphism agrees on the entire prescribed equator. -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma.Puncture
variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  {F : X → OnePoint V} {w : V}

theorem DoubleMap.matching (d : DoubleMap F (↑(0:V)) ∞) (dim : 1 < Module.finrank ℝ V)
    (E : X ≃ₜ OnePoint V) (ne : w ≠ 0)
    (g : ∀ᶠ y in 𝓝 (↑w : OnePoint V), F (E.symm y) = y) :
    ∃ H : X ≃ₜ OnePoint V, ∀ x, ∀ u : V, ‖u‖ = 1 → F x = ↑u → H x = ↑u := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  let h := involution w
  have k : h.symm ∞ = ↑w := h.symm_apply_eq.mpr (swap_self w).symm
  have u : h ↑(0:V) ≠ ∞ := fun e => ne (OnePoint.coe_injective
    (h.injective ((swap_self w).trans e.symm)))
  have v : h ∞ ≠ ∞ := fun e => OnePoint.coe_ne_infty w
    (h.injective ((swap_self w).trans e.symm))
  have a : Tendsto h.symm (𝓝 ∞) (𝓝 (↑w : OnePoint V)) := by
    rw [← k]; exact h.symm.continuous.tendsto _
  have l : ∀ᶠ z in 𝓝 ∞, h (F ((h.symm.trans E.symm) z)) = z := by
    filter_upwards [a.eventually g] with z e
    rw [Homeomorph.trans_apply,e,h.apply_symm_apply]
  obtain ⟨_,p⟩ := d.resolve dim (OnePoint.coe_ne_infty _) _ _ u v l
  obtain ⟨_,q⟩ := d.swap.resolve dim (OnePoint.infty_ne_coe _) _ _ v u l
  obtain ⟨_,A⟩ := d.half p (squeezeN V)
  obtain ⟨_,B⟩ := d.swap.half q (squeezeS V)
  have n : (↑(0:V) : OnePoint V) ∉ south V :=
    not_not.mpr (mem_image_of_mem _ (mem_ball_self zero_lt_one))
  have m : (∞ : OnePoint V) ∉ north V := by simp [north]
  obtain ⟨H,i⟩ := sew A B d.cont (northClosed _) (southClosed _) (poles _) n m
  refine ⟨H,fun x y b e => (i _ ?_).trans e⟩
  rw [e,north,south,mem_inter_iff,mem_compl_iff,OnePoint.coe_injective.mem_set_image,
    OnePoint.coe_injective.mem_set_image,mem_closedBall,mem_ball,dist_zero_right,b]
  exact ⟨le_rfl,lt_irrefl _⟩

end
end Tame.Brown
end

/-! ## Intrexagon.BrownQuotient -/
section

/-! # Collapsing the two closed sides outside the collar -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture
variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {g : A × I → X}
variable {Y : Type*} [TopologicalSpace Y] {a b : Y}

structure Suspension (f : A × I → Y) (a b : Y) : Prop where
  cont : Continuous f
  onto : Surjective f
  inj : InjOn f (middle A)
  bot : ∀ x, f (x,0) = a
  top : ∀ x, f (x,1) = b

variable {f : A × I → Y}

theorem Suspension.low (p : Suspension f a b) {z : A × I} (e : z.2.val ≤ 0) :
    f z = a := by
  have k : z.2 = 0 := Subtype.ext (le_antisymm e z.2.property.1)
  exact (congrArg f (Prod.ext rfl k : z = (z.1,0))).trans (p.bot _)

theorem Suspension.high (p : Suspension f a b) {z : A × I} (e : 1 ≤ z.2.val) :
    f z = b := by
  have k : z.2 = 1 := Subtype.ext (le_antisymm z.2.property.2 e)
  exact (congrArg f (Prod.ext rfl k : z = (z.1,1))).trans (p.top _)

theorem Collar.quotient [ConnectedSpace A] (k : Collar g) (h : Heights X)
    (p : Suspension f a b) : ∃ F : X → Y, DoubleMap F a b ∧ ∀ z, F (g z) = f z := by
  classical
  obtain ⟨t,c,e,o⟩ := k.separate h
  let F (x) := if m : x ∈ range g then f m.choose else if t x ≤ 0 then a else b
  have eq (z) : F (g z) = f z := by
    have m := mem_range_self (f := g) z
    simp only [F,dite_eq_left m,k.emb.injective m.choose_spec]
  have left (x) (m : t x ≤ 0) : F x = a := by
    by_cases u : x ∈ range g
    · obtain ⟨z,rfl⟩ := u
      rw [eq]
      exact p.low (by rwa [e] at m)
    simp only [F,dite_eq_right u,ite_eq_left m]
  have right (x) (m : 1 ≤ t x) : F x = b := by
    by_cases u : x ∈ range g
    · obtain ⟨z,rfl⟩ := u
      rw [eq]
      exact p.high (by rwa [e] at m)
    simp only [F,dite_eq_right u,ite_eq_right (not_le.mpr (zero_lt_one.trans_le m))]
  have all : range g ∪ {x | t x ≤ 0} ∪ {x | 1 ≤ t x} = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases j : x ∈ g '' middle A
    · exact .inl (.inl (image_subset_range _ _ j))
    exact (o x j).imp_left fun m => .inr m
  have reg (x) (u : F x ≠ a) (v : F x ≠ b) : x ∈ g '' middle A := by
    by_contra n
    exact (o x n).elim (fun z => u (left _ z)) (fun z => v (right _ z))
  refine ⟨F,⟨?_,?_,?_⟩,eq⟩
  · rw [← continuousOn_univ,← all]
    have q : ContinuousOn F (range g) := on_image k.emb.isEmbedding
      (p.cont.congr fun z => (eq z).symm)
    have l : ContinuousOn F {x | t x ≤ 0} := continuousOn_const.congr left
    have r : ContinuousOn F {x | 1 ≤ t x} := continuousOn_const.congr right
    have s := isClosed_le c (continuous_const (y := (0:ℝ)))
    exact (q.union_of_isClosed l k.emb.isClosed_range s).union_of_isClosed r
      (k.emb.isClosed_range.union s) (isClosed_le continuous_const c)
  · intro y
    obtain ⟨z,rfl⟩ := p.onto y
    exact ⟨g z,eq z⟩
  intro y u v x w l r
  obtain ⟨z,m,rfl⟩ := reg x (l ▸ u) (l ▸ v)
  obtain ⟨z',m',rfl⟩ := reg w (r ▸ u) (r ▸ v)
  rw [eq] at l r
  exact congrArg g (p.inj m m' (l.trans r.symm))

theorem Collar.patch {F : X → Y} (k : Collar g) (act : ∀ z, F (g z) = f z)
    {z : A × I} (m : z ∈ middle A) (E : X ≃ₜ Y)
    (agree : ∀ᶠ t in 𝓝 z, E (g t) = f t) :
    ∀ᶠ y in 𝓝 (f z), F (E.symm y) = y := by
  have near : ∀ᶠ x in 𝓝 (g z), F x = E x := by
    have t : range g ∈ 𝓝 (g z) := mem_of_superset
      (k.op.mem_nhds (mem_image_of_mem _ m)) (image_subset_range _ _)
    rw [← nhdsWithin_eq_nhds.mpr t,← k.emb.isEmbedding.map_nhds_eq,eventually_map]
    exact agree.mono fun x e => (act x).trans e.symm
  have q : Tendsto E.symm (𝓝 (f z)) (𝓝 (g z)) :=
    (E.symm_apply_eq.mpr agree.self_of_nhds.symm) ▸ E.symm.continuous.tendsto (f z)
  filter_upwards [q.eventually near] with y h
  exact h.trans (E.apply_symm_apply _)

end
end Tame.Brown
end

/-! ## Intrexagon.BrownPolar -/
section

/-! # The suspension of the unit sphere is compactified affine space -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev UnitShell (V : Type) [NormedAddCommGroup V] := ↥(sphere (0:V) 1)

omit [NormedSpace ℝ V] in
theorem unit (x : UnitShell V) : ‖x.val‖ = 1 := by simp

def gap (s : ℝ) := min (1/2) (2*(1-s))

theorem gap_pos {s : ℝ} (l : s < 1) : 0 < gap s :=
  lt_min (half_pos zero_lt_one) (mul_pos zero_lt_two (sub_pos.mpr l))

theorem gap_cont : Continuous gap :=
  continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))

def radius (s : ℝ) := s / gap s

theorem radius_linear {s : ℝ} (h : 1/2 ≤ 2*(1-s)) : radius s = 2*s := by
  rw [radius,gap,min_eq_left h, div_div_eq_mul_div,div_one,mul_comm]

def polar (p : UnitShell V × I) : OnePoint V :=
  if p.2.val = 1 then ∞ else ↑(radius p.2.val • p.1.val)

theorem polar_val {p : UnitShell V × I} (l : p.2.val < 1) :
    polar p = ↑(radius p.2.val • p.1.val) := ite_eq_right l.ne

theorem radius_norm (x : UnitShell V) {s : ℝ} (u : 0 ≤ s) (l : s < 1) :
    ‖radius s • x.val‖ = radius s := by
  rw [norm_smul,unit,mul_one,radius,Real.norm_of_nonneg (div_nonneg u (gap_pos l).le)]

theorem polar_right [FiniteDimensional ℝ V] {p : UnitShell V × I} (u : 0 < p.2.val) :
    polar p = swap 0 (↑((gap p.2.val/p.2.val) • p.1.val) : OnePoint V) := by
  rcases p.2.property.2.eq_or_lt with l|l
  · rw [polar,ite_eq_left l,l,show gap 1 = 0 by simp [gap],zero_div,zero_smul,swap_self]
  have k := gap_pos l
  let q := gap p.2.val/p.2.val
  have pq : 0 < q := div_pos k u
  have n : dist (q • p.1.val) 0 = q := by
    rw [dist_zero_right,norm_smul,unit,mul_one,Real.norm_of_nonneg pq.le]
  have z : q • p.1.val ≠ (0:V) := dist_pos.mp (n.symm ▸ pq)
  rw [polar_val l,swap_of_ne z,invAt,n,sub_zero,add_zero,smul_smul]
  have v : q⁻¹ ^ 2 * q = radius p.2.val := by
    rw [sq,mul_assoc,inv_mul_cancel₀ pq.ne',mul_one]
    exact inv_div _ _
  rw [v]

theorem polar_cont [FiniteDimensional ℝ V] : Continuous (polar (V := V)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have x : Continuous (fun p : UnitShell V × I => p.1.val) := continuous_fst.subtype_val
  have s : Continuous (fun p : UnitShell V × I => p.2.val) := continuous_snd.subtype_val
  rcases p.2.property.2.eq_or_lt with l|l
  · have u : 0 < p.2.val := l.symm ▸ zero_lt_one
    have c : ContinuousAt (fun y : UnitShell V × I => gap y.2.val/y.2.val) p :=
      (gap_cont.comp s).continuousAt.div s.continuousAt u.ne'
    apply (((involution (0:V)).continuous.comp OnePoint.continuous_coe).continuousAt.comp
      (c.smul x.continuousAt)).congr
    exact ((s.tendsto p).eventually (lt_mem_nhds u)).mono fun y h => (polar_right h).symm
  have c : ContinuousAt (fun z : UnitShell V × I => radius z.2.val) p :=
    s.continuousAt.div (gap_cont.comp s).continuousAt (gap_pos l).ne'
  apply (OnePoint.continuous_coe.continuousAt.comp (c.smul x.continuousAt)).congr
  exact ((s.tendsto p).eventually (gt_mem_nhds l)).mono fun y h => (polar_val h).symm

theorem polar_inj : InjOn (polar (V := V)) (middle (UnitShell V)) := by
  intro x u y v e
  rw [polar_val u.2,polar_val v.2,OnePoint.coe_eq_coe] at e
  have a := congrArg norm e
  rw [radius_norm _ u.1.le u.2,radius_norm _ v.1.le v.2] at a
  have sm : StrictMonoOn radius (Ioo (0:ℝ) 1) := fun _ i _ j k =>
    div_lt_div₀ k (min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left k.le _) zero_le_two)) j.1.le (gap_pos j.2)
  have s : x.2.val = y.2.val := sm.injOn u v a
  rw [s] at e
  have m : 0 < radius y.2.val := div_pos v.1 (gap_pos v.2)
  have i := congrArg (fun z => (radius y.2.val)⁻¹ • z) e
  exact Prod.ext (Subtype.ext (by simpa only [inv_smul_smul₀ m.ne'] using i)) (Subtype.ext s)

theorem polar_suspension [FiniteDimensional ℝ V] [Nonempty (UnitShell V)] :
    Suspension (polar (V := V)) ↑(0:V) ∞ := by
  have z (x : UnitShell V) : polar (x,0) = ↑(0:V) := by
    rw [polar_val (show ((x,(0:I)).2.val) < 1 from zero_lt_one)]
    simp [radius]
  have w (x : UnitShell V) : polar (x,1) = ∞ := ite_eq_left rfl
  refine ⟨polar_cont,?_,polar_inj,z,w⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty (UnitShell V))
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨(a,1),w a⟩
  | coe y =>
    rcases eq_or_ne y 0 with e|e
    · subst y; exact ⟨(a,0),z a⟩
    have p := norm_pos_iff.mpr e
    have c : Continuous (fun s => s - ‖y‖ * gap s) :=
      continuous_id.sub (continuous_const.mul gap_cont)
    obtain ⟨s,⟨a,b⟩,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn
      (show (0:ℝ) ∈ Icc (0 - ‖y‖ * gap 0) (1 - ‖y‖ * gap 1) from
        ⟨sub_le_self _ (mul_nonneg p.le (gap_pos zero_lt_one).le),by simp [gap]⟩)
    have h := sub_eq_zero.mp e
    have l := b.lt_of_ne (by intro w; rw [w] at h; simp [gap] at h)
    let r : I := ⟨s,a,b⟩
    have t : radius r.val = ‖y‖ := (div_eq_iff (gap_pos l).ne').mpr h
    have m : ‖y‖⁻¹ • y ∈ sphere (0:V) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
    refine ⟨(⟨_,m⟩,r),?_⟩
    rw [polar_val (p := (⟨_,m⟩,r)) l]
    change (↑(radius r.val • ‖y‖⁻¹ • y) : OnePoint V) = ↑y
    rw [t,smul_inv_smul₀ p.ne']

end
end Tame.Brown
end

/-! ## Intrexagon.BrownSphere -/
section

/-! # Sphere straightening with a prescribed boundary map
The collar is an actual embedding of a closed product, open on its middle.
We need one regular patch, on which the comparison with the radial
coordinates is the restriction of a global ambient homeomorphism. -/
namespace Tame.Brown
open Set Metric Topology Filter Function
open scoped OnePoint
noncomputable section
open WeakSakuma WeakSakuma.Puncture

def mid : I := ⟨1/2,by constructor <;> norm_num⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {g : UnitShell V × I → X}

def Patch (g : UnitShell V × I → X) : Prop :=
  ∃ z ∈ middle (UnitShell V), ∃ E : X ≃ₜ OnePoint V, ∀ᶠ t in 𝓝 z, E (g t) = polar t

theorem polar_mid (x : UnitShell V) : polar (x,mid) = ↑x.val := by
  rw [polar_val (p := (x,mid)) (by norm_num [mid])]
  change (↑(radius (1/2) • x.val) : OnePoint V) = ↑x.val
  rw [show radius (1/2) = 1 by norm_num [radius,gap],one_smul]

theorem Collar.sphere (k : Collar g) (p : Patch g) (h : Heights X)
    (dim : 1 < Module.finrank ℝ V) :
    ∃ H : X ≃ₜ OnePoint V, ∀ x : UnitShell V, H (g (x,mid)) = ↑x.val := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_locallyCompactSpace ℝ
  have rank : 1 < Module.rank ℝ V := by rw [← Module.finrank_eq_rank]; exact_mod_cast dim
  have : ConnectedSpace (UnitShell V) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere rank (0:V) zero_le_one)
  obtain ⟨F,d,e⟩ := k.quotient h polar_suspension
  obtain ⟨z,u,E,m⟩ := p
  have n : radius z.2.val • z.1.val ≠ (0:V) := norm_pos_iff.mp (by
    rw [radius_norm _ u.1.le u.2]; exact div_pos u.1 (gap_pos u.2))
  have t := k.patch e u E m
  rw [polar_val u.2] at t
  obtain ⟨H,l⟩ := d.matching dim E n t
  exact ⟨H,fun x => l _ _ (unit x) ((e _).trans (polar_mid x))⟩

end
end Tame.Brown
end

/-! ## Intrexagon.SideChoice -/
section

/-! # Coherent choices of sides
A local signed function is specified up to inversion of its sign.
No one of the admissible functions vanishes identically as a germ. -/
namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [TopologicalSpace X] {G : (X → ℝ) → X → Prop}
    {f g : X → ℝ} {U V : Set X} {x : X}

structure Choices (G : (X → ℝ) → X → Prop) : Prop where
  around : ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, G f y
  change : ∀ {x f g}, G f x → f =ᶠ[𝓝 x] g → G g x
  flip : ∀ {x f}, G f x → G (-f) x
  unique : ∀ {x f g}, G f x → G g x → f =ᶠ[𝓝 x] g ∨ f =ᶠ[𝓝 x] -g
  distinct : ∀ {x f}, G f x → ¬ f =ᶠ[𝓝 x] -f

def Valid (G : (X → ℝ) → X → Prop) (f : X → ℝ) (U : Set X) := ∀ x ∈ U, G f x

namespace Choices
variable (s : Choices G)
include s

theorem through (c : IsPreconnected U) (p : Valid G f U) (q : Valid G g U)
    (m : x ∈ U) (eq : f =ᶠ[𝓝 x] g) : EqOn f g U := by
  have a (u v : X → ℝ) : IsOpen {y | u =ᶠ[𝓝 y] v} :=
    isOpen_iff_mem_nhds.mpr fun _ t => Filter.Eventually.eventually_nhds t
  let A := {y | f =ᶠ[𝓝 y] g}
  let B := {y | f =ᶠ[𝓝 y] -g}
  have b : IsOpen B := a _ _
  have d : U ⊆ A ∪ B := fun y t => s.unique (p y t) (q y t)
  have no {y} (t : y ∈ U) (h : y ∈ A) (w : y ∈ B) : False :=
    s.distinct (q y t) (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm h) w)
  intro y t
  by_cases j : y ∈ A
  · exact Filter.EventuallyEq.eq_of_nhds j
  have k : y ∈ B := (d t).resolve_left j
  obtain ⟨z,u,v,w⟩ := c A B (a _ _) b d ⟨x,m,eq⟩ ⟨y,t,k⟩
  exact (no u v w).elim

theorem align (c : IsPreconnected (U ∩ V)) (p : Valid G f U) (q : Valid G g V)
    (m : x ∈ U ∩ V) : ∃ b, Valid G b V ∧ EqOn f b (U ∩ V) := by
  have i : Valid G f (U ∩ V) := fun y t => p y t.1
  rcases s.unique (p x m.1) (q x m.2) with e|e
  · exact ⟨g,q,s.through c i (fun y t => q y t.2) m e⟩
  exact ⟨-g,fun y t => s.flip (q y t),s.through c i (fun y t => s.flip (q y t.2)) m e⟩

theorem join (o : IsOpen U) (w : IsOpen V) (c : IsPreconnected (U ∩ V))
    (p : Valid G f U) (q : Valid G g V) (m : x ∈ U ∩ V) :
    ∃ b, Valid G b (U ∪ V) ∧ EqOn b f U := by
  classical
  obtain ⟨j,d,e⟩ := s.align c p q m
  let b (y : X) := if y ∈ U then f y else j y
  have l : EqOn b f U := fun _ t => ite_eq_left t
  have r : EqOn b j V := by
    intro y t
    by_cases a : y ∈ U
    · exact (l a).trans (e ⟨a,t⟩)
    exact ite_eq_right a
  refine ⟨b,?_,l⟩
  rintro y (t|t)
  · exact s.change (p _ t) ((eventually_mem_set.mpr (o.mem_nhds t)).mono fun _ a => (l a).symm)
  exact s.change (d _ t) ((eventually_mem_set.mpr (w.mem_nhds t)).mono fun _ a => (r a).symm)

end Choices
end
end Tame.Sides
end

/-! ## Intrexagon.SideContinue -/
section

/-! # Continuing a choice along closed segments
Normalized choices on open convex sets containing the origin agree
on overlaps. Extend along a segment and take a small convex neighborhood
each time two choices have been glued. -/
namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : (X → ℝ) → X → Prop} {f g : X → ℝ} {U V : Set X} {x : X}

def Reaches (G : (X → ℝ) → X → Prop) (f : X → ℝ) (x : X) : Prop :=
  ∃ U, IsOpen U ∧ Convex ℝ U ∧ (0:X) ∈ U ∧ x ∈ U ∧
    ∃ g, Valid G g U ∧ g =ᶠ[𝓝 0] f

namespace Choices
variable (s : Choices G)
include s

theorem patch (x : X) :
    ∃ U, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧ ∃ f, Valid G f U := by
  obtain ⟨f,t⟩ := s.around x
  obtain ⟨r,p,e⟩ := Metric.eventually_nhds_iff.mp t
  exact ⟨_,isOpen_ball,convex_ball x r,mem_ball_self p,f,fun _ m => e (mem_ball.mp m)⟩

theorem advance (o : IsOpen V) (w : Convex ℝ V) (q : Valid G g V)
    {a b : ℝ} (u : 0 ≤ a) (v : 0 ≤ b) (i : a • x ∈ V) (j : b • x ∈ V)
    (r : Reaches G f (a • x)) : Reaches G f (b • x) := by
  obtain ⟨U,k,c,m,n,h,t,e⟩ := r
  obtain ⟨l,d,y⟩ := s.join k o (c.inter w).isPreconnected t q ⟨n,i⟩
  let L := LinearMap.toSpanSingleton ℝ X x
  have cont : Continuous L := continuous_id.smul continuous_const
  have z : L 0 = 0 := map_zero _
  have covers : L '' Icc 0 b ⊆ U ∪ V := by
    rintro _ ⟨a',⟨p,h⟩,rfl⟩
    rcases le_total a' a with left|right
    · have cv := c.linear_preimage L
      apply Or.inl
      exact cv.ordConnected.out (show (0:ℝ) ∈ L ⁻¹' U by rwa [mem_preimage,z])
        (show a ∈ L ⁻¹' U from n) ⟨p,left⟩
    exact Or.inr ((w.linear_preimage L).ordConnected.out (show a ∈ L ⁻¹' V from i)
      (show b ∈ L ⁻¹' V from j) ⟨right,h⟩)
  obtain ⟨δ,hδ,sub⟩ := (isCompact_Icc.image cont).exists_thickening_subset_open (k.union o) covers
  have ins := self_subset_thickening hδ (L '' Icc 0 b)
  refine ⟨_,isOpen_thickening,(convex_Icc _ _).linear_image L |>.thickening _,
    ins ⟨0,left_mem_Icc.mpr v,z⟩,ins ⟨b,right_mem_Icc.mpr v,rfl⟩,l,fun _ m => d _ (sub m),?_⟩
  exact EventuallyEq.trans ((eventually_mem_set.mpr (k.mem_nhds m)).mono fun _ r => y r) e

theorem reach (st : Reaches G f 0) (x : X) : Reaches G f x := by
  let P (a b : ℝ) := Reaches G f (a • x) ↔ Reaches G f (b • x)
  have h (a) (t : a ∈ Icc (0:ℝ) 1) : ∀ᶠ b in 𝓝[Icc (0:ℝ) 1] a, P a b := by
    obtain ⟨V,o,w,i,g,q⟩ := s.patch (a • x)
    have c : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((c.tendsto a) (o.mem_nhds i)),self_mem_nhdsWithin]
      with b m u
    exact ⟨s.advance o w q t.1 u.1 i m,s.advance o w q u.1 t.1 m i⟩
  have r : P 0 1 := isPreconnected_Icc.induction₂ P h
    (fun _ _ _ _ _ _ e d => Iff.trans e d) (fun _ _ _ _ e => Iff.symm e)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [P,zero_smul,one_smul,st,true_iff] using r

theorem global_sign : ∃ f, ∀ x, G f x := by
  obtain ⟨U,c,y,m,f,q⟩ := s.patch 0
  have st : Reaches G f 0 := ⟨U,c,y,m,m,f,q,.rfl⟩
  choose D o v a b g t w using s.reach st
  let h (x) := g x x
  refine ⟨h,fun x => s.change (t x x (b x)) ?_⟩
  filter_upwards [o x |>.mem_nhds (b x)] with z n
  have k := s.through ((v x).inter (v z)).isPreconnected
    (f := g x) (g := g z) (fun _ u => t x _ u.1) (fun _ u => t z _ u.2)
    ⟨a x,a z⟩ ((w x).trans (w z).symm)
  exact k ⟨n,b z⟩

end Choices
end
end Tame.Sides
end

/-! ## Intrexagon.SideSigns -/
section

/-! # A sign changing across a locally separating set
Local product charts will provide the existence of these signs and
at most two pieces in the complement of small neighborhoods. -/
namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [TopologicalSpace X] {G : (X → ℝ) → X → Prop}
    {f g : X → ℝ} {U V : Set X} {x : X}
variable {S L R D : Set X}

def Signed (S : Set X) (f : X → ℝ) (x : X) : Prop :=
  (x ∈ S → f x = 0 ∧ (∃ᶠ y in 𝓝 x, f y = 1) ∧ (∃ᶠ y in 𝓝 x, f y = -1)) ∧
    (x ∉ S → (f x = 1 ∨ f x = -1) ∧ ∀ᶠ y in 𝓝 x, f y = f x)

def Nearby (S : Set X) (f : X → ℝ) (x : X) : Prop := ∀ᶠ y in 𝓝 x, Signed S f y

def Two (S : Set X) (x : X) : Prop := ∀ D ∈ 𝓝 x,
  ∃ L ⊆ D \ S, ∃ R ⊆ D \ S, IsPreconnected L ∧ IsPreconnected R ∧
    ∀ᶠ y in 𝓝 x, y ∉ S → y ∈ L ∪ R

theorem Signed.neg (e : Signed S f x) : Signed S (-f) x := by
  constructor
  · intro t
    obtain ⟨z,u,v⟩ := e.1 t
    exact ⟨by simp [z],v.mono fun y h => by simp [h],u.mono fun y h => by simp [h]⟩
  intro t
  obtain ⟨a,b⟩ := e.2 t
  exact ⟨a.symm.imp (fun h => by simp [h]) (fun h => by simp [h]),
    b.mono fun y h => congrArg Neg.neg h⟩

theorem Signed.congr (e : Signed S f x) (m : f =ᶠ[𝓝 x] g) : Signed S g x := by
  constructor
  · intro t
    obtain ⟨z,u,v⟩ := e.1 t
    exact ⟨m.eq_of_nhds.symm.trans z,
      (u.and_eventually m).mono fun _ l => l.2.symm.trans l.1,
      (v.and_eventually m).mono fun _ l => l.2.symm.trans l.1⟩
  intro t
  obtain ⟨a,b⟩ := e.2 t
  rw [← m.eq_of_nhds]
  exact ⟨a,(b.and m).mono fun _ l => l.2.symm.trans l.1⟩

theorem Signed.out (e : Signed S f x) (n : x ∉ S) : f x ≠ 0 := by
  rcases (e.2 n).1 with l|l <;> rw [l] <;> norm_num

theorem Signed.constant (c : IsPreconnected L) (q : L ⊆ D \ S)
    (j : ∀ z ∈ D, Signed S f z) {y} (a : x ∈ L) (b : y ∈ L) : f x = f y := by
  have t (z) (m : z ∈ L) : ∀ᶠ w in 𝓝[L] z, f z = f w :=
    ((((j z (q m).1).2 (q m).2).2).mono fun _ e => e.symm).filter_mono nhdsWithin_le_nhds
  exact c.induction₂ (fun z w => f z = f w) t
    (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ e => e.symm) a b

theorem Nearby.change (h : Nearby S f x) (e : f =ᶠ[𝓝 x] g) : Nearby S g x :=
  (Filter.Eventually.and h e.eventually_nhds).mono fun _ w => w.1.congr w.2

theorem Nearby.distinct (h : Nearby S f x) : ¬ f =ᶠ[𝓝 x] -f := by
  intro e
  have k := Filter.Eventually.self_of_nhds h
  by_cases j : x ∈ S
  · obtain ⟨y,t,u⟩ := (((k.1 j).2.1).and_eventually e).exists
    norm_num [t] at u
  have a := k.out j
  have b : f x = -f x := e.eq_of_nhds
  exact a (by linarith)

omit [TopologicalSpace X] in
theorem two_values {f : X → ℝ} {L R : Set X}
    (p : ∀ x ∈ L, ∀ y ∈ L, f x = f y) (q : ∀ x ∈ R, ∀ y ∈ R, f x = f y)
    (j : ∃ x ∈ L ∪ R, f x = 1) (k : ∃ x ∈ L ∪ R, f x = -1) :
    (EqOn f (fun _ => 1) L ∧ EqOn f (fun _ => -1) R) ∨
    (EqOn f (fun _ => -1) L ∧ EqOn f (fun _ => 1) R) := by
  obtain ⟨x,i,a⟩ := j
  obtain ⟨y,l,b⟩ := k
  rcases i with i|i <;> rcases l with l|l
  · linarith [p x i y l]
  · exact Or.inl ⟨fun _ m => (p _ m _ i).trans a,fun _ m => (q _ m _ l).trans b⟩
  · exact Or.inr ⟨fun _ m => (p _ m _ l).trans b,fun _ m => (q _ m _ i).trans a⟩
  linarith [q x i y l]

end
end Tame.Sides
end

/-! ## Intrexagon.SideUnique -/
section

/-! # Uniqueness of the local sign up to reversal -/
namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [TopologicalSpace X] {G : (X → ℝ) → X → Prop}
    {f g : X → ℝ} {U V : Set X} {x : X}
variable {S L R D : Set X}

theorem Nearby.values (m : x ∈ S) (h : Nearby S f x) (n : D ∈ 𝓝 x)
    (e : ∀ y ∈ D, Signed S f y)
    (l : L ⊆ D \ S) (r : R ⊆ D \ S) (p : IsPreconnected L) (q : IsPreconnected R)
    (j : ∀ᶠ y in 𝓝 x, y ∉ S → y ∈ L ∪ R) :
    (EqOn f (fun _ => 1) L ∧ EqOn f (fun _ => -1) R) ∨
    (EqOn f (fun _ => -1) L ∧ EqOn f (fun _ => 1) R) := by
  obtain ⟨_,u,v⟩ := (Filter.Eventually.self_of_nhds h).1 m
  have k (a : ℝ) (ne : a ≠ 0) (t : ∃ᶠ y in 𝓝 x, f y = a) :
      ∃ y ∈ L ∪ R, f y = a := by
    obtain ⟨y,b,c,d⟩ := (t.and_eventually (j.and (eventually_mem_set.mpr n))).exists
    exact ⟨y,c (fun s => ne (b.symm.trans ((e y d).1 s).1)),b⟩
  exact two_values (fun _ a _ b => Signed.constant p l e a b)
    (fun _ a _ b => Signed.constant q r e a b) (k _ one_ne_zero u) (k _ (by norm_num) v)

theorem Nearby.unique (t : x ∈ S → Two S x) (p : Nearby S f x) (q : Nearby S g x) :
    f =ᶠ[𝓝 x] g ∨ f =ᶠ[𝓝 x] -g := by
  by_cases n : x ∈ S
  · let D := {z | Signed S f z ∧ Signed S g z}
    have a : D ∈ 𝓝 x := Filter.Eventually.and p q
    obtain ⟨L,l,R,r,c,d,e⟩ := t n D a
    have h := p.values n a (fun _ u => u.1) l r c d e
    have k := q.values n a (fun _ u => u.2) l r c d e
    have z : ∀ᶠ y in 𝓝 x, (f y = 0 ∧ g y = 0) ∨ y ∈ L ∨ y ∈ R := by
      filter_upwards [a,e] with y i j
      by_cases m : y ∈ S
      · exact Or.inl ⟨(i.1.1 m).1,(i.2.1 m).1⟩
      exact Or.inr (j m)
    rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rcases k with ⟨w,b⟩|⟨w,b⟩
    · exact Or.inl (z.mono fun _ s => s.elim (fun i => i.1.trans i.2.symm)
        (fun i => i.elim (fun m => (u m).trans (w m).symm) (fun m => (v m).trans (b m).symm)))
    · right
      filter_upwards [z] with y h
      rcases h with ⟨i,j⟩|i|i
      · simp [i,j]
      · simp [u i,w i]
      · simp [v i,b i]
    · right
      filter_upwards [z] with y h
      rcases h with ⟨i,j⟩|i|i
      · simp [i,j]
      · simp [u i,w i]
      · simp [v i,b i]
    exact Or.inl (z.mono fun _ s => s.elim (fun i => i.1.trans i.2.symm)
      (fun i => i.elim (fun m => (u m).trans (w m).symm) (fun m => (v m).trans (b m).symm)))
  obtain ⟨a,b⟩ := (Filter.Eventually.self_of_nhds p).2 n
  obtain ⟨c,d⟩ := (Filter.Eventually.self_of_nhds q).2 n
  rcases (show f x = g x ∨ f x = -g x by rcases a with a|a <;> rcases c with c|c <;> simp [a,c])
    with h|h
  · exact Or.inl ((b.and d).mono fun _ u => (u.1.trans h).trans u.2.symm)
  exact Or.inr ((b.and d).mono fun _ u => (u.1.trans h).trans (congrArg Neg.neg u.2.symm))

structure Separating (S : Set X) : Prop where
  closed : IsClosed S
  patches : ∀ x ∈ S, ∃ f, Nearby S f x
  two : ∀ x ∈ S, Two S x

theorem Separating.choices (s : Separating S) : Choices (Nearby S) := by
  refine ⟨?_,fun h e => h.change e,fun h => Filter.Eventually.mono h fun _ v => v.neg,
    fun {x _ _} p q => Nearby.unique (s.two x) p q,fun h => h.distinct⟩
  intro x
  by_cases n : x ∈ S
  · obtain ⟨f,h⟩ := s.patches x n
    exact ⟨f,Filter.Eventually.eventually_nhds h⟩
  refine ⟨fun _ => 1,Filter.Eventually.eventually_nhds ?_⟩
  filter_upwards [s.closed.isOpen_compl.mem_nhds n] with y m
  exact ⟨fun h => (m h).elim,fun _ => ⟨Or.inl rfl,Eventually.of_forall fun _ => rfl⟩⟩

theorem Separating.global {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (s : Separating S) : ∃ f, ∀ x, Signed S f x := by
  obtain ⟨f,h⟩ := s.choices.global_sign
  exact ⟨f,fun x => Filter.Eventually.self_of_nhds (h x)⟩

end
end Tame.Sides
end

/-! ## Intrexagon.SidePlane -/
section

/-! # A flat local coordinate gives the two signs -/
namespace Tame.Sides
open Set Function Filter Topology Metric
noncomputable section
variable {X : Type*} [TopologicalSpace X] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set X}
    {x : X} {E : X ≃ₜ (ℝ × P)} {f : X → ℝ}

def dir (t : ℝ) := if 0 < t then (1:ℝ) else if t < 0 then -1 else 0

theorem dir_pos {t : ℝ} (h : 0 < t) : dir t = 1 := ite_eq_left h

theorem dir_neg {t : ℝ} (h : t < 0) : dir t = -1 := by simp [dir,h.not_gt,h]

theorem dir_zero : dir 0 = 0 := by simp [dir]

theorem dir_flip (t : ℝ) : dir (-t) = -dir t := by
  rcases lt_trichotomy t 0 with h|e|h
  · rw [dir_neg h,dir_pos (neg_pos.mpr h),neg_neg]
  · subst t; simp [dir_zero]
  rw [dir_pos h,dir_neg (neg_neg_of_pos h)]

theorem dir_nonneg {u : ℝ} : 0 ≤ dir u ↔ 0 ≤ u := by
  rcases lt_trichotomy u 0 with h|h|h
  · rw [dir_neg h]
    exact iff_of_false (neg_neg_of_pos zero_lt_one).not_ge h.not_ge
  · rw [h,dir_zero]
  rw [dir_pos h]
  exact iff_of_true zero_le_one h.le

theorem dir_nonpos {u : ℝ} : dir u ≤ 0 ↔ u ≤ 0 := by
  rw [← neg_nonneg,← dir_flip,dir_nonneg,neg_nonneg]

theorem dir_ne {t : ℝ} : dir t ≠ 0 ↔ t ≠ 0 := by
  rw [Ne,Ne,le_antisymm_iff,dir_nonneg,dir_nonpos,le_antisymm_iff]

def LocalPlane (S : Set X) (E : X ≃ₜ (ℝ × P)) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ S ↔ (E y).1 = 0

omit [NormedSpace ℝ P] in
theorem plane_sign (h : x ∈ S ↔ (E x).1 = 0) :
    Signed S (fun y => dir (E y).1) x := by
  constructor
  · intro m
    have a := h.mp m
    let L (t : ℝ) := E.symm (t,(E x).2)
    have c : Continuous L := E.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have e : L 0 = x := by
      unfold L
      rw [← a,Prod.mk.eta,E.symm_apply_apply]
    have t : Tendsto L (𝓝 0) (𝓝 x) := by simpa only [e] using c.tendsto 0
    refine ⟨by simp only [a,dir_zero],?_,?_⟩
    · intro n
      obtain ⟨y,p,q⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (t.eventually n)).exists
      exact q (by simp only [show E (L y) = (y,(E x).2) from E.apply_symm_apply _]; exact dir_pos p)
    intro n
    obtain ⟨y,p,q⟩ := ((frequently_lt_nhds (0:ℝ)).and_eventually (t.eventually n)).exists
    exact q (by simp only [show E (L y) = (y,(E x).2) from E.apply_symm_apply _]; exact dir_neg p)
  intro n
  rcases lt_or_gt_of_ne (mt h.mpr n) with l|l
  · refine ⟨Or.inr (dir_neg l),?_⟩
    filter_upwards [(E.continuous.fst.tendsto x).eventually (gt_mem_nhds l)] with y k
    exact (dir_neg k).trans (dir_neg l).symm
  refine ⟨Or.inl (dir_pos l),?_⟩
  filter_upwards [(E.continuous.fst.tendsto x).eventually (lt_mem_nhds l)] with y k
  exact (dir_pos k).trans (dir_pos l).symm

omit [NormedSpace ℝ P] in
theorem LocalPlane.nearby (h : LocalPlane S E x) : Nearby S (fun y => dir (E y).1) x :=
  Filter.Eventually.mono h fun _ a => plane_sign a

theorem LocalPlane.two (h : LocalPlane S E x) : Two S x := by
  intro D m
  have i : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by
    simpa using E.symm.continuous.tendsto (E x)
  obtain ⟨r,p,e⟩ := Metric.mem_nhds_iff.mp (i (inter_mem m h))
  let A := ball (E x) r
  let L := A ∩ {y | y.1 < 0}
  let R := A ∩ {y | 0 < y.1}
  have c : Convex ℝ A := convex_ball _ _
  have a : IsLinearMap ℝ (@Prod.fst ℝ P) := (LinearMap.fst ℝ ℝ P).isLinear
  have l : Convex ℝ L := c.inter (convex_halfSpace_lt a _)
  have b : Convex ℝ R := c.inter (convex_halfSpace_gt a _)
  have sub {V : Set (ℝ × P)} (k : ∀ y ∈ V, y ∈ A ∧ y.1 ≠ 0) : E.symm '' V ⊆ D \ S := by
    rintro _ ⟨z,q,rfl⟩
    obtain ⟨u,v⟩ := e (k _ q).1
    refine ⟨u,fun n => (k _ q).2 ?_⟩
    simpa only [Homeomorph.apply_symm_apply] using v.mp n
  refine ⟨_,sub (V := L) (fun _ y => ⟨y.1,ne_of_lt y.2⟩),_,
    sub (V := R) (fun _ y => ⟨y.1,ne_of_gt y.2⟩),
    l.isPreconnected.image E.symm E.symm.continuous.continuousOn,
    b.isPreconnected.image E.symm E.symm.continuous.continuousOn,?_⟩
  filter_upwards [(E.continuous.tendsto x) (ball_mem_nhds _ p),h] with y t d n
  rcases lt_or_gt_of_ne (mt d.mpr n) with j|j
  · exact .inl ⟨E y,⟨t,j⟩,E.symm_apply_apply _⟩
  exact .inr ⟨E y,⟨t,j⟩,E.symm_apply_apply _⟩

def Flat (S : Set X) (P : Type*) [NormedAddCommGroup P] :=
  ∀ x ∈ S, ∃ E : X ≃ₜ (ℝ × P), LocalPlane S E x

theorem Flat.separating (k : Flat S P) (c : IsClosed S) : Separating S := by
  refine ⟨c,?_,?_⟩
  · intro x m
    obtain ⟨E,h⟩ := k x m
    exact ⟨_,h.nearby⟩
  intro x m
  obtain ⟨E,h⟩ := k x m
  exact h.two

end
end Tame.Sides
end

/-! ## Intrexagon.Coat -/
section

/-! # One side of a variable width collar
A layer only uses the sign function, its zero set and the change of coordinates.
Its outer face is the image of the zero set under an ambient homeomorphism. -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}

def skin (f : X → ℝ) := {x | f x = 0}
def band (f d : X → ℝ) := {z : X × ℝ | f z.1 = 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ d z.1}

structure Layer (f : X → ℝ) where
  d : X → ℝ
  J : X × ℝ → X
  E : X ≃ₜ X
  cd : Continuous d
  pos : ∀ x, 0 ≤ d x
  c : ContinuousOn J (band f d)
  inj : InjOn J (band f d)
  start : ∀ x, f x = 0 → J (x,0) = x
  finish : ∀ x, f x = 0 → J (x,d x) = E x
  keeps : ∀ x, 0 ≤ f x → 0 ≤ f (E x)
  keeps_open : ∀ x, 0 < f x → 0 < f (E x)
  covers : ∀ x, x ∈ J '' band f d ↔ 0 ≤ f x ∧ f (E.symm x) ≤ 0

variable (A B : Layer f)

theorem band_closed (s : IsClosed (skin f)) (c : Continuous d) : IsClosed (band f d) :=
  (s.preimage continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd (c.comp continuous_fst)))

theorem base (m : f x = 0) : (x,(0:ℝ)) ∈ band f A.d := ⟨m,le_rfl,A.pos x⟩
theorem end_mem (m : f x = 0) : (x,A.d x) ∈ band f A.d := ⟨m,A.pos x,le_rfl⟩

theorem back (t : z ∈ band f A.d) : f (A.E.symm (A.J z)) ≤ 0 :=
  ((A.covers _).mp (mem_image_of_mem _ t)).2
theorem front (t : z ∈ band f A.d) : 0 ≤ f (A.J z) :=
  ((A.covers _).mp (mem_image_of_mem _ t)).1

theorem base_iff (t : z ∈ band f A.d) : f (A.J z) = 0 ↔ z.2 = 0 := by
  constructor
  · intro h
    exact congrArg Prod.snd (A.inj t (base A h) (A.start _ h).symm)
  intro h
  rw [show z = (z.1,(0:ℝ)) from Prod.ext rfl h,A.start _ t.1]
  exact t.1

theorem end_iff (t : z ∈ band f A.d) :
    f (A.E.symm (A.J z)) = 0 ↔ z.2 = A.d z.1 := by
  constructor
  · intro h
    have e := A.inj t (end_mem A h) ((A.finish _ h).trans (A.E.apply_symm_apply _)).symm
    exact (congrArg Prod.snd e).trans ((congrArg A.d (congrArg Prod.fst e)).symm)
  intro h
  rw [show z = (z.1,A.d z.1) from Prod.ext rfl h,A.finish _ t.1,A.E.symm_apply_apply]
  exact t.1

theorem overlap {w : X × ℝ} (t : z ∈ band f A.d) (u : w ∈ band f B.d)
    (e : A.J z = A.E (B.J w)) : z = (w.1,A.d w.1) ∧ w.2 = 0 := by
  have k := back A t
  rw [e,A.E.symm_apply_apply] at k
  have o := (base_iff B u).mp (le_antisymm k (front B u))
  have q : A.J z = A.J (w.1,A.d w.1) := by
    conv_lhs => rw [e,show w = (w.1,(0:ℝ)) from Prod.ext rfl o,B.start _ u.1]
    rw [A.finish _ u.1]
  exact ⟨A.inj t (end_mem A u.1) q,o⟩

def empty (f : X → ℝ) : Layer f where
  d := fun _ => 0
  J := Prod.fst
  E := Homeomorph.refl _
  cd := continuous_const
  pos _ := le_rfl
  c := continuous_fst.continuousOn
  inj := fun _ i _ j e => Prod.ext e ((le_antisymm i.2.2 i.2.1).trans
    (le_antisymm j.2.1 j.2.2))
  start _ _ := rfl
  finish _ _ := rfl
  keeps _ h := h
  keeps_open _ h := h
  covers x := by
    constructor
    · rintro ⟨z,m,rfl⟩
      exact ⟨m.1.ge,m.1.le⟩
    rintro ⟨a,b⟩
    exact ⟨(x,0),⟨le_antisymm b a,le_rfl,le_rfl⟩,rfl⟩

end
end Tame.Coat
end

/-! ## Intrexagon.CoatJoin -/
section

/-! # Stacking two layers in their common boundary coordinates -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable (A B : Layer f)

def drop (d : X → ℝ) (z : X × ℝ) := (z.1,z.2-d z.1)
def lift (d : X → ℝ) (z : X × ℝ) := (z.1,z.2+d z.1)

def stack (A B : Layer f) (z : X × ℝ) : X :=
  if z.2 ≤ A.d z.1 then A.J z else A.E (B.J (drop A.d z))

theorem stack_left (t : z ∈ band f A.d) : stack A B z = A.J z := ite_eq_left t.2.2

theorem stack_right (t : z ∈ band f B.d) :
    stack A B (lift A.d z) = A.E (B.J z) := by
  unfold stack lift
  split
  next n =>
    have w : z.2 = 0 := le_antisymm (by linarith) t.2.1
    rw [w,zero_add,A.finish _ t.1]
    conv_rhs => rw [show z = (z.1,(0:ℝ)) from Prod.ext rfl w,B.start _ t.1]
  simp only [drop,add_sub_cancel_right,Prod.mk.eta]

omit [TopologicalSpace X] in
theorem undrop (d : X → ℝ) (z : X × ℝ) : lift d (drop d z) = z := by simp [lift,drop]
omit [TopologicalSpace X] in
theorem unlift (d : X → ℝ) (z : X × ℝ) : drop d (lift d z) = z := by simp [lift,drop]

theorem bands : band f (A.d + B.d) = band f A.d ∪ drop A.d ⁻¹' band f B.d := by
  ext z
  simp only [band,mem_ofPred_eq,Pi.add_apply,mem_union,mem_preimage,drop]
  have i := A.pos z.1
  have j := B.pos z.1
  grind

theorem split_mem (m : z ∈ band f (A.d+B.d)) :
    z ∈ band f A.d ∨ ∃ y ∈ band f B.d, z = lift A.d y := by
  rw [bands] at m
  exact m.imp_right fun n => ⟨_,n,(undrop A.d z).symm⟩

theorem stack_inj : InjOn (stack A B) (band f (A.d+B.d)) := by
  have cross {u v} (h : u ∈ band f A.d) (k : v ∈ band f B.d)
      (e : stack A B u = stack A B (lift A.d v)) : u = lift A.d v := by
    rw [stack_left A B h,stack_right A B k] at e
    obtain ⟨l,r⟩ := overlap A B h k e
    simp [l,lift,r]
  intro x s y t e
  rcases split_mem A B s with m|⟨u,m,rfl⟩ <;>
    rcases split_mem A B t with n|⟨v,n,rfl⟩
  · rw [stack_left A B m,stack_left A B n] at e
    exact A.inj m n e
  · exact cross m n e
  · exact (cross n m e.symm).symm
  rw [stack_right A B m,stack_right A B n] at e
  exact congrArg _ (B.inj m n (A.E.injective e))

theorem stack_cont (k : IsClosed (skin f)) :
    ContinuousOn (stack A B) (band f (A.d+B.d)) := by
  have c : Continuous (drop A.d) := continuous_fst.prodMk (continuous_snd.sub
    (A.cd.comp continuous_fst))
  rw [bands]
  apply ContinuousOn.union_of_isClosed _ _ (band_closed k A.cd)
    ((band_closed k B.cd).preimage c)
  · exact A.c.congr fun _ m => stack_left A B m
  apply (A.E.continuous.comp_continuousOn (B.c.comp c.continuousOn (mapsTo_preimage _ _))).congr
  intro z t
  simpa only [undrop,comp_apply] using stack_right A B (z := drop A.d z) t

theorem stack_image :
    stack A B '' band f (A.d+B.d) = A.J '' band f A.d ∪ A.E '' (B.J '' band f B.d) := by
  ext x
  constructor
  · rintro ⟨z,m,rfl⟩
    rcases split_mem A B m with n|⟨u,n,rfl⟩
    · exact .inl ⟨_,n,(stack_left A B n).symm⟩
    exact .inr ⟨_,mem_image_of_mem _ n,(stack_right A B n).symm⟩
  rw [bands]
  rintro (⟨z,m,rfl⟩|⟨_,⟨z,m,rfl⟩,rfl⟩)
  · exact ⟨z,Or.inl m,stack_left A B m⟩
  exact ⟨lift A.d z,Or.inr (by rwa [mem_preimage,unlift]),stack_right A B m⟩

def add (k : IsClosed (skin f)) : Layer f where
  d := A.d+B.d
  J := stack A B
  E := B.E.trans A.E
  cd := A.cd.add B.cd
  pos x := add_nonneg (A.pos x) (B.pos x)
  c := stack_cont A B k
  inj := stack_inj A B
  start x m := (stack_left A B (base A m)).trans (A.start x m)
  finish x m := by
    rw [Pi.add_apply,add_comm]
    exact (stack_right A B (end_mem B m)).trans (congrArg A.E (B.finish x m))
  keeps x h := A.keeps _ (B.keeps x h)
  keeps_open x h := A.keeps_open _ (B.keeps_open x h)
  covers x := by
    rw [stack_image,mem_union,A.covers,← Homeomorph.preimage_symm,mem_preimage,B.covers]
    change _ ↔ 0 ≤ f x ∧ f (B.E.symm (A.E.symm x)) ≤ 0
    have a (m : 0 ≤ f (A.E.symm x)) : 0 ≤ f x := by simpa using A.keeps _ m
    have b (m : f (A.E.symm x) ≤ 0) : f (B.E.symm (A.E.symm x)) ≤ 0 := by
      by_contra! n
      exact m.not_gt (by simpa using B.keeps_open _ n)
    exact ⟨fun m => m.elim (fun h => ⟨h.1,b h.2⟩) (fun h => ⟨a h.1,h.2⟩),fun m =>
      (le_total (f (A.E.symm x)) 0).imp (fun h => ⟨m.1,h⟩) (fun h => ⟨h,m.2⟩)⟩

end
end Tame.Coat
end

/-! ## Intrexagon.CoatPyramid -/
section

/-! # A local push across a flat chart -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {r : ℝ}
    {F : (ℝ × P) ≃ₜ (ℝ × P)} {E : X ≃ₜ (ℝ × P)} {u : ℝ × P}

theorem dir_le {u v : ℝ} (h : u ≤ v) : dir u ≤ dir v := by
  rcases lt_or_ge v 0 with m|m
  · rw [dir_neg m,dir_neg (h.trans_lt m)]
  rcases lt_or_ge 0 u with p|p
  · rw [dir_pos p,dir_pos (p.trans_le h)]
  exact (dir_nonpos.mpr p).trans (dir_nonneg.mpr m)

structure Push (a : P) (r : ℝ) (F : (ℝ × P) ≃ₜ (ℝ × P)) : Prop where
  second : ∀ u, (F u).2 = u.2
  mono : ∀ u v, u.2 = v.2 → u.1 < v.1 → (F u).1 < (F v).1
  up : ∀ u, u.1 ≤ (F u).1
  active : ∀ u, u.1 < (F u).1 ↔ u ∈ ball (0,a) r

def tent (a : P) (r : ℝ) (x : ℝ × P) := Flow.halfMargin r (dist x (0,a))

omit [NormedSpace ℝ P] in
theorem tent_cont (a : P) (r : ℝ) : Continuous (tent a r) := by unfold tent Flow.halfMargin; fun_prop

omit [NormedSpace ℝ P] in
theorem tent_rise (a : P) (r : ℝ) (x y : ℝ × P)
    (e : x.2 = y.2) (h : x.1 < y.1) :
    x.1 + tent a r x < y.1 + tent a r y := by
  exact Flow.add_step ((le_abs_self _).trans_lt (Flow.halfMargin_lip r e h (abs_dist_sub_le x y (0,a))))

theorem tent_push [ProperSpace P] (p : 0 < r) (a : P) :
    ∃ F, Push a r F ∧ ∀ z, F z = (z.1+tent a r z,z.2) := by
  have b (x : ℝ × P) : |tent a r x| ≤ r := by
    rw [abs_of_nonneg (show 0 ≤ tent a r x from le_max_left ..)]
    exact Flow.halfMargin_le p.le dist_nonneg
  obtain ⟨F,_,k⟩ := Flow.rising_product (tent_cont a r) b (tent_rise a r)
  refine ⟨F,⟨fun u => by rw [k],?_,?_,?_⟩,k⟩
  · intro x y e h
    rw [k,k]
    exact tent_rise a r x y e h
  · intro x
    rw [k]
    exact le_add_of_nonneg_right (le_max_left _ _)
  intro x
  rw [k,lt_add_iff_pos_right,tent,Flow.halfMargin_pos,mem_ball]

namespace Push
variable (p : Push a r F)
include p

omit [NormedSpace ℝ P] in
theorem fixed (n : u ∉ ball (0,a) r) : F u = u :=
  Prod.ext (le_antisymm (not_lt.mp (mt (p.active _).mp n)) (p.up _)) (p.second _)

omit [NormedSpace ℝ P] in
theorem stays : F u ∈ ball (0,a) r ↔ u ∈ ball (0,a) r := by
  constructor
  · exact fun e => by_contra fun t => t ((p.fixed t) ▸ e)
  intro t
  by_contra e
  exact e ((F.injective (p.fixed e)).symm ▸ t)

omit [NormedSpace ℝ P] in
theorem ordered {v : ℝ × P} (e : u.2 = v.2) (l : u.1 ≤ v.1) :
    (F u).1 ≤ (F v).1 := by
  rcases l.eq_or_lt with t|t
  · rw [Prod.ext t e]
  exact (p.mono _ _ e t).le

end Push
end
end Tame.Coat
end

/-! ## Intrexagon.CoatLocal -/
section

/-! # The image of one layer is exactly the region swept by the moving plane -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {r : ℝ}
    {F : (ℝ × P) ≃ₜ (ℝ × P)} {E : X ≃ₜ (ℝ × P)} {u : ℝ × P}
namespace Push
variable {q : ℝ × P → ℝ} (p : Push a r F)
  (w : ∀ y ∈ ball ((0:ℝ),a) r, q y = dir y.1)
  {y : ℝ × P} {t : ℝ}

def thick (F : (ℝ × P) ≃ₜ (ℝ × P)) (y : ℝ × P) := (F y).1 - y.1

def ray (z : (ℝ × P) × ℝ) : ℝ × P := (z.1.1+z.2,z.1.2)

include p w
omit [NormedSpace ℝ P] in
theorem increasing (y : ℝ × P) : q y ≤ q (F y) := by
  by_cases e : y ∈ ball (0,a) r
  · rw [w y e,w _ (p.stays.mpr e)]
    exact dir_le (p.up _)
  rw [p.fixed e]

omit [NormedSpace ℝ P] p in
theorem central (m : y ∈ ball (0,a) r) (zero : q y = 0) : y.1 = 0 := by
  by_contra h
  exact (dir_ne.mpr h) ((w y m).symm.trans zero)

omit [NormedSpace ℝ P] in
theorem along (zero : q y = 0) (u : 0 < t) (v : t ≤ thick F y) :
    y.1 = 0 ∧ 0 < q (ray (y,t)) ∧ q (F.symm (ray (y,t))) ≤ 0 := by
  have i : y ∈ ball (0,a) r := (p.active _).mp (sub_pos.mp (u.trans_le v))
  have b := central w i zero
  have j := p.stays.mpr i
  rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg (b.ge.trans (p.up _)),
    p.second,max_lt_iff] at j
  have k : ray (y,t) ∈ ball (0,a) r := by
    rw [ray,mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,b,zero_add,abs_of_pos u,max_lt_iff]
    exact ⟨lt_of_le_of_lt (by unfold thick at v; linarith : t ≤ (F y).1) j.1,j.2⟩
  have m : F.symm (ray (y,t)) ∈ ball (0,a) r := p.stays.mp (by rwa [F.apply_symm_apply])
  rw [w _ k,w _ m,show (ray (y,t)).1 = t by simp [ray,b],dir_pos u,dir_nonpos]
  refine ⟨b,zero_lt_one,?_⟩
  by_contra! h
  have s : y.2 = (F.symm (ray (y,t))).2 := by
    rw [← p.second (F.symm _),F.apply_symm_apply]; rfl
  have o := p.mono _ _ s (b.trans_lt h)
  rw [F.apply_symm_apply] at o
  change (F y).1 < y.1 + t at o
  unfold thick at v
  linarith

omit [NormedSpace ℝ P] in
theorem initial (zero : q y = 0) : q (F.symm y) ≤ 0 := by
  simpa only [F.apply_symm_apply,zero] using p.increasing w (F.symm y)

omit [NormedSpace ℝ P] in
theorem covers (y : ℝ × P) :
    y ∈ ray '' band q (thick F) ↔ 0 ≤ q y ∧ q (F.symm y) ≤ 0 := by
  constructor
  · rintro ⟨⟨u,t⟩,⟨m,n,d⟩,rfl⟩
    change 0 ≤ t at n
    rcases n.eq_or_lt with h|h
    · subst t
      simp only [ray,add_zero,Prod.mk.eta]
      exact ⟨m.ge,p.initial w m⟩
    have k := p.along w m h d
    exact ⟨k.2.1.le,k.2.2⟩
  rintro ⟨m,k⟩
  by_cases n : y ∈ ball (0,a) r
  · have t : F.symm y ∈ ball (0,a) r := p.stays.mp (by rwa [F.apply_symm_apply])
    rw [w _ t,dir_nonpos] at k
    rw [w _ n,dir_nonneg] at m
    let v := ((0:ℝ),y.2)
    have i : v ∈ ball (0,a) r := by
      rw [mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      rw [mem_ball,Prod.dist_eq,max_lt_iff] at n
      exact n.2
    have o : v.2 = (F.symm y).2 := by rw [← p.second (F.symm _),F.apply_symm_apply]
    have h := p.ordered o.symm k
    rw [F.apply_symm_apply] at h
    refine ⟨(v,y.1),⟨(w _ i).trans dir_zero,m,?_⟩,by simp [ray,v]⟩
    simpa only [thick,v,sub_zero] using h
  rw [show F.symm y = y from F.symm_apply_eq.mpr (p.fixed n).symm] at k
  exact ⟨(y,0),⟨le_antisymm k m,le_rfl,sub_nonneg.mpr (p.up y)⟩,by simp [ray]⟩

omit [NormedSpace ℝ P] in
theorem recovery {z : (ℝ × P) × ℝ} (m : z ∈ band q (thick F)) :
    z.2 = if 0 < q (ray z) then (ray z).1 else 0 := by
  obtain ⟨y,t⟩ := z
  rcases m.2.1.eq_or_lt with e|e
  · change 0 = t at e
    subst t
    have k : q y = 0 := m.1
    simp [ray,k]
  obtain ⟨b,l,_⟩ := p.along w m.1 e m.2.2
  rw [ite_eq_left l]
  change y.1 = 0 at b
  simp [ray,b]

def layer (p : Push a r F) (w : ∀ y ∈ ball ((0:ℝ),a) r, q y = dir y.1) : Layer q where
  d := thick F
  J := ray
  E := F
  cd := F.continuous.fst.sub continuous_fst
  pos u := sub_nonneg.mpr (p.up u)
  c := ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd).continuousOn
  inj := by
    intro x m y n e
    have i : x.2 = y.2 := by rw [p.recovery w m,p.recovery w n,e]
    have k : x.1.1 + x.2 = y.1.1 + y.2 := congrArg Prod.fst e
    rw [i] at k
    have t := congrArg Prod.snd e
    exact Prod.ext (Prod.ext (add_right_cancel k) t) i
  start u _ := by simp [ray]
  finish u _ := by apply Prod.ext; · simp [ray,thick]
                   exact (p.second u).symm
  keeps u m := m.trans (p.increasing w u)
  keeps_open u m := m.trans_le (p.increasing w u)
  covers := p.covers w

end Push
end
end Tame.Coat
end

/-! ## Intrexagon.CoatChart -/
section

/-! # Changing coordinates and covering a compact part of the seam -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {r : ℝ}
    {F : (ℝ × P) ≃ₜ (ℝ × P)} {E : X ≃ₜ (ℝ × P)} {u : ℝ × P}

def pull {Y : Type*} [TopologicalSpace Y] (H : X ≃ₜ Y) (A : Layer (f ∘ H.symm)) :
    Layer f where
  d := A.d ∘ H
  E := (H.trans A.E).trans H.symm
  J z := H.symm (A.J (H z.1,z.2))
  cd := A.cd.comp H.continuous
  pos _ := A.pos _
  c := by
    have m : MapsTo (fun z : X × ℝ => (H z.1,z.2)) (band f (A.d ∘ H)) (band (f ∘ H.symm) A.d) :=
      fun z v => ⟨by simpa using v.1,v.2⟩
    exact H.symm.continuous.comp_continuousOn (A.c.comp
      ((H.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn m)
  inj := by
    intro u i v j e
    have m : (H u.1,u.2) ∈ band (f ∘ H.symm) A.d := ⟨by simpa using i.1,i.2⟩
    have n : (H v.1,v.2) ∈ band (f ∘ H.symm) A.d := ⟨by simpa using j.1,j.2⟩
    obtain ⟨l,t⟩ := Prod.mk.inj (A.inj m n (H.symm.injective e))
    exact Prod.ext (H.injective l) t
  start x t := by
    rw [A.start (H x) (by simpa using t),H.symm_apply_apply]
  finish x t := congrArg H.symm (A.finish (H x) (by simpa using t))
  keeps x t := A.keeps (H x) (by simpa using t)
  keeps_open x t := A.keeps_open (H x) (by simpa using t)
  covers x := by
    have i := A.covers (H x)
    simp only [comp_apply,H.symm_apply_apply] at i
    constructor
    · rintro ⟨u,m,e⟩
      exact i.mp ⟨(H u.1,u.2),⟨by simpa using m.1,m.2⟩,H.symm_apply_eq.mp e⟩
    intro t
    obtain ⟨y,m,e⟩ := i.mpr t
    refine ⟨(H.symm y.1,y.2),⟨m.1,?_⟩,?_⟩
    · simpa only [comp_apply,H.apply_symm_apply] using m.2
    simp only [H.apply_symm_apply,Prod.mk.eta,e,H.symm_apply_apply]

def Oriented (f : X → ℝ) (E : X ≃ₜ ℝ × P) (x : X) :=
  ∀ᶠ y in 𝓝 x, f y = dir (E y).1

theorem Oriented.layer [ProperSpace P] (h : Oriented f E x) (m : f x = 0) :
    ∃ A : Layer f, 0 < A.d x ∧
      ∀ y t, E (A.J (y,t)) = ((E y).1+t,(E y).2) := by
  have j : Tendsto E.symm (𝓝 (E x)) (𝓝 x) := by simpa using E.symm.continuous.tendsto (E x)
  have v : ∀ᶠ z in 𝓝 (E x), (f ∘ E.symm) z = dir z.1 := by
    filter_upwards [j.eventually h] with z d
    simpa using d
  obtain ⟨r,w,b⟩ := Metric.mem_nhds_iff.mp v
  obtain ⟨F,p,k⟩ := tent_push w (E x).2
  have u : E x = (0,(E x).2) := Prod.ext
    (by_contra fun n => (dir_ne.mpr n) ((Filter.Eventually.self_of_nhds h).symm.trans m)) rfl
  have l : ∀ y ∈ ball ((0:ℝ),(E x).2) r, (f ∘ E.symm) y = dir y.1 := by
    intro y a
    exact b (by rwa [u])
  refine ⟨pull E (p.layer l),?_,fun y t => E.apply_symm_apply _⟩
  exact sub_pos.mpr ((p.active _).mpr (by rw [← u]; exact mem_ball_self w))

theorem cover (s : IsClosed (skin f)) {D : Set X} (k : IsCompact D)
    (loc : ∀ x ∈ D, ∃ A : Layer f, 0 < A.d x) : ∃ A : Layer f, ∀ x ∈ D, 0 < A.d x := by
  apply k.induction_on (p := fun K => ∃ A : Layer f, ∀ x ∈ K, 0 < A.d x)
  · exact ⟨empty _,fun _ t => (notMem_empty _ t).elim⟩
  · rintro _ _ h ⟨A,t⟩
    exact ⟨A,fun x u => t x (h u)⟩
  · rintro _ _ ⟨A,u⟩ ⟨B,v⟩
    refine ⟨add A B s,?_⟩
    rintro x (m|m)
    · exact add_pos_of_pos_of_nonneg (u x m) (B.pos x)
    exact add_pos_of_nonneg_of_pos (A.pos x) (v x m)
  intro x i
  obtain ⟨A,h⟩ := loc x i
  exact ⟨{y | 0 < A.d y},mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const A.cd).mem_nhds h),A,fun _ u => u⟩

end
end Tame.Coat
end

/-! ## Intrexagon.CoatSlice -/
section

/-! # Parametrizing each half of a full collar -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
open WeakSakuma Brown
variable {Z : Type*} [TopologicalSpace Z] {h : Z → X} {A : Layer f} {s t : ℝ} {u v : Z}

structure Full (A : Layer f) (h : Z → X) : Prop where
  c : Continuous h
  inj : Injective h
  onto : range h = skin f
  pos : ∀ u, 0 < A.d (h u)

def cut (A : Layer f) (h : Z → X) (u : Z) (s : ℝ) := A.J (h u,s * A.d (h u))

namespace Full
variable (k : Full A h)
include k

theorem zero (u) : f (h u) = 0 := show h u ∈ skin f by rw [← k.onto]; exact mem_range_self _

theorem data (u) (m : s ∈ Icc (0:ℝ) 1) : (h u,s*A.d (h u)) ∈ band f A.d :=
  ⟨k.zero u,mul_nonneg m.1 (A.pos _),mul_le_of_le_one_left (A.pos _) m.2⟩

theorem start (u) : cut A h u 0 = h u := by rw [cut,zero_mul,A.start _ (k.zero u)]

theorem unique (m : s ∈ Icc (0:ℝ) 1) (n : t ∈ Icc (0:ℝ) 1)
    (e : cut A h u s = cut A h v t) : u = v ∧ s = t := by
  have i := A.inj (k.data _ m) (k.data _ n) e
  have j : u = v := k.inj (congrArg Prod.fst i)
  subst v
  exact ⟨rfl,mul_right_cancel₀ (k.pos u).ne' (congrArg Prod.snd i)⟩

theorem nonneg (m : s ∈ Icc (0:ℝ) 1) : 0 ≤ f (cut A h u s) := front A (k.data _ m)

theorem on_face (m : s ∈ Icc (0:ℝ) 1) : f (cut A h u s) = 0 ↔ s = 0 := by
  unfold cut
  rw [base_iff _ (k.data _ m)]
  simp only [mul_eq_zero,(k.pos u).ne',or_false]

theorem inward (m : s ∈ Ico (0:ℝ) 1) : f (A.E.symm (cut A h u s)) < 0 := by
  have e := k.data u (Ico_subset_Icc_self m)
  apply lt_of_le_of_ne (back A e)
  intro j
  exact (mul_lt_of_lt_one_left (k.pos u) m.2).ne ((end_iff A e).mp j)

theorem fills (m : 0 ≤ f x) (n : f (A.E.symm x) < 0) :
    ∃ u, ∃ t ∈ Ico (0:ℝ) 1, cut A h u t = x := by
  obtain ⟨⟨y,t⟩,e,rfl⟩ := (A.covers x).mpr ⟨m,n.le⟩
  obtain ⟨u,rfl⟩ : y ∈ range h := by rw [k.onto]; exact e.1
  have l : t < A.d (h u) := lt_of_le_of_ne e.2.2 (mt (end_iff _ e).mpr n.ne)
  have p := k.pos u
  exact ⟨u,t/A.d (h u),⟨div_nonneg e.2.1 p.le,(div_lt_one p).mpr l⟩,
    by rw [cut,div_mul_cancel₀ _ p.ne']⟩

theorem run {Y : Type*} [TopologicalSpace Y] {p : Y → Z} {w : Y → ℝ}
    {U : Set Y} (c : Continuous p) (d : Continuous w) (m : MapsTo w U (Icc 0 1)) :
    ContinuousOn (fun y => cut A h (p y) (w y)) U :=
  A.c.comp ((k.c.comp c).prodMk (d.mul (A.cd.comp (k.c.comp c)))).continuousOn
    (fun y t => k.data _ (m t))

end Full
end
end Tame.Coat
end

/-! ## Intrexagon.CoatDouble -/
section

/-! # The seam lies in the open image of the combined layers -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
open WeakSakuma Brown
variable {Z : Type*} [TopologicalSpace Z] {h : Z → X} {A : Layer f} {s t : ℝ} {u v : Z}
variable {B : Layer (-f)} {p q : Z × I} (l : Full A h) (r : Full B h)

def span (A : Layer f) (B : Layer (-f)) (h : Z → X) (p : Z × I) :=
  if 1 ≤ 2*p.2.val then cut A h p.1 (2*p.2.val-1) else cut B h p.1 (1-2*p.2.val)

omit [TopologicalSpace Z] in
theorem upper (w : 1 ≤ 2*p.2.val) :
    span A B h p = cut A h p.1 (2*p.2.val-1) := ite_eq_left w

theorem left_time {s : I} (w : 1 ≤ 2*s.val) : 2*s.val-1 ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr w,sub_le_iff_le_add.mpr (by
    rw [← two_mul]; exact mul_le_mul_of_nonneg_left s.property.2 zero_le_two)⟩

theorem right_time {s : I} (w : 2*s.val ≤ 1) : 1-2*s.val ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr w,sub_le_self _ (mul_nonneg zero_le_two s.property.1)⟩

include l r
theorem lower (w : 2*p.2.val ≤ 1) :
    span A B h p = cut B h p.1 (1-2*p.2.val) := by
  rcases w.eq_or_lt with t|t
  · rw [upper t.ge,t,sub_self,l.start,r.start]
  exact ite_eq_right t.not_ge

theorem core (u : Z) : span A B h (u,mid) = h u := by
  rw [upper (by norm_num [mid]),show 2*(u,mid).2.val-1 = 0 by norm_num [mid],l.start]

theorem span_cont : Continuous (span A B h) := by
  have c : Continuous (fun z : Z × I => 2*z.2.val) := continuous_const.mul continuous_snd.subtype_val
  have e : {p : Z × I | 1 ≤ 2*p.2.val} ∪ {p | 2*p.2.val ≤ 1} = univ :=
    eq_univ_of_forall (fun z => le_total 1 (2*z.2.val))
  rw [← continuousOn_univ,← e]
  apply ContinuousOn.union_of_isClosed _ _ (isClosed_le continuous_const c) (isClosed_le c continuous_const)
  · exact (l.run continuous_fst (c.sub continuous_const) (fun z v => left_time (s := z.2) v)).congr
      fun _ m => upper m
  exact (r.run continuous_fst (continuous_const.sub c) (fun z v => right_time (s := z.2) v)).congr
      fun _ m => lower l r m

theorem span_cross (u : 1 ≤ 2*p.2.val) (v : 2*q.2.val ≤ 1)
    (e : span A B h p = span A B h q) : p = q := by
  rw [upper u,lower l r v] at e
  have a := left_time u
  have b := right_time v
  have n : f (cut A h p.1 (2*p.2.val-1)) = 0 := le_antisymm
    (by rw [e]; exact neg_nonneg.mp (r.nonneg b)) (l.nonneg a)
  have w := (l.on_face a).mp n
  rw [e] at n
  have z := (r.on_face (u := q.1) b).mp (neg_eq_zero.mpr n)
  rw [w,z,l.start,r.start] at e
  exact Prod.ext (l.inj e) (Subtype.ext (mul_left_cancel₀ two_ne_zero
    ((sub_eq_zero.mp w).trans (sub_eq_zero.mp z))))

theorem span_inj : Injective (span A B h) := by
  intro x y e
  rcases le_total 1 (2*x.2.val) with u|u <;> rcases le_total 1 (2*y.2.val) with v|v
  · rw [upper u,upper v] at e
    obtain ⟨a,b⟩ := l.unique (left_time u) (left_time v) e
    exact Prod.ext a (Subtype.ext (mul_left_cancel₀ two_ne_zero (sub_left_inj.mp b)))
  · exact span_cross l r u v e
  · exact (span_cross l r v u e.symm).symm
  rw [lower l r u,lower l r v] at e
  obtain ⟨a,b⟩ := r.unique (right_time u) (right_time v) e
  exact Prod.ext a (Subtype.ext (mul_left_cancel₀ two_ne_zero (sub_right_inj.mp b)))

omit l r in
theorem Full.below (k : Full A h) (n : f x ≤ 0) : f (A.E.symm x) < 0 := by
  rcases n.eq_or_lt with j|j
  · obtain ⟨u,rfl⟩ : x ∈ range h := by rw [k.onto]; exact j
    simpa only [k.start] using k.inward (u := u) (left_mem_Ico.mpr zero_lt_one)
  exact lt_of_not_ge fun b => j.not_ge (by simpa using A.keeps _ b)

theorem span_middle :
    span A B h '' middle Z = {x | f (A.E.symm x) < 0} ∩ {x | (-f) (B.E.symm x) < 0} := by
  ext x
  constructor
  · rintro ⟨z,⟨m,n⟩,rfl⟩
    rcases le_total 1 (2*z.2.val) with a|a
    · rw [upper a]
      refine ⟨l.inward ⟨sub_nonneg.mpr a,?_⟩,r.below (neg_nonpos.mpr (l.nonneg (left_time a)))⟩
      rw [sub_lt_iff_lt_add,← two_mul]
      exact mul_lt_mul_of_pos_left n zero_lt_two
    rw [lower l r a]
    exact ⟨l.below (neg_nonneg.mp (r.nonneg (right_time a))),
      r.inward ⟨sub_nonneg.mpr a,sub_lt_self 1 (mul_pos zero_lt_two m)⟩⟩
  rintro ⟨b,c⟩
  have hit (z : ℝ) (m : 0 < z) (n : z < 1+1) :
      ∃ t : I, (0 < t.val ∧ t.val < 1) ∧ 2*t.val = z := by
    have l : z/2 < 1 := (div_lt_one zero_lt_two).mpr (by rwa [← one_add_one_eq_two])
    exact ⟨⟨z/2,(half_pos m).le,l.le⟩,⟨half_pos m,l⟩,mul_div_cancel₀ _ two_ne_zero⟩
  rcases le_total 0 (f x) with t|t
  · obtain ⟨u,s,⟨i,j⟩,e⟩ := l.fills t b
    obtain ⟨a,m,w⟩ := hit (s+1) (add_pos_of_nonneg_of_pos i zero_lt_one) (add_lt_add_left j _)
    refine ⟨(u,a),m,?_⟩
    rw [upper (p := (u,a)) (by rw [Prod.snd,w]; exact le_add_of_nonneg_left i),
      Prod.snd,w,add_sub_cancel_right]
    exact e
  obtain ⟨u,s,⟨i,j⟩,e⟩ := r.fills (neg_nonneg.mpr t) c
  obtain ⟨a,m,w⟩ := hit (1-s) (sub_pos.mpr j)
    ((sub_le_self _ i).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  refine ⟨(u,a),m,?_⟩
  rw [lower l r (p := (u,a)) (by rw [Prod.snd,w]; exact sub_le_self _ i),
    Prod.snd,w,sub_sub_cancel]
  exact e

theorem span_collar [CompactSpace Z] [T2Space X]
    (o : IsOpen {x | f x < 0}) (v : IsOpen {x | 0 < f x}) : Collar (span A B h) := by
  refine ⟨(span_cont l r).isClosedEmbedding (span_inj l r),?_⟩
  rw [span_middle l r]
  simp only [Pi.neg_apply,neg_lt_zero]
  exact (o.preimage A.E.symm.continuous).inter (v.preimage B.E.symm.continuous)

end
end Tame.Coat
end

/-! ## Intrexagon.CoatFull -/
section

/-! # A full product neighborhood of a compact, locally flat hypersurface -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : P} {r : ℝ}
    {F : (ℝ × P) ≃ₜ (ℝ × P)} {E : X ≃ₜ (ℝ × P)} {u : ℝ × P}
variable {S : Set X} {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {h : Z → X}

theorem orient (s : ∀ x, Signed S f x) (u : LocalPlane S E x) :
    Oriented f E x ∨ Oriented (-f) E x := by
  have q : Nearby S f x := Eventually.of_forall s
  rcases q.unique (fun _ => u.two) u.nearby with t|t
  · exact Or.inl t
  exact Or.inr (t.mono fun y e => by simpa using congrArg Neg.neg e)

theorem oriented (s : ∀ x, Signed S f x) (u : LocalPlane S E x) :
    ∃ H : X ≃ₜ ℝ × P, Oriented f H x := by
  rcases orient s u with m|m
  · exact ⟨_,m⟩
  refine ⟨E.trans (Homeomorph.neg _),?_⟩
  filter_upwards [m] with y e
  change f y = dir (-(E y).1)
  rw [dir_flip,← e,Pi.neg_apply,neg_neg]

theorem border (s : ∀ x, Signed S f x) : skin f = S := by
  ext x
  exact ⟨fun z => by_contra (fun n => (s x).out n z),fun h => ((s x).1 h).1⟩

theorem opens (s : ∀ x, Signed S f x) : IsOpen {x | 0 < f x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y m
  have n : y ∉ S := fun t => (show 0 < f y from m).ne' ((s y).1 t).1
  filter_upwards [((s y).2 n).2] with u e
  exact show 0 < f u by rw [e]; exact m

theorem exist_full [ProperSpace P] [T2Space X] (p : Flat S P)
    (s : ∀ x, Signed S f x) (c : Continuous h) (i : Injective h) (m : range h = S) :
    ∃ A : Layer f, Full A h := by
  have k : IsCompact (skin f) := by rw [border s,← m]; exact isCompact_range c
  obtain ⟨A,w⟩ := cover k.isClosed k (by
    intro y t
    have z : f y = 0 := t
    rw [border s] at t
    obtain ⟨E,q⟩ := p _ t
    obtain ⟨H,b⟩ := oriented s q
    obtain ⟨A,r,_⟩ := b.layer z
    exact ⟨_,r⟩)
  have e := m.trans (border s).symm
  exact ⟨A,c,i,e,fun u => w _ (by rw [← e]; exact mem_range_self u)⟩

theorem surround [ProperSpace P] [T2Space X] (p : Flat S P)
    (s : ∀ x, Signed S f x) (c : Continuous h) (i : Injective h) (m : range h = S)
    (J : Layer f) : ∃ (A : Layer f) (B : Layer (-f)) (k : IsClosed (skin f)),
      Full (add J A k) h ∧ Full B h ∧ Brown.Collar (span (add J A k) B h) := by
  obtain ⟨A,t⟩ := exist_full p s c i m
  obtain ⟨B,q⟩ := exist_full p (fun x => (s x).neg) c i m
  have z : IsClosed (skin f) := by rw [border s,← m]; exact (isCompact_range c).isClosed
  have r : Full (add J A z) h :=
    ⟨c,i,t.onto,fun x => add_pos_of_nonneg_of_pos (J.pos _) (t.pos x)⟩
  have v := opens (fun x => (s x).neg)
  simp only [Pi.neg_apply,neg_pos] at v
  exact ⟨A,B,z,r,q,span_collar r q v (opens s)⟩

end
end Tame.Coat
end

/-! ## Intrexagon.CoatRadial -/
section

/-! # Extending the change from product to radial coordinates on a face -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
open WeakSakuma Brown
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def vertical (d : P → ℝ) (c : Continuous d) (p : ∀ y, 0 < d y) :
    (ℝ × P) ≃ₜ (ℝ × P) where
  toFun x := (x.1/d x.2,x.2)
  invFun x := (x.1*d x.2,x.2)
  left_inv x := Prod.ext (div_mul_cancel₀ _ (p _).ne') rfl
  right_inv x := Prod.ext (mul_div_cancel_right₀ _ (p _).ne') rfl
  continuous_toFun :=
    (continuous_fst.div (c.comp continuous_snd) fun x => (p x.2).ne').prodMk continuous_snd
  continuous_invFun := by fun_prop

def horizontal (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (ℝ × P) ≃ₜ (ℝ × P) where
  toFun x := (x.1,max 1 x.1 • x.2)
  invFun x := (x.1,(max 1 x.1)⁻¹ • x.2)
  left_inv x := Prod.ext rfl (inv_smul_smul₀
    (ne_of_gt (lt_max_of_lt_left (zero_lt_one : (0:ℝ) < 1))) _)
  right_inv x := Prod.ext rfl (smul_inv_smul₀
    (ne_of_gt (lt_max_of_lt_left (zero_lt_one : (0:ℝ) < 1))) _)
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_fst.prodMk
    (((continuous_const.max continuous_fst).inv₀
      fun _ => ne_of_gt (lt_max_of_lt_left zero_lt_one)).smul continuous_snd)

theorem to_radial {d : P → ℝ} (c : Continuous d) (p : ∀ y, 0 < d y) :
    ∃ H : (ℝ × P) ≃ₜ (ℝ × P), ∀ (t : ℝ) (y : P), 1 ≤ 2*t → 1/2 ≤ 2*(1-t) →
      H ((2*t-1)*d y,y) = radius t • ((1:ℝ),y) := by
  refine ⟨((vertical d c p).trans ((Homeomorph.addRight (1:ℝ)).prodCongr (Homeomorph.refl _))).trans
    (horizontal P),?_⟩
  intro t y u v
  change ((2*t-1)*d y/d y+1,max 1 ((2*t-1)*d y/d y+1) • y) =
    (radius t * 1,radius t • y)
  rw [mul_div_cancel_right₀ _ (p y).ne',sub_add_cancel,radius_linear v,max_eq_right u,mul_one]

end
end Tame.Coat
end

/-! ## Intrexagon.CoatPatch -/
section

/-! # A regular patch survives the successive layers -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides Brown WeakSakuma
open scoped OnePoint
noncomputable section
variable {X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {f : X → ℝ} {h : UnitShell (ℝ × P) → X}
    {u : UnitShell (ℝ × P)} {E : X ≃ₜ (ℝ × P)}

def Face (h : UnitShell (ℝ × P) → X) (E : X ≃ₜ (ℝ × P)) (u : UnitShell (ℝ × P)) :=
  ∀ᶠ v in 𝓝 u, v.val.1 = 1 ∧ E (h v) = (0,v.val.2)

theorem carried {J A : Layer f} {B : Layer (-f)} (k : IsClosed (skin f))
    (l : Full (add J A k) h) (p : 0 < J.d (h u))
    (formula : ∀ y t, E (J.J (y,t)) = ((E y).1+t,(E y).2))
    (m : Face h E u) :
    Patch (OnePoint.some ∘ span (add J A k) B h) := by
  let C := add J A k
  let L := span C B h
  let b := C.d (h u) / 2
  have pb := half_pos (l.pos u)
  let d (y : P) := max b (C.d (E.symm (0,y)))
  have cd : Continuous d := continuous_const.max
    (C.cd.comp (E.symm.continuous.comp (continuous_const.prodMk continuous_id)))
  have pd (y : P) : 0 < d y := lt_max_of_lt_left pb
  obtain ⟨H,g⟩ := to_radial cd pd
  let w := (u,mid)
  have lt : mid < (1:I) := show (1:ℝ)/2 < 1 from half_lt_self zero_lt_one
  have : (𝓝[>] mid).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,lt⟩
  suffices q : ∀ᶠ y in 𝓝 w, mid < y.2 →
      (E.trans H).onePointCongr (↑(L y)) = polar y by
    have c : Continuous (fun t : I => (u,t)) := continuous_const.prodMk continuous_id
    obtain ⟨s,l,r,a⟩ := ((eventually_lt_nhds lt).and
      ((c.tendsto mid).eventually q.eventually_nhds)).exists_gt
    refine ⟨(u,s),⟨lt_trans (half_pos zero_lt_one) l,r⟩,(E.trans H).onePointCongr,?_⟩
    exact ((continuous_snd.tendsto (u,s)).eventually (lt_mem_nhds l)).mp a
  let T (z : UnitShell (ℝ × P) × I) := 2*z.2.val-1
  have ct : Continuous T := (continuous_const.mul continuous_snd.subtype_val).sub continuous_const
  have ac : Continuous (fun z : UnitShell (ℝ × P) × I => C.d (h z.1)) :=
    C.cd.comp (l.c.comp continuous_fst)
  have jc : Continuous (fun z : UnitShell (ℝ × P) × I => J.d (h z.1)) :=
    J.cd.comp (l.c.comp continuous_fst)
  have k' : T w * C.d (h w.1) < J.d (h w.1) := by
    simpa [T,w,mid] using p
  have e : b < C.d (h w.1) := half_lt_self (l.pos _)
  have ce : Continuous (fun z : UnitShell (ℝ × P) × I => 2*(1-z.2.val)) :=
    continuous_const.mul (continuous_const.sub continuous_snd.subtype_val)
  filter_upwards [(continuous_fst.tendsto w).eventually m,
    (ce.tendsto w).eventually (lt_mem_nhds
      (show (1:ℝ)/2 < 2*(1-w.2.val) by norm_num [w,mid])),
    (ct.mul ac).continuousAt.eventually_lt jc.continuousAt k',
    (ac.tendsto w).eventually (lt_mem_nhds e)] with y a h1 sm big h0
  have t0 : 1 ≤ 2*y.2.val := ((div_lt_iff₀' zero_lt_two).mp h0).le
  have t1 : y.2.val < 1 := sub_pos.mp (pos_of_mul_pos_right
    (lt_trans (half_pos zero_lt_one) h1) zero_le_two)
  have dy : d y.1.val.2 = C.d (h y.1) := by
    unfold d
    rw [← a.2,E.symm_apply_apply,max_eq_right (le_of_lt big)]
  have band' : (h y.1,(2*y.2.val-1)*C.d (h y.1)) ∈ band f J.d :=
    ⟨l.zero _,mul_nonneg (sub_nonneg.mpr t0) (C.pos _),le_of_lt sm⟩
  change (↑(H (E (L y))) : OnePoint (ℝ × P)) = polar y
  unfold L
  rw [upper t0,cut]
  change (↑(H (E (stack J A _))) : OnePoint (ℝ × P)) = _
  rw [stack_left J A band',formula,a.2,Prod.fst,zero_add,Prod.snd,← dy,
    g _ _ t0 h1.le,polar_val t1]
  have uy : ((1:ℝ),y.1.val.2) = y.1.val := Prod.ext a.1.symm rfl
  rw [uy]

end
end Tame.Coat
end

/-! ## Intrexagon.CoatSphere -/
section

/-! # Relative Schoenflies for locally flat spheres with a regular face
No ball charts for the complementary regions are assumed. The regular
face tells us only how the given parametrization looks on one open patch. -/
namespace Tame.Coat
open Set Function Filter Topology Metric Sides Brown WeakSakuma
open scoped OnePoint
noncomputable section
variable {X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {f : X → ℝ} {h : UnitShell (ℝ × P) → X}
    {u : UnitShell (ℝ × P)} {E : X ≃ₜ (ℝ × P)}

structure StandardFace (h : UnitShell (ℝ × P) → X) : Prop where
  emb : IsEmbedding h
  flat : Flat (range h) P
  patch : ∃ u E, Face h E u ∧ LocalPlane (range h) E (h u)

theorem compactify {A : Type*} [TopologicalSpace A] [CompactSpace A] {g : A × I → X}
    (k : Collar g) : Collar (OnePoint.some ∘ g) := by
  refine ⟨(OnePoint.continuous_coe.comp k.emb.continuous).isClosedEmbedding
    (OnePoint.coe_injective.comp k.emb.injective),?_⟩
  rw [image_comp]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ k.op

theorem StandardFace.thicken (j : StandardFace h) :
    ∃ g : UnitShell (ℝ × P) × I → OnePoint X, Collar g ∧ Patch g ∧
      ∀ y, g (y,mid) = ↑(h y) := by
  have sep := j.flat.separating (isCompact_range j.emb.continuous).isClosed
  obtain ⟨f,s⟩ := sep.global
  obtain ⟨u,E,m,a⟩ := j.patch
  obtain ⟨q,t,v⟩ : ∃ q : X → ℝ, (∀ x, Signed (range h) q x) ∧ Oriented q E (h u) := by
    rcases orient s a with l|l
    · exact ⟨_,s,l⟩
    exact ⟨-f,fun x => (s x).neg,l⟩
  have z := ((t (h u)).1 (mem_range_self u)).1
  obtain ⟨J,p,w⟩ := v.layer z
  obtain ⟨A,B,k,l,r,e⟩ := surround j.flat t j.emb.continuous j.emb.injective rfl J
  exact ⟨_,compactify e,carried k l p w m,fun y => congrArg OnePoint.some (core l r y)⟩

theorem schoenflies (j : StandardFace h)
    (dx : 1 < Module.finrank ℝ X) (dp : 1 < Module.finrank ℝ (ℝ × P)) :
    ∃ H : OnePoint X ≃ₜ OnePoint (ℝ × P), ∀ y : UnitShell (ℝ × P), H ↑(h y) = ↑y.val := by
  have : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨g,k,e,t⟩ := j.thicken
  obtain ⟨H,d⟩ := k.sphere e (double_heights dx) dp
  exact ⟨H,fun y => (congrArg H (t y).symm).trans (d y)⟩

end
end Tame.Coat
end

/-! ## Intrexagon.PolyCube -/
section

/-! # A PL plane chart at every point of the cubical sphere -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

abbrev cube := Metric.sphere (0:R3) 1
abbrev Shell := UnitShell R3
abbrev inner := ball (0:Plane) 1
abbrev edge := range rim

theorem cube_iff {x : R3} : x ∈ cube ↔ ‖x‖ = 1 := by simp [cube]
theorem inner_iff {x : Plane} : x ∈ inner ↔ ‖x‖ < 1 := by simp [inner]
theorem edge_iff {x : Plane} : x ∈ edge ↔ ‖x‖ = 1 := by
  constructor
  · rintro ⟨i,rfl⟩; exact rim_norm i
  intro e
  have b : 0 < ‖x‖ := by linarith
  exact ⟨angle x b,by rw [rim_angle,e,inv_one,one_smul]⟩

theorem inner_slab : inner ⊆ slab := fun _ m => (inner_iff.mp m).le
theorem slab_cases {x : Plane} (m : x ∈ slab) : x ∈ inner ∨ x ∈ edge :=
  (show ‖x‖ ≤ 1 from m).lt_or_eq.imp inner_iff.mpr edge_iff.mpr
theorem slab_closedBall : slab = closedBall (0:Plane) 1 := by
  ext; simp [slab,mem_closedBall]
theorem slab_compact : IsCompact slab := slab_closedBall.symm ▸ isCompact_closedBall _ _
theorem slab_convex : Convex ℝ slab := slab_closedBall.symm ▸ convex_closedBall _ _
theorem zero_inner : (0:Plane) ∈ inner := by simp [inner]
theorem slab_nhds {x : Plane} (h : x ∈ inner) : slab ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds h) inner_slab
theorem square_inverse {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Plane → Y}
    (p : Form slab f) (c : ContinuousOn f slab) (i : InjOn f slab) : Writes slab f id :=
  inverse_convex p c i slab_convex ⟨0,mem_interior_iff_mem_nhds.mpr (slab_nhds zero_inner)⟩

def flip (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

theorem flip_sq (a x : ℝ) : flip a * (flip a * x) = x := by unfold flip; split <;> ring

theorem flip_big (a : ℝ) : -1 < flip a * a := by unfold flip; split <;> linarith

def orient (p x : R3) : R3 := (flip p.1 * x.1,flip p.2.1 * x.2.1,flip p.2.2 * x.2.2)

theorem orient_sq (p x : R3) : orient p (orient p x) = x := by
  simp [orient,flip_sq]

theorem orient_cont (p : R3) : Continuous (orient p) := by unfold orient; fun_prop

theorem orient_form (p : R3) : Form univ (orient p) := by
  have h := Writes.ident (univ : Set R3) id
  exact (h.fst.mul _).prod ((h.snd.fst.mul _).prod (h.snd.snd.mul _))

theorem orient_norm (p x : R3) : ‖orient p x‖ = ‖x‖ := by
  have h (a : ℝ) : |flip a| = 1 := by unfold flip; split <;> simp
  simp [orient,Prod.norm_def,Real.norm_eq_abs,h]

def top (u : Plane) : ℝ := max 0 (max u.1 u.2)
def diff (x : R3) : Plane := (x.2.1 - x.1,x.2.2 - x.1)
def out (x : R3) : R3 := (x.1 + top (diff x) - 1, diff x)
def back (x : R3) : R3 :=
  let a := x.1 + 1 - top x.2
  (a,x.2.1 + a,x.2.2 + a)

theorem back_out (x : R3) : back (out x) = x := by
  ext <;> simp only [back,out,diff] <;> ring

theorem out_back (x : R3) : out (back x) = x := by
  have e : diff (back x) = x.2 := by ext <;> simp [diff,back]
  rw [out,e]
  exact Prod.ext (by simp [back]) rfl

def straighten (p : R3) : R3 ≃ₜ R3 where
  toFun x := out (orient p x)
  invFun x := orient p (back x)
  left_inv x := by dsimp; rw [back_out,orient_sq]
  right_inv x := by dsimp; rw [orient_sq,out_back]
  continuous_toFun := by
    refine Continuous.comp (g := out) ?_ (orient_cont p)
    unfold out top diff
    fun_prop
  continuous_invFun := by
    apply (orient_cont p).comp
    unfold back top
    fun_prop

theorem straighten_form (p : R3) : Form univ (straighten p) ∧ Form univ (straighten p).symm := by
  have f := orient_form p
  have g := (f.snd.fst.sub f.fst).prod (f.snd.snd.sub f.fst)
  have z := Writes.const univ (id : R3 → R3) (0:ℝ)
  have a := Writes.const univ (id : R3 → R3) (1:ℝ)
  have h := Writes.ident (univ : Set R3) id
  have b := (h.fst.add a).sub (z.mx (h.snd.fst.mx h.snd.snd))
  exact ⟨((f.fst.add (z.mx (g.fst.mx g.snd))).sub a).prod g,
    f.comp (b.prod ((h.snd.fst.add b).prod (h.snd.snd.add b))) (mapsTo_univ _ _)⟩

theorem norm_one {x y z : ℝ} (a : -1 < x) (b : -1 < y) (c : -1 < z) :
    ‖((x,y,z):R3)‖ = 1 ↔ x + top (y-x,z-x) - 1 = 0 := by
  simp only [Prod.norm_mk,Real.norm_eq_abs,top]
  rw [sub_eq_zero,add_max,add_zero,add_max,add_sub_cancel,add_sub_cancel]
  have e : max (-x) (max (-y) (-z)) < 1 :=
    max_lt (neg_lt.mp a) (max_lt (neg_lt.mp b) (neg_lt.mp c))
  simp only [abs_eq_max_neg]
  rw [max_max_max_comm y (-y),max_max_max_comm x (-x),max_eq_iff]
  exact ⟨fun h => (h.resolve_right (fun m => e.ne m.1)).1,fun h => .inl ⟨h,e.le.trans h.ge⟩⟩

theorem straighten_at (p : R3) : Sides.LocalPlane cube (straighten p) p := by
  have t := orient_cont p
  filter_upwards [(t.fst.tendsto p).eventually (lt_mem_nhds (flip_big p.1)),
    (t.snd.fst.tendsto p).eventually (lt_mem_nhds (flip_big p.2.1)),
    (t.snd.snd.tendsto p).eventually (lt_mem_nhds (flip_big p.2.2))] with x a b c
  rw [cube_iff,← orient_norm p x]
  exact norm_one a b c

end
end Tame.Poly
end

/-! ## Intrexagon.PolyDisk -/
section

/-! # Polyhedral disks and plane covers -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

theorem polygon_edge {f : Plane → R3} (p : Form edge f) (c : ContinuousOn f edge) :
    Polygonal (range (f ∘ rim)) :=
  rim_polygon p (c.comp_continuous rim_cont (fun _ => mem_range_self _))

structure Disk (d : Plane → R3) : Prop where
  cont : ContinuousOn d slab
  inj : InjOn d slab
  pl : Form slab d

variable {d : Plane → R3}

theorem Disk.inverse (m : Disk d) : Writes slab d id := square_inverse m.pl m.cont m.inj

theorem Disk.poly (m : Disk d) : Polygonal (range (d ∘ rim)) :=
  polygon_edge (m.pl.mono rim_subset_slab) (m.cont.mono rim_subset_slab)

theorem Disk.trace (m : Disk d) : IsClosedEmbedding (d ∘ rim) :=
  (m.cont.comp_continuous rim_cont (fun s => (rim_norm s).le)).isClosedEmbedding
    (fun s t h => rim_inj (m.inj (rim_norm s).le (rim_norm t).le h))

theorem Disk.planes (m : Disk d) : FlatCover (d '' slab) 2 :=
  FlatCover.of_form m.pl

theorem Disk.compact (m : Disk d) : IsCompact (d '' slab) := slab_compact.image_of_continuousOn m.cont

theorem Disk.split (d : Plane → R3) : d '' slab = d '' inner ∪ range (d ∘ rim) := by
  rw [range_comp,← image_union,show inner ∪ range rim = slab from
    Subset.antisymm (union_subset inner_slab rim_subset_slab) (fun _ h => slab_cases h)]

theorem Disk.exclude (m : Disk d) : Disjoint (d '' inner) (range (d ∘ rim)) := by
  rw [range_comp]
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,h,rfl⟩ ⟨y,k,e⟩
  obtain rfl := m.inj (rim_subset_slab k) (inner_slab h) e
  exact (inner_iff.mp h).ne (edge_iff.mp k)

theorem Disk.full (m : Disk d) : closure (d '' inner) = d '' slab := by
  refine Subset.antisymm (closure_minimal (image_mono inner_slab) m.compact.isClosed) ?_
  have a : closure inner = slab := by rw [inner,closure_ball _ one_ne_zero,slab_closedBall]
  exact image_subset_iff.mpr fun x h => ((m.cont x h).mono inner_slab).mem_closure_image
    (show x ∈ closure inner by rwa [a])

end
end Tame.Poly
end

/-! ## Intrexagon.PolySurface -/
section

/-! # Planar openness in the surface containing a disk -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S U : Set X}

theorem fills (s : IsPreconnected S) (m : (S ∩ U).Nonempty)
    (k : closure U ∩ S ⊆ U) (v : ∀ x ∈ S ∩ U, U ∈ 𝓝[S] x) : S ⊆ U := by
  have := isPreconnected_iff_preconnectedSpace.mp s
  let B := (Subtype.val : S → X) ⁻¹' U
  have e : B = Subtype.val ⁻¹' closure U := by
    ext x
    exact ⟨fun h => subset_closure h,fun h => k ⟨h,x.property⟩⟩
  have p : IsClopen B := by
    refine ⟨by rw [e]; exact isClosed_closure.preimage continuous_subtype_val,isOpen_iff_mem_nhds.mpr ?_⟩
    intro x h
    have t : Tendsto (@Subtype.val X (· ∈ S)) (𝓝 x) (𝓝[S] x.val) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuous_subtype_val.continuousAt (Eventually.of_forall fun z => z.property)
    exact t (v _ ⟨x.property,h⟩)
  obtain ⟨x,a,b⟩ := m
  intro y j
  have r : (⟨y,j⟩ : S) ∈ B := by rw [p.eq_univ ⟨⟨x,a⟩,b⟩]; exact mem_univ _
  exact r

theorem inverse_cont [T2Space Y] {f : X → Y} {g : Y → X}
    (k : IsCompact S) (c : ContinuousOn f S) (i : InjOn f S)
    (l : LeftInvOn g f S) : ContinuousOn g (f '' S) := by
  have := isCompact_iff_compactSpace.mp k
  let t := S.domRestrict f
  have e : IsEmbedding t := ((continuousOn_iff_continuous_domRestrict.mp c).isClosedEmbedding
    (fun x y h => Subtype.ext (i x.property y.property h))).isEmbedding
  rw [show f '' S = t '' univ by rw [image_univ]; exact (range_domRestrict _ _).symm]
  apply e.isInducing.continuousOn_image_iff.mpr
  rw [show g ∘ t = Subtype.val from funext fun x => l x.property]
  exact continuous_subtype_val.continuousOn

/-- Only local injectivity into the plane is required here. -/
def Surface (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ (f : X → Plane) (U : Set X), U ∈ 𝓝[S] x ∧ ContinuousOn f U ∧ InjOn f U

theorem Surface.opens (s : Surface S) {D : Set Plane} {d : Plane → X}
    (c : ContinuousOn d D) (i : InjOn d D) (m : MapsTo d D S) {z : Plane} (h : D ∈ 𝓝 z) :
    d '' D ∈ 𝓝[S] d z := by
  have a := mem_of_mem_nhds h
  obtain ⟨f,U,t,p,r⟩ := s (d z) (m a)
  have q : Tendsto d (𝓝 z) (𝓝[S] d z) := by
    have l := (c z a).tendsto_nhdsWithin m
    rwa [nhdsWithin_eq_nhds.mpr h] at l
  let B := D ∩ d ⁻¹' U
  have k : B ∈ 𝓝 z := inter_mem h (q t)
  have w : MapsTo d B U := fun _ u => u.2
  have y := plane_interior k (p.comp (c.mono inter_subset_left) w)
    (r.comp (i.mono inter_subset_left) w)
  have o : Tendsto f (𝓝[S] d z) (𝓝 (f (d z))) :=
    (p _ (w (mem_of_mem_nhds k))).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr t))
  filter_upwards [o y,t] with x j b
  obtain ⟨v,u,e⟩ := j
  exact ⟨v,u.1,r (w u) b e⟩

theorem Surface.transport {f : Y → X} (s : Surface S) {T : Set Y} (c : ContinuousOn f T)
    (i : InjOn f T) (m : MapsTo f T S) : Surface T := by
  intro y a
  obtain ⟨g,D,h,p,j⟩ := s _ (m a)
  have l : MapsTo f (T ∩ f ⁻¹' D) D := fun _ r => r.2
  exact ⟨g ∘ f,_,inter_mem self_mem_nhdsWithin (((c y a).tendsto_nhdsWithin m) h),
    p.comp (c.mono inter_subset_left) l,j.comp (i.mono inter_subset_left) l⟩

theorem cube_surface : Surface cube := by
  intro p _
  let e := straighten p
  let U := {x | (e x).1 = 0}
  have u : U ∈ 𝓝[cube] p := by
    filter_upwards [self_mem_nhdsWithin,(straighten_at p).filter_mono nhdsWithin_le_nhds] with x h m
    exact m.mp h
  refine ⟨fun x => (e x).2,U,u,e.continuous.snd.continuousOn,?_⟩
  exact fun _ h _ k a => e.injective (Prod.ext (Eq.trans h (Eq.symm k)) a)

variable {S : Set R3} {d : Plane → R3}

theorem Surface.disk (s : Surface S) (p : Disk d) (m : d '' slab ⊆ S)
    (x : R3) (a : x ∈ d '' inner) : d '' inner ∈ 𝓝[S] x := by
  obtain ⟨z,b,rfl⟩ := a
  exact s.opens (p.cont.mono inner_slab) (p.inj.mono inner_slab)
    (fun y l => m ⟨y,inner_slab l,rfl⟩) (isOpen_ball.mem_nhds b)

theorem Disk.whole (p : Disk d) (s : Surface S) (m : d '' slab ⊆ S)
    {D : Set R3} (c : IsPreconnected D) (a : D ⊆ S)
    (b : Disjoint D (range (d ∘ rim))) (j : (D ∩ d '' inner).Nonempty) : D ⊆ d '' inner := by
  refine fills c j ?_ fun x h => mem_of_superset
    (show d '' inner ∈ 𝓝[D] x from (nhdsWithin_mono x a) (s.disk p m x h.2)) Subset.rfl
  rw [p.full,Disk.split]
  rintro x ⟨h,u⟩
  exact h.resolve_right (disjoint_left.mp b u)

theorem Disk.connected (p : Disk d) : IsPreconnected (d '' inner) :=
  (convex_ball _ _).isPreconnected.image _ (p.cont.mono inner_slab)

end
end Tame.Poly
end

/-! ## Intrexagon.Fit -/
section

/-! # Matching two compact pieces with a specified common boundary -/
namespace Tame
open Set Function Topology Filter
noncomputable section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S T : Set X} {U V : Set Y} {W : Set Z} {f g : X → Y} {h : Y → Z}

structure Fit (f : X → Y) (S : Set X) (U : Set Y) : Prop where
  cont : ContinuousOn f S
  bij : BijOn f S U

namespace Fit

theorem maps (p : Fit f S U) : MapsTo f S U := p.bij.mapsTo
theorem inj (p : Fit f S U) : InjOn f S := p.bij.injOn
theorem onto (p : Fit f S U) : SurjOn f S U := p.bij.surjOn
theorem image (p : Fit f S U) : f '' S = U := p.bij.image_eq
theorem comp (q : Fit h U W) (p : Fit f S U) : Fit (h ∘ f) S W :=
  ⟨q.cont.comp p.cont p.maps,q.bij.comp p.bij⟩
theorem congr (p : Fit f S U) (e : EqOn f g S) : Fit g S U :=
  ⟨p.cont.congr e.symm,p.bij.congr e⟩
theorem inclusion (c : ContinuousOn f S) (i : InjOn f S) : Fit f S (f '' S) :=
  ⟨c,i.bijOn_image⟩
theorem refl (S : Set X) : Fit id S S := ⟨continuousOn_id,bijOn_id _⟩
theorem restrict (p : Fit f S U) (i : T ⊆ S) : Fit f T (f '' T) :=
  inclusion (p.cont.mono i) (p.inj.mono i)

theorem inverse [Nonempty X] [T2Space Y] (p : Fit f S U) (k : IsCompact S) :
    Fit (invFunOn f S) U S := by
  have q := p.bij.invOn_invFunOn
  exact ⟨p.image ▸ Poly.inverse_cont k p.cont p.inj q.1,p.bij.symm q.symm⟩

theorem left [Nonempty X] (p : Fit f S U) {x : X} (m : x ∈ S) : invFunOn f S (f x) = x :=
  p.bij.invOn_invFunOn.1 m

theorem right [Nonempty X] (p : Fit f S U) {y : Y} (m : y ∈ U) : f (invFunOn f S y) = y :=
  p.bij.invOn_invFunOn.2 m

theorem compact (p : Fit f S U) (k : IsCompact S) : IsCompact U :=
  p.image ▸ k.image_of_continuousOn p.cont

theorem union (p : Fit f S U) (q : Fit f T V) (c : IsClosed S) (d : IsClosed T)
    (m : U ∩ V ⊆ f '' (S ∩ T)) : Fit f (S ∪ T) (U ∪ V) := by
  have r {x y} (i : x ∈ S) (j : y ∈ T) (e : f x = f y) : x = y := by
    obtain ⟨z,t,b⟩ := m ⟨p.maps i,e.symm ▸ q.maps j⟩
    exact (p.inj i t.1 b.symm).trans (q.inj t.2 j (b.trans e))
  refine ⟨p.cont.union_of_isClosed q.cont c d,p.bij.union q.bij ?_⟩
  rintro x (i|i) y (j|j) e
  · exact p.inj i j e
  · exact r i j e
  · exact (r j i e.symm).symm
  exact q.inj i j e

theorem glue (p : Fit f S U) (q : Fit g T V) (c : IsClosed S) (d : IsClosed T)
    (e : EqOn f g (S ∩ T)) (m : U ∩ V ⊆ f '' (S ∩ T)) :
    ∃ F, Fit F (S ∪ T) (U ∪ V) ∧ EqOn F f S ∧ EqOn F g T := by
  classical
  let F (x : X) := if x ∈ S then f x else g x
  have a : EqOn F f S := fun _ t => ite_eq_left t
  have b : EqOn F g T := by
    intro x h
    by_cases j : x ∈ S
    · exact (a j).trans (e ⟨j,h⟩)
    exact ite_eq_right j
  exact ⟨F,(p.congr a.symm).union (q.congr b.symm) c d
    (by rw [(a.mono inter_subset_left).image_eq]; exact m),a,b⟩

end Fit
end
end Tame
end

/-! ## Intrexagon.Banks -/
section

/-! # Complementary open sides and their behavior along a shared patch -/
namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}

def LocalSide (U : Set X) (x : X) := ∀ W ∈ 𝓝 x, ∃ D ⊆ W ∩ U,
  IsPreconnected D ∧ D ∈ 𝓝[U] x

structure Bank (S U : Set X) : Prop where
  opened : IsOpen U
  connected : IsPreconnected U
  edge : closure U = U ∪ S
  near : ∀ x ∈ S, LocalSide U x

structure Split (S U V : Set X) : Prop where
  left : Bank S U
  right : Bank S V
  sep : Disjoint U V
  cover : Sᶜ = U ∪ V

theorem Bank.limit (h : Bank S U) : S ⊆ closure U :=
  subset_union_right.trans h.edge.symm.subset

theorem Bank.meet (h : Bank S U) (a : x ∈ S) (m : V ∈ 𝓝 x) : (V ∩ U).Nonempty :=
  mem_closure_iff_nhds.mp (h.limit a) _ m

theorem Split.swap (h : Split S U V) : Split S V U :=
  ⟨h.right,h.left,h.sep.symm,h.cover.trans (union_comm _ _)⟩

theorem Split.closed (h : Split S U V) : IsClosed S :=
  isOpen_compl_iff.mp (h.cover.symm ▸ h.left.opened.union h.right.opened)

theorem Split.miss (h : Split S U V) : Disjoint U S :=
  disjoint_left.mpr fun _ i => h.cover.symm.subset (Or.inl i)

theorem Split.out (h : Split S U V) (m : x ∉ S) : x ∈ U ∨ x ∈ V := h.cover.subset m

theorem Split.opposite (h : Split S U V) : closure U = Vᶜ := by
  rw [h.left.edge]
  refine Subset.antisymm ?_ ?_
  · rintro z (a|a)
    · exact disjoint_left.mp h.sep a
    exact disjoint_right.mp h.swap.miss a
  intro z m
  by_cases n : z ∈ S
  · exact Or.inr n
  exact Or.inl ((h.out n).resolve_right m)

theorem Split.inter (h : Split S U V) : closure U ∩ closure V = S := by
  rw [h.left.edge,h.right.edge,← inter_union_distrib_right,disjoint_iff_inter_eq_empty.mp h.sep,empty_union]

theorem Split.full (h : Split S U V) : closure U ∪ closure V = univ := by
  rw [h.opposite,h.right.edge,union_comm V,← union_assoc,union_right_comm,compl_union_self,univ_union]

theorem Split.either (h : Split S U V) (c : IsPreconnected D) (m : Disjoint D S) :
    D ⊆ U ∨ D ⊆ V :=
  c.subset_or_subset h.left.opened h.right.opened h.sep
    (fun _ t => h.out (disjoint_left.mp m t))

theorem Split.fills (h : Split S U V) (c : IsPreconnected D) (m : Disjoint D S)
    (t : (D ∩ U).Nonempty) : D ⊆ U := by
  obtain ⟨x,i,j⟩ := t
  exact (h.either c m).resolve_right (fun s => disjoint_left.mp h.sep j (s i))

theorem Split.rev (h : Split S I O) (q : Split T U V) (u : O ⊆ V) : U ⊆ I := by
  intro z m
  have t : z ∉ closure O := by
    intro a
    exact (q.swap.opposite.subset (closure_mono u a)) m
  rw [h.swap.opposite] at t
  exact not_not.mp t

theorem Split.clean (h : Split S I O) (q : Split T U V) (u : O ⊆ V)
    (m : x ∈ S) (n : x ∉ T) : x ∈ V :=
  (q.swap.out n).resolve_right (fun i => disjoint_left.mp h.miss (h.rev q u i) m)

theorem Split.germ (h : Split S I O) (q : Split T U V) (u : O ⊆ V)
    (m : x ∈ S) (n : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T) : ∀ᶠ y in 𝓝 x, y ∈ I → y ∈ U := by
  obtain ⟨D,l,c,r⟩ := h.left.near x m {y | y ∈ S ↔ y ∈ T} n
  have w : Disjoint D T := disjoint_left.mpr fun _ t a =>
    disjoint_left.mp h.miss (l t).2 ((l t).1.mpr a)
  obtain ⟨E,g,s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp r
  obtain ⟨y,i,j⟩ := q.left.meet (n.self_of_nhds.mp m) g
  have f := q.fills c w ⟨y,s ⟨i,h.rev q u j⟩,j⟩
  filter_upwards [g] with y t a
  exact f (s ⟨t,a⟩)

theorem Split.less (h : Split S U V) (m : D ⊆ S) (n : (S \ D).Nonempty) :
    IsPreconnected Dᶜ := by
  obtain ⟨z,i,j⟩ := n
  have a : IsPreconnected (U ∪ (S \ D)) :=
    h.left.connected.subset_closure subset_union_left
      (union_subset subset_closure (sdiff_subset.trans h.left.limit))
  have b : IsPreconnected (V ∪ (S \ D)) :=
    h.right.connected.subset_closure subset_union_left
      (union_subset subset_closure (sdiff_subset.trans h.right.limit))
  have e : Dᶜ = (U ∪ (S \ D)) ∪ (V ∪ (S \ D)) := by
    ext x
    have := @m x
    have hc : x ∈ Sᶜ ↔ x ∈ U ∪ V := by rw [h.cover]
    simp only [mem_union,mem_compl_iff,Set.mem_sdiff] at hc ⊢
    tauto
  rw [e]
  exact a.union z (Or.inr ⟨i,j⟩) (Or.inr ⟨i,j⟩) b

end
end Tame.Banks
end

/-! ## Intrexagon.BankCut -/
section

/-! # Three disks on a common rim cut one side into two balls -/
namespace Tame.Banks
open Set Function Topology Filter Metric
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S T U V O I J D A B L R P Q : Set X} {x y : X}

/-- The three panels have a common seam. Their open sides are named
so the old outer side lies outside both of the smaller cells. -/
structure Cut (A B D I O U P V Q : Set X) : Prop where
  first : IsClosed A
  last : IsClosed B
  disk : IsClosed D
  ab : A ∩ D = A ∩ B
  ba : B ∩ D = B ∩ A
  old : Split (A ∪ B) I O
  left : Split (A ∪ D) U P
  right : Split (B ∪ D) V Q
  guard : O ⊆ P
  guard' : O ⊆ Q
  x : (A \ B).Nonempty
  y : (B \ A).Nonempty

namespace Cut
variable (h : Cut A B D I O U P V Q)
include h

theorem swap : Cut B A D I O V Q U P :=
  ⟨h.last,h.first,h.disk,h.ba,h.ab,by rw [union_comm]; exact h.old,h.right,h.left,h.guard',h.guard,h.y,h.x⟩

theorem sub : U ⊆ I := h.old.rev h.left h.guard

theorem outside (m : x ∈ A) (n : x ∉ B) : x ∈ Q :=
  h.old.clean h.right h.guard' (Or.inl m)
    (fun r => n (r.elim id fun k => (h.ab.subset ⟨m,k⟩).2))

theorem inner : U ⊆ Q := by
  have f : Disjoint U (B ∪ D) := disjoint_union_right.mpr
    ⟨h.old.miss.mono h.sub subset_union_right,h.left.miss.mono_right subset_union_right⟩
  obtain ⟨x,i,j⟩ := h.x
  obtain ⟨y,q,u⟩ := h.left.left.meet (Or.inl i) (h.right.right.opened.mem_nhds (h.outside i j))
  exact h.right.swap.fills h.left.left.connected f ⟨y,u,q⟩

theorem apart : Disjoint U (closure V) :=
  disjoint_left.mpr fun _ j m => (h.right.opposite.subset m) (h.inner j)

theorem meet : closure U ∩ closure V = D := by
  have q : A ∩ (B ∪ D) ⊆ D := by
    rw [inter_union_distrib_left,h.ab]
    exact union_subset (h.ab.symm.subset.trans inter_subset_right)
      (h.ab.symm.subset.trans inter_subset_right)
  refine Subset.antisymm ?_ (subset_inter (subset_union_right.trans h.left.left.limit)
    (subset_union_right.trans h.right.left.limit))
  rintro z ⟨m,n⟩
  have a := (h.left.left.edge.subset m).resolve_left (disjoint_right.mp h.apart n)
  have b := (h.right.left.edge.subset n).resolve_left (disjoint_right.mp h.swap.apart m)
  exact a.elim (fun x => q ⟨x,b⟩) id

theorem fence (i : x ∈ A) (n : x ∉ B) : x ∉ closure (I ∩ P) := by
  have z : x ∉ D := fun m => n (h.ab.subset ⟨i,m⟩).2
  have t : ∀ᶠ y in 𝓝 x, y ∈ A ∪ B ↔ y ∈ A ∪ D := by
    filter_upwards [h.last.isOpen_compl.mem_nhds n,h.disk.isOpen_compl.mem_nhds z] with y k m
    exact (or_iff_left k).trans (or_iff_left m).symm
  have g := h.old.germ h.left h.guard (Or.inl i) t
  intro e
  obtain ⟨y,f,r,s⟩ := mem_closure_iff_nhds.mp e _ g
  exact disjoint_left.mp h.left.sep (f r) s

theorem residual : I ∩ P ∩ Q = ∅ := by
  let W := I ∩ P ∩ Q
  have o : IsOpen W := (h.old.left.opened.inter h.left.right.opened).inter h.right.right.opened
  have c : IsPreconnected (A ∩ B)ᶜ :=
    h.old.less (inter_subset_left.trans subset_union_left) (by
      obtain ⟨x,m,n⟩ := h.x
      exact ⟨x,Or.inl m,fun k => n k.2⟩)
  have z : closure W ∩ (A ∩ B)ᶜ ⊆ W := by
    rintro x ⟨m,n⟩
    have i : x ∉ A := fun r => h.fence r (fun t => n ⟨r,t⟩) (closure_mono inter_subset_left m)
    have j : x ∉ B := fun r => h.swap.fence r (fun t => n ⟨t,r⟩)
      (closure_mono (show W ⊆ I ∩ Q from fun _ e => ⟨e.1.1,e.2⟩) m)
    have l : x ∉ D := by
      intro k
      have t : ∀ᶠ y in 𝓝 x, y ∈ A ∪ D ↔ y ∈ B ∪ D := by
        filter_upwards [h.first.isOpen_compl.mem_nhds i,h.last.isOpen_compl.mem_nhds j] with y a b
        exact (or_iff_right a).trans (or_iff_right b).symm
      have g := h.left.swap.germ h.right h.inner (Or.inr k) t
      obtain ⟨y,f,⟨_,p⟩,q⟩ := mem_closure_iff_nhds.mp m _ g
      exact disjoint_left.mp h.right.sep (f p) q
    have s := (h.old.left.edge.subset (closure_mono
      (inter_subset_left.trans inter_subset_left) m)).resolve_right (not_or.mpr ⟨i,j⟩)
    exact ⟨⟨s,(h.left.right.edge.subset (closure_mono
      (inter_subset_left.trans inter_subset_right) m)).resolve_right (not_or.mpr ⟨i,l⟩)⟩,
      (h.right.right.edge.subset (closure_mono inter_subset_right m)).resolve_right
        (not_or.mpr ⟨j,l⟩)⟩
  by_contra n
  obtain ⟨x,i⟩ := Set.nonempty_iff_ne_empty.mpr n
  have f := Poly.fills c (U := W)
    ⟨x,fun k => disjoint_left.mp h.old.miss i.1.1 (Or.inl k.1),i⟩ z
    (fun _ m => mem_nhdsWithin_of_mem_nhds (o.mem_nhds m.2))
  obtain ⟨y,j,k⟩ := h.x
  exact disjoint_left.mp h.old.miss (f (show y ∉ A ∩ B from fun l => k l.2)).1.1 (Or.inl j)

theorem cover : closure U ∪ closure V = closure I := by
  refine Subset.antisymm (union_subset (closure_mono h.sub) (closure_mono h.swap.sub)) ?_
  intro z m
  by_cases a : z ∈ closure U
  · exact Or.inl a
  by_cases b : z ∈ closure V
  · exact Or.inr b
  have p : z ∈ P := not_not.mp (fun n => a (h.left.opposite.symm.subset n))
  have q : z ∈ Q := not_not.mp (fun n => b (h.right.opposite.symm.subset n))
  rcases h.old.left.edge.subset m with i|i
  · exact (notMem_empty z (h.residual.subset ⟨⟨i,p⟩,q⟩)).elim
  exact i.imp (fun t => h.left.left.limit (Or.inl t)) (fun t => h.right.left.limit (Or.inl t))

end Cut

end
end Tame.Banks
end

/-! ## Intrexagon.PolyPair -/
section

/-! # Two squares joined on their common rim -/
namespace Tame.Square
open WeakSakuma Turnover Poly
noncomputable section

def radial (t : ℝ) (y : Plane) : Plane := pairClip (2:ℝ)⁻¹ (1-t) y

theorem radial_spec {r : ℝ} {y : Plane} (h : 1/2 ≤ r) (k : r ≤ 1) (m : y ∈ Poly.edge) :
    ‖radial r y‖ = r ∧ annDir (radial r y) = y := by
  have n := sub_nonneg.mpr k
  have p : ‖radial r y‖ = r := by
    rw [radial,pairClip_norm (inv_pos.mpr zero_lt_two) n,edge_iff.mp m]
    exact (congrArg (clip (2:ℝ)⁻¹ (1-r)) (ann_boundary h k).symm).trans (clip_back zero_lt_two n r)
  refine ⟨p,?_⟩
  rw [annDir,p,radial]
  simpa only [inv_inv] using pairClip_back (inv_pos.mpr zero_lt_two) n y

end
end Tame.Square

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type*} {S : Set ι} {u : ι → ℝ} {v : ι → Plane} {w : ι → Y}

theorem Writes.clip (a : Writes S w u) (k : ℝ) {g : ι → ℝ} (b : Writes S w g) :
    Writes S w (fun i => Turnover.clip k (u i) (g i)) :=
  (b.sub a).mx ((b.add a).mn (b.mul k))

theorem Writes.pairClip (a : Writes S w u) (k : ℝ) (b : Writes S w v) :
    Writes S w (fun i => Turnover.pairClip k (u i) (v i)) :=
  (a.clip k b.fst).prod (a.clip k b.snd)

end

structure Pair (d g : Plane → R3) : Prop where
  a : Disk d
  b : Disk g
  eq : EqOn d g edge
  dis : Disjoint (d '' inner) (g '' inner)

variable {d g : Plane → R3} {x y : Plane}

theorem Pair.symm (p : Pair d g) : Pair g d := ⟨p.b,p.a,p.eq.symm,p.dis.symm⟩

theorem Pair.same_rim (p : Pair d g) : d ∘ WeakSakuma.rim = g ∘ WeakSakuma.rim :=
  funext fun _ => p.eq (mem_range_self _)

theorem Pair.hit (p : Pair d g) (a : x ∈ slab) (b : y ∈ slab) :
    d x = g y ↔ x = y ∧ x ∈ edge := by
  constructor
  · intro h
    rcases slab_cases a with l|k
    · rcases slab_cases b with m|j
      · exact (disjoint_left.mp p.dis ⟨x,l,rfl⟩ ⟨y,m,h.symm⟩).elim
      have t := p.a.inj a b (h.trans (p.eq j).symm)
      exact ⟨t,t.symm ▸ j⟩
    exact ⟨p.b.inj a b ((p.eq k).symm.trans h),k⟩
  rintro ⟨rfl,k⟩
  exact p.eq k

theorem Pair.miss (p : Pair d g) : Disjoint (d '' inner) (g '' slab) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,a,rfl⟩ ⟨y,b,e⟩
  exact (inner_iff.mp a).ne (edge_iff.mp (((p.hit (inner_slab a) b).mp e.symm).2))

theorem Pair.planes (p : Pair d g) : FlatCover (d '' slab ∪ g '' slab) 2 :=
  p.a.planes.union p.b.planes

/-- The height of a shell is constant on the inner half-square. -/
def height (x : Plane) : ℝ := min 1 (2*(1-‖x‖))
def halfShell (e : ℝ) (x : Plane) : R3 := (e * height x,annDir x)

theorem height_nonneg (a : x ∈ slab) : 0 ≤ height x :=
  le_min zero_le_one (mul_nonneg (by norm_num) (sub_nonneg.mpr a))

theorem height_zero (a : x ∈ edge) : height x = 0 := by simp [height,edge_iff.mp a]

theorem height_pos (a : x ∈ inner) : 0 < height x :=
  lt_min zero_lt_one (mul_pos (by norm_num) (sub_pos.mpr (inner_iff.mp a)))

theorem half_eq {e : ℝ} (a : x ∈ edge) : halfShell e x = (0,x) := by
  simp [halfShell,height_zero a,annDir_one (edge_iff.mp a)]

theorem height_one : height x = 1 ↔ ‖x‖ ≤ 1/2 := by
  rw [height,min_eq_left_iff,← div_le_iff₀' zero_lt_two,le_sub_comm,sub_half]

theorem height_unique (h : height x = height y) (t : annDir x = annDir y) : x = y := by
  by_cases e : height x = 1
  · rw [ann_small (height_one.mp e),ann_small (height_one.mp (h.symm.trans e))] at t
    exact (smul_right_inj two_ne_zero).mp t
  have val {z : Plane} (j : height z ≠ 1) : height z = 2*(1-‖z‖) :=
    (min_choice _ _).resolve_left j
  rw [val (fun g => e (h.trans g)),val e] at h
  exact annDir_inj (sub_right_injective (mul_left_cancel₀ two_ne_zero h)) t

theorem half_disk {e : ℝ} (k : e ≠ 0) : Disk (halfShell e) := by
  have w := Writes.ident slab id
  have a := (Writes.const slab id (1:ℝ)).sub w.norm2
  refine ⟨Continuous.continuousOn ?_,fun x _ y _ h =>
    height_unique (mul_left_cancel₀ k (congrArg Prod.fst h)) (congrArg Prod.snd h),?_⟩
  · unfold halfShell height
    exact (continuous_const.mul (continuous_const.min (continuous_const.mul
      (continuous_const.sub continuous_id.norm)))).prodMk annDir_cont
  exact (((Writes.const slab id (1:ℝ)).mn (a.mul 2)).mul e).prod
    (a.pairClip 2 w)

abbrev up := halfShell 1
abbrev down := halfShell (-1)

theorem hemispheres : Pair up down := by
  refine ⟨half_disk one_ne_zero,half_disk (neg_ne_zero.mpr one_ne_zero),
    fun x m => (half_eq m).trans (half_eq m).symm,disjoint_left.mpr ?_⟩
  rintro _ ⟨x,h,rfl⟩ ⟨y,k,l⟩
  have q : (-1:ℝ)*height y = 1*height x := congrArg Prod.fst l
  linarith [height_pos h,height_pos k]

end
end Tame.Poly
end

/-! ## Intrexagon.PolyHemis -/
section

/-! # The two closed hemispheres cover the unit sphere -/
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

theorem half_mem {x : Plane} (a : x ∈ slab) {e : ℝ} (h : |e| = 1) : halfShell e x ∈ cube := by
  rw [cube_iff,halfShell,Prod.norm_mk,Real.norm_eq_abs,abs_mul,h,one_mul,
    abs_of_nonneg (height_nonneg a)]
  rcases le_total (1/2) ‖x‖ with t|t
  · rw [annDir_norm t a,height,max_eq_right (min_le_left _ _)]
  rw [ann_small t,norm_smul_of_nonneg zero_le_two,height_one.mpr t,
    max_eq_left ((le_div_iff₀' zero_lt_two).mp t)]

theorem height_lift {a : ℝ} {y : Plane} (b : 0 ≤ a) (t : max a ‖y‖ = 1) :
    ∃ x ∈ slab, height x = a ∧ annDir x = y := by
  obtain ⟨p,r⟩ := max_le_iff.mp t.le
  rcases max_choice a ‖y‖ with j|j
  · have u : ‖(1/2:ℝ) • y‖ ≤ 1/2 := by
      rw [norm_smul_of_nonneg (half_pos zero_lt_one).le]
      exact mul_le_of_le_one_right (half_pos zero_lt_one).le r
    exact ⟨_,u.trans (half_le_self zero_le_one),
      (height_one.mpr u).trans (t.symm.trans j),
      by rw [ann_small u,smul_smul,mul_div_cancel₀ _ two_ne_zero,one_smul]⟩
  have lo : 1/2 ≤ 1-a/2 := le_sub_comm.mpr (by
    rw [sub_half]; exact div_le_div_of_nonneg_right p zero_le_two)
  have hi := sub_le_self (1:ℝ) (div_nonneg b zero_le_two)
  obtain ⟨m,e⟩ := Square.radial_spec (y := y) lo hi (edge_iff.mpr (j.symm.trans t))
  exact ⟨_,m.trans_le hi,by rw [height,m,sub_sub_cancel,mul_div_cancel₀ _ two_ne_zero,min_eq_right p],e⟩

theorem cover_cube : cube = up '' slab ∪ down '' slab := by
  apply Subset.antisymm
  · intro z a
    rw [cube_iff,Prod.norm_def,Real.norm_eq_abs] at a
    obtain ⟨x,b,h,t⟩ := height_lift (abs_nonneg _) a
    rcases le_total 0 z.1 with m|m
    · exact Or.inl ⟨x,b,Prod.ext (by change 1 * height x = _; rw [one_mul,h,abs_of_nonneg m]) t⟩
    exact Or.inr ⟨x,b,Prod.ext (by change -1 * height x = _; rw [neg_one_mul,h,abs_of_nonpos m,neg_neg]) t⟩
  rintro _ (⟨x,b,rfl⟩|⟨x,b,rfl⟩) <;> exact half_mem b (by norm_num)

theorem cube_connected : IsPreconnected cube := by
  rw [cover_cube]
  have a := (slab_convex.isPreconnected.image _ hemispheres.a.cont)
  have b := (slab_convex.isPreconnected.image _ hemispheres.b.cont)
  have t : rim 0 ∈ edge := mem_range_self _
  exact a.union (up (rim 0)) (mem_image_of_mem up (rim_subset_slab t))
    ⟨_,rim_subset_slab t,(hemispheres.eq t).symm⟩ b

theorem cube_compact : IsCompact cube := isCompact_sphere _ _

variable {f : R3 → R3} {d g d' g' : Plane → R3}

theorem Disk.transfer (p : Disk d) (q : Disk g)
    (e : ∀ x ∈ slab, f (d x) = g x) :
    ContinuousOn f (d '' slab) ∧ Form (d '' slab) f := by
  constructor
  · have := isCompact_iff_compactSpace.mp slab_compact
    have i := (continuousOn_iff_continuous_domRestrict.mp p.cont).isClosedEmbedding
      (fun x y h => Subtype.ext (p.inj x.property y.property h))
    rw [← range_domRestrict,← image_univ]
    apply i.isEmbedding.isInducing.continuousOn_image_iff.mpr
    rw [show f ∘ slab.domRestrict d = slab.domRestrict g from funext (fun x => e _ x.property)]
    exact (continuousOn_iff_continuous_domRestrict.mp q.cont).continuousOn
  exact inverse_map (p.inverse.trans q.pl) e

theorem Pair.map_on (p : Pair d g) (q : Pair d' g') :
    ∃ f : R3 → R3, (∀ x ∈ slab, f (d x) = d' x) ∧ (∀ x ∈ slab, f (g x) = g' x) := by
  classical
  let F (y z : R3) := (∃ x ∈ slab, d x = y ∧ z = d' x) ∨ (∃ x ∈ slab, g x = y ∧ z = g' x)
  let f (y) := if t : ∃ z, F y z then t.choose else 0
  have t (y z) (a : F y z) : F y (f y) := by
    have h : ∃ z, F y z := ⟨z,a⟩
    rw [show f y = h.choose from dite_eq_left h]
    exact h.choose_spec
  refine ⟨f,fun x a => ?_,fun x a => ?_⟩
  · rcases t _ _ (show F (d x) (d' x) from Or.inl ⟨x,a,rfl,rfl⟩) with ⟨y,b,h,l⟩|⟨y,b,h,l⟩
    · exact l.trans (congrArg d' (p.a.inj b a h))
    obtain ⟨rfl,k⟩ := (p.symm.hit b a).mp h
    exact l.trans (q.eq k).symm
  rcases t _ _ (show F (g x) (g' x) from Or.inr ⟨x,a,rfl,rfl⟩) with ⟨y,b,h,l⟩|⟨y,b,h,l⟩
  · obtain ⟨rfl,k⟩ := (p.hit b a).mp h
    exact l.trans (q.eq k)
  exact l.trans (congrArg g' (p.b.inj b a h))

theorem Pair.transport (p : Pair d g) (q : Pair d' g')
    (e : ∀ x ∈ slab, f (d x) = d' x) (t : ∀ x ∈ slab, f (g x) = g' x) :
    ContinuousOn f (d '' slab ∪ g '' slab) ∧ Form (d '' slab ∪ g '' slab) f ∧
    InjOn f (d '' slab ∪ g '' slab) ∧ f '' (d '' slab ∪ g '' slab) = d' '' slab ∪ g' '' slab := by
  obtain ⟨a,h⟩ := p.a.transfer q.a e
  obtain ⟨b,l⟩ := p.b.transfer q.b t
  refine ⟨a.union_of_isClosed b p.a.compact.isClosed p.b.compact.isClosed,h.join l,?_,?_⟩
  · rintro _ (⟨x,m,rfl⟩|⟨x,m,rfl⟩) _ (⟨y,n,rfl⟩|⟨y,n,rfl⟩) k
    · rw [e _ m,e _ n] at k
      exact congrArg d (q.a.inj m n k)
    · rw [e _ m,t _ n] at k
      exact (p.hit m n).mpr ((q.hit m n).mp k)
    · rw [t _ m,e _ n] at k
      exact (p.symm.hit m n).mpr ((q.symm.hit m n).mp k)
    rw [t _ m,t _ n] at k
    exact congrArg g (q.b.inj m n k)
  rw [image_union,image_image,image_image]
  exact congrArg₂ (· ∪ ·) (image_congr fun x m => e x m) (image_congr fun x m => t x m)

end
end Tame.Poly
end

end
