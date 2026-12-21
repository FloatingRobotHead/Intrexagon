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
public import Intrexagon.Topology.Part02

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## LineJoinAccess -/
section

/-!
# Collinear limits and lateral access

The selections in a limiting cluster are labelled in the six-point
model. Transfer the planar access statements to arbitrary real lifts of
the same spatial points, then reserve two labels for straddling contacts.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other}

theorem Lateral.cross_access (B : c.Lateral) {t : ℝ} (ac : c.across (K.curve t)) :
    (∀ᶠ u in 𝓝 t, K.curve u ∈ A.P) ∧
      (∃ᶠ u in 𝓝 t, B.F (K.curve u) < B.d) ∧ (∃ᶠ u in 𝓝 t, B.d < B.F (K.curve u)) := by
  obtain ⟨on,inactive,s,X,eq,hx,_,str⟩ := ac
  have cp := listed_closed A.pin.listed
  have ht : K.curve t ∈ A.P := by
    rw [← eq]
    exact interior_subset (s := K.curve ⁻¹' A.P) str.1
  have inside : t ∈ interior (K.curve ⁻¹' A.P) :=
    flat_of_inactive cp ht inactive
  obtain ⟨_,neg,pos⟩ := Triangle.straddle_access (B.zero _ hx)
    (show B.F (K.curve s) = B.d by rw [eq]; exact B.zero _ on) B.nontrivial str
  exact ⟨mem_interior_iff_mem_nhds.mp inside,
    transfer_often (R := fun y => B.F y < B.d) eq neg,
    transfer_often (R := fun y => B.d < B.F y) eq pos⟩

namespace Lateral
variable (B : c.Lateral)

def height (t : ℝ) : ℝ := B.F (K.curve t) - B.d

theorem continuous : Continuous B.height :=
  (B.F.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const

theorem small_values {t : ℝ} (ac : c.across (K.curve t))
    (U : Set ℝ) (hu : U ∈ 𝓝 t) (v : ℝ) :
    ∀ᶠ r : ℝ in 𝓝 0, ∃ s ∈ U, K.curve s ∈ A.P ∧ B.height s = r*v := by
  obtain ⟨near,neg,pos⟩ := B.cross_access ac
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu near)
  obtain ⟨p,lt,hp⟩ := (neg.and_eventually (Ioo_mem_nhds ha hb)).exists
  obtain ⟨q,gt,hq⟩ := (pos.and_eventually (Ioo_mem_nhds ha hb)).exists
  have cv : Tendsto (fun r : ℝ => r*v) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.mul (continuous_const (y := v))).tendsto (0 : ℝ)
  filter_upwards [cv.eventually (Ioo_mem_nhds (sub_neg.mpr lt) (sub_pos.mpr gt))] with r hr
  obtain ⟨s,hs,hit⟩ := isPreconnected_Ioo.intermediate_value hp hq B.continuous.continuousOn
    (show r*v ∈ Icc (B.height p) (B.height q) from ⟨hr.1.le,hr.2.le⟩)
  exact ⟨s,(sub hs).1,(sub hs).2,hit⟩

end Lateral

theorem Lateral.off_access (B : c.Lateral) {t : ℝ}
    (cl : t ∈ closure (interior (K.curve ⁻¹' A.P) \ K.curve ⁻¹' through K c.l)) :
    ∃ᶠ v in 𝓝 t, K.curve v ∈ A.P ∧ B.F (K.curve v) ≠ B.d := by
  intro never
  obtain ⟨v,bad,inside,off⟩ := mem_closure_iff_nhds.mp cl _ never
  have on : K.curve v ∈ A.P := interior_subset (s := K.curve ⁻¹' A.P) inside
  exact bad ⟨on,fun e => off (B.exact_on _ on e)⟩

theorem Lateral.one_access (B : c.Lateral) (free : c.freeLine)
    {t : ℝ} (u : Fin 6) (eq : K.curve (c.t u) = K.curve t)
    (first : K.curve t ≠ K.curve (c.t (modelToCyclic c.i)))
    (second : K.curve t ≠ K.curve (c.t (modelToCyclic c.j))) :
    ∃ᶠ v in 𝓝 t, K.curve v ∈ A.P ∧ B.F (K.curve v) ≠ B.d := by
  apply transfer_often (R := fun y => y ∈ A.P ∧ B.F y ≠ B.d) eq
  have hi : u ≠ modelToCyclic c.i := fun e => first (eq.symm.trans (congrArg (K.curve ∘ c.t) e))
  have hj : u ≠ modelToCyclic c.j := fun e => second (eq.symm.trans (congrArg (K.curve ∘ c.t) e))
  exact B.off_access (free.2.2 u hi hj)

theorem Lateral.unit_in_plane (B : c.Lateral)
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (eqn : A.P = {x | H x = d}) :
    ∃ n : Space, H n = 0 ∧ B.F n = 1 := by
  obtain ⟨p,on,ne⟩ := B.nontrivial
  have h0 := c.on_plane 0
  rw [eqn] at h0 on
  refine ⟨(B.F p-B.d)⁻¹ • (p-K.curve (c.t 0)),?_,?_⟩
  · rw [map_smul,map_sub,show H p = d from on,show H (K.curve (c.t 0)) = d from h0,
      sub_self,smul_zero]
  · rw [map_smul,map_sub,B.vanishes,smul_eq_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne)]

theorem line_station (K : Knot) (l : LineParam) :
    ∃ D : Space →ₗ[ℝ] ℝ, Set.InjOn D (through K l) := by
  have nz : l.2.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  obtain ⟨D,hD⟩ := Module.Projective.exists_dual_eq_one ℝ nz
  refine ⟨D,?_⟩
  intro x hx y hy eq
  have diff : x-y ∈ Submodule.span ℝ {l.2.val} := by
    simpa only [sub_sub_sub_cancel_right] using
      (Submodule.span ℝ {l.2.val}).sub_mem
        (show x-K.curve l.1 ∈ _ from hx) (show y-K.curve l.1 ∈ _ from hy)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp diff
  have z := congrArg D hr
  rw [map_smul,map_sub,eq,sub_self,hD,smul_eq_mul,mul_one] at z
  rw [z,zero_smul] at hr
  exact sub_eq_zero.mp hr.symm

private theorem one_left (i j r s : Fin 5) (ij : i ≠ j) (rs : r ≠ s)
    (ri : r ≠ i) (rj : r ≠ j) (si : s ≠ i) (sj : s ≠ j) :
    ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧
      ∀ b : Fin 5, b ≠ k → b ≠ i → b ≠ j → b = r ∨ b = s := by
  let S : Finset (Fin 5) := {i,j,r,s}
  have size : S.card = 4 := by
    simp [S,ij,rs,ri.symm,rj.symm,si.symm,sj.symm]
  have one : Sᶜ.card = 1 := by simp [Finset.card_compl,size]
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp one
  have mem : k ∉ S := Finset.mem_compl.mp (by rw [hk]; simp)
  simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at mem
  refine ⟨k,mem.1,mem.2.1,?_⟩
  intro b bk bi bj
  have h : b ∉ Sᶜ := by rw [hk]; simpa using bk
  have mem : b ∈ S := by simpa only [Finset.mem_compl,not_not] using h
  simpa [S,bi,bj] using mem

theorem two_across (free : c.freeLine) {p : Fin 5 → ℝ} {i j : Fin 5}
    (cover : ∀ u : Fin 6, ∃ b, K.curve (p b) = K.curve (c.t u))
    (ij : i ≠ j)
    (hi : K.curve (p i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (p j) = K.curve (c.t (modelToCyclic c.j))) :
    ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧
      ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)) := by
  obtain ⟨v,w,ne,av,aw⟩ := free.2.1
  rw [c.frame_points,c.frame_points] at ne
  rw [c.frame_points] at av aw
  obtain ⟨r,hr⟩ := cover (Split.frameIndex v)
  obtain ⟨s,hs⟩ := cover (Split.frameIndex w)
  rw [← hr] at av
  rw [← hs] at aw
  rw [← hr,← hs] at ne
  obtain ⟨_,si,sj⟩ := c.limiting_signs
  have ai : K.curve (p i) ∈ K.activeImage A.P := by
    rw [hi]; exact side_active (listed_closed A.pin.listed) E (c.on_plane _) si
  have aj : K.curve (p j) ∈ K.activeImage A.P := by
    rw [hj]; exact side_active (listed_closed A.pin.listed) E (c.on_plane _) sj
  have rs : r ≠ s := fun e => ne (congrArg (K.curve ∘ p) e)
  obtain ⟨k,ki,kj,others⟩ := one_left i j r s ij rs
    (fun e => av.2.1 (e.symm ▸ ai)) (fun e => av.2.1 (e.symm ▸ aj))
    (fun e => aw.2.1 (e.symm ▸ ai)) (fun e => aw.2.1 (e.symm ▸ aj))
  refine ⟨k,ki,kj,?_⟩
  intro b bk bi bj
  rcases others b bk bi bj with rfl|rfl
  · exact av
  · exact aw

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## MovingMarkerScale -/
section

/-!
# Pinned lateral recovery

When a marker approaches the exceptional contact, its distance to
the original curve parameter at that contact need have no uniform lower
bound. Realize every sufficiently close planar point off the limiting
line at this position. Two straddling contacts supply the residual
lateral coordinates. Both selected positions stay fixed.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster.Lateral
open Set Filter Topology Realization Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other} (B : c.Lateral)
  {p : Fin 5 → ℝ} {i j k : Fin 5}

theorem pinned_scale (h : Fin 5 → ℝ) (n : Space) (hi : h i = 0) (hj : h j = 0)
    (ki : k ≠ i) (kj : k ≠ j)
    (plane : ∀ b, K.curve (p b) ∈ A.P) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (V : Set (Fin 5 → Space))
    (hu : U ∈ 𝓝 p) (hv : V ∈ 𝓝 (fun b => K.curve (p b) + h b • n)) :
    ∀ᶠ s in 𝓝 (p k), K.curve s ∈ A.P → B.F (K.curve s) ≠ B.d →
    ∃ (r : ℝ) (v : Fin 5 → ℝ), r ≠ 0 ∧ v ∈ U ∧ v i = p i ∧ v j = p j ∧ v k = s ∧
      (∀ b, K.curve (v b) ∈ A.P) ∧
      (fun b => scale B.F B.d n r⁻¹ (K.curve (v b))) ∈ V := by
  -- Openness allows a nonzero target height at the moving contact.
  -- Its actual height then determines the common scale.
  let w (z : ℝ) := Function.update h k z
  let W (q : ℝ × (Fin 5 → ℝ)) (b) :=
    K.curve (q.2 b) + (w q.1 b - B.height (q.2 b)) • n
  have zero (b) : B.height (p b) = 0 := sub_eq_zero.mpr (line b)
  have cw : Continuous (fun z => w z) := continuous_const.update k continuous_id
  have c : Continuous W := by
    have a := K.continuous
    have b := B.continuous
    unfold W
    fun_prop
  have m : W ⁻¹' V ∈ 𝓝 (h k,p) :=
    (c.tendsto (h k,p)) (show V ∈ 𝓝 (W (h k,p)) by simpa [W,w,zero] using hv)
  obtain ⟨D,d,U',u,su⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨z,dz,nz⟩ := mem_closure_iff_nhds.mp (dense_compl_singleton (0:ℝ) (h k)) _ d
  have hk : w z k ≠ 0 := by rw [show w z k = z from Function.update_self ..]; exact nz
  obtain ⟨δ,hd,near⟩ := Metric.mem_nhds_iff.mp (inter_mem hu u)
  let r (s) := B.height s / w z k
  have lim : Tendsto r (𝓝 (p k)) (𝓝 0) := by
    simpa only [zero,zero_div] using (B.continuous.tendsto (p k)).div_const (w z k)
  have joint : ∀ᶠ s in 𝓝 (p k), ∀ b, K.curve s ∈ A.P →
      ∃ y, dist y (p b) < δ ∧ K.curve y ∈ A.P ∧ (b = i ∨ b = j → y = p b) ∧
        (b = k → y = s) ∧ B.height y = r s * w z b := by
    refine eventually_all.mpr fun b => ?_
    by_cases bk : b = k
    · subst b
      filter_upwards [Metric.ball_mem_nhds (p k) hd] with s ds ins
      exact ⟨s,ds,ins,fun e => (e.elim ki kj).elim,fun _ => rfl,(div_mul_cancel₀ _ hk).symm⟩
    by_cases fixed : b = i ∨ b = j
    · have hz : w z b = 0 := (Function.update_of_ne bk ..).trans
        (fixed.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj))
      exact Eventually.of_forall fun s _ =>
        ⟨p b,by simpa,plane b,fun _ => rfl,fun e => (bk e).elim,by rw [zero,hz,mul_zero]⟩
    have both := ac b bk (fun e => fixed (.inl e)) (fun e => fixed (.inr e))
    filter_upwards [lim.eventually (B.small_values both _ (Metric.ball_mem_nhds (p b) hd) (w z b))]
      with s hit _
    obtain ⟨y,dist,hp,eq⟩ := hit
    exact ⟨y,dist,hp,fun e => (fixed e).elim,fun e => (bk e).elim,eq⟩
  filter_upwards [joint] with s all ins ns
  choose v dv mv same fixedk hit using fun b => all b ins
  have rn : r s ≠ 0 := div_ne_zero (sub_ne_zero.mpr ns) hk
  obtain ⟨vu,vu'⟩ := near (show v ∈ Metric.ball p δ from (dist_pi_lt_iff hd).mpr dv)
  refine ⟨r s,v,rn,vu,same i (.inl rfl),same j (.inr rfl),fixedk k rfl,mv,?_⟩
  have eq : (fun b => scale B.F B.d n (r s)⁻¹ (K.curve (v b))) = W (z,v) := by
    funext b
    change K.curve (v b) + (((r s)⁻¹ - 1) * B.height (v b)) • n =
      K.curve (v b) + (w z b - B.height (v b)) • n
    rw [hit,sub_mul,one_mul,inv_mul_cancel_left₀ rn]
  rw [eq]
  exact su ⟨dz,vu'⟩

end
end Tame.Ray.Box.ScaleArray.Cluster.Lateral
end

/-! ## PicEqSpan -/
section

/-! A limiting frame that does not collapse to a line supplies the span
needed for the strict pentagon test, for any off-plane marker. -/
namespace Tame.Ray.Box
noncomputable section

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem rank_two {rev : Bool} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Triangle.Pentagon (K.curve ∘ fiveTimes c.t rev)) (ne : ¬ c.exception) :
    Triangle.StrictAt (K.curve ∘ fiveTimes c.t rev) M := by
  have on (j) : H (K.curve (c.t j)) = d := by
    have h := c.on_plane j
    rw [eqn] at h
    exact h
  obtain ⟨diff,fg,gf⟩ := c.line_cases.resolve_left ne
  refine ⟨pen,?_⟩
  simp only [Function.comp_apply,curve_fiveTimes]
  cases rev
  · exact Arc.span_triangle (on 0) (on 3) (on 4) off diff fg
  · exact Arc.span_triangle (on 0) (on 4) (on 3) off diff.symm gf

end ScaleArray.Cluster
end
end Tame.Ray.Box
end

/-! ## LineJoin -/
section

/-!
# Retaining both signed contacts in a genuine pentagon on the knot

For either station order, the model equations, sparsity and the
boundary exclusions supply every hypothesis of the planar recovery
theorem. The extra point M can be any point outside the plane.
-/
namespace Tame.Triangle
open Set Filter Topology

def NarrowApprox (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space)
    (p : Fin 5 → ℝ) (i j : Fin 5) (B : ℝ) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ v ∈ U, v i = p i ∧ v j = p j ∧
    (∀ b, H (K.curve (v b)) = d) ∧ NarrowAt (K.curve ∘ v) M B

end Tame.Triangle

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem five_cover (rev : Bool) (u : Fin 6) :
    ∃ b, K.curve (fiveTimes c.t rev b) = K.curve (c.t u) := by
  have covers : ∀ (r : Bool) (i : Fin 6), ∃ b, fiveIdx r b = if i = 1 then 0 else i := by
    decide
  obtain ⟨b,hb⟩ := covers rev u
  refine ⟨b,?_⟩
  rw [curve_fiveTimes,hb]
  split
  · next e => rw [e,c.collapse]
  · rfl

theorem five_on {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (eqn : A.P = {x | H x = d})
    (rev : Bool) (b : Fin 5) : H (K.curve (fiveTimes c.t rev b)) = d := by
  rw [curve_fiveTimes]
  have h := c.on_plane (fiveIdx rev b)
  rw [eqn] at h
  exact h

open Triangle
variable {B₀ : ℝ}

/-- At either station order, the other two transverse contacts can be
chosen for *any* sufficiently close off-line value at the free position. -/
theorem Lateral.pinned {c : A.Cluster m n E a other} (B : c.Lateral)
    {p : Fin 5 → ℝ} {i j k : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Narrow (K.curve (p 0)) (K.curve (p 1)) (K.curve (p 2)) (K.curve (p 3)) (K.curve (p 4)) B₀) (ord : FiveOrder p)
    (plane : ∀ b, H (K.curve (p b)) = d) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ s in 𝓝 (p k), K.curve s ∈ A.P → B.F (K.curve s) ≠ B.d →
    ∃ v ∈ U, v i = p i ∧ v j = p j ∧ v k = s ∧
      (∀ b, H (K.curve (v b)) = d) ∧ NarrowAt (K.curve ∘ v) M B₀ := by
  obtain ⟨n,hn,xn⟩ := B.unit_in_plane eqn
  obtain ⟨D,inj⟩ := line_station K c.l
  have on (b) : K.curve (p b) ∈ A.P := by rw [eqn]; exact plane b
  have mem (b) := B.exact_on _ (on b) (line b)
  have separate {r s : Fin 5} (diff : r ≠ s) : D (K.curve (p r)) ≠ D (K.curve (p s)) :=
    fun e => diff (ord.injective K (inj (mem r) (mem s) e))
  have sep : D (K.curve (p 2) - K.curve (p 0)) ≠ 0 := by
    rw [map_sub]; exact sub_ne_zero.mpr (separate (by decide))
  obtain ⟨h,hi,hj,strict⟩ := lift_narrow (K.curve ∘ p) (B := B₀) (i := i) (j := j)
    pen plane line off hn xn sep (separate ij)
  let Q := fun b => K.curve (p b) + h b • n
  let V := {P : Fin 5 → Space | (∀ b, H (P b)=d) → NarrowAt P M B₀}
  have hv : V ∈ 𝓝 Q := strict.open_in_plane off
  filter_upwards [B.pinned_scale h n hi hj ki kj on line ac U V hu hv] with s pick ins nz
  obtain ⟨r,v,pr,vu,vi,vj,vk,pv,res⟩ := pick ins nz
  have orig (b) : H (K.curve (v b)) = d := by
    have h := pv b
    rw [eqn] at h
    exact h
  exact ⟨v,vu,vi,vj,vk,orig,NarrowAt.undo (P := K.curve ∘ v)
    (X := B.F) (a := B.d) res orig off hn xn pr⟩

theorem narrow_approx {rev : Bool} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Narrow (K.curve (fiveTimes c.t rev 0)) (K.curve (fiveTimes c.t rev 1)) (K.curve (fiveTimes c.t rev 2)) (K.curve (fiveTimes c.t rev 3)) (K.curve (fiveTimes c.t rev 4)) B₀)
    (ord : Triangle.FiveOrder (fiveTimes c.t rev)) (ij : i ≠ j)
    (hi : K.curve (fiveTimes c.t rev i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (fiveTimes c.t rev j) = K.curve (c.t (modelToCyclic c.j))) :
    Triangle.NarrowApprox K H d M (fiveTimes c.t rev) i j B₀ := by
  by_cases exc : c.exception
  case neg =>
    exact fun _ h => ⟨_,mem_of_mem_nhds h,rfl,rfl,c.five_on eqn rev,⟨pen,(c.rank_two (rev:=rev) eqn off ⟨pen.choose⟩ exc).2⟩⟩
  have free := c.free_of_exception exc
  obtain ⟨B⟩ := c.lateral free
  let p := fiveTimes c.t rev
  have line (b) : B.F (K.curve (p b)) = B.d := by
    unfold p; rw [curve_fiveTimes]; exact B.vanishes _
  obtain ⟨k,ki,kj,others⟩ := two_across free (c.five_cover rev) ij hi hj
  have nki : K.curve (p k) ≠ K.curve (c.t (modelToCyclic c.i)) :=
    fun h => ki (ord.injective K (h.trans hi.symm))
  have nkj : K.curve (p k) ≠ K.curve (c.t (modelToCyclic c.j)) :=
    fun h => kj (ord.injective K (h.trans hj.symm))
  have acc := B.one_access free _ (curve_fiveTimes K c.t rev k).symm nki nkj
  intro U hu
  obtain ⟨s,⟨inP,nz⟩,ok⟩ := (acc.and_eventually
    (B.pinned eqn off pen ord (c.five_on eqn rev) line ij ki kj others U hu)).exists
  obtain ⟨v,vu,vi,vj,_,pv,h⟩ := ok inP nz
  exact ⟨v,vu,vi,vj,pv,h⟩

theorem approximable {rev : Bool} {i j : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
    (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Triangle.Pentagon (K.curve ∘ fiveTimes c.t rev))
    (ord : Triangle.FiveOrder (fiveTimes c.t rev)) (ij : i ≠ j)
    (hi : K.curve (fiveTimes c.t rev i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (fiveTimes c.t rev j) = K.curve (c.t (modelToCyclic c.j))) :
    Triangle.Approximable K H d M (fiveTimes c.t rev) i j := by
  obtain ⟨m⟩ := pen
  obtain ⟨B,lt⟩ := m.exists_bound
  intro U hu
  obtain ⟨v,vu,vi,vj,on,h⟩ := c.narrow_approx (B₀ := B) eqn off ⟨m,lt⟩ ord ij hi hj U hu
  exact ⟨v,vu,vi,vj,on,h.strict⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## StartMarker -/
section

/-!
# Markers at the two ends of the collapsed front arc

An active endpoint of the front arc in a fixed interval has only
finitely many possible lifted parameters. The selected endpoint therefore
becomes constant along the converging subsequence. The planar arc forces
a strict departure to occur on the outward side.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem limit_intervals :
    K.curve (c.t 0) ∈ A.I ∧ K.curve (c.t 3) ∈ A.J ∧ K.curve (c.t 4) ∈ A.J :=
  ⟨A.left_closed.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 0))
    (Eventually.of_forall fun k => (A.pin.ends _ _ (c.signed k).1).1),c.right_end,c.right_tip⟩

private theorem stable_endpoint {f : ℕ → ℝ} {t : ℝ} {P I : Set Space}
    (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) (conv : Tendsto f atTop (𝓝 t))
    (mem : ∀ k, f k ∈ Icc (0:ℝ) 3 ∧ K.curve (f k) ∈ I ∩ K.activeImage P) :
    ∀ᶠ k in atTop, f k = t := by
  let S := {x : ℝ | x ∈ Icc (0:ℝ) 3 ∧ K.curve x ∈ I ∩ K.activeImage P}
  have fin : S.Finite := section_times_finite hp hi
  have open' : IsOpen (S \ {t})ᶜ := (fin.diff (t := {t})).isClosed.isOpen_compl
  have loc : t ∈ (S \ {t})ᶜ := fun h => h.2 rfl
  filter_upwards [conv.eventually (open'.mem_nhds loc)] with k hk
  exact by_contra fun ne => hk ⟨mem k,ne⟩

private theorem front_bounds {D : ConeTest K} (z : D.S) :
    let t := timesOf D.hw D.hs z.val
    t 0 ∈ Icc (0:ℝ) 3 ∧ t 1 ∈ Icc (0:ℝ) 3 ∧ t 0 < t 1 := by
  obtain ⟨a₀,a₂⟩ := start_mem D.ht z.val.1 false
  obtain ⟨g₀,g₁⟩ := gap_mem D.hs z.val.1 false
  change start z.val.1 false ∈ Icc (0:ℝ) 3 ∧
    start z.val.1 false + gap D.w z.val.1 false ∈ Icc (0:ℝ) 3 ∧
    start z.val.1 false < start z.val.1 false + gap D.w z.val.1 false
  exact ⟨⟨a₀,by linarith⟩,⟨by linarith [D.hw],by linarith [D.hw]⟩,
    lt_add_of_pos_right _ (D.hw.trans_le g₀)⟩

private theorem front_arc (k : ℕ)
    (ht : Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))) :
    let t := A.clock6 (c.z (c.φ k))
    ∀ x ∈ Icc (t 0) (t 1), E.H (K.curve x) = E.d := by
  intro t x hx
  have inside := (ht _ (c.signed k).1).1 false x hx
  have h : K.curve x ∈ A.P := A.pin.left.on_plane inside
  rw [E.plane] at h
  exact h

theorem stable_U (hi : c.i = 1) :
    ∀ᶠ k in atTop, A.clock6 (c.z (c.φ k)) 1 = c.t 0 := by
  rw [← c.collapse]
  apply stable_endpoint A.pin.listed A.pin.left (c.time_limit 1)
  intro k
  have si := (c.active_pair k).1
  rw [hi] at si
  exact ⟨(front_bounds _).2.1,(A.pin.ends _ _ (c.signed k).1).2.1,si⟩

theorem stable_A (hj : c.j = 4) :
    ∀ᶠ k in atTop, A.clock6 (c.z (c.φ k)) 0 = c.t 0 := by
  apply stable_endpoint A.pin.listed A.pin.left (c.time_limit 0)
  intro k
  have sj := (c.active_pair k).2
  rw [hj] at sj
  exact ⟨(front_bounds _).1,(A.pin.ends _ _ (c.signed k).1).1,sj⟩

theorem start_forward
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k))))
    (hi : c.i = 1) :
    ∃ t ∈ Ioo (c.t 0) (c.t 3), 0 < -a * (E.H (K.curve t) - E.d) := by
  obtain ⟨k,hk,eq⟩ := (ht.and (c.stable_U hi)).exists
  have si := (c.signed k).2.2.1
  rw [hi,show Model.orient 1 = -1 from rfl,mul_neg_one] at si
  let t := A.clock6 (c.z (c.φ k))
  change Displacement.upAt (fun x => -a * (E.H (K.curve x) - E.d)) (t 1) at si
  change t 1 = c.t 0 at eq
  have lt : t 0 < c.t 0 := ((front_bounds (c.z (c.φ k))).2.2).trans_eq eq
  rw [eq] at si
  obtain ⟨x,hx,hpos⟩ := mem_closure_iff.mp si _ isOpen_Ioo
    (show c.t 0 ∈ Ioo (t 0) (c.t 3) from ⟨lt,c.order.1.trans c.order.2.1⟩)
  change 0 < -a * (E.H (K.curve x) - E.d) at hpos
  refine ⟨x,⟨lt_of_not_ge ?_,hx.2⟩,hpos⟩
  intro bad
  have zero := c.front_arc k hk x ⟨hx.1.le,bad.trans_eq eq.symm⟩
  simp only [zero,sub_self,mul_zero,lt_self_iff_false] at hpos

theorem start_reverse
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k))))
    (hj : c.j = 4) :
    ∃ t ∈ Ioo (c.t 4) (c.t 0 + 1), 0 < -other * (E.H (K.curve t) - E.d) := by
  obtain ⟨k,hk,eq⟩ := (ht.and (c.stable_A hj)).exists
  have sj := (c.signed k).2.2.2
  rw [hj,show Model.orient 4 = -1 from rfl,mul_neg_one] at sj
  let t := A.clock6 (c.z (c.φ k))
  change Displacement.upAt (fun x => -other * (E.H (K.curve x) - E.d)) (t 0) at sj
  change t 0 = c.t 0 at eq
  have lt : c.t 0 < t 1 := eq ▸ (show t 0 < t 1 from (front_bounds (c.z (c.φ k))).2.2)
  have last := c.order.2.2.2.1.trans c.order.2.2.2.2
  rw [eq] at sj
  obtain ⟨x,hx,hpos⟩ := mem_closure_iff.mp sj _ isOpen_Ioo
    (show c.t 0 ∈ Ioo (c.t 4 - 1) (t 1) from ⟨by linarith,lt⟩)
  change 0 < -other * (E.H (K.curve x) - E.d) at hpos
  refine ⟨x+1,⟨by linarith [hx.1],add_lt_add_left (lt_of_not_ge ?_) _⟩,by rwa [K.periodic]⟩
  intro bad
  have zero := c.front_arc k hk x ⟨eq.trans_le bad,hx.2.le⟩
  simp only [zero,sub_self,mul_zero,lt_self_iff_false] at hpos

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## PentagonBounds -/
section

/-!
# The two station minors of the limiting pentagon

The first minor is the sum of the two transverse offsets weighted by
the opposite station. Its upper bound gives both narrowness and the
sign of the second minor, uniformly over all middle scales.
-/
namespace Tame.Triangle
open Model
noncomputable section

def stationRow (x p h : ℝ) : Coeff := nomD (x-1) (x*p+h) (x*(1-p)-h)

theorem station_normal (x p h : ℝ) : Normal (stationRow x p h) := by
  unfold Normal stationRow nomD
  dsimp
  ring

theorem station_eval (A F G : Space) (x p h : ℝ) :
    point A A F G (stationRow x p h) =
      A + x • ((1-p) • F + p • G - A) + h • (G-F) := by
  simp only [point,stationRow,nomD,neg_zero,zero_smul,zero_add]
  module

private theorem xi_bounds {μ s : ℝ} (hμ : 0 < μ) (hs : 1 < s) :
    0 < ξ μ s ∧ ξ μ s < μ*s := by
  have pos := zero_lt_one.trans hs
  obtain ⟨lo,hi⟩ := bounds_X hμ hs
  have px : 0 < X μ s := by linarith only [lo,hμ]
  have l := (lt_div_iff₀ pos).mp px
  rw [zero_mul] at l
  exact ⟨l,(div_lt_iff₀ pos).mp hi⟩

theorem station_minors {b d p μ M α : ℝ} (hb : 1 < b) (bd : b < d)
    (hd : d ≤ M) (ha : 0 < α) (left : α ≤ p) (right : α ≤ 1-p)
    (hm : 0 < μ) (ma : 2*μ < α) (ma' : μ ≤ α^2)
    (small : 2*α*M^2 < d-b) :
    let v := stationRow b p (ξ μ b)
    let w := stationRow d p (-ξ μ d)
    markerCore v w ∧ v.2.1*w.2.2.1-v.2.2.1*w.2.1 < (4*M*α)*w.2.1 := by
  have b0 := zero_lt_one.trans hb
  have d0 := b0.trans bd
  have big := d0.trans_le hd
  obtain ⟨xb,bx⟩ := xi_bounds hm hb
  obtain ⟨xd,dx⟩ := xi_bounds hm (hb.trans bd)
  let Z := d*p - ξ μ d
  let W := d*(1-p) + ξ μ d
  let R := b*p + ξ μ b
  let S := b*(1-p) - ξ μ b
  have low : α/2*d < Z := by
    unfold Z
    have t : α/2 < p-μ := by linarith only [left,ma]
    linarith only [dx,mul_lt_mul_of_pos_right t d0]
  have zp := (mul_pos (half_pos ha) d0).trans low
  have wp : 0 < W := add_pos (mul_pos d0 (ha.trans_le right)) xd
  have rp : 0 < R := add_pos (mul_pos b0 (ha.trans_le left)) xb
  have sp : 0 < S := sub_pos.mpr (bx.trans (by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (by linarith only [right,ma,hm]) b0))
  have det : R*W-S*Z = d*ξ μ b + b*ξ μ d := by
    unfold R W S Z
    ring
  have pos := add_pos (mul_pos d0 xb) (mul_pos b0 xd)
  have upper : d*ξ μ b + b*ξ μ d < 2*α^2*M*d := by
    calc
      _ < d*(μ*b)+b*(μ*d) := add_lt_add (mul_lt_mul_of_pos_left bx d0)
        (mul_lt_mul_of_pos_left dx b0)
      _ = 2*μ*b*d := by ring
      _ ≤ _ := by gcongr; exact bd.le.trans hd
  have first : S*Z < R*W := sub_pos.mp (det ▸ pos)
  have second : (b-1)*W < S*(d-1) := by
    have cut : 2*α^2*M*d < (d-b)*(1-p) := calc
      _ ≤ 2*α^2*M*M := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (2*α*M^2)*α := by ring
      _ < _ := (mul_lt_mul_of_pos_right small ha).trans_le
        (mul_le_mul_of_nonneg_left right (sub_nonneg.mpr bd.le))
    unfold W S
    linarith only [upper.trans cut,xb,xd]
  simp only [stationRow,nomD,← sub_eq_add_neg,sub_neg_eq_add,markerCore,tailPos]
  refine ⟨⟨⟨rp,sp,sub_pos.mpr hb⟩,⟨zp,wp,sub_pos.mpr (hb.trans bd)⟩,first,second⟩,?_⟩
  change R*W-S*Z < 4*M*α*Z
  rw [det]
  exact upper.trans_le ((show 2*α^2*M*d = 4*M*α*(α/2*d) by ring).le.trans
    (mul_le_mul_of_nonneg_left low.le (by positivity)))

end
end Tame.Triangle
end

/-! ## PictureEquations -/
section

/-!
# The affine pentagon equations for an actual cluster

In the frame E,F,G the red and blue contacts already give normalized
rows. Reading the nearer station first makes both minors positive.
The same estimate controls the transverse ratio in either order.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Model Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

def narrowBound (m : ℕ) : ℝ := 4*A.upper*A.p m

theorem narrowBound_zero : Tendsto A.narrowBound atTop (𝓝 0) := by
  simpa only [mul_zero] using! A.p_zero.const_mul (4*A.upper)

namespace Cluster
variable {A} {m n : ℕ} {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def StationOrder (rev : Bool) : Prop :=
  let r := A.factor c.t (c.r false)
  let s := A.factor c.t (c.r true)
  if rev then s < r else r < s

def picture : Prop :=
  ∃ rev : Bool, c.StationOrder rev ∧
    let P := K.curve ∘ fiveTimes c.t rev
    Narrow (P 0) (P 1) (P 2) (P 3) (P 4) (A.narrowBound m)

theorem pentagon (pic : c.picture) :
    ∃ rev : Bool, c.StationOrder rev ∧ Pentagon (K.curve ∘ fiveTimes c.t rev) := by
  obtain ⟨rev,st,h⟩ := pic
  exact ⟨rev,st,⟨h.choose⟩⟩

private theorem station_swap (X F G : Space) (x p h : ℝ) :
    point X X G F (stationRow x (1-p) h) = point X X F G (stationRow x p (-h)) := by
  rw [station_eval,station_eval,sub_sub_cancel,add_comm (_ • G) (_ • F),← neg_sub G F,
    smul_neg,neg_smul]

theorem present (low : 2 * A.p m * A.upper ^ 2 < A.margin) : c.picture := by
  let r := A.factor c.t (c.r false)
  let s := A.factor c.t (c.r true)
  obtain ⟨hp,hp',hm,hmp,_,_,sq⟩ := A.sizes m n
  have gt (i) := (lt_add_of_pos_right (1 : ℝ) A.margin_pos).trans_le (c.bound i).1
  have diff : A.margin ≤ |r-s| := c.apart
  have small : A.p m ≤ 1-A.p m := by linarith only [hp']
  rcases le_total r s with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] at diff
    have bd := sub_pos.mp (A.margin_pos.trans_le diff)
    obtain ⟨core,q⟩ := station_minors (gt false) bd (c.bound true).2 hp le_rfl
      small hm hmp sq (low.trans_le diff)
    refine ⟨false,bd,?_⟩
    simp only [Function.comp_apply,curve_fiveTimes]
    refine ⟨⟨_,_,core,station_normal ..,station_normal ..,rfl,rfl,?_,?_⟩,q⟩
    · rw [station_eval]
      exact c.red.symm
    rw [station_eval,neg_smul,← sub_eq_add_neg]
    exact c.blue.symm
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at diff
  have bd := sub_pos.mp (A.margin_pos.trans_le diff)
  obtain ⟨core,q⟩ := station_minors (gt true) bd (c.bound false).2 hp small
    (by rw [sub_sub_cancel]) hm hmp sq (low.trans_le diff)
  refine ⟨true,bd,?_⟩
  simp only [Function.comp_apply,curve_fiveTimes]
  refine ⟨⟨_,_,core,station_normal ..,station_normal ..,rfl,rfl,?_,?_⟩,q⟩
  · rw [station_swap,station_eval,neg_smul,← sub_eq_add_neg]
    exact c.blue.symm
  rw [station_swap,neg_neg,station_eval]
  exact c.red.symm

end Cluster
end
end Tame.Ray.Box.ScaleArray
end

/-! ## PicEqStation -/
section

/-! The nearer contact in the limiting affine model is also the nearer
contact on the original rays along every sufficiently late record of
the chosen subsequence. The common raw station margin is retained. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ}

theorem mark_sep (A : ScaleArray K L) {k : ℕ} (z : (A.test m n k).S) {rev : Bool}
    (lt : A.mark z rev < A.mark z (!rev)) :
    A.mark z rev + (A.R 0).σ ≤ A.mark z (!rev) := by
  have sep := A.sweep_gap z rev
  rw [abs_of_neg (sub_neg.mpr lt)] at sep
  linarith

namespace Cluster
variable (c : A.Cluster m n E a other) {rev : Bool}

theorem station_order_iff : c.StationOrder rev ↔ c.r rev < c.r (!rev) := by
  cases rev <;> exact (A.factor_strictMono c.t).lt_iff_lt

theorem station_gap_late (ord : c.StationOrder rev) : ∀ᶠ k in atTop,
    A.mark (c.z (c.φ k)) rev + (A.R 0).σ ≤ A.mark (c.z (c.φ k)) (!rev) := by
  have near := c.station_order_iff.mp ord
  filter_upwards [(c.cr rev).eventually_lt (c.cr (!rev)) near] with k hk
  exact A.mark_sep _ hk

end Cluster
end
end Tame.Ray.Box.ScaleArray
end

/-! ## FiveSample -/
section

/-! Five original positions recovered from one convergent family. The
selected labels are kept at their true times, with either station order. -/
namespace Tame.Ray.Box
open Set Topology Filter Triangle
noncomputable section

def ArmTurn (rev : Bool) (p : Fin 5 → ℝ) : Prop :=
  if rev then p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1
  else p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1

theorem ArmTurn.of_order {rev : Bool} {q : Fin 5 → ℝ} (ord : InOrder rev q) : ArmTurn rev q := by
  cases rev
  · exact ⟨ord.1 (by decide),ord.1 (by decide), (ord.1 (by decide : (2:Fin 5)<4)).trans ord.2⟩
  exact ⟨ord.1 (by decide),ord.1 (by decide), ord.2.trans (add_lt_add_left (ord.1 (by decide)) _)⟩

structure FiveSample (K : Knot) {P : Set Space} (I J : Set Space)
    (E : PlaneEquation P) (rev : Bool) (p : Fin 5 → ℝ) (i j : Fin 6) (u v : ℝ) : Prop where
  lt : i < j
  front : ¬ (i = 1 ∧ j = 4)
  rear : ¬ (i = 2 ∧ j = 3)
  first : K.curve (p 0) ∈ I
  last : K.curve (p 2) ∈ J
  ord : InOrder rev p
  approx : ∀ M, E.H M ≠ E.d → Approximable K E.H E.d M p (slot i) (slot j)
  si : ∃ᶠ x in 𝓝 (p (slot i)), 0 < (u * Model.orient i) * (E.H (K.curve x) - E.d)
  sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < (v * Model.orient j) * (E.H (K.curve x) - E.d)
  start : i = 1 → ∃ x ∈ uIoo (p 0) (p 2), 0 < -u * (E.H (K.curve x) - E.d)

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ}

namespace ScaleArray.Cluster
variable (c : A.Cluster m n E a b)

theorem keep (rev : Bool) (ht : c.lateTrim)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space} (eq : A.P = {x | H x = d}) (off : H M ≠ d) :
    Approximable K H d M (fiveTimes c.t rev) (slot (firstLabel rev c.i c.j))
      (slot (lastLabel rev c.i c.j)) := by
  have ord := fiveOrder c.order rev
  have ne := slot_ne (c.labels ht rev).1 (c.labels ht rev).2.1
  have l := read_curve K c.t c.collapse rev c.i
  have r := read_curve K c.t c.collapse rev c.j
  cases rev
  · exact c.approximable eq off pen ord ne l r
  intro U hu
  obtain ⟨v,hv,vi,vj,pl,good⟩ := c.approximable eq off pen ord ne.symm l r U hu
  exact ⟨v,hv,vj,vi,pl,good⟩

theorem sample (rev : Bool) (ht : c.lateTrim)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev)) :
    FiveSample K A.I A.J E rev (fiveTimes c.t rev)
      (firstLabel rev c.i c.j) (lastLabel rev c.i c.j)
      (if rev then b else a) (if rev then a else b) := by
  obtain ⟨ij,na,nw⟩ := c.labels ht rev
  obtain ⟨first,last,last'⟩ := c.limit_intervals
  obtain ⟨_,si,sj⟩ := c.limiting_signs
  have hi := read_side E c.collapse rev c.i si
  have hj := read_side E c.collapse rev c.j sj
  refine ⟨ij,na,nw,?_,?_,fiveTimes_order c.order rev,
    fun _ off => c.keep rev ht pen E.plane off,?_,?_,?_⟩
  · rw [curve_fiveTimes]; cases rev <;> exact first
  · rw [curve_fiveTimes]; cases rev
    · exact last
    · exact last'
  · cases rev
    · exact hi
    · simpa only [firstLabel,readLabel,if_true,mirror_orient] using hj
  · cases rev
    · exact hj
    · simpa only [lastLabel,readLabel,if_true,mirror_orient] using hi
  intro label
  cases rev
  · obtain ⟨x,hx,sg⟩ := c.start_forward ht label
    exact ⟨x,by simpa [fiveTimes,fiveIdx,uIoo_of_lt (c.order.1.trans c.order.2.1)] using hx,sg⟩
  · have j : c.j = 4 := (show ∀ k, mirrorLabel k = 1 → k = 4 by decide) c.j label
    obtain ⟨x,hx,sg⟩ := c.start_reverse ht j
    have l := c.order.2.2.2.1.trans c.order.2.2.2.2
    exact ⟨x,by simpa [fiveTimes,fiveIdx,uIoo_of_gt l] using hx,sg⟩

end ScaleArray.Cluster

def ScaleArray.Ready (A : ScaleArray K L) (m : ℕ) : Prop :=
  ∀ n, ∀ {E : PlaneEquation A.P} {a b : ℝ} (c : A.Cluster m n E a b),
    c.lateTrim ∧ c.picture

theorem ScaleArray.ready (A : ScaleArray K L) : ∀ᶠ m in atTop, A.Ready m := by
  have lim : Tendsto (fun m => 2 * A.p m * A.upper ^ 2) atTop (𝓝 0) := by
    simpa using (A.p_zero.const_mul 2).mul_const (A.upper ^ 2)
  filter_upwards [lim.eventually (gt_mem_nhds A.margin_pos), A.separate] with m low trim
  intro n E a b c
  exact ⟨c.mono.tendsto_atTop.eventually (trim n),c.present low⟩

end
end Tame.Ray.Box
end

/-! ## LateMarkerClock -/
section

/-!
# Five actual times before the front coalescence

When U is selected, retain U rather than A at the front. The two
selected indices cannot both occupy this position. Both signed
departures and all three planar neighborhoods are present in the
projected records themselves.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section

def fiveProjection (i j : Fin 6) (b : Fin 6) : Fin 6 :=
  if b = 0 ∧ (i = 1 ∨ j = 1) then 1 else b

private theorem select_projection (i j : Fin 6) (rev : Bool)
    (ij : i < j) (ne : ¬(i = 1 ∧ j = 4)) :
    fiveProjection i j (fiveIdx rev (slot (readLabel rev i))) = modelToCyclic i ∧
    fiveProjection i j (fiveIdx rev (slot (readLabel rev j))) = modelToCyclic j := by
  revert ne ij rev j i
  decide

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def actualFive (rev : Bool) (k : ℕ) :=
  fiveTimes (A.clock6 (c.z (c.φ k)) ∘ fiveProjection c.i c.j) rev

theorem actual_conv (rev : Bool) :
    Tendsto (c.actualFive rev) atTop (𝓝 (fiveTimes c.t rev)) := by
  have lim : Tendsto (fun k => A.clock6 (c.z (c.φ k)) ∘ fiveProjection c.i c.j)
      atTop (𝓝 c.t) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have e : c.t (fiveProjection c.i c.j i) = c.t i := by
      unfold fiveProjection
      split
      · next h => rw [h.1,c.collapse]
      · rfl
    exact e ▸ c.time_limit (fiveProjection c.i c.j i)
  exact ((fiveTimes_continuous rev).tendsto c.t).comp lim

theorem actual_plane (F : PlaneEquation A.P) (rev : Bool) (k : ℕ) (b : Fin 5) :
    F.H (K.curve (c.actualFive rev k b)) = F.d := by
  unfold actualFive
  rw [curve_fiveTimes]
  have on := ((A.pin.universal _ F).1 (c.z (c.φ k)) (c.signed k).1).1
    (fiveProjection c.i c.j (fiveIdx rev b))
  rw [F.plane] at on
  exact on

def Selected (rev : Bool) (k : ℕ) : Prop :=
  let q := c.actualFive rev k
  let t := A.clock6 (c.z (c.φ k))
  ∀ b, b = c.i ∨ b = c.j →
    q (slot (readLabel rev b)) = t (modelToCyclic b) ∨
      q (slot (readLabel rev b)) = t (modelToCyclic b) + 1

theorem selected (ht : c.lateTrim) (rev : Bool) (k : ℕ) : c.Selected rev k := by
  obtain ⟨l,r⟩ := select_projection c.i c.j rev c.limiting_signs.1 (c.allowed_pairs ht).1
  unfold Selected
  intro q t b hb
  have e : fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b))) = modelToCyclic b :=
    hb.elim (fun h => h.symm ▸ l) (fun h => h.symm ▸ r)
  change t (fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b)))) +
    (if rev ∧ slot (readLabel rev b) = 0 then 1 else 0) = _ ∨
    t (fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b)))) +
    (if rev ∧ slot (readLabel rev b) = 0 then 1 else 0) = _
  rw [e]; split <;> simp

theorem selected_curve (ht : c.lateTrim) (rev : Bool) (k : ℕ)
    {b : Fin 6} (hb : b = c.i ∨ b = c.j) :
    K.curve (c.actualFive rev k (slot (readLabel rev b))) =
      K.curve (A.clock6 (c.z (c.φ k)) (modelToCyclic b)) := by
  rcases c.selected ht rev k b hb with eq|eq
  · rw [eq]
  · rw [eq,K.periodic]

def ActualSigns (rev : Bool) (k : ℕ) : Prop :=
  let q := c.actualFive rev k
  (∃ᶠ x in 𝓝 (q (slot (readLabel rev c.i))),
      0 < (a * Model.orient c.i) * (E.H (K.curve x) - E.d)) ∧
    (∃ᶠ x in 𝓝 (q (slot (readLabel rev c.j))),
      0 < (other * Model.orient c.j) * (E.H (K.curve x) - E.d))

theorem actual_signs (ht : c.lateTrim) (rev : Bool) (k : ℕ) : c.ActualSigns rev k := by
  obtain ⟨_,_,si,sj⟩ := c.signed k
  exact ⟨actual_side E (c.selected ht rev k _ (.inl rfl)) si,
    actual_side E (c.selected ht rev k _ (.inr rfl)) sj⟩

theorem actual_interiors (ht : c.lateTrim) (rev : Bool) :
    ∀ᶠ k in atTop, ∀ b, b ≠ slot (readLabel rev c.i) → b ≠ slot (readLabel rev c.j) →
      c.actualFive rev k b ∈ interior (K.curve ⁻¹' A.P) := by
  filter_upwards [(c.actual_conv rev).eventually (fiveOrder c.order rev).stable] with k ord b bi bj
  let u := fiveProjection c.i c.j (fiveIdx rev b)
  have eq : K.curve (c.actualFive rev k b) = K.curve (A.clock6 (c.z (c.φ k)) u) :=
    curve_fiveTimes _ _ _ _
  have ui : u ≠ modelToCyclic c.i := by
    intro e
    apply bi
    apply ord.injective K
    simp only [Function.comp_apply,eq,c.selected_curve ht rev k (.inl rfl),e]
  have uj : u ≠ modelToCyclic c.j := by
    intro e
    apply bj
    apply ord.injective K
    simp only [Function.comp_apply,eq,c.selected_curve ht rev k (.inr rfl),e]
  exact c.other_interior k u ui uj eq

end ScaleArray.Cluster
end
end Tame.Ray.Box
end

/-! ## MarkerIntervals -/
section

/-!
# Sign restrictions on entire intervals

The reference point used to witness noncollinearity can be changed
after the pentagon has been chosen. Thus the same two moving parameters
exclude every marker in an interval, even if the markers accumulate.
-/
namespace Tame.Triangle
open Set Filter Topology

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M N : Space}
    {p : Fin 5 → ℝ} {i j : Fin 5} {s : ℕ → Fin 5 → ℝ}

theorem Approximable.change (ap : Approximable K H d M p i j) (off : H N ≠ d) :
    Approximable K H d N p i j := by
  intro U hu
  obtain ⟨v,hv,vi,vj,plane,pen,span⟩ := ap U hu
  exact ⟨v,hv,vi,vj,plane,pen,frame_of_height (E := K.curve (v 0)) (F := K.curve (v 2))
    (G := K.curve (v 3)) (n := M-K.curve (v 0)) span (plane 0) (plane 2) (plane 3) off⟩

theorem StrictAt.approx (pent : StrictAt (K.curve ∘ p) M)
    (plane : ∀ a, H (K.curve (p a)) = d) : Approximable K H d M p i j :=
  fun _ hu => ⟨p,mem_of_mem_nhds hu,rfl,rfl,plane,pent⟩

noncomputable def Window (b : Bool) (p : Fin 5 → ℝ) : Set ℝ :=
  if b then uIoo (p 0) (p 1) else uIoo (p 1) (p 2)

def ArmRestriction (K : Knot) : Prop :=
  ∀ (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (M : Space) (p : Fin 5 → ℝ) (i j : Fin 5),
    FiveOrder p → Approximable K H d M p i j →
    ∀ (s : ℕ → Fin 5 → ℝ), Tendsto s atTop (𝓝 p) →
    (∀ᶠ n in atTop, H (K.curve (s n i)) = d) → (∀ᶠ n in atTop, H (K.curve (s n j)) = d) →
    ∀ b : Bool, (∃ᶠ n in atTop, PairSigns b (fun x => H (K.curve x)) d i j (s n)) →
      ∀ m ∈ Window b p, H (K.curve m) ≤ d

theorem arm_restriction (no : ¬ Minor.HasCertificate K) : ArmRestriction K := by
  intro H d M p i j order ap s conv pi pj b signs m loc
  apply le_of_not_gt
  intro above
  have ord : Inserted b m p := by
    cases b
    · exact order.marked loc
    · exact order.before loc
  exact no ((ap.change above.ne').late_test ord above conv pi pj signs)

/-- The paired test does not depend on which side of Q contains the marker. -/
theorem ArmRestriction.both (res : ArmRestriction K) (order : FiveOrder p)
    (ap : Approximable K H d M p i j) (conv : Tendsto s atTop (𝓝 p))
    (pi : ∀ᶠ n in atTop, H (K.curve (s n i)) = d)
    (pj : ∀ᶠ n in atTop, H (K.curve (s n j)) = d)
    (signs : ∃ᶠ n in atTop, ∀ v : Fin 5 → ℝ, v i = s n i → v j = s n j →
      Paired (fun x => H (K.curve x)) d (v 0) (v 2) (v 3) (v 4)) :
    ∀ m ∈ uIcc (p 0) (p 2), H (K.curve m) ≤ d := by
  have test (b : Bool) := res H d M p i j order ap s conv pi pj b
    (signs.mono fun _ h v hi hj => Or.inr (h v hi hj))
  have h1 : ∀ m ∈ uIoo (p 0) (p 1), H (K.curve m) ≤ d := test true
  have h2 : ∀ m ∈ uIoo (p 1) (p 2), H (K.curve m) ≤ d := test false
  have closed : IsClosed {x | H (K.curve x) ≤ d} :=
    isClosed_le (H.continuous_of_finiteDimensional.comp K.continuous) continuous_const
  have ext {a b : ℝ} (ne : a ≠ b) (bound : ∀ x ∈ uIoo a b, H (K.curve x) ≤ d) :
      uIcc a b ⊆ {x | H (K.curve x) ≤ d} := by
    rw [← closure_uIoo ne]
    exact closure_minimal (fun x hx => bound x hx) closed
  have ne : Function.Injective p :=
    order.elim (fun h => h.1.injective) (fun h => h.1.injective)
  have l := ext (ne.ne (by decide : (0 : Fin 5) ≠ 1)) h1
  have r := ext (ne.ne (by decide : (1 : Fin 5) ≠ 2)) h2
  exact fun _ hx => (uIcc_subset_uIcc_union_uIcc (b := p 1) hx).elim
    (fun h => l h) (fun h => r h)

end Tame.Triangle
end

/-! ## MovingMarkerOrder -/
section

/-!
# Stable order against a variable marker

Near two retained positions we can use the original parameters for
those positions. Near a third position we require only that its
replacement is on the same side of the marker. The two remaining
positions have planar neighborhoods which exclude the marker.
-/
namespace Tame.Triangle
open Set Filter Topology
noncomputable section
variable {K : Knot} {p : Fin 5 → ℝ} {i j k : Fin 5} {H : Space →ₗ[ℝ] ℝ}
    {d : ℝ} {M N : Space}

/-- Change the off-plane witness without changing a single position. -/
theorem StrictAt.new_marker (st : StrictAt (K.curve ∘ p) M)
    (plane : ∀ b, H (K.curve (p b)) = d) (off : H N ≠ d) : StrictAt (K.curve ∘ p) N :=
  ⟨st.1,frame_of_height (E := K.curve (p 0)) (F := K.curve (p 2))
    (G := K.curve (p 3)) (n := M-K.curve (p 0)) st.2 (plane 0) (plane 2) (plane 3) off⟩

theorem marker_windows (ord : FiveOrder p)
    (inter : ∀ b, b ≠ k → b ≠ i → b ≠ j → ∀ᶠ t in 𝓝 (p b), H (K.curve t) = d) :
    ∃ r : ℝ, 0 < r ∧ ∀ b, b ≠ k → 2*r < dist (p b) (p k) ∧
      (b ≠ i → b ≠ j → ∀ x, dist x (p b) < r → H (K.curve x) = d) := by
  have inj : Function.Injective p :=
    ord.elim (fun h => h.1.injective) (fun h => h.1.injective)
  have ev : ∀ᶠ r : ℝ in 𝓝 0, ∀ b, b ≠ k → 2*r < dist (p b) (p k) ∧
      (b ≠ i → b ≠ j → ∀ x, dist x (p b) < r → H (K.curve x) = d) := by
    refine eventually_all.mpr fun b => ?_
    by_cases bk : b = k
    · exact Eventually.of_forall fun _ e => (e bk).elim
    have pos := dist_pos.mpr (inj.ne bk)
    have near : ∀ᶠ r : ℝ in 𝓝 0, 2*r < dist (p b) (p k) := by
      filter_upwards [gt_mem_nhds (half_pos pos)] with r h
      linarith
    by_cases bi : b = i
    · exact near.mono fun _ h _ => ⟨h,fun e => (e bi).elim⟩
    by_cases bj : b = j
    · exact near.mono fun _ h _ => ⟨h,fun _ e => (e bj).elim⟩
    obtain ⟨δ,hd,fit⟩ := Metric.eventually_nhds_iff.mp (inter b bk bi bj)
    filter_upwards [near,gt_mem_nhds hd] with r h hr _
    exact ⟨h,fun _ _ _ hx => fit (hx.trans hr)⟩
  obtain ⟨r,win,pos⟩ := ((ev.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from
    nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact ⟨r,pos,win⟩

theorem side_when_far {u v t x r : ℝ}
    (hu : dist u t < r) (hv : dist v t < r) (far : ¬ dist x t < r) :
    (u < x ↔ v < x) := by
  rw [Real.dist_eq,abs_lt] at hu hv
  rw [Real.dist_eq,abs_lt,not_and_or] at far
  rcases far with lo|hi <;> constructor <;> intro <;> linarith

theorem matching_side {u x : ℝ} (ne : u ≠ x) :
    {v : ℝ | v < x ↔ u < x} ∈ 𝓝 u := by
  rcases ne.lt_or_gt with lt|gt
  · exact Filter.mem_of_superset (gt_mem_nhds lt) fun _ h => iff_of_true h lt
  · exact Filter.mem_of_superset (lt_mem_nhds gt) fun _ h =>
      iff_of_false (not_lt_of_ge (le_of_lt h)) (not_lt_of_ge gt.le)

end
end Tame.Triangle
end

/-! ## MovingMarkerPin -/
section

/-!
# Recovering a strict pentagon with the third free position prescribed

The reference point witnessing strictness can be changed to the marker
after choosing the assisted position. In particular no bound on the
marker's distance from the plane is needed.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Realization Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other} (B : c.Lateral)
  {p : Fin 5 → ℝ} {i j k : Fin 5} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}

theorem Lateral.access_closure (free : c.freeLine) {t : ℝ}
    (h : t ∈ closure (interior (K.curve ⁻¹' A.P))) :
    ∃ᶠ s in 𝓝 t, K.curve s ∈ A.P ∧ B.F (K.curve s) ≠ B.d := by
  have cl := closure_minimal (fun _ inside => off_line free.1.2.good inside) isClosed_closure h
  exact B.off_access cl

/-- A request at the free position can be met inside any open window
about the requested parameter, however thin the window might be. -/
theorem Lateral.request (free : c.freeLine) (eqn : A.P = {x | H x = d}) (off : H M ≠ d)
    (pen : Pentagon (K.curve ∘ p)) (ord : FiveOrder p)
    (plane : ∀ b, H (K.curve (p b)) = d) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝 (p k), t ∈ closure (interior (K.curve ⁻¹' A.P)) →
    ∀ W ∈ 𝓝 t, ∃ v ∈ U, v i = p i ∧ v j = p j ∧ v k ∈ W ∧
      (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) M := by
  obtain ⟨mk⟩ := pen
  obtain ⟨R,bound⟩ := mk.exists_bound
  have ev := B.pinned (B₀ := R) eqn off ⟨mk,bound⟩ ord plane line ij ki kj ac U hu
  filter_upwards [eventually_eventually_nhds.mpr ev] with t et touch W hw
  obtain ⟨s,⟨ins,nz⟩,ready,sw⟩ :=
    ((B.access_closure free touch).and_eventually (et.and (eventually_mem_set.mpr hw))).exists
  obtain ⟨v,vu,vi,vj,vk,pl,strict⟩ := ready ins nz
  exact ⟨v,vu,vi,vj,vk.symm ▸ sw,pl,strict.strict⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## MovingMarker -/
section

/-!
# Uniform recovery for a marker outside the plane

The marker may lie arbitrarily close to any of the five parameters.
If it lies near the one exceptional mobile position, choose the
replacement there on the required side of the marker and leave the
two selected limiting positions fixed. Otherwise retain the two
selected parameters of the nearby record. Both constructions keep
the marker in its original place relative to all five labels.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)
  {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {i j : Fin 5} {rev : Bool}

theorem moving_marker (eqn : A.P = {x | H x = d})
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (ord : FiveOrder (fiveTimes c.t rev)) (ij : i ≠ j)
    (hi : K.curve (fiveTimes c.t rev i) = K.curve (c.t (modelToCyclic c.i)))
    (hj : K.curve (fiveTimes c.t rev j) = K.curve (c.t (modelToCyclic c.j))) :
    let p := fiveTimes c.t rev
    ∀ U ∈ 𝓝 p, ∀ᶠ q in 𝓝 p, (∀ b, H (K.curve (q b)) = d) →
      (∀ b, b ≠ i → b ≠ j → q b ∈ closure (interior (K.curve ⁻¹' A.P))) →
      ∀ x : ℝ, H (K.curve x) ≠ d →
        ∃ v ∈ U, ((v i = q i ∧ v j = q j) ∨ (v i = p i ∧ v j = p j)) ∧
          (∀ b, (v b < x ↔ q b < x)) ∧
          (∀ b, H (K.curve (v b)) = d) ∧ StrictAt (K.curve ∘ v) (K.curve x) := by
  intro p U hu
  by_cases witness : ∃ M : Space, H M ≠ d
  case neg =>
    exact Eventually.of_forall fun _ _ _ x hx => (witness ⟨K.curve x,hx⟩).elim
  obtain ⟨M,off⟩ := witness
  by_cases exc : c.exception
  case neg =>
    have strict := c.rank_two eqn off pen exc
    have cv : Continuous (fun q : Fin 5 → ℝ => K.curve ∘ q) :=
      continuous_pi fun b => K.continuous.comp (continuous_apply b)
    filter_upwards [hu,(cv.tendsto p).eventually (strict.open_in_plane off)]
      with q qu good plane _ x hx
    exact ⟨q,qu,Or.inl ⟨rfl,rfl⟩,fun _ => Iff.rfl,plane,(good plane).new_marker plane hx⟩
  have free := c.free_of_exception exc
  obtain ⟨B⟩ := c.lateral free
  obtain ⟨k,ki,kj,ac⟩ := two_across free (c.five_cover rev) ij hi hj
  have inter (b) (bk : b ≠ k) (bi : b ≠ i) (bj : b ≠ j) :
      ∀ᶠ t in 𝓝 (p b), H (K.curve t) = d := by
    have h := (B.cross_access (ac b bk bi bj)).1
    rw [eqn] at h
    exact h
  obtain ⟨r,hr,win⟩ := marker_windows ord inter
  let W := U ∩ Metric.ball p r
  have hw : W ∈ 𝓝 p := inter_mem hu (Metric.ball_mem_nhds p hr)
  have line (b) : B.F (K.curve (p b)) = B.d := by
    unfold p; rw [curve_fiveTimes]; exact B.vanishes _
  have pin := B.request free eqn off pen ord (c.five_on eqn rev) line ij ki kj ac W hw
  have ap := c.approximable eqn off pen ord ij hi hj
  filter_upwards [Metric.ball_mem_nhds p hr,ap.nearby off W hw,
    ((continuous_apply k).tendsto p).eventually pin] with q close nearby req plane touch x hx
  have qc := (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp close)
  by_cases near : dist x (p k) < r
  · have ne : q k ≠ x := fun e => hx (e ▸ plane k)
    obtain ⟨v,⟨vu,vb⟩,vi,vj,vk,pv,strict⟩ := req (touch _ ki kj) _ (matching_side ne)
    refine ⟨v,vu,Or.inr ⟨vi,vj⟩,?_,pv,strict.new_marker pv hx⟩
    intro b
    by_cases bk : b = k
    · subst b; exact vk
    have far : ¬ dist x (p b) < r := by
      intro out
      have len := (win b bk).1
      have tri := dist_triangle (p b) x (p k)
      rw [dist_comm (p b) x] at tri
      linarith only [tri,len,near,out]
    exact side_when_far ((dist_pi_lt_iff hr).mp (Metric.mem_ball.mp vb) b) (qc b) far
  · obtain ⟨v,⟨vu,vb⟩,vi,vj,pv,strict⟩ := nearby (plane i) (plane j)
    refine ⟨v,vu,Or.inl ⟨vi,vj⟩,?_,pv,strict.new_marker pv hx⟩
    intro b
    by_cases bi : b = i
    · rw [bi,vi]
    by_cases bj : b = j
    · rw [bj,vj]
    apply side_when_far ((dist_pi_lt_iff hr).mp (Metric.mem_ball.mp vb) b) (qc b)
    by_cases bk : b = k
    · exact bk.symm ▸ near
    exact fun out => hx ((win b bk).2 bi bj _ out)

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## LateMarker -/
section

/-! Keep the two prescribed contacts in the narrow planar pentagon,
with the traversal direction of the record. -/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def Keeps (rev : Bool) (v q : Fin 5 → ℝ) : Prop :=
  v (slot (readLabel rev c.i)) = q (slot (readLabel rev c.i)) ∧
  v (slot (readLabel rev c.j)) = q (slot (readLabel rev c.j))

def Rebuilt {P : Set Space} (E : PlaneEquation P) (rev : Bool) (v : Fin 5 → ℝ) : Prop :=
  InOrder rev v ∧ (∀ b, E.H (K.curve (v b)) = E.d) ∧
    ∀ M, E.H M ≠ E.d → StrictAt (K.curve ∘ v) M

theorem in_order (rev : Bool) :
    ∀ᶠ v in 𝓝 (fiveTimes c.t rev), InOrder rev v :=
  (fiveTimes_order c.order rev).stable

theorem selected_distinct (ht : c.lateTrim) (rev : Bool) :
    slot (readLabel rev c.i) ≠ slot (readLabel rev c.j) := by
  have h := slot_ne (c.labels ht rev).1 (c.labels ht rev).2.1
  cases rev
  · exact h
  · exact h.symm

theorem narrow_fixed {B₀ : ℝ} (ht : c.lateTrim) (rev : Bool)
    (pen : Narrow (K.curve (fiveTimes c.t rev 0)) (K.curve (fiveTimes c.t rev 1)) (K.curve (fiveTimes c.t rev 2)) (K.curve (fiveTimes c.t rev 3)) (K.curve (fiveTimes c.t rev 4)) B₀)
    (U : Set (Fin 5 → ℝ)) (hu : U ∈ 𝓝 (fiveTimes c.t rev)) :
    ∀ᶠ k in atTop, ∃ v ∈ U, c.Keeps rev v (c.actualFive rev k) ∧
      Rebuilt (K := K) E rev v ∧ Narrow (K.curve (v 0)) (K.curve (v 1)) (K.curve (v 2)) (K.curve (v 3)) (K.curve (v 4)) B₀ := by
  let M := K.curve (c.t 0) + E.n
  have first : E.H (K.curve (c.t 0)) = E.d := by
    have h := c.on_plane 0
    rw [E.plane] at h
    exact h
  have off : E.H M ≠ E.d := by
    simp [M,first,E.normalized]
  have ap := c.narrow_approx E.plane off pen (fiveOrder c.order rev)
    (c.selected_distinct ht rev) (read_curve K c.t c.collapse rev c.i)
      (read_curve K c.t c.collapse rev c.j)
  have nh := inter_mem hu (c.in_order rev)
  obtain ⟨v,vin,vi,vj,plane,strict⟩ := ap _ (interior_mem_nhds.mpr nh)
  have near := strict.replace_two vin vi vj plane off
  filter_upwards [(c.actual_conv rev).eventually near] with k fit
  obtain ⟨w,⟨wu,ord⟩,wi,wj,pl,st⟩ := fit (c.actual_plane E rev k _) (c.actual_plane E rev k _)
  exact ⟨w,wu,⟨wi,wj⟩,⟨ord,pl,fun _ outside => st.strict.new_marker pl outside⟩,st.1⟩

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## LateArm -/
section

/-!
# Arm bounds at the moving parameters

A marker may approach either endpoint of its window. The only
departures from the plane at the five actual times are at the selected
contacts. If the reconstruction must use the limiting pair, these
departures still occur arbitrarily close to the limiting times.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

/-- The two departures, in the order in which the pentagon reads them. -/
def Reads (rev : Bool) (v : Fin 5 → ℝ) : Prop :=
  let i := firstLabel rev c.i c.j
  let j := lastLabel rev c.i c.j
  (∃ᶠ x in 𝓝 (v (slot i)),
      0 < ((if rev then other else a) * Model.orient i) * (E.H (K.curve x) - E.d)) ∧
    (∃ᶠ x in 𝓝 (v (slot j)),
      0 < ((if rev then a else other) * Model.orient j) * (E.H (K.curve x) - E.d))

theorem late_arm (ht : c.lateTrim) (rev : Bool)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (no : ¬ Minor.HasCertificate K) (F : PlaneEquation A.P) :
    ∀ᶠ k in atTop, ∀ b : Bool,
      (∀ v, c.Reads rev v → TestSigns b (fun x => F.H (K.curve x)) F.d v) →
      ∀ x ∈ Window b (c.actualFive rev k), F.H (K.curve x) ≤ F.d := by
  have move := c.moving_marker F.plane pen (fiveOrder c.order rev) (c.selected_distinct ht rev)
    (read_curve K c.t c.collapse rev c.i) (read_curve K c.t c.collapse rev c.j)
    _ (fiveOrder c.order rev).stable
  filter_upwards [(c.actual_conv rev).eventually move,c.actual_interiors ht rev]
    with k fit ins b test x win
  by_contra! above
  have on := c.actual_plane F rev k
  obtain ⟨v,ord,save,left,pl,pent⟩ := fit on
    (fun i hi hj => subset_closure (ins i hi hj)) x above.ne'
  have right (i) : x < v i ↔ x < c.actualFive rev k i := by
    have ne₁ : v i ≠ x := fun h => above.ne' (h ▸ pl i)
    have ne₂ : c.actualFive rev k i ≠ x := fun h => above.ne' (h ▸ on i)
    rw [← not_le,← not_le,le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left ne₁,or_iff_left ne₂,left]
  have both (i j : Fin 5) :
      x ∈ uIoo (v i) (v j) ↔ x ∈ uIoo (c.actualFive rev k i) (c.actualFive rev k j) := by
    simp only [uIoo_eq_union,mem_union,mem_Ioo,left,right]
  have inserted : Inserted b x v := by
    cases b
    · exact ord.marked ((both 1 2).mpr win)
    · exact ord.before ((both 0 1).mpr win)
  apply no
  refine pent.trefoil inserted pl above (test v ?_)
  have sg :
      (∃ᶠ x in 𝓝 (v (slot (readLabel rev c.i))),
        0 < (a * Model.orient c.i) * (E.H (K.curve x) - E.d)) ∧
      (∃ᶠ x in 𝓝 (v (slot (readLabel rev c.j))),
        0 < (other * Model.orient c.j) * (E.H (K.curve x) - E.d)) := by
    rcases save with h|h
    · rw [h.1,h.2]
      exact c.actual_signs ht rev k
    rw [h.1,h.2]
    exact ⟨read_side E c.collapse rev c.i c.limiting_signs.2.1,
      read_side E c.collapse rev c.j c.limiting_signs.2.2⟩
  cases rev
  · exact sg
  simpa only [Reads,firstLabel,lastLabel,readLabel,ite_true,mirror_orient] using And.symm sg

end
end Tame.Ray.Box.ScaleArray.Cluster
end

/-! ## PicEqAxis -/
section

/-! A same-sign displacement with slope between the coordinate axis
of the nearer hit and all the frame directions. -/
namespace Tame.Ray.Box.ConeTest
open Set Displacement Split
noncomputable section

def NearAxis (f : Fin 6 → ℝ × ℝ) (rev : Bool) (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧
    if rev then ∀ i : Fin 6, i < 5 → 0 < Displacement.det (f i) (x,y)
    else ∀ i : Fin 6, 0 < i → 0 < Displacement.det (x,y) (f i)

variable {K : Knot} (D : ConeTest K)

def unsigned (z : TestPoint D.τ) : Fin 6 → ℝ × ℝ :=
  Model.changed D.p (D.distAt false z) (D.distAt true z) (D.sample false z) (D.sample true z)

theorem sectors_at (reg : D.Regular) (z : D.S) : Model.Sectors (D.unsigned z.val) :=
  (reg.real _ z.property).fit.sectors

end
end Tame.Ray.Box.ConeTest
end

/-! ## AxisSigns -/
section

/-!
# The signs of a pair producing a request close to an axis

Travel along the sector order from the nearer hit. The request lies
strictly between the first ray and all later rays. Cramer's rule gives
the sign of the first coefficient. More generally both signs can be tested by determinants with
one of the two unsigned columns. This also works on a boundary ray.
-/
namespace Tame.Ray.Box.ConeTest
open Displacement Split Set
noncomputable section

variable {K : Knot} (D : ConeTest K) {P : Set Space}

private theorem sweep_side (E : PlaneEquation P) {z : TestPoint D.τ} {i : Fin 6} {s c : ℝ}
    (hc : Allowed (upAt (fun t => E.H (K.curve t) - E.d) (D.time z i))
      (downAt (fun t => E.H (K.curve t) - E.d) (D.time z i)) c)
    (pos : 0 < s * c) : D.side E.H E.d z i s := by
  unfold side upAt
  rcases mul_pos_iff.mp pos with ⟨hs,hc'⟩ | ⟨hs,hc'⟩
  · exact closure_mono (fun _ h => mul_pos hs h) (hc.1 hc')
  · exact closure_mono (fun _ h => mul_pos_of_neg_of_neg hs h) (hc.2 hc')

variable {p : D.B} {E : PlaneEquation P} (h : D.Universal p P E)
    (z : D.S) (inside : D.base z ∈ connectedComponent p)

include h inside in
theorem sweep_angles {w : Plane} (hit : D.cone E.H E.d z.val w) :
    ∃ (i j : Fin 6) (u v : ℝ), i < j ∧
      pairMix (D.unsigned z.val i) (D.unsigned z.val j) u v = w ∧
      (∀ a : ℝ, 0 < a * u → D.side E.H E.d z.val i (a * Model.orient i)) ∧
      (∀ a : ℝ, 0 < a * v → D.side E.H E.d z.val j (a * Model.orient j)) := by
  obtain ⟨on,sp⟩ := h.1 z inside
  obtain ⟨r,s,ne,cover⟩ :=
    cone_two_active E.plane on sp
  have ordered {p q : Vertex → Prop} (hh : Covers p q r s) :
      ∃ i j : Vertex, i < j ∧ Covers p q i j := by
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨r,s,lt,hh⟩
    · exact ⟨s,r,gt,fun k hk => (hh k hk).symm⟩
  obtain ⟨i,j,lt,cov⟩ := ordered cover
  obtain ⟨c,hc,eq⟩ := hit
  rw [mix_eq_pair lt.ne cov _ hc] at eq
  refine ⟨i,j,Model.orient i * c i,Model.orient j * c j,lt,?_,?_,?_⟩
  · rw [← eq]
    apply Prod.ext <;> simp [pairMix,cols,signedCols,unsigned] <;> ring
  · exact fun a ha => D.sweep_side E (z := z.val) (i := i) (hc i) (by rwa [mul_assoc])
  · exact fun a ha => D.sweep_side E (z := z.val) (i := j) (hc j) (by rwa [mul_assoc])

variable (reg : D.Regular)
include h inside reg

theorem sweep_dets {w : Plane} (hit : D.cone E.H E.d z.val w) :
    ∃ i j : Fin 6, i < j ∧
      (∀ a : ℝ, 0 < a * det w (D.unsigned z.val j) →
        D.side E.H E.d z.val i (a * Model.orient i)) ∧
      (∀ a : ℝ, 0 < a * det (D.unsigned z.val i) w →
        D.side E.H E.d z.val j (a * Model.orient j)) := by
  obtain ⟨i,j,u,v,ij,eq,si,sj⟩ := D.sweep_angles h z inside hit
  have pos : 0 < det (D.unsigned z.val i) (D.unsigned z.val j) :=
    sub_pos.mpr ((D.sectors_at reg z).det i j ij)
  obtain ⟨eu,ev⟩ := cramer_unique pos.ne' eq
  refine ⟨i,j,ij,fun a ha => si a ?_,fun a ha => sj a ?_⟩
  · rw [← eu,← mul_div_assoc]
    exact div_pos ha pos
  · rw [← ev,← mul_div_assoc]
    exact div_pos ha pos

theorem axis_signs {x y : ℝ} {rev : Bool} (ax : NearAxis (D.unsigned z.val) rev x y)
    (hit : D.cone E.H E.d z.val (x,y)) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev ∧ j ≠ 5 then -1 else 1) * Model.orient i) ∧
      D.side E.H E.d z.val j ((if ¬ rev ∧ i ≠ 0 then -1 else 1) * Model.orient j) := by
  obtain ⟨i,j,ij,si,sj⟩ := D.sweep_dets h z inside reg hit
  obtain ⟨hx,hy,axis⟩ := ax
  have sec := D.sectors_at reg z
  have flip (u v : Plane) : -det u v = det v u := by unfold det; ring
  refine ⟨i,j,ij,si _ ?_,sj _ ?_⟩
  all_goals cases rev <;> simp at axis ⊢
  · exact axis j (by omega)
  · by_cases e : j = 5
    · simp [e,det,sec.Dx,mul_pos hx sec.Dy]
    rw [if_neg e,flip]
    exact axis j (by omega)
  · by_cases e : i = 0
    · simp [e,det,sec.Vy,mul_pos sec.Vx hy]
    rw [if_neg e,flip]
    exact axis i (by omega)
  · exact axis i (by omega)

end
end Tame.Ray.Box.ConeTest
end

/-! ## PicEqBounds -/
section

/-!
# One exponential weight for all records at a test

The station margin is measured before normalization by the lengths
of the perturbed starts. Compactness bounds each ratio of positive
direction coordinates uniformly over all the records of this test.
-/
namespace Tame.Ray.Box.ConeTest
open Set Displacement Split Filter Topology
noncomputable section

def decay (N r : ℝ) : ℝ := Real.exp (-N*r)

theorem decay_pos (N r : ℝ) : 0 < decay N r := Real.exp_pos _

theorem decay_cont (N : ℝ) : Continuous (decay N) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem decay_ratio_bound {σ : ℝ} (hs : 0 < σ) (M : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ r s : ℝ, r + σ ≤ s → M < decay N r / decay N s := by
  filter_upwards [eventually_gt_atTop (M / σ),eventually_gt_atTop (0 : ℝ)] with N hN hn
  intro r s h
  unfold decay
  rw [← Real.exp_sub]
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  have mx := (div_lt_iff₀ hs).mp hN
  have step := mul_le_mul_of_nonneg_left h hn.le
  linarith only [step,mx]

private theorem slope_bound {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {σ : ℝ} (hs : 0 < σ) {u v : Z → ℝ} (cu : Continuous u) (cv : Continuous v)
    (pv : ∀ z, 0 < v z) :
    ∀ᶠ N : ℝ in atTop, ∀ z r s, r + σ ≤ s → u z * decay N s < decay N r * v z := by
  obtain ⟨M,hM⟩ := (isCompact_range (cu.div cv (fun z => (pv z).ne'))).bddAbove
  filter_upwards [decay_ratio_bound hs M] with N h
  intro z r s rs
  exact (div_lt_div_iff₀ (pv z) (decay_pos _ _)).mp
    ((show u z / v z ≤ M from hM ⟨z,rfl⟩).trans_lt (h r s rs))

variable {K : Knot} (D : ConeTest K)

theorem unsigned_cont (reg : D.Regular) (i : Fin 6) :
    Continuous (fun z : D.S => D.unsigned z.val i) := by
  have signed : Continuous (fun z : D.S => D.cols z.val i) := by
    apply continuous_iff_continuousAt.mpr
    exact fun z => (D.cols_cont_at (reg.real _ z.property) i).comp continuous_subtype_val.continuousAt
  have eq : (fun z : D.S => D.unsigned z.val i) =
      (fun z : D.S => (Model.orient i)⁻¹ • D.cols z.val i) := by
    funext z
    exact (inv_smul_smul₀ (Model.orient_ne i) (D.unsigned z.val i)).symm
  rw [eq]
  exact (continuous_const (y := (Model.orient i)⁻¹)).smul signed

theorem decay_uniform (reg : D.Regular) (hs : 0 < D.σ) :
    ∀ᶠ N : ℝ in atTop, ∀ z : D.S, ∀ r s : ℝ, ∀ rev : Bool,
      (if rev then s + D.σ ≤ r else r + D.σ ≤ s) →
        NearAxis (D.unsigned z.val) rev (decay N r) (decay N s) := by
  letI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  have red : ∀ᶠ N : ℝ in atTop, ∀ i : Fin 6, 0 < i →
      ∀ (z : D.S) (r s : ℝ), r + D.σ ≤ s →
        0 < det (decay N r,decay N s) (D.unsigned z.val i) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < i
    · have h := slope_bound hs (D.unsigned_cont reg i).fst (D.unsigned_cont reg i).snd
        (fun z => (D.sectors_at reg z).second_pos hi)
      filter_upwards [h] with N hN _ z r s rs
      exact sub_pos.mpr ((mul_comm _ _).trans_lt (hN z r s rs))
    exact Eventually.of_forall (fun _ h => (hi h).elim)
  have blue : ∀ᶠ N : ℝ in atTop, ∀ i : Fin 6, i < 5 →
      ∀ (z : D.S) (r s : ℝ), s + D.σ ≤ r →
        0 < det (D.unsigned z.val i) (decay N r,decay N s) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i < 5
    · have h := slope_bound hs (D.unsigned_cont reg i).snd (D.unsigned_cont reg i).fst
        (fun z => (D.sectors_at reg z).first_pos hi)
      filter_upwards [h] with N hN _ z r s rs
      exact sub_pos.mpr ((hN z s r rs).trans_eq (mul_comm _ _))
    exact Eventually.of_forall (fun _ h => (hi h).elim)
  filter_upwards [red,blue] with N hr hb z r s rev sep
  refine ⟨decay_pos _ _,decay_pos _ _,?_⟩
  cases rev
  · exact fun i hi => hr i hi z r s sep
  · exact fun i hi => hb i hi z r s sep

end
end Tame.Ray.Box.ConeTest
end

/-! ## AxisRequest -/
section

/-! Both station fields act on one test. The initial sign calculation
uses the constant pair (1,1). The mixed arm will also use varying fields. -/
namespace Tame.Ray.Box.ConeTest
open Set
noncomputable section
variable {K : Knot} (D : ConeTest K) {P : Set Space}

/-- The two station multipliers are `r` on the other color and `d` on the
mixed color. The decay factors `x` and `y` remain in coordinate order. -/
def sweepHit (E : PlaneEquation P) (z : D.S) (rev : Bool) (x y r d : ℝ) : Prop :=
  D.cone E.H E.d z.val ((if rev then r else d)*x, (if rev then d else r)*y)

end
end Tame.Ray.Box.ConeTest

namespace Tame.Ray.Box.ScaleArray
open Set ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem sweep_request (A : ScaleArray K L) (m n k : ℕ) (E : PlaneEquation A.P)
    (rev : Bool) (f : Bool → ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ)
    (cf : ∀ i, Continuous (f i)) :
    ∃ z : (A.test m n k).S,
    ∃ hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)),
    ∃ (b : Bool) (x y : ℝ), A.mark z b < A.mark z (!b) ∧
      NearAxis ((A.test m n k).unsigned z.val) b x y ∧
      (A.test m n k).sweepHit E z rev x y
        (f (!rev) (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf (!rev) z))
        (f rev (⟨(A.test m n k).base z,hz⟩,(A.test m n k).stationOf rev z)) := by
  let D := A.test m n k
  have reg : D.Regular := (A.control.marked _).reg
  have hs : 0 < D.σ := A.control.pos.2.1.trans_eq (A.control.common (cell m n k)).2.1.symm
  have h : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  obtain ⟨N,good⟩ := (D.decay_uniform reg hs).exists
  obtain ⟨z,hz,hit⟩ :=
    h.2 (fun i q => f i q * decay N q.2.val)
      (fun i => (cf i).mul ((decay_cont N).comp continuous_snd.subtype_val))
  have ne : A.mark z false ≠ A.mark z true :=
    sub_ne_zero.mp (abs_pos.mp (A.control.pos.2.1.trans_le (A.sweep_gap z false)))
  obtain ⟨b,lt⟩ : ∃ b, A.mark z b < A.mark z (!b) :=
    ne.lt_or_gt.elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
  have sep := A.mark_sep z lt
  rw [← (A.control.common (cell m n k)).2.1] at sep
  refine ⟨z,hz,b,_,_,lt,good z (A.mark z false) (A.mark z true) b ?_,?_⟩
  · cases b <;> exact sep
  · cases rev <;> exact hit

theorem axis_request (A : ScaleArray K L) (m n k : ℕ) (E : PlaneEquation A.P) :
    ∃ (b : Bool) (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if b ∧ j ≠ 5 then -1 else 1) (if ¬b ∧ i ≠ 0 then -1 else 1) i j z ∧
      A.mark z b < A.mark z (!b) := by
  obtain ⟨z,hz,b,x,y,lt,ax,hit⟩ :=
    A.sweep_request m n k E false (fun _ _ => 1) (fun _ => continuous_const)
  simp only [sweepHit,Bool.false_eq_true,↓reduceIte,one_mul] at hit
  obtain ⟨i,j,ij,si,sj⟩ := (A.test m n k).axis_signs (A.pin.universal _ E) z hz
    (A.control.marked _).reg ax hit
  exact ⟨b,i,j,z,⟨hz,ij,si,sj⟩,lt⟩

end
end Tame.Ray.Box.ScaleArray
end

/-! ## MarkerSplitOrder -/
section

/-!
# Splitting the second of five times

The replacement pair can lie anywhere in the open gap between the
first and third times, provided it has the prescribed relative order.
-/
namespace Tame.Triangle
open Set

variable {p : Fin 5 → ℝ}

theorem FiveOrder.gap (ord : FiveOrder p) : p 1 ∈ uIoo (p 0) (p 2) := by
  rcases ord with ⟨inc,_⟩ | ⟨dec,_⟩
  · exact mem_uIoo_of_lt (inc (by decide)) (inc (by decide))
  · exact mem_uIoo_of_gt (dec (by decide)) (dec (by decide))

theorem FiveOrder.split (ord : FiveOrder p) (b : Bool) (m z : ℝ)
    (mid : if b then (p 0 < m ∧ m < z ∧ z < p 2) ∨ (p 2 < z ∧ z < m ∧ m < p 0)
      else (p 0 < z ∧ z < m ∧ m < p 2) ∨ (p 2 < m ∧ m < z ∧ z < p 0)) :
    MarkedOrder b (p 0) m z (p 2) (p 3) (p 4) := by
  have insert (x y : ℝ)
      (h : (p 0 < x ∧ x < y ∧ y < p 2) ∨ (p 2 < y ∧ y < x ∧ x < p 0)) :
      MarkerOrder (p 0) x y (p 2) (p 3) (p 4) := by
    rcases ord with ⟨inc,span⟩ | ⟨dec,span⟩ <;> rcases h with ⟨a,c,d⟩ | ⟨a,c,d⟩
    · exact Or.inl ⟨a,c,d,inc (by decide),inc (by decide),span⟩
    · exact ((inc (by decide : (0 : Fin 5) < 2)).asymm (a.trans (c.trans d))).elim
    · exact ((dec (by decide : (0 : Fin 5) < 2)).asymm (a.trans (c.trans d))).elim
    · exact Or.inr ⟨dec (by decide),dec (by decide),a,c,d,span⟩
  cases b
  · exact insert z m mid
  · exact insert m z mid

end Tame.Triangle
end

/-! ## MarkerZero -/
section

/-!
# A boundary contact approachable from below

Connectedness supplies the required zero even when the set of zeros
contains an interval, or separates infinitely many negative pieces.
-/
namespace Tame.Triangle
open Set Filter Topology

theorem negative_boundary {h : ℝ → ℝ} {d m x : ℝ} (ch : Continuous h)
    (pos : d < h m) (neg : h x < d) :
    ∃ z ∈ uIoo m x, h z = d ∧ (∃ᶠ w in 𝓝 z, h w < d) := by
  let N := {z | h z < d}
  let A := {z | d ≤ h z}
  have cover : uIcc m x ⊆ A ∪ closure N := by
    intro z _
    rcases le_or_gt d (h z) with a|b
    · exact Or.inl a
    exact Or.inr (subset_closure (show z ∈ N from b))
  have clo : IsClosed A := isClosed_le continuous_const ch
  have left : (uIcc m x ∩ A).Nonempty := ⟨m,left_mem_uIcc,pos.le⟩
  have right : (uIcc m x ∩ closure N).Nonempty :=
    ⟨x,right_mem_uIcc,subset_closure (show x ∈ N from neg)⟩
  obtain ⟨z,hz,lo,cl⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_uIcc (a := m) (b := x)) A
      (closure N) clo isClosed_closure cover left right
  have sub : closure N ⊆ {z | h z ≤ d} := by
    apply closure_minimal _ (isClosed_le ch continuous_const)
    exact fun z hz => le_of_lt (show h z < d from hz)
  have eq : h z = d := le_antisymm (sub cl) lo
  have zm : z ≠ m := fun e => pos.ne' (e ▸ eq)
  have zx : z ≠ x := fun e => neg.ne (e ▸ eq)
  refine ⟨z,?_,eq,mem_closure_iff_frequently.mp cl⟩
  rcases mem_uIcc.mp hz with a|a
  · exact mem_uIoo_of_lt (a.1.lt_of_ne zm.symm) (a.2.lt_of_ne zx)
  exact mem_uIoo_of_gt (a.1.lt_of_ne zx.symm) (a.2.lt_of_ne zm)

end Tame.Triangle
end

/-! ## MarkerEndpoint -/
section

/-!
# Splitting a contact at the end of a planar interval

Take a negative point X on the far side of Q from the prescribed marker
position. A positive point M sufficiently close to Q lies on the required
side of X. Between M and X there is a planar contact Z approached by
negative points. Moving Q to Z reduces the split to the fixed marker test.
No isolation of a zero or control on the relative heights is needed.
-/
namespace Tame.Triangle
open Set Filter Topology

def tipTime (b : Bool) (p : Fin 5 → ℝ) : ℝ := if b then p 0 else p 2

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
  {p : Fin 5 → ℝ} {b : Bool} {j : Fin 5}

private theorem split_order {m x z : ℝ} (ord : FiveOrder p)
    (hx : x ∈ uIoo (p 0) (p 2)) (hm : m ∈ uIoo (tipTime b p) x)
    (hz : z ∈ uIoo m x) : MarkedOrder b (p 0) m z (p 2) (p 3) (p 4) := by
  apply ord.split b m z
  have chain {a c : ℝ} (ax : x ∈ uIoo a c) (am : m ∈ uIoo a x) :
      (a < m ∧ m < z ∧ z < c) ∨ (c < z ∧ z < m ∧ m < a) := by
    rw [uIoo_eq_union] at ax
    rcases ax with h | h
    · rw [uIoo_of_lt h.1] at am
      rw [uIoo_of_lt am.2] at hz
      exact Or.inl ⟨am.1,hz.1,hz.2.trans h.2⟩
    · rw [uIoo_of_gt h.2] at am
      rw [uIoo_of_gt am.1] at hz
      exact Or.inr ⟨h.1.trans hz.1,hz.2,am.2⟩
  cases b
  · rw [uIoo_comm] at hx
    exact (chain hx hm).symm
  · exact chain hx hm

private theorem tilt_q (pent : StrictAt (K.curve ∘ p) M) (off : H M ≠ d)
    (plane : ∀ i, H (K.curve (p i)) = d) :
    ∀ᶠ z in 𝓝 (p 1), H (K.curve z) = d →
      Nonempty (Marker (K.curve (p 0)) (K.curve z) (K.curve (p 2))
        (K.curve (p 3)) (K.curve (p 4))) := by
  let f := fun z => Function.update (K.curve ∘ p) 1 (K.curve z)
  have co : Continuous f := continuous_const.update 1 K.continuous
  have lim : Tendsto f (𝓝 (p 1)) (𝓝 (K.curve ∘ p)) := by
    convert co.tendsto (p 1) using 2
    exact (Function.update_eq_self 1 (K.curve ∘ p)).symm
  filter_upwards [lim.eventually (pent.open_in_plane off)] with z good eq
  have planar (i) : H (f z i) = d := by
    by_cases hi : i = 1
    · simp [f,hi,eq]
    · simpa [f,hi] using plane i
  simpa [Pentagon,f] using (good planar).1

theorem StrictAt.split_test (pent : StrictAt (K.curve ∘ p) M) (off : H M ≠ d)
    (ord : FiveOrder p) (plane : ∀ i, H (K.curve (p i)) = d)
    (pos : ∃ᶠ y in 𝓝 (p 1), d < H (K.curve y))
    (neg : ∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ H (K.curve x) < d)
    (partner : Partner b (fun y => H (K.curve y)) d (p 0) (p 2) (p 3) (p 4)) :
    Minor.HasCertificate K := by
  obtain ⟨a,c,q,sub⟩ := (tilt_q pent off plane).exists_Ioo_subset
  have close : ∀ᶠ y in 𝓝 (p 1), y ∈ Ioo a c := Ioo_mem_nhds q.1 q.2
  have gap : ∀ᶠ y in 𝓝 (p 1), y ∈ uIoo (p 0) (p 2) := isOpen_Ioo.mem_nhds ord.gap
  obtain ⟨x,⟨qx,nx⟩,cx,gx⟩ := (neg.and_eventually (close.and gap)).exists
  have seg : ∀ᶠ y in 𝓝 (p 1), y ∈ uIoo (tipTime b p) x := isOpen_Ioo.mem_nhds qx
  obtain ⟨m,pm,cm,gm⟩ := (pos.and_eventually (close.and seg)).exists
  obtain ⟨z,hz,eq,nz⟩ := negative_boundary (h := fun u => H (K.curve u))
    (d := d) (m := m) (x := x) (H.continuous_of_finiteDimensional.comp K.continuous) pm nx
  have cz := uIoo_subset_Ioo (Ioo_subset_Icc_self cm) (Ioo_subset_Icc_self cx) hz
  have mkz : Nonempty (Marker (K.curve (p 0)) (K.curve z) (K.curve (p 2))
    (K.curve (p 3)) (K.curve (p 4))) := sub cz eq
  obtain ⟨mk⟩ := mkz
  have sp := frame_of_height (E := K.curve (p 0)) (F := K.curve (p 2)) (G := K.curve (p 3))
    (n := M - K.curve (p 0)) pent.2 (plane 0) (plane 2) (plane 3) pm.ne'
  let v : Fin 5 → ℝ := ![p 0,z,p 2,p 3,p 4]
  have strict : StrictAt (K.curve ∘ v) (K.curve m) := ⟨⟨mk⟩,sp⟩
  refine strict.trefoil (split_order (p := p) (z := z) ord gx gm hz) ?_ pm (Or.inl ⟨nz,partner⟩)
  intro i
  fin_cases i
  · exact plane 0
  · exact eq
  · exact plane 2
  · exact plane 3
  · exact plane 4

private theorem same_side {a q : ℝ} {h : ℝ → Prop}
    (occurs : ∃ᶠ x in 𝓝 q, q ∈ uIoo a x ∧ h x) :
    ∀ᶠ c in 𝓝 a, ∃ᶠ x in 𝓝 q, q ∈ uIoo c x ∧ h x := by
  rcases lt_trichotomy a q with lt|eq|gt
  · filter_upwards [gt_mem_nhds lt] with c hc
    refine occurs.mono fun x hx => ⟨mem_uIoo_of_lt hc ?_,hx.2⟩
    have hq := hx.1
    rw [uIoo_eq_union] at hq
    exact hq.elim (fun h => h.2) (fun h => (lt.asymm h.2).elim)
  · obtain ⟨x,hx,_⟩ := occurs.exists
    subst a
    exact (left_notMem_uIoo hx).elim
  · filter_upwards [lt_mem_nhds gt] with c hc
    refine occurs.mono fun x hx => ⟨mem_uIoo_of_gt ?_ hc,hx.2⟩
    have hq := hx.1
    rw [uIoo_eq_union] at hq
    exact hq.elim (fun h => (gt.asymm h.1).elim) (fun h => h.1)

theorem Approximable.split_test (ap : Approximable K H d M p 1 j) (ord : FiveOrder p)
    (pos : ∃ᶠ y in 𝓝 (p 1), d < H (K.curve y))
    (neg : ∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ H (K.curve x) < d)
    (partner : ∀ v : Fin 5 → ℝ, v j = p j →
      Partner b (fun y => H (K.curve y)) d (v 0) (v 2) (v 3) (v 4)) :
    Minor.HasCertificate K := by
  obtain ⟨y,hy⟩ := pos.exists
  have co : Continuous (tipTime b) := by unfold tipTime; cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have good := ord.stable.and ((co.tendsto p).eventually (same_side neg))
  obtain ⟨v,⟨order,far⟩,vq,vj,plane,pent⟩ := ap.change hy.ne' _ good
  refine pent.split_test hy.ne' order plane ?_ ?_ (partner v vj)
  · rw [vq]; exact pos
  · rw [vq]; exact far

end Tame.Triangle
end

/-! ## SignExclude -/
section

/-!
# The impossible opposite request in nearer-first order

If a positive departure is available at the final end of an arm,
the positive-then-negative signed pair forces a trefoil. The case
where the nearer hit reaches the section endpoint uses the contact
splitting argument. The cases with no nearer hit in the pair use a
marker anywhere on the open arm.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {J : Set Space} {rev : Bool}
    {p : Fin 5 → ℝ}

theorem exclude_paired {i j : Fin 5} {M : Space}
    (no : ¬ Minor.HasCertificate K) (ord : FiveOrder p)
    (ap : Approximable K H d M p i j) (m : ℝ) (loc : m ∈ uIoo (p 0) (p 2))
    (pos : d < H (K.curve m)) (pair : ∀ v : Fin 5 → ℝ, v i = p i → v j = p j →
      Paired (fun x => H (K.curve x)) d (v 0) (v 2) (v 3) (v 4)) : False := by
  obtain ⟨v,_,vi,vj,plane,_⟩ := ap univ univ_mem
  have pi := plane i
  have pj := plane j
  rw [vi] at pi
  rw [vj] at pj
  have bound := (arm_restriction no).both (s := fun _ => p) ord ap tendsto_const_nhds
    (Eventually.of_forall fun _ => pi) (Eventually.of_forall fun _ => pj)
    (Eventually.of_forall (f := atTop) (fun _ => pair)).frequently
  exact pos.not_ge (bound _ (Ioo_subset_Icc_self loc))

theorem axis_partner {j : Fin 6} (ij : 0 < j)
    (sj : ∃ᶠ x in 𝓝 (p (slot j)), 0 < Model.orient j * (H (K.curve x) - d)) :
    ∀ v : Fin 5 → ℝ, v (slot j) = p (slot j) →
      Partner true (fun x => H (K.curve x)) d (v 0) (v 2) (v 3) (v 4) := by
  intro v hv
  fin_cases j <;> simp at ij
  all_goals simp [slot, Model.orient, neg_sub, sub_pos] at sj hv
  all_goals rw [hv]
  · exact Or.inl sj
  · exact Or.inr (Or.inr (Or.inl sj))
  · exact Or.inr (Or.inl sj)
  · exact Or.inl sj
  · exact Or.inr (Or.inr (Or.inr sj))

end Tame.Ray.Box
end

/-! ## SignedSamples -/
section

/-! The endpoint obstructions for a five-point sample. Both apply
to the very same limits used to read the late records. -/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {P I J : Set Space} {L : Set (Set Space)}
    {E : PlaneEquation P} {p : Fin 5 → ℝ} {i j : Fin 6} {rev : Bool} {u v : ℝ}

namespace FiveSample

theorem flip (s : FiveSample K I J E rev p i j u v) :
    FiveSample K I J E.flip rev p i j (-u) (-v) := by
  refine ⟨s.lt,s.front,s.rear,s.first,s.last,s.ord,?_,?_,?_,?_⟩
  · intro M off U hU
    obtain ⟨w,h,hi,hj,inP,good⟩ :=
      s.approx M (fun eq => off (congrArg Neg.neg eq)) U hU
    exact ⟨w,h,hi,hj,fun k => congrArg Neg.neg (inP k),good⟩
  · refine s.si.mono fun x hx => ?_
    change 0 < -u * Model.orient i * (- E.H (K.curve x) - -E.d)
    linarith only [hx]
  · refine s.sj.mono fun x hx => ?_
    change 0 < -v * Model.orient j * (- E.H (K.curve x) - -E.d)
    linarith only [hx]
  · intro hi
    obtain ⟨x,hx,neg⟩ := s.start hi
    refine ⟨x,hx,?_⟩
    change 0 < - -u * (-E.H (K.curve x) - -E.d)
    linarith only [neg]

/-- Away from the nearer station, the two signs must belong either to
the middle and an end, or to the two ends. In the one reversed case
the first label supplies a marker of the other sign. -/
theorem must_start (s : FiveSample K I J E rev p i j u v)
    (no : ¬ Minor.HasCertificate K) (pu : 0 < u) (nv : i ≠ 0 → v < 0)
    (high : ∃ m ∈ uIoo (p 0) (p 2), E.d < E.H (K.curve m)) : i = 0 := by
  by_contra ne
  have groups : ∀ i j : Fin 6, i ≠ 0 → i < j → ¬ (i = 1 ∧ j = 4) → ¬ (i = 2 ∧ j = 3) →
      (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 4 ∨ j = 5)) ∨
      ((i = 1 ∨ i = 4) ∧ j = 5) := by decide
  have si := s.si.mono fun x h => pos_of_mul_pos_right (h.trans_eq (mul_assoc _ _ _)) pu.le
  have sj := s.sj.mono fun x h => neg_of_mul_pos_right (h.trans_eq (mul_assoc _ _ _)) (nv ne).le
  rcases groups i j ne s.lt s.front s.rear with ⟨rfl,jm⟩ | pair
  · obtain ⟨x,hx,n⟩ := s.start rfl
    have low := sub_neg.mp (neg_of_mul_pos_right n (neg_nonpos.mpr pu.le))
    have hi : E.flip.d < E.flip.H (K.curve x) := neg_lt_neg low
    refine exclude_paired no s.ord.five (s.flip.approx _ hi.ne') x hx hi ?_
    intro t vi vj
    rw [← vi] at si
    rw [← vj] at sj
    refine Or.inl ⟨?_,Or.inl ?_⟩
    · rcases jm with rfl|rfl <;> simp [slot,Model.orient,sub_neg] at sj
      · exact Or.inr (sj.mono fun _ h => neg_lt_neg h)
      · exact Or.inl (sj.mono fun _ h => neg_lt_neg h)
    · simp [slot,Model.orient,neg_sub,sub_pos] at si
      exact si.mono fun _ h => neg_lt_neg h
  obtain ⟨x,hx,hi⟩ := high
  refine exclude_paired no s.ord.five (s.approx _ hi.ne') x hx hi ?_
  intro t vi vj
  rw [← vi] at si
  rw [← vj] at sj
  rcases pair with ⟨im,je⟩ | ⟨ie,rfl⟩
  · refine Or.inl ⟨?_,?_⟩
    · rcases im with rfl|rfl <;> simp [slot,Model.orient,sub_pos] at si
      · exact Or.inr si
      · exact Or.inl si
    · rcases je with rfl|rfl <;> simp [slot,Model.orient,neg_sub,sub_neg] at sj
      · exact Or.inl sj
      · exact Or.inr sj
  refine Or.inr ⟨?_,?_⟩
  · rcases ie with rfl|rfl <;> simpa [slot,Model.orient,neg_sub,sub_pos] using si
  · simpa [slot,Model.orient,neg_sub,sub_neg] using sj

private theorem block_tip {b : Bool} (s : FiveSample K I J E rev p 0 j 1 (if b then 1 else -1))
    (no : ¬ Minor.HasCertificate K)
    (high : ∃ m ∈ uIoo (p 0) (p 2), E.d < E.H (K.curve m))
    (near : (∃ᶠ x in 𝓝 (p 1), E.H (K.curve x) < E.d) →
      (∃ y ∈ uIoo (p 1) (tipTime b p), E.d < E.H (K.curve y)) ∨
      ((∃ᶠ y in 𝓝 (p 1), E.d < E.H (K.curve y)) ∧
        (∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ E.H (K.curve x) < E.d))) : False := by
  have neg : ∃ᶠ x in 𝓝 (p 1), E.H (K.curve x) < E.d := by
    simpa [slot,Model.orient,neg_sub,sub_pos] using s.si
  have partner : ∀ t : Fin 5 → ℝ, t (slot j) = p (slot j) →
      Partner b (fun x => E.H (K.curve x)) E.d (t 0) (t 2) (t 3) (t 4) := by
    cases b
    · have r := axis_partner (p := p) (H := E.flip.H) (K := K) (d := E.flip.d) s.lt
        (by simpa using s.flip.sj)
      simpa [Partner,PlaneEquation.flip] using r
    exact axis_partner s.lt (by simpa using s.sj)
  apply no
  rcases near neg with ⟨y,hy,py⟩ | ⟨plus,far⟩
  · have ins : Inserted b y p := by
      cases b
      · exact s.ord.five.marked hy
      rw [uIoo_comm] at hy
      exact s.ord.five.before hy
    refine (s.approx _ py.ne').test ins py ?_
    intro t vi vj
    exact Or.inl ⟨by rw [show t 1 = p 1 from vi]; exact neg,partner t vj⟩
  obtain ⟨m,_,pos⟩ := high
  exact Approximable.split_test (b := b) (j := slot j) (s.approx _ pos.ne') s.ord.five plus far partner

theorem block_end (s : FiveSample K I J E rev p i j 1 (-1))
    (no : ¬ Minor.HasCertificate K) (out : K.curve (p 0) ∉ J) :
    ¬ ArmEnd K E.H E.d J rev := by
  intro endSign
  obtain ⟨high,near⟩ := endSign _ _ _ (ArmTurn.of_order s.ord) out s.last
  have eq := s.must_start no one_pos (fun _ => neg_one_lt_zero) high
  subst i
  exact block_tip (b := false) s no high near

theorem block_start (s : FiveSample K I J E rev p i j 1 (if i = 0 then 1 else -1))
    (no : ¬ Minor.HasCertificate K) (out : K.curve (p 2) ∉ I) :
    ¬ ArmEnd K E.H E.d I (!rev) := by
  intro endSign
  have back : if !rev then p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1
      else p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1 := by
    cases rev <;> exact (ArmTurn.of_order s.ord)
  obtain ⟨high,near⟩ := endSign _ _ _ back out s.first
  rw [uIoo_comm] at high
  have eq := s.must_start no one_pos (fun ne => by simp [ne]) high
  subst i
  simp only [ite_true] at s
  exact block_tip (b := true) s no high near

end FiveSample

end
end Tame.Ray.Box
end

/-! ## LateMixed -/
section

/-!
# Mixed contacts in actual records

Only the interval forced by the prescribed sign at the near contact
is needed. The other active contact supplies the paired marker test.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} {rev : Bool}

variable (A) in
structure MixedEnds (E : PlaneEquation A.P) (rev : Bool) : Prop where
  distinct : A.I ≠ A.J
  initial : ArmEnd K (-E.H) (-E.d) A.I (!rev)
  initial_only : ¬ ArmEnd K E.H E.d A.I (!rev)
  other : ArmEnd K E.H E.d A.I rev
  final : ∀ r, ArmEnd K E.H E.d A.J r
  final_only : ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.J r
  near_J : ∀ t, K.curve t ∈ A.J → ∀ᶠ s in 𝓝 t, E.d ≤ E.H (K.curve s)

structure LateMixed (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (u : ℝ) (q : Fin 5 → ℝ) : Prop where
  first : K.curve (q 0) ∈ A.I
  last : K.curve (q 2) ∈ A.J
  turn : ArmTurn rev q
  before : 0 < u → ∀ x ∈ uIoo (q 0) (q 1), E.H (K.curve x) ≤ E.d
  after : u < 0 → ∀ x ∈ uIoo (q 1) (q 2), E.d ≤ E.H (K.curve x)

namespace ScaleArray.Cluster
variable (c : A.Cluster m n E a other)

theorem actual_ends (rev : Bool) (k : ℕ) :
    K.curve (c.actualFive rev k 0) ∈ A.I ∧ K.curve (c.actualFive rev k 2) ∈ A.J := by
  obtain ⟨ha,hu,hf,hg⟩ := A.pin.ends _ _ (c.signed k).1
  unfold actualFive
  rw [curve_fiveTimes,curve_fiveTimes]
  have e : fiveIdx rev 0 = 0 := by cases rev <;> rfl
  rw [e, Function.comp_apply, fiveProjection]
  constructor
  · split
    · exact hu
    · exact ha
  · cases rev
    · exact hf
    · exact hg

theorem late_mixed (no : ¬ Minor.HasCertificate K)
    (ht : c.lateTrim) (pen : Pentagon (K.curve ∘ fiveTimes c.t rev))
    (zero : firstLabel rev c.i c.j = 0) (one : (if rev then a else other) = 1) :
    ∀ᶠ k in atTop, LateMixed A E rev (if rev then other else a) (c.actualFive rev k) := by
  have s := c.sample rev ht pen
  rw [zero,one] at s
  filter_upwards [(c.actual_conv rev).eventually (c.in_order rev),c.late_arm ht rev pen no E,
    c.late_arm ht rev pen no E.flip] with k ord bound flip
  obtain ⟨l,r⟩ := c.actual_ends rev k
  have contacts (v) (reads : c.Reads rev v) :
      (∃ᶠ x in 𝓝 (v 1), 0 < -(if rev then other else a) * (E.H (K.curve x) - E.d)) ∧
      Partner true (fun x => E.H (K.curve x)) E.d (v 0) (v 2) (v 3) (v 4) := by
    simp only [Reads,zero,one,one_mul] at reads
    exact ⟨by simpa [slot,Model.orient] using reads.1,
      axis_partner (p := v) (K := K) (H := E.H) (d := E.d) s.lt reads.2 _ rfl⟩
  refine ⟨l,r,ArmTurn.of_order ord,fun pos => bound true ?_,?_⟩
  · intro v reads
    obtain ⟨leave,pair⟩ := contacts v reads
    exact Or.inl ⟨leave.mono fun _ h => sub_neg.mp (neg_of_mul_pos_right h (neg_nonpos.mpr pos.le)),pair⟩
  intro neg x hx
  apply neg_le_neg_iff.mp
  refine flip false ?_ x hx
  intro v reads
  obtain ⟨leave,pair⟩ := contacts v reads
  have pos := leave.mono fun _ h => sub_pos.mp (pos_of_mul_pos_right h (neg_nonneg.mpr neg.le))
  refine Or.inl ⟨pos.mono (fun y hy => neg_lt_neg hy),?_⟩
  simpa [Partner,PlaneEquation.flip] using pair

end ScaleArray.Cluster
end
end Tame.Ray.Box
end

/-! ## FixedArmDef -/
section

/-! Fix one increasing interval of length less than one, read in the
mixed direction, between the two closed sections. Its endpoints are
the last point in the first section and the first point in the second. -/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

namespace Mixed
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ}

def height (K : Knot) {P : Set Space} (E : PlaneEquation P) (rev : Bool) (t : ℝ) : ℝ :=
  E.H (K.curve (orientTime rev t)) - E.d

structure FixedArm (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (x y : ℝ) : Prop where
  gap : Gap (height K E rev) x y
  short : y < x+1
  first : K.curve (orientTime rev x) ∈ A.I
  last : K.curve (orientTime rev y) ∈ A.J
  outside : ∀ t ∈ Ioo x y, K.curve (orientTime rev t) ∉ A.I ∧ K.curve (orientTime rev t) ∉ A.J
  distinct : A.I ≠ A.J

@[simp] theorem orientTime_twice (r : Bool) (t : ℝ) :
    orientTime r (orientTime r t) = t := by cases r <;> simp [orientTime]

theorem orientTime_between {r : Bool} {a b t : ℝ}
    (h : t ∈ Ioo (orientTime r a) (orientTime r b)) : orientTime r t ∈ uIoo a b := by
  cases r
  · rw [uIoo_of_lt (show a < b from h.1.trans h.2)]
    exact h
  simp only [orientTime,if_true,mem_Ioo] at h ⊢
  rw [uIoo_of_gt (by linarith : b < a)]
  exact ⟨by linarith, by linarith⟩

theorem oriented_turn {p : Fin 5 → ℝ} (ord : ArmTurn rev p) :
    orientTime rev (p 0) < orientTime rev (p 1) ∧
    orientTime rev (p 1) < orientTime rev (p 2) ∧
    orientTime rev (p 2) < orientTime rev (p 0) + 1 := by
  cases rev
  · exact ord
  simp only [orientTime,if_true,ArmTurn] at ord ⊢
  exact ⟨neg_lt_neg ord.2.1,neg_lt_neg ord.1,by linarith [ord.2.2]⟩

theorem FixedArm.of_turn (mix : MixedEnds A E rev) {p : Fin 5 → ℝ}
    (hi : K.curve (p 0) ∈ A.I) (hj : K.curve (p 2) ∈ A.J) (ord : ArmTurn rev p) :
    ∃ x y, FixedArm A E rev x y := by
  have turn : if rev then p 2 < p 0 ∧ p 0 < p 2+1 else p 0 < p 2 ∧ p 2 < p 0+1 := by
    cases rev <;> exact ⟨ord.1.trans ord.2.1,ord.2.2⟩
  obtain ⟨a,b,bounds,front,rear,open_gap,gap⟩ :=
    gap_on_arm (listed_closed A.pin.listed) E A.pin.left A.pin.right mix.distinct rev
      mix.initial_only (mix.final_only rev) hi hj turn
  refine ⟨_,_,gap,?_,?_,?_,fun _ h => open_gap _ (orientTime_between h),mix.distinct⟩
  · have lt := gap.lt
    have len := (oriented_turn ord).2.2
    cases rev <;> simp only [orientTime,Bool.false_eq_true,↓reduceIte] at lt len ⊢ <;>
      rcases bounds with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> linarith
  · rw [orientTime_twice]
    exact front _ right_mem_uIcc
  rw [orientTime_twice]
  exact rear _ left_mem_uIcc

end Mixed

end
end Tame.Ray.Box
end

/-! ## FixedArmShift -/
section

/-! Align the initial point of any other turn with the period immediately
preceding the fixed terminal point. Connectedness of both sections forces
the fixed gap to lie entirely within the translated turn, with planar
subarcs on either side. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

theorem curve_shift (K : Knot) (r : Bool) (t : ℝ) (z : ℤ) :
    K.curve (orientTime r (t + (z:ℝ))) = K.curve (orientTime r t) := by
  cases r
  · simpa only [orientTime,Bool.false_eq_true,↓reduceIte,mul_one]
      using K.periodic.int_mul z t
  simp only [orientTime,if_true,neg_add]
  simpa only [mul_one,sub_eq_add_neg] using K.periodic.sub_int_mul_eq (x := -t) z

private theorem section_turn {K : Knot} {P D : Set Space}
    (sec : SectionInterval K P D) (hp : IsClosed P)
    {r : Bool} {c s t : ℝ} (off : K.curve (orientTime r c) ∉ D)
    (hs : K.curve (orientTime r s) ∈ D) (ht : K.curve (orientTime r t) ∈ D)
    (sc : s ∈ Ioo c (c+1)) (tc : t ∈ Ioo c (c+1)) :
    ∀ u ∈ uIcc s t, K.curve (orientTime r u) ∈ D := by
  cases r
  · exact sec.in_turn hp off hs ht sc tc
  simp only [orientTime,if_true] at off hs ht ⊢
  have off' : K.curve (-c-1) ∉ D := by
    have eq : K.curve (-c-1) = K.curve (-c) := by simpa using (K.periodic (-c-1)).symm
    rwa [eq]
  intro u hu
  apply sec.in_turn hp off' hs ht ⟨by linarith [sc.2],by linarith [sc.1]⟩
      ⟨by linarith [tc.2],by linarith [tc.1]⟩
  rw [mem_uIcc] at hu ⊢
  rcases hu with ⟨l,h⟩|⟨l,h⟩
  · exact Or.inr ⟨neg_le_neg h,neg_le_neg l⟩
  exact Or.inl ⟨neg_le_neg h,neg_le_neg l⟩

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ}

namespace FixedArm
variable (arm : FixedArm A E rev x y)
include arm

theorem enclose {s t : ℝ} (hi : K.curve (orientTime rev s) ∈ A.I)
    (hj : K.curve (orientTime rev t) ∈ A.J) (lt : s < t) (short : t < s+1) :
    ∃ z : ℤ, s + z ≤ x ∧ y ≤ t + z ∧
      (∀ u ∈ Icc (s + z) x, K.curve (orientTime rev u) ∈ A.I) ∧
      (∀ u ∈ Icc y (t + z), K.curve (orientTime rev u) ∈ A.J) := by
  let z := -⌊s-(y-1)⌋
  have hs : K.curve (orientTime rev (s + z)) ∈ A.I := by rwa [curve_shift]
  have ht : K.curve (orientTime rev (t + z)) ∈ A.J := by rwa [curve_shift]
  have sy : s + z < y := by
    unfold z
    rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one (s-(y-1))]
  have ys : y-1 < s + z := by
    have le : y-1 ≤ s + z := by
      unfold z
      rw [Int.cast_neg]
      linarith [Int.floor_le (s-(y-1))]
    apply le.lt_of_ne
    intro e
    have es : s + z + ((1:ℤ):ℝ) = y := by rw [Int.cast_one]; linarith
    apply A.pin.left.outside A.pin.right arm.distinct hs
    rw [← curve_shift K rev (s+z) 1, es]
    exact arm.last
  have sx : s + z ≤ x := le_of_not_gt fun h => (arm.outside _ ⟨h,sy⟩).1 hs
  have hp := listed_closed A.pin.listed
  have off : K.curve (orientTime rev (y-1)) ∉ A.I := by
    have es : y-1 + ((1:ℤ):ℝ) = y := by rw [Int.cast_one]; ring
    rw [← curve_shift K rev (y-1) 1,es]
    exact A.pin.right.outside A.pin.left arm.distinct.symm arm.last
  have front := section_turn A.pin.left hp off hs arm.first
    ⟨ys,by linarith⟩ ⟨by linarith [arm.short],by linarith [arm.gap.lt]⟩
  have rear := section_turn A.pin.right hp
    (A.pin.left.outside A.pin.right arm.distinct hs) arm.last ht
    ⟨sy,by linarith⟩ ⟨by linarith,by linarith⟩
  have yt : y ≤ t + z := by
    by_contra! ty
    have xt : x < t + z := by
      by_contra! tx
      apply A.pin.left.outside A.pin.right arm.distinct arm.first
      exact rear x (by rw [uIcc_of_ge ty.le]; exact ⟨tx,arm.gap.lt.le⟩)
    exact (arm.outside _ ⟨xt,ty⟩).2 ht
  rw [uIcc_of_le sx] at front
  rw [uIcc_of_le yt] at rear
  exact ⟨z,sx,yt,front,rear⟩

end FixedArm
end
end Tame.Ray.Box.Mixed
end

/-! ## PicEqTail -/
section

/-! A predicate checked along every convergent signed extraction
eventually holds for all records with these signs in the row. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem signed_tail (A : ScaleArray K L) (m n : ℕ) (E : PlaneEquation A.P)
    (i j : Fin 6) (a b : ℝ) (P : ∀ k, (A.test m n k).S → Prop)
    (pass : ∀ c : A.Cluster m n E a b, c.i = i → c.j = j →
      ∀ᶠ k in atTop, P (c.φ k) (c.z (c.φ k))) :
    ∀ᶠ k in atTop, ∀ z : (A.test m n k).S, A.Signed E a b i j z → P k z := by
  classical
  by_contra fail
  have many : ∃ᶠ k in atTop, ∃ z : (A.test m n k).S, A.Signed E a b i j z ∧ ¬ P k z := by
    apply (not_eventually.mp fail).mono
    intro k h
    push Not at h
    exact h
  obtain ⟨c,ei,ej,bad⟩ := A.subcluster m n E i j a b (fun k z => ¬ P k z) many
  obtain ⟨k,hk⟩ := (pass c ei ej).exists
  exact bad k hk

end
end Tame.Ray.Box.ScaleArray
end

/-! ## LateRecord -/
section

/-!
# Reading the original signed record on the mixed arm

The ordering of the station pair determines how to read the two
requested signs. Once read, the first selected index must be zero.
The conclusion retains the original station gap and the original
six-clock positions used to define the five projected times.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {a other u : ℝ} {rev : Bool}

namespace ScaleArray

def LateRecord (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (u : ℝ) (i j : Fin 6) (z : (A.test m n k).S) : Prop :=
  A.Signed E (if rev then 1 else u) (if rev then u else 1) i j z ∧
  A.mark z rev + (A.R 0).σ ≤ A.mark z (!rev) ∧ firstLabel rev i j = 0 ∧
  LateMixed A E rev u (fiveTimes (A.clock6 z ∘ fiveProjection i j) rev)

end ScaleArray

theorem MixedEnds.first_zero (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K)
    {i j : Fin 6} {p : Fin 5 → ℝ} (ne : u ≠ 0)
    (s : FiveSample K A.I A.J E rev p i j u (if i = 0 then 1 else -u)) :
    i = 0 := by
  rcases ne.lt_or_gt with n|h
  · have away := A.pin.right.outside A.pin.left mix.distinct.symm s.last
    have back : if !rev then p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 0 + 1
        else p 2 < p 1 ∧ p 1 < p 0 ∧ p 0 < p 2 + 1 := by
      cases rev <;> exact (ArmTurn.of_order s.ord)
    have low := (mix.initial _ _ _ back away s.first).1
    rw [uIoo_comm] at low
    exact s.flip.must_start no (neg_pos.mpr n) (fun e => by simp [e,n]) low
  have out := A.pin.left.outside A.pin.right mix.distinct s.first
  exact s.must_start no h (fun e => by simp [e,h]) (mix.final rev _ _ _ (ArmTurn.of_order s.ord) out s.last).1

theorem ScaleArray.Cluster.late_record (c : A.Cluster m n E a other)
    (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K)
    (ht : c.lateTrim) (st : c.StationOrder rev)
    (pen : Pentagon (K.curve ∘ fiveTimes c.t rev)) (ne : u ≠ 0)
    (first : (if rev then other else a) = u)
    (last : (if rev then a else other) = (if firstLabel rev c.i c.j = 0 then 1 else -u)) :
    ∀ᶠ k in atTop, A.LateRecord E rev u c.i c.j (c.z (c.φ k)) := by
  have s := c.sample rev ht pen
  rw [first,last] at s
  have zero := mix.first_zero no ne s
  rw [if_pos zero] at last
  have ea : (if rev then (1:ℝ) else u) = a := by
    cases rev
    · exact first.symm
    · exact last.symm
  have eb : (if rev then u else (1:ℝ)) = other := by
    cases rev
    · exact last.symm
    · exact first.symm
  have mixed := c.late_mixed no ht pen zero last
  rw [first] at mixed
  filter_upwards [c.station_gap_late st,mixed] with k gap recd
  exact ⟨by rw [ea,eb]; exact c.signed k,gap,zero,recd⟩

end
end Tame.Ray.Box
end

/-! ## LateRecords -/
section

/-!
# The two tests give the endpoint obstructions and the late records at once

Keep both consequences of each limiting pentagon. The exclusion of one
endpoint sign needs no choice of mixed ends. Once those ends are fixed,
the same limit supplies the late record with its original six times.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {rev : Bool}

namespace ScaleArray
variable (ready : A.Ready m) (no : ¬ Minor.HasCertificate K) (ne : A.I ≠ A.J)
include ready no ne

theorem Ready.axis (n : ℕ) (E : PlaneEquation A.P) :
    ∀ᶠ k in atTop, ∀ (b : Bool) (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if b ∧ j ≠ 5 then -1 else 1)
        (if ¬b ∧ i ≠ 0 then -1 else 1) i j z →
      A.mark z b < A.mark z (!b) →
        ¬ ArmEnd K E.H E.d A.I (!b) ∧ (MixedEnds A E b → A.LateRecord E b 1 i j z) := by
  refine eventually_all.mpr fun b => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j (if b ∧ j ≠ 5 then -1 else 1)
    (if ¬b ∧ i ≠ 0 then -1 else 1)
    (fun _ z => A.mark z b < A.mark z (!b) →
      ¬ ArmEnd K E.H E.d A.I (!b) ∧ (MixedEnds A E b → A.LateRecord E b 1 i j z))
  intro c ei ej
  obtain ⟨ht,pic⟩ := ready n c
  obtain ⟨v,st,pen⟩ := c.pentagon pic
  by_cases dir : v = b
  case neg =>
    filter_upwards [c.station_gap_late st] with k gap earlier
    have lt := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap
    cases v <;> cases b <;> first | exact (dir rfl).elim | exact (lt_asymm earlier lt).elim
  subst v
  have first : (if b then (if ¬b ∧ i ≠ 0 then (-1:ℝ) else 1)
      else (if b ∧ j ≠ 5 then -1 else 1)) = 1 := by cases b <;> simp
  have last : (if b then (if b ∧ j ≠ 5 then (-1:ℝ) else 1)
      else (if ¬b ∧ i ≠ 0 then -1 else 1)) = (if firstLabel b c.i c.j = 0 then 1 else -1) := by
    rw [ei,ej]
    have mir : ∀ k, mirrorLabel k = 0 ↔ k = 5 := by decide
    cases b <;> simp [firstLabel,mir,ite_not]
  have s := c.sample b ht pen
  rw [first,last] at s
  have away := s.block_start no (A.pin.right.outside A.pin.left ne.symm s.last)
  have pass := eventually_all.mpr (fun mix : MixedEnds A E b =>
    c.late_record mix no ht st pen one_ne_zero first last)
  rw [ei,ej] at pass
  exact pass.mono fun _ h _ => ⟨away,h⟩

theorem Ready.opposite (n : ℕ) (E : PlaneEquation A.P) (rev : Bool)
    (pos : ArmEnd K E.H E.d A.J (!rev)) :
    ∀ᶠ k in atTop, ∀ (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if rev then 1 else -1) (-(if rev then 1 else -1)) i j z →
      ¬ ArmEnd K (-E.H) (-E.d) A.J rev ∧ (MixedEnds A E rev → A.LateRecord E rev (-1) i j z) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j (if rev then 1 else -1)
    (-(if rev then 1 else -1)) (fun _ z => ¬ ArmEnd K (-E.H) (-E.d) A.J rev ∧
      (MixedEnds A E rev → A.LateRecord E rev (-1) i j z))
  intro c ei ej
  obtain ⟨ht,pic⟩ := ready n c
  obtain ⟨v,st,pen⟩ := c.pentagon pic
  have same : v = rev := by
    by_contra h
    have s := c.sample v ht pen
    have pair : FiveSample K A.I A.J E v (fiveTimes c.t v) (firstLabel v c.i c.j)
        (lastLabel v c.i c.j) 1 (-1) := by
      cases v <;> cases rev <;> first | exact (h rfl).elim | simpa using s
    have e : (!rev) = v := Bool.not_eq.mpr (Ne.symm h)
    exact pair.block_end no (A.pin.left.outside A.pin.right ne pair.first) (e ▸ pos)
  subst v
  have back : FiveSample K A.I A.J E.flip rev (fiveTimes c.t rev) (firstLabel rev c.i c.j)
      (lastLabel rev c.i c.j) 1 (-1) := by
    have s := (c.sample rev ht pen).flip
    cases rev <;> simpa using s
  have away := back.block_end no (A.pin.left.outside A.pin.right ne back.first)
  have pass := eventually_all.mpr (fun mix : MixedEnds A E rev =>
    c.late_record mix no ht st pen (neg_ne_zero.mpr one_ne_zero)
      (by cases rev <;> simp) (by cases rev <;> simp))
  rw [ei,ej] at pass
  exact pass.mono fun _ h => ⟨away,h⟩

end ScaleArray

namespace MixedEnds
variable (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K) (ready : A.Ready m)
include mix no ready

theorem axis_records (n : ℕ) :
    ∀ᶠ k in atTop, ∀ (b : Bool) (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E (if b ∧ j ≠ 5 then -1 else 1)
        (if ¬b ∧ i ≠ 0 then -1 else 1) i j z →
      A.mark z b < A.mark z (!b) → b = rev ∧ A.LateRecord E rev 1 i j z := by
  filter_upwards [ready.axis no mix.distinct n E] with k use b i j z s earlier
  obtain ⟨away,pass⟩ := use b i j z s earlier
  have e : b = rev := by
    by_contra h
    exact away ((Bool.not_eq.mpr h).symm ▸ mix.other)
  subst b
  exact ⟨rfl,pass mix⟩

end MixedEnds
end
end Tame.Ray.Box
end

/-! ## RecordRecovery -/
section

/-! Project a six-point record to the five chosen times. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a b : ℝ}

def projectFive (A : ScaleArray K L) {m n k : ℕ} (z : (A.test m n k).S)
    (rev : Bool) (i j : Fin 6) := fiveTimes (A.clock6 z ∘ fiveProjection i j) rev

end
end Tame.Ray.Box.ScaleArray
end

/-! ## LateFields -/
section

/-! The mixed hit in a five-point record is the original ray contact. -/
namespace Tame.Ray.Box
open Set Filter Topology Split ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}
    {E : PlaneEquation A.P} {rev : Bool}

theorem ScaleArray.projectFive_one (A : ScaleArray K L) (z : (A.test m n k).S)
    (rev : Bool) (i j : Fin 6) :
    A.projectFive z rev i j 1 = A.clock6 z (if rev then 5 else 2) := by
  cases rev <;> simp [projectFive,fiveTimes,fiveIdx,fiveProjection]

end
end Tame.Ray.Box
end

/-! ## HitTargets -/
section

/-! Compact projected targets on a single test. The inequalities for the
two colors include a fixed positive station margin, so no strict-order
boundary needs to be discarded when taking a limit of records. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)
    {m n k : ℕ} (E : PlaneEquation A.P) (rev : Bool)

def hitPoint (rev : Bool) (z : (A.test m n k).S) : Space :=
  K.curve (A.clock6 z (if rev then 5 else 2))

def allHits (rev : Bool) (m n k : ℕ) : Set Space :=
  (A.hitPoint (m := m) (n := n) (k := k) rev) ''
    {z | (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))}

theorem hitPoint_cont (m n k : ℕ) :
    Continuous (A.hitPoint (m := m) (n := n) (k := k) rev) :=
  K.continuous.comp ((continuous_apply _).comp
    ((timesOf_cont (A.test m n k).hw (A.test m n k).hs).comp continuous_subtype_val))

theorem hits_on {x : Space} (hx : x ∈ A.allHits rev m n k) (G : PlaneEquation A.P) :
    x ∈ range K.curve ∩ A.P := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨mem_range_self _,((A.pin.universal _ G).1 z hz).1 _⟩

end
end Tame.Ray.Box.ScaleArray
end

/-! ## ArmContinuum -/
section

/-! The fixed arm is embedded on its whole closed parameter interval. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

def point (K : Knot) (rev : Bool) (t : ℝ) := K.curve (orientTime rev t)

theorem point_cont (K : Knot) (rev : Bool) : Continuous (point K rev) := by
  apply K.continuous.comp
  cases rev
  · exact continuous_id
  exact continuous_neg

theorem point_ne (K : Knot) (rev : Bool) (h : s < t) (ht : t < s+1) :
    point K rev s ≠ point K rev t := by
  cases rev
  · exact knot_distinct K h ht
  exact (knot_distinct K (neg_lt_neg h) (by linarith)).symm

namespace FixedArm
variable (arm : FixedArm A E rev x y)
include arm

theorem injective : InjOn (point K rev) (Icc x y) := by
  intro s hs t ht eq
  rcases lt_trichotomy s t with h|h|h
  · exact (point_ne K rev h (by linarith [arm.short,ht.2,hs.1]) eq).elim
  · exact h
  exact (point_ne K rev h (by linarith [arm.short,hs.2,ht.1]) eq.symm).elim

end FixedArm
end
end Tame.Ray.Box.Mixed
end

/-! ## FixedArm -/
section

/-! Compare the mixed hit directly with a positive marker followed by a negative
marker. The late interval bounds force the hit to the side selected by its sign,
including when the hit lies on one of the two planar end sections. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ}

private theorem shift_between {s t u : ℝ} {z : ℤ}
    (h : u ∈ Ioo (orientTime rev s + z) (orientTime rev t + z)) :
    orientTime rev (u-z) ∈ uIoo s t :=
  orientTime_between ⟨by linarith [h.1],by linarith [h.2]⟩

private theorem shift_height {P : Set Space} (E : PlaneEquation P)
    (K : Knot) (r : Bool) (u : ℝ) (z : ℤ) :
    height K E r u = E.H (K.curve (orientTime r (u-z))) - E.d := by
  rw [← curve_shift K r (u-z) z,sub_add_cancel]
  rfl

theorem FixedArm.cut (arm : FixedArm A E rev x y) {r u a : ℝ} {p : Fin 5 → ℝ}
    (c : LateMixed A E rev a p) (xr : x < r) (ru : r < u) (uy : u < y)
    (pos : 0 < height K E rev r) (neg : height K E rev u < 0) :
    (0 < a → K.curve (p 1) ∈ A.I ∪ point K rev '' Icc x r) ∧
    (a < 0 → K.curve (p 1) ∈ A.J ∪ point K rev '' Icc r y) := by
  obtain ⟨lt,gt,len⟩ := oriented_turn c.turn
  obtain ⟨z,sx,yt,front,rear⟩ := arm.enclose
    (s := orientTime rev (p 0)) (t := orientTime rev (p 2))
    (by rw [orientTime_twice]; exact c.first) (by rw [orientTime_twice]; exact c.last)
    (lt.trans gt) len
  let q := orientTime rev (p 1) + (z:ℝ)
  have eq : point K rev q = K.curve (p 1) := by rw [point,curve_shift,orientTime_twice]
  rw [← eq]
  constructor
  · intro ha
    have qr : q ≤ r := by
      by_contra! bad
      rw [shift_height E K rev r z] at pos
      exact pos.not_ge (sub_nonpos.mpr (c.before ha _
        (shift_between (z := z) ⟨sx.trans_lt xr,bad⟩)))
    rcases le_total q x with h|h
    · exact .inl (front q ⟨add_le_add_left lt.le _,h⟩)
    exact .inr ⟨q,⟨h,qr⟩,rfl⟩
  intro ha
  have uq : u ≤ q := by
    by_contra! bad
    rw [shift_height E K rev u z] at neg
    exact neg.not_ge (sub_nonneg.mpr (c.after ha _
      (shift_between (z := z) ⟨bad,uy.trans_le yt⟩)))
  rcases le_total y q with h|h
  · exact .inl (rear q ⟨h,add_le_add_left gt.le _⟩)
  exact .inr ⟨q,⟨ru.le.trans uq,h⟩,rfl⟩

end
end Tame.Ray.Box.Mixed
end

/-! ## FinalSigns -/
section

/-!
# Which departures survive on distinct intervals

Opposite constant requests rule out different signs at the two ends of
the second section. A pair of positive, rapidly decreasing requests
rules out a common sign at the two ends of the first section.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

namespace ScaleArray
variable (no : ¬ Minor.HasCertificate K) (ne : A.I ≠ A.J)
include no ne

theorem final_consistent (E : PlaneEquation A.P) :
    ¬ (ArmEnd K E.H E.d A.J false ∧ ArmEnd K (-E.H) (-E.d) A.J true) := by
  rintro ⟨f,r⟩
  obtain ⟨m,hm⟩ := A.ready.exists
  obtain ⟨k,late⟩ := (hm.opposite no ne 0 E true f).exists
  obtain ⟨z,hz,i,j,ij,si,sj,_⟩ := A.both (cell m 0 k) E 1 one_ne_zero
  exact (late i j z ⟨hz,ij,si,sj⟩).1 r

theorem initial_incompatible (E : PlaneEquation A.P) :
    ¬ (ArmEnd K E.H E.d A.I false ∧ ArmEnd K E.H E.d A.I true) := by
  rintro ⟨f,r⟩
  obtain ⟨m,hm⟩ := A.ready.exists
  obtain ⟨k,late⟩ := (hm.axis no ne 0 E).exists
  obtain ⟨b,i,j,z,sg,sep⟩ := A.axis_request m 0 k E
  apply (late b i j z sg sep).1
  cases b
  · exact r
  · exact f

theorem orient_final :
    ∃ E : PlaneEquation A.P, (∀ r, ArmEnd K E.H E.d A.J r) ∧
      ∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.J r := by
  have hp := listed_closed A.pin.listed
  obtain ⟨G⟩ := plane_equation ⟨A.P,A.pin.listed⟩
  let E : PlaneEquation A.P := G
  have choose : ∃ F : PlaneEquation A.P, ArmEnd K F.H F.d A.J false := by
    rcases arm_end_choice hp E A.pin.right false with h|h
    · exact ⟨E,h⟩
    exact ⟨E.flip,h⟩
  obtain ⟨F,hf⟩ := choose
  have nt : ¬ ArmEnd K (-F.H) (-F.d) A.J true :=
    fun h => A.final_consistent no ne F ⟨hf,h⟩
  have ht := (arm_end_choice hp F A.pin.right true).resolve_right nt
  have nf : ¬ ArmEnd K (-F.H) (-F.d) A.J false := by
    intro h
    apply A.final_consistent no ne F.flip
    refine ⟨h,?_⟩
    simpa only [PlaneEquation.flip,neg_neg] using ht
  exact ⟨F,fun r => by cases r <;> assumption,fun r => by cases r <;> assumption⟩

theorem mixed_ends : ∃ (E : PlaneEquation A.P) (rev : Bool), MixedEnds A E rev := by
  obtain ⟨E,yes,only⟩ := A.orient_final no ne
  have hp := listed_closed A.pin.listed
  have upper := arm_end_nonneg hp E A.pin.right (only false) (only true)
  have pos := A.initial_incompatible no ne E
  have right := arm_end_choice hp E A.pin.left true
  rcases arm_end_choice hp E A.pin.left false with f|f
  · have nt := fun t => pos ⟨f,t⟩
    exact ⟨E,false,ne,right.resolve_left nt,nt,f,yes,only,upper⟩
  have t := right.resolve_right fun r => A.initial_incompatible no ne E.flip ⟨f,r⟩
  exact ⟨E,true,ne,f,fun g => pos ⟨g,t⟩,t,yes,only,upper⟩

end ScaleArray
end
end Tame.Ray.Box
end

/-! ## SweepConeDef -/
section

/-!
# Coordinates of a two-color sweep

The mixed color is `rev`. In angular order the horizontal and vertical
axes have indices 0 and 5. A signed column can contribute negatively in
coordinate `b` only away from the perpendicular axis.
-/

namespace Tame.Ray.Box.ConeTest
open Set
noncomputable section

def sweepAxis (b : Bool) : Fin 6 := if b then 5 else 0

variable {K : Knot} (D : ConeTest K) {P : Set Space}

def sweepNonneg (E : PlaneEquation P) (z : D.S) (b : Bool) : Prop :=
  ∀ j : Fin 6, j ≠ sweepAxis (!b) → ¬ D.side E.H E.d z.val j (-Model.orient j)

end
end Tame.Ray.Box.ConeTest
end

/-! ## SweepConePair -/
section

/-!
# Angular bounds for a scaled request

The nearer axis is unchanged on decreasing the perpendicular weight.
-/

namespace Tame.Ray.Box.ConeTest
open Displacement
noncomputable section

variable {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)

include sec in
/-- Increasing the relative horizontal weight preserves every strict
lower slope comparison. -/
theorem sweep_horizontal_ratio {x y u v : ℝ} (hx : 0 < x) (hv : 0 < v)
    (ratio : v ≤ u) (i : Fin 6) (h : 0 < det (x,y) (f i)) :
    0 < det (u*x,v*y) (f i) := by
  have e : det (u*x,v*y) (f i) =
      v * det (x,y) (f i) + ((u-v)*x) * (f i).2 := by unfold det; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos hv h)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ratio) hx.le) (sec.first i).2.1)

include sec in
/-- Increasing the relative vertical weight preserves every strict
upper slope comparison. -/
theorem sweep_vertical_ratio {x y u v : ℝ} (hy : 0 < y) (hu : 0 < u)
    (ratio : u ≤ v) (i : Fin 6) (h : 0 < det (f i) (x,y)) :
    0 < det (f i) (u*x,v*y) := by
  have e : det (f i) (u*x,v*y) =
      u * det (f i) (x,y) + ((v-u)*y) * (f i).1 := by unfold det; ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos hu h)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ratio) hy.le) (sec.first i).1)

end
end Tame.Ray.Box.ConeTest
end

/-! ## SweepConeSigns -/
section

/-!
# Pointwise cone calculations for varying station multipliers

All conclusions refer to the two actual contacts on the same universal
record. In particular a zero entry does not require a limiting argument.
-/

namespace Tame.Ray.Box.ConeTest
open Displacement Split Set
noncomputable section

theorem sweep_ratio {f : Fin 6 → ℝ × ℝ} (sec : Model.Sectors f)
    {b : Bool} {x y u v : ℝ} (ax : NearAxis f b x y) (hu : 0 < u) (hv : 0 < v)
    (ratio : if b then u ≤ v else v ≤ u) : NearAxis f b (u*x) (v*y) := by
  obtain ⟨hx,hy,h⟩ := ax
  refine ⟨mul_pos hu hx,mul_pos hv hy,?_⟩
  cases b
  · exact fun i hi => sweep_horizontal_ratio sec hx hv ratio i (h i hi)
  · exact fun i hi => sweep_vertical_ratio sec hy hu ratio i (h i hi)

variable {K : Knot} (D : ConeTest K) {P : Set Space}

variable {p : D.B} {E : PlaneEquation P} (h : D.Universal p P E)
    (z : D.S) (inside : D.base z ∈ connectedComponent p)

variable (reg : D.Regular)
include h inside reg

theorem sweep_nonneg {w : Plane} {b : Bool} (hit : D.cone E.H E.d z.val w)
    (nn : D.sweepNonneg E z b) : 0 ≤ (if b then w.2 else w.1) := by
  obtain ⟨i,j,u,v,_,eq,si,sj⟩ := D.sweep_angles h z inside hit
  have sec := D.sectors_at reg z
  have col (k : Fin 6) (t : ℝ)
      (sk : ∀ a : ℝ, 0 < a * t → D.side E.H E.d z.val k (a * Model.orient k)) :
      0 ≤ t * (if b then (D.unsigned z.val k).2 else (D.unsigned z.val k).1) := by
    by_cases hk : k = sweepAxis (!b)
    · cases b <;> simp [hk,sweepAxis,sec.Dx,sec.Vy]
    have ht : 0 ≤ t := by
      by_contra! neg
      exact nn k hk (by simpa using sk (-1) (by simpa using neg))
    apply mul_nonneg ht
    split
    · exact (sec.first k).2.1
    · exact (sec.first k).1
  rw [← eq]
  have good := add_nonneg (col i u si) (col j v sj)
  cases b <;> exact good

/-- A single-axis request either uses its own signed contact or has two
off-axis contacts in the indicated angular order. -/
theorem sweep_axis_cases {s t : ℝ} (st : 0 < s*t) (b : Bool)
    (hit : D.cone E.H E.d z.val (if b then (0,t) else (t,0))) :
    D.side E.H E.d z.val (sweepAxis b) (-s) ∨
    ∃ i j : Fin 6, i < j ∧ i ≠ sweepAxis b ∧ j ≠ sweepAxis b ∧
      D.side E.H E.d z.val i ((if b then -s else s) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if b then -s else s) * Model.orient j) := by
  obtain ⟨i,j,ij,si,sj⟩ := D.sweep_dets h z inside reg hit
  have sec := D.sectors_at reg z
  have px (k : Fin 6) (h : k < 5) : 0 < (D.unsigned z.val k).1 := by
    have p := sec.det k 5 h
    rw [sec.Dx,mul_zero] at p
    exact pos_of_mul_pos_left p sec.Dy.le
  have py (k : Fin 6) (h : 0 < k) : 0 < (D.unsigned z.val k).2 := by
    have p := sec.det 0 k h
    rw [sec.Vy,zero_mul] at p
    exact pos_of_mul_pos_right p sec.Vx.le
  cases b
  · have jp : 0 < j := by omega
    have first := si s (by simpa [det,← mul_assoc] using mul_pos st (py j jp))
    by_cases e : i = 0
    · exact .inl (by simpa [sweepAxis,e,Model.orient] using first)
    refine .inr ⟨i,j,ij,e,jp.ne',first,sj (-s) ?_⟩
    simpa [det,mul_comm _ t,mul_left_comm,mul_assoc] using mul_pos st (py i (by omega))
  · have ip : i < 5 := by omega
    have second := sj s (by
      simpa [det,mul_comm _ t,mul_left_comm,mul_assoc] using mul_pos st (px i ip))
    by_cases e : j = 5
    · exact .inl (by simpa [sweepAxis,e,Model.orient] using second)
    refine .inr ⟨i,j,ij,ip.ne,e,si (-s) ?_,by simpa using second⟩
    simpa [det,← mul_assoc] using mul_pos st (px j (by omega))

variable {b rev : Bool} {x y r d : ℝ}
    (ax : NearAxis (D.unsigned z.val) b x y) (hit : D.sweepHit E z rev x y r d)
include ax hit

theorem sweep_red (nn : D.sweepNonneg E z (!rev)) : 0 ≤ r := by
  have good := D.sweep_nonneg h z inside reg hit nn
  cases rev
  · exact nonneg_of_mul_nonneg_left good ax.2.1
  · exact nonneg_of_mul_nonneg_left good ax.1

theorem sweep_vert (hz : r = 0) {s : ℝ} (sign : s = 1 ∨ s = -1) (hsd : 0 < s*d)
    (nn : D.sweepNonneg E z (!rev)) : D.side E.H E.d z.val (sweepAxis rev) (-s) := by
  have ht : 0 < s * (d * (if rev then y else x)) := by
    rw [← mul_assoc]
    exact mul_pos hsd (by split; exact ax.2.1; exact ax.1)
  have hit' : D.cone E.H E.d z.val
      (if rev then (0,d * (if rev then y else x)) else (d * (if rev then y else x),0)) := by
    cases rev <;> simpa [sweepHit,hz] using hit
  rcases D.sweep_axis_cases h z inside reg ht rev hit' with ok|⟨i,j,_,ni,nj,si,sj⟩
  · exact ok
  unfold sweepNonneg at nn
  rw [Bool.not_not] at nn
  exfalso
  rcases sign with rfl|rfl <;> cases rev
  · exact nn j nj (by simpa using sj)
  · exact nn i ni (by simpa using si)
  · exact nn i ni (by simpa using si)
  · exact nn j nj (by simpa using sj)

theorem sweep_horiz (hr : 0 < r) (hd : d = 0) :
    D.side E.H E.d z.val (sweepAxis (!rev)) (-1) ∨
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev then 1 else -1) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if rev then 1 else -1) * Model.orient j) := by
  have ht : 0 < (1:ℝ) * (r * (if rev then x else y)) :=
    mul_pos one_pos (mul_pos hr (by split; exact ax.1; exact ax.2.1))
  have hit' : D.cone E.H E.d z.val
      (if !rev then (0,r * (if rev then x else y)) else (r * (if rev then x else y),0)) := by
    cases rev <;> simpa [sweepHit,hd] using hit
  rcases D.sweep_axis_cases h z inside reg ht (!rev) hit' with ok|⟨i,j,ij,_,_,si,sj⟩
  · exact .inl ok
  right
  refine ⟨i,j,ij,?_,?_⟩
  · cases rev <;> exact si
  · cases rev <;> exact sj

theorem sweep_pos (hr : 0 < r) (hd : 0 < d) (ratio : if b = rev then r ≤ d else d ≤ r) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if b ∧ j ≠ 5 then -1 else 1) * Model.orient i) ∧
      D.side E.H E.d z.val j ((if ¬b ∧ i ≠ 0 then -1 else 1) * Model.orient j) := by
  have ax' : NearAxis (D.unsigned z.val) b
      ((if rev then r else d)*x) ((if rev then d else r)*y) := by
    apply sweep_ratio (D.sectors_at reg z) ax
    · split <;> assumption
    · split <;> assumption
    · cases b <;> cases rev <;> simpa using ratio
  exact D.axis_signs h z inside reg ax' hit

theorem sweep_neg (hr : 0 < r) (hd : d < 0) :
    ∃ i j : Fin 6, i < j ∧
      D.side E.H E.d z.val i ((if rev then 1 else -1) * Model.orient i) ∧
      D.side E.H E.d z.val j (-(if rev then 1 else -1) * Model.orient j) := by
  let w : Plane := ((if rev then r else d)*x, (if rev then d else r)*y)
  let a : ℝ := if rev then 1 else -1
  have hx : 0 < a * w.1 := by
    cases rev <;> simp [a,w,mul_pos hr ax.1,mul_neg_of_neg_of_pos hd ax.1]
  have hy : a * w.2 < 0 := by
    cases rev <;> simp [a,w,mul_pos hr ax.2.1,mul_neg_of_neg_of_pos hd ax.2.1]
  have strict (k : Fin 6) : 0 < a * det w (D.unsigned z.val k) := by
    obtain ⟨s,t,st⟩ := (D.sectors_at reg z).first k
    rw [det,mul_sub,← mul_assoc a w.1,← mul_assoc a w.2,sub_pos]
    rcases s.eq_or_lt with e|e
    · rw [← e,zero_add] at st
      rw [← e,mul_zero]
      exact mul_pos hx st
    exact (mul_neg_of_neg_of_pos hy e).trans_le (mul_nonneg hx.le t)
  obtain ⟨i,j,ij,si,sj⟩ := D.sweep_dets h z inside reg (w := w) hit
  refine ⟨i,j,ij,si a (strict j),sj (-a) ?_⟩
  rw [neg_mul,← mul_neg,show -det (D.unsigned z.val i) w = det w (D.unsigned z.val i) by
    unfold det; ring]
  exact strict i

end
end Tame.Ray.Box.ConeTest
end

/-! ## SweepCone -/
section

/-!
# Cone tests at one common index of the mixed arm

The late-record conclusions apply to every pair of multipliers on the
same test. The zero-coordinate cases retain the actual signed contact
and avoid any choice of a limiting sequence.
-/

namespace Tame.Ray.Box
open Set Filter Topology ConeTest
noncomputable section

variable {K : Knot} {L : Set (Set Space)}

def ScaleArray.SweepRecords (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (m n k : ℕ) : Prop :=
  ∀ (z : (A.test m n k).S), (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    ∀ {b : Bool} {x y r d : ℝ}, NearAxis ((A.test m n k).unsigned z.val) b x y →
    A.mark z b < A.mark z (!b) → (A.test m n k).sweepHit E z rev x y r d →
    0 < r →
    (0 < d → (if b = rev then r ≤ d else d ≤ r) →
      b = rev ∧ ∃ i j, A.LateRecord E rev 1 i j z) ∧
    (d < 0 → b = rev ∧ ∃ i j, A.LateRecord E rev (-1) i j z) ∧
    (d = 0 → b ≠ rev → (A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1))

variable {A : ScaleArray K L} {E : PlaneEquation A.P} {m : ℕ} {rev : Bool}

theorem MixedEnds.sweep_records (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K)
    (ready : A.Ready m) (n : ℕ) :
    ∀ᶠ k in atTop, A.SweepRecords E rev m n k := by
  filter_upwards [mix.axis_records no ready n,
    ready.opposite no mix.distinct n E rev (mix.final _)] with k axis op
  let D := A.test m n k
  have reg : D.Regular := (A.control.marked _).reg
  have h : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  intro z inside b x y r d ax lt hit hr
  have order {i j : Fin 6} (rec' : A.LateRecord E rev (-1) i j z) : b = rev := by
    have near := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le rec'.2.1
    cases b <;> cases rev <;> first | rfl | exact (lt_asymm lt near).elim
  refine ⟨?_,?_,?_⟩
  · intro hd ratio
    obtain ⟨i,j,ij,si,sj⟩ := D.sweep_pos h z inside reg ax hit hr hd ratio
    obtain ⟨eq,rec'⟩ := axis b i j z ⟨inside,ij,si,sj⟩ lt
    exact ⟨eq,i,j,rec'⟩
  · intro hd
    obtain ⟨i,j,ij,si,sj⟩ := D.sweep_neg h z inside reg ax hit hr hd
    have rec' := (op i j z ⟨inside,ij,si,sj⟩).2 mix
    exact ⟨order rec',i,j,rec'⟩
  intro hd other
  rcases D.sweep_horiz h z inside reg ax hit hr hd with ok | ⟨i,j,ij,si,sj⟩
  · exact ok
  exact (other (order ((op i j z ⟨inside,ij,si,sj⟩).2 mix))).elim

end
end Tame.Ray.Box
end

/-! ## SweepRequest -/
section

/-!
# Actual stations and signed endpoints of a sweep

Each field is sampled at its own station over the common base. The leading
angular index of a late record is exactly the mixed contact, whose physical
height sign is the negative of its angular sign.
-/
namespace Tame.Ray.Box.ScaleArray
open Set ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

theorem LateRecord.sweep_side {A : ScaleArray K L} {E : PlaneEquation A.P} {rev : Bool}
    {u : ℝ} {m n k : ℕ} {i j : Fin 6} {z : (A.test m n k).S}
    (h : A.LateRecord E rev u i j z) :
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) (-u) := by
  have zero := h.2.2.1
  cases rev
  · change i = 0 at zero
    simpa [zero,sweepAxis,Model.orient] using h.1.2.2.1
  · have mir : ∀ l, mirrorLabel l = 0 ↔ l = 5 := by decide
    have eq : j = 5 := (mir j).mp zero
    simpa [eq,sweepAxis,Model.orient] using h.1.2.2.2

end
end Tame.Ray.Box.ScaleArray
end

/-! ## Seamed -/
section

/-!
# Keeping periodicity at the annulus seam

Equal errors on the two identified edges allow a continuous function
of a hit to descend to the four spatial vertices and one station.
-/
namespace Tame.Ray.Box
open Set Split
noncomputable section

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)}

def Seamed (A : ScaleArray K L) : Prop :=
  ∀ (m n k : ℕ) i d u,
    (A.test m n k).E i (topEdge d,u) = (A.test m n k).E i (bottom d,u)

end ScaleArray
end
end Tame.Ray.Box
end

/-! ## HitField -/
section

/-!
# Evaluating a continuous function at an actual hit

The four spatial vertices determine the frame up to the two representatives
of the seam. Periodicity identifies the perturbed rays there. The quotient
map from all recorded frames times the station interval therefore carries
a continuous evaluation map. Its values at the counted stations are the
points of the original curve, in both traversal directions.
-/
namespace Tame.Ray.Box
open Set Split Topology
noncomputable section
variable {K : Knot}

namespace ConeTest
variable (D : ConeTest K)

private theorem identify {x y : FrameBase D.τ}
    (eq : vertices K D.w x = vertices K D.w y) (u : x.1.1.val = y.1.1.val) :
    x = y := by
  rcases le_total x.1.1.val (1/2) with h|h
  · exact Rear.vertices_inj_half K D.ht D.hw D.hs true (x₁ := x) (x₂ := y) h (u.symm.trans_le h) eq
  exact Rear.vertices_inj_half K D.ht D.hw D.hs false (x₁ := x) (x₂ := y) h (h.trans_eq u) eq

theorem eq_of_seam {Y : Type} (f : FrameBase D.τ → Y)
    (seam : ∀ d u, f (topEdge d,u) = f (bottom d,u))
    {x y : FrameBase D.τ} (eq : vertices K D.w x = vertices K D.w y) : f x = f y := by
  have edge {p q : FrameBase D.τ} (ev : vertices K D.w p = vertices K D.w q)
      (le : q.1.1.val + 1 ≤ p.1.1.val) : f p = f q := by
    have first : p.1.1.val = 1 := by linarith only [le,q.1.1.property.1,p.1.1.property.2]
    have last : q.1.1.val = 0 := by linarith only [le,q.1.1.property.1,p.1.1.property.2]
    have et : p = (topEdge p.1.2,p.2) := Prod.ext (Prod.ext (Subtype.ext first) rfl) rfl
    have eb : (bottom p.1.2,p.2) = q := D.identify ((vertices_seam K D.w p.1.2 p.2).symm.trans
      ((congrArg (vertices K D.w) et.symm).trans ev)) last.symm
    exact (congrArg f et).trans ((seam _ _).trans (congrArg f eb))
  rcases lt_or_ge x.1.1.val (y.1.1.val + 1) with h|h
  · rcases lt_or_ge y.1.1.val (x.1.1.val + 1) with r|r
    · exact congrArg f (D.identify eq
        (Rear.within K id strictMono_id (fun _ => rfl) h r (congrFun eq 0)))
    exact (edge eq.symm r).symm
  exact edge eq h

def rayAt (i : Bool) (x : FrameBase D.τ) :=
  pair K D.hw D.hs D.c D.η D.p D.μ D.κ D.E i x

theorem rayAt_vertices (i : Bool)
    (seam : ∀ j d u, D.E j (topEdge d,u) = D.E j (bottom d,u))
    {x y : FrameBase D.τ} (eq : vertices K D.w x = vertices K D.w y) :
    D.rayAt i x = D.rayAt i y := by
  exact D.eq_of_seam _ (pair_periodic K D.hw D.hs D.p D.μ D.κ D.E D.c D.η seam i) eq

/-- A periodic function of a frame and a station defines a continuous
field on the actual vertices. Extend it off their compact image. -/
theorem on_vertices (F : FrameBase D.τ → ℝ → Space)
    (seam : ∀ d u, F (topEdge d,u) = F (bottom d,u)) (cf : Continuous F.uncurry) :
    ∃ g : FourPoints × ℝ → Space, Continuous g ∧
      ∀ x, ∀ s ∈ Icc 0 (lastStation K), g (vertices K D.w x,s) = F x s := by
  let U := FrameBase D.τ × Station K
  let p : U → FourPoints × ℝ := fun x => (vertices K D.w x.1,x.2.val)
  have cp : Continuous p :=
    ((vertices_continuous K D.w).comp continuous_fst).prodMk continuous_snd.subtype_val
  let f : C(U,Space) := ⟨fun x => F x.1 x.2.val,cf.comp
    (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  have fact : Function.FactorsThrough f p := by
    intro x y e
    have v : vertices K D.w x.1 = vertices K D.w y.1 := congrArg Prod.fst e
    have s : x.2.val = y.2.val := congrArg Prod.snd e
    exact congrFun (D.eq_of_seam F seam v) x.2.val |>.trans (congrArg (F y.1) s)
  let : TietzeExtension.{0,0} Space :=
    .of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  obtain ⟨g,hg⟩ := Diagram.extend_fiber cp f fact
  exact ⟨g,g.continuous,fun x t ht => hg (x,⟨t,ht⟩)⟩

end ConeTest

namespace ScaleArray
open ConeTest
variable {L : Set (Set Space)}

theorem field_on_hits (A : ScaleArray K L) (m n k : ℕ) (mixed : Bool)
    (seam : ∀ i d u, (A.test m n k).E i (topEdge d,u) = (A.test m n k).E i (bottom d,u))
    (f : Space → ℝ) (cf : Continuous f) :
    ∃ g : ↥(connectedComponent (A.b (cell m n k))) × Station K → ℝ, Continuous g ∧
      ∀ (z : (A.test m n k).S)
        (inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))),
        g (⟨(A.test m n k).base z,inside⟩,(A.test m n k).stationOf mixed z) =
          f (K.curve (A.clock6 z (if mixed then 5 else 2))) := by
  let D := A.test m n k
  obtain ⟨h,ch,eq⟩ := D.on_vertices (D.rayAt mixed)
    (pair_periodic K D.hw D.hs D.p D.μ D.κ D.E D.c D.η seam mixed)
    (pair_cont K D.hw D.hs D.p D.μ D.κ D.E D.ht D.hc D.η D.ce mixed)
  refine ⟨fun q => f (h (q.1.val.val,q.2.val)),cf.comp
    (ch.comp (continuous_fst.subtype_val.subtype_val.prodMk continuous_snd.subtype_val)),?_⟩
  intro z inside
  apply congrArg f
  refine (eq z.val.1 _ (D.stationOf mixed z).property).trans ?_
  cases mixed
  · exact z.property.2.2.2.2.2.1
  exact z.property.2.2.2.2.2.2.1

end ScaleArray
end
end Tame.Ray.Box
end

/-! ## PersistentArc -/
section

/-!
# A single transition on the fixed arm

Cut the arm at any positive marker and use the ordinary sweep on that
cut. A positive height is followed only by nonnegative heights. The
infimum of the positive times is the required transition point.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t r : ℝ} {m n k : ℕ}

/-- The lift includes a neighborhood certificate in the two exterior
cases, so it works for both active and inactive records. -/
theorem FixedArm.place_hit (arm : FixedArm A E rev x y)
    (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    let p := fiveTimes (A.clock6 z) rev
    let a := orientTime rev (p 0)
    let v := orientTime rev (p 1)
    ∃ q : ℝ, point K rev q = A.hitPoint rev z ∧
      (∀ t ∈ Ioo x q, ∃ s ∈ Ioo a v, point K rev s = point K rev t) ∧
      ((q < x ∧ A.hitPoint rev z ∈ A.I ∧ ∀ᶠ u in 𝓝 q, height K E rev u = 0) ∨
       q ∈ Icc x y ∨
       (y < q ∧ A.hitPoint rev z ∈ A.J ∧ ∀ᶠ u in 𝓝 q, height K E rev u = 0)) := by
  let p := fiveTimes (A.clock6 z) rev
  have pt (i) : point K rev (orientTime rev (p i)) = K.curve (A.clock6 z (fiveIdx rev i)) := by
    rw [point,orientTime_twice,curve_fiveTimes]
  obtain ⟨first,_,w,g⟩ := A.pin.ends _ _ hz
  have hi : point K rev (orientTime rev (p 0)) ∈ A.I := by
    rw [pt]; cases rev <;> exact first
  have hj : point K rev (orientTime rev (p 2)) ∈ A.J := by
    rw [pt]; cases rev
    · exact w
    · exact g
  obtain ⟨lo,up,len⟩ := oriented_turn (ArmTurn.of_order (fiveTimes_order (A.clock_order z) rev))
  obtain ⟨j,sx,_,front,rear⟩ := arm.enclose hi hj (lo.trans up) len
  let q := orientTime rev (p 1) + (j:ℝ)
  have eq : point K rev q = A.hitPoint rev z := by
    exact (curve_shift K rev _ _).trans ((pt 1).trans (by cases rev <;> rfl))
  have hq : orientTime rev (p 0) + j < q := add_lt_add_left lo _
  have qh : q < orientTime rev (p 2) + j := add_lt_add_left up _
  have zero {u : ℝ} (hu : point K rev u ∈ A.P) : height K E rev u = 0 := by
    rw [E.plane] at hu
    exact sub_eq_zero.mpr hu
  refine ⟨q,eq,?_,?_⟩
  · intro t ht
    refine ⟨t-j,⟨(lt_sub_iff_add_lt.mpr (sx.trans_lt ht.1)),
      sub_lt_iff_lt_add.mpr ht.2⟩,?_⟩
    exact (curve_shift K rev (t-j) j).symm.trans (congrArg (point K rev) (sub_add_cancel _ _))
  rcases lt_or_ge q x with h|h
  · refine Or.inl ⟨h,eq ▸ (show point K rev q ∈ A.I from front q ⟨hq.le,h.le⟩),?_⟩
    filter_upwards [lt_mem_nhds hq,gt_mem_nhds h] with u l u'
      using zero (A.pin.left.on_plane (front u ⟨l.le,u'.le⟩))
  rcases le_or_gt q y with p|p
  · exact Or.inr (Or.inl ⟨h,p⟩)
  refine Or.inr (Or.inr ⟨p,eq ▸ (show point K rev q ∈ A.J from rear q ⟨p.le,qh.le⟩),?_⟩)
  filter_upwards [lt_mem_nhds p,gt_mem_nhds qh] with u l u'
    using zero (A.pin.right.on_plane (rear u ⟨l.le,u'.le⟩))

/-- The two closed sides of an arm meet only at the dividing point. -/
theorem FixedArm.common_hit (arm : FixedArm A E rev x y) (hr : r ∈ Ioo x y)
    {p : Space} (left : p ∈ A.I ∪ point K rev '' Icc x r)
    (right : p ∈ A.J ∪ point K rev '' Icc r y) : p = point K rev r := by
  rcases left with hi|⟨u,hu,rfl⟩
  · rcases right with hj|⟨v,hv,rfl⟩
    · exact False.elim <| A.pin.left.outside A.pin.right arm.distinct hi hj
    rcases hv.2.eq_or_lt with e|e
    · subst v
      exact False.elim <| A.pin.left.outside A.pin.right arm.distinct hi arm.last
    exact False.elim <| (arm.outside v ⟨hr.1.trans_le hv.1,e⟩).1 hi
  rcases right with hj|⟨v,hv,eq⟩
  · rcases hu.1.eq_or_lt with e|e
    · subst u
      exact False.elim <| A.pin.left.outside A.pin.right arm.distinct arm.first hj
    exact False.elim <| (arm.outside u ⟨e,hu.2.trans_lt hr.2⟩).2 hj
  have e : v = u := arm.injective ⟨hr.1.le.trans hv.1,hv.2⟩ ⟨hu.1,hu.2.trans hr.2.le⟩ eq
  have ur : u = r := le_antisymm hu.2 (hv.1.trans_eq e)
  exact congrArg _ ur

/-- Both spatial sets are closed after intersecting with the plane.
The only possible overlap inside the gap is the off-plane marker. -/
theorem FixedArm.separate_hits (arm : FixedArm A E rev x y) (hr : r ∈ Ioo x y)
    (pos : 0 < height K E rev r) :
    ∃ g : Space → ℝ, Continuous g ∧
      (∀ p ∈ A.I ∪ point K rev '' Icc x r, p ∈ A.P → g p = 0) ∧
      (∀ p ∈ A.J ∪ point K rev '' Icc r y, p ∈ A.P → g p = 1) := by
  have hp := listed_closed A.pin.listed
  have ci := ((A.pin.left.isClosed hp).union
    (isCompact_Icc (a := x) (b := r) |>.image (point_cont K rev)).isClosed).inter hp
  have cj := ((A.pin.right.isClosed hp).union
    (isCompact_Icc (a := r) (b := y) |>.image (point_cont K rev)).isClosed).inter hp
  have sep : Disjoint ((A.I ∪ point K rev '' Icc x r) ∩ A.P)
      ((A.J ∪ point K rev '' Icc r y) ∩ A.P) := by
    apply disjoint_left.mpr
    rintro p ⟨left,on⟩ ⟨right,_⟩
    rw [arm.common_hit hr left right,E.plane] at on
    exact pos.ne' (sub_eq_zero.mpr on)
  obtain ⟨g,lo,hi,_⟩ := exists_continuous_zero_one_of_isClosed ci cj sep
  exact ⟨g,g.continuous,fun _ h k => lo ⟨h,k⟩,fun _ h k => hi ⟨h,k⟩⟩

/-- Apply a single continuous station field on both arms, replacing
its mixed value by −1 on the part before the off-plane marker. -/
theorem FixedArm.sweep_at (arm : FixedArm A E rev x y)
    (seam : A.Seamed) (hr : r ∈ Ioo x y) (pos : 0 < height K E rev r)
    (F : (A.test m n k).B → ℝ → ℝ) (cont : Continuous F.uncurry) :
    ∃ z : (A.test m n k).S, (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) ∧
    ∃ (b : Bool) (X Y d : ℝ), A.mark z b < A.mark z (!b) ∧
      ConeTest.NearAxis ((A.test m n k).unsigned z.val) b X Y ∧
      (A.test m n k).sweepHit E z rev X Y (F ((A.test m n k).base z) (A.mark z (!rev))) d ∧
      (A.hitPoint rev z ∈ A.I ∪ point K rev '' Icc x r → d = -1) ∧
      (A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc r y →
        d = F ((A.test m n k).base z) (A.mark z rev)) := by
  obtain ⟨g,cg,left,right⟩ := arm.separate_hits hr pos
  obtain ⟨w,cw,ev⟩ := A.field_on_hits m n k rev (seam m n k) g cg
  let C := connectedComponent (A.b (cell m n k))
  let R (p : ↥C × ConeTest.Station K) := F p.1.val p.2.val
  have cr : Continuous R :=
    cont.comp (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)
  let f (i : Bool) := if i = rev then fun p => w p * (R p + 1) - 1 else R
  have cf (i) : Continuous (f i) := by
    unfold f
    split
    · exact (cw.mul (cr.add continuous_const)).sub continuous_const
    exact cr
  obtain ⟨z,hz,b,X,Y,lt,ax,hit⟩ := A.sweep_request m n k E rev f cf
  have ne : (!rev) ≠ rev := by cases rev <;> decide
  simp only [f,ite_eq_right ne,ite_true,ev z hz] at hit
  have on : A.hitPoint rev z ∈ A.P := ((A.pin.universal _ E).1 z hz).1 _
  refine ⟨z,hz,b,X,Y,_,lt,ax,hit,?_,?_⟩
  · intro a
    rw [show g (K.curve (A.clock6 z (if rev then 5 else 2))) = 0 from left _ a on,
      zero_mul,zero_sub]
  intro a
  rw [show g (K.curve (A.clock6 z (if rev then 5 else 2))) = 1 from right _ a on,
    one_mul,add_sub_cancel_right]
  rfl

/-- With constant field one, positive heights can never precede
negative ones along the fixed arm. -/
theorem FixedArm.after_positive (arm : FixedArm A E rev x y)
    (seam : A.Seamed) (rows : A.SweepRecords E rev m n k)
    (hr : r ∈ Ioo x y) (pos : 0 < height K E rev r) :
    ∀ u ∈ Ioo r y, 0 ≤ height K E rev u := by
  obtain ⟨z,hz,b,X,Y,d,lt,ax,hit,left,right⟩ :=
    arm.sweep_at (m := m) (n := n) (k := k) seam hr pos (fun _ _ => 1) continuous_const
  have split : d = -1 ∨ d = 1 := by
    obtain ⟨q,eq,_,h⟩ := arm.place_hit z hz
    rcases h with a|a|a
    · exact .inl (left (.inl a.2.1))
    · rcases le_total q r with l|l
      · exact .inl (left (.inr ⟨_,⟨a.1,l⟩,eq⟩))
      exact .inr (right (.inr ⟨_,⟨l,a.2⟩,eq⟩))
    exact .inr (right (.inl a.2.1))
  intro u hu
  by_contra! neg
  have cut {a : ℝ} {i j : Fin 6} (row : A.LateRecord E rev a i j z) :
      (0 < a → d = -1) ∧ (a < 0 → d = 1) := by
    have c : LateMixed A E rev a (A.projectFive z rev i j) := row.2.2.2
    have side := arm.cut c hr.1 hu.1 hu.2 pos neg
    rw [A.projectFive_one] at side
    exact ⟨fun ha => left (side.1 ha),fun ha => right (side.2 ha)⟩
  have h := rows z hz ax lt hit one_pos
  rcases split with e|e
  · obtain ⟨_,i,j,row⟩ := h.2.1 (e.trans_lt neg_one_lt_zero)
    exact (by norm_num : (-1 : ℝ) ≠ 1) (e.symm.trans ((cut row).2 neg_one_lt_zero))
  obtain ⟨_,i,j,row⟩ := h.1 (one_pos.trans_eq e.symm) (by simp [e])
  exact (by norm_num : (-1 : ℝ) ≠ 1) (((cut row).1 one_pos).symm.trans e)

structure Persistent (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (x y t : ℝ) : Prop where
  mixed : MixedEnds A E rev
  arm : FixedArm A E rev x y
  interior : t ∈ Ioo x y
  before : ∀ u ∈ Ioo x t, height K E rev u ≤ 0
  after : ∀ u ∈ Ioo t y, 0 ≤ height K E rev u
  positive : ∃ᶠ u in 𝓝 t, u ∈ Ioo t y ∧ 0 < height K E rev u

theorem persistent_of_distinct (A : ScaleArray K L) (seam : A.Seamed)
    (no : ¬ Minor.HasCertificate K) (ne : A.I ≠ A.J) :
    ∃ (E : PlaneEquation A.P) (rev : Bool) (x y t : ℝ), Persistent A E rev x y t := by
  obtain ⟨E,rev,mix⟩ := A.mixed_ends no ne
  obtain ⟨m,ready⟩ := A.ready.exists
  obtain ⟨k,rows,axis⟩ := ((mix.sweep_records no ready 0).and (mix.axis_records no ready 0)).exists
  obtain ⟨b,i,j,z,sg,sep⟩ := A.axis_request m 0 k E
  have recd := (axis b i j z sg sep).2.2.2.2
  obtain ⟨x,y,arm⟩ := FixedArm.of_turn mix recd.first recd.last recd.turn
  let S := Ioo x y ∩ {u | 0 < height K E rev u}
  have b : BddBelow S := ⟨x,fun _ h => h.1.1.le⟩
  have o : IsOpen S := isOpen_Ioo.inter (isOpen_lt (continuous_const (y := (0:ℝ))) arm.gap.cont)
  let t := sInf S
  have near : ∃ᶠ u in 𝓝 t, u ∈ S :=
    mem_closure_iff_frequently.mp (csInf_mem_closure arm.gap.positive.exists b)
  have up : ∃ᶠ u in 𝓝 t, u ∈ Ioo t y ∧ 0 < height K E rev u := by
    refine near.mono fun u hu => ⟨⟨?_,hu.1.2⟩,hu.2⟩
    obtain ⟨v,hv,vu⟩ := (show ∀ᶠ v in 𝓝[<] u, v ∈ S ∧ v < u from
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (o.mem_nhds hu))).and
        (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact (csInf_le b hv).trans_lt vu
  have after (u) (hu : u ∈ Ioo t y) : 0 ≤ height K E rev u := by
    obtain ⟨r,h,ru⟩ := (near.and_eventually (gt_mem_nhds hu.1)).exists
    exact arm.after_positive seam rows h.1 h.2 u ⟨ru,hu.2⟩
  have xt : x < t := by
    obtain ⟨u,m,h⟩ := arm.gap.negative.exists
    exact m.1.trans_le (le_of_not_gt fun l => h.not_ge (after _ ⟨l,m.2⟩))
  obtain ⟨_,⟨a,c⟩,_⟩ := up.exists
  exact ⟨E,rev,x,y,t,mix,arm,⟨xt,a.trans c⟩,fun u hu => le_of_not_gt fun h =>
    hu.2.not_ge (csInf_le b ⟨⟨hu.1,hu.2.trans (a.trans c)⟩,h⟩),after,up⟩

end
end Tame.Ray.Box.Mixed
end

/-! ## SweepSeamCurve -/
section

/-!
# Equal chord endpoints and period transport

The initial parameter may be represented by 0 or 1. The relative chord
gap, progress and all signs of the original curve agree in either case.
-/
namespace Tame.Ray
open Set Filter Topology Displacement
noncomputable section
variable {K : Knot} {τ : ℝ}

theorem splice_sign {x y : ℝ} (e : K.curve x = K.curve y) (g : Space → ℝ) :
    upAt (fun u => g (K.curve u)) x ↔ upAt (fun u => g (K.curve u)) y := by
  simp only [upAt,mem_closure_iff_frequently]
  exact ⟨transfer_often (R := fun v => 0 < g v) e, transfer_often (R := fun v => 0 < g v) e.symm⟩

theorem splice_chord {z w : Base τ} (ht : 0 < τ)
    (h₁ : first K z = first K w) (h₂ : second K z = second K w) :
    z.2.val = w.2.val ∧
    (∀ t : Time, travel K (z,t) = travel K (w,t)) ∧
    (∀ r, progress (range K.curve) (secant K) z r =
      progress (range K.curve) (secant K) w r) := by
  have eq : K.curve (z.1.val + z.2.val) = K.curve (z.1.val + w.2.val) :=
    h₂.trans (splice_shift h₁ w.2.val).symm
  refine ⟨?_,fun t => splice_shift h₁ t.val,?_⟩
  · exact add_left_cancel (knot_eq_of_close K eq
      (by linarith [z.2.property.2,w.2.property.1])
      (by linarith [z.2.property.1,w.2.property.2]))
  intro r
  simp only [progress,secant,direction,h₁,h₂]

end
end Tame.Ray
end

/-! ## SweepThresholdArm -/
section

/-!
# Splitting every actual mixed hit at a positive marker

Even an inactive hit has a lift to the turn between the pinned sections.
Outside the fixed gap this lift has a planar neighborhood. Within the
gap the before and after bounds control both possible departures.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t r : ℝ} {m n k : ℕ}

private theorem side_iff_hit (z : (A.test m n k).S) {q d : ℝ}
    (eq : A.hitPoint rev z = point K rev q) :
    (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) d ↔
      ∃ᶠ u in 𝓝 q, 0 < d * height K E rev u := by
  let v := A.clock6 z (if rev then 5 else 2)
  have e : K.curve v = K.curve (orientTime rev q) := eq
  have sign := splice_sign e (fun x => d * (E.H x - E.d))
  refine Iff.trans (by cases rev <;> rfl) (Iff.trans sign ?_)
  rw [Displacement.upAt,mem_closure_iff_frequently]
  cases rev
  · rfl
  change (∃ᶠ u in 𝓝 ((Homeomorph.neg ℝ) q), 0 < d * (E.H (K.curve u) - E.d)) ↔ _
  rw [← (Homeomorph.neg ℝ).map_nhds_eq q,frequently_map]
  rfl

theorem Persistent.positive_side (h : Persistent A E rev x y t)
    (z : (A.test m n k).S) (eq : A.hitPoint rev z = point K rev t) :
    (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) 1 :=
  (side_iff_hit (E := E) z eq).mpr (h.positive.mono fun _ hu => by simpa using hu.2)

/-- A positive departure in the minus part is restricted to the short
segment. A negative departure in the plus part is impossible. -/
theorem Persistent.split_hit (h : Persistent A E rev x y t)
    (hr : r ∈ Ioo t y) (z : (A.test m n k).S)
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    (A.hitPoint rev z ∈ A.I ∪ point K rev '' Icc x r ∧
      ((A.test m n k).side E.H E.d z.val (if rev then 5 else 0) 1 →
        A.hitPoint rev z ∈ point K rev '' Icc t r)) ∨
    (A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc r y ∧
      ¬ (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) (-1)) := by
  obtain ⟨q,eq,_,whereAt⟩ := h.arm.place_hit z hz
  have inactive (flat : ∀ᶠ u in 𝓝 q, height K E rev u = 0) {d : ℝ}
      (side : (A.test m n k).side E.H E.d z.val (if rev then 5 else 0) d) : False := by
    obtain ⟨u,p,e⟩ := (((side_iff_hit (E := E) z eq.symm).mp side).and_eventually flat).exists
    exact p.ne' (by rw [e,mul_zero])
  rcases whereAt with ⟨_,hi,flat⟩|mid|⟨_,hj,flat⟩
  · exact Or.inl ⟨Or.inl hi,fun side => (inactive flat side).elim⟩
  · have rel := h.arm.gap.relative (t := q) mid
    rcases le_or_gt q r with l|l
    · refine Or.inl ⟨Or.inr ⟨q,⟨mid.1,l⟩,eq⟩,fun side => ⟨q,⟨?_,l⟩,eq⟩⟩
      by_contra! qt
      have up := (side_iff_hit (E := E) z eq.symm).mp side
      obtain ⟨u,p,inside,b⟩ := (up.and_eventually (rel.and (gt_mem_nhds qt))).exists
      rw [one_mul] at p
      exact p.not_ge (h.before u ⟨(inside p.ne').1,b⟩)
    refine Or.inr ⟨Or.inr ⟨q,⟨l.le,mid.2⟩,eq⟩,?_⟩
    intro side
    have sq : t < q := hr.1.trans l
    have down := (side_iff_hit (E := E) z eq.symm).mp side
    obtain ⟨u,p,inside,b⟩ := (down.and_eventually (rel.and (lt_mem_nhds sq))).exists
    have neg := neg_of_mul_pos_right p (by linarith : (-1:ℝ) ≤ 0)
    exact neg.not_ge (h.after u ⟨b,(inside neg.ne).2⟩)
  exact Or.inr ⟨Or.inl hj,fun side => inactive flat side⟩

end
end Tame.Ray.Box.Mixed
end

/-! ## SweepSpliceDef -/
section

/-!
# Interchanging two counted hits over a common frame

The projection to the four spatial vertices forgets the representative
at the annulus seam.  Signs on the curve depend only on the spatial
point, even when the times before and after a splice differ by a period.
-/
namespace Tame.Ray.Box.ScaleArray
open Set ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

def Spliced (A : ScaleArray K L) : Prop :=
  ∀ {m n k : ℕ} (E : PlaneEquation A.P) (rev : Bool) (z w : (A.test m n k).S),
    (A.test m n k).base z = (A.test m n k).base w →
    ∃ q : (A.test m n k).S,
      (A.test m n k).base q = (A.test m n k).base z ∧
      A.mark q (!rev) = A.mark z (!rev) ∧
      A.hitPoint rev q = A.hitPoint rev w ∧
      (∀ (i : Fin 6), i ≠ sweepAxis rev → ∀ s : ℝ,
        (A.test m n k).side E.H E.d q.val i s ↔ (A.test m n k).side E.H E.d z.val i s)

end
end Tame.Ray.Box.ScaleArray
end

/-! ## MixedBracket -/
section

/-!
# Signs in a bracket of three hits

The two ordered records need only share the spatial hit of the other
color. A positive departure at the first mixed hit excludes a positive
departure at the shared hit. A negative departure at the shared hit
forces the last mixed hit to be inactive.
-/
namespace Tame.Ray.Box
open Set Topology Filter Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ} {rev : Bool}

namespace Mixed
variable {P : Set Space} {E : PlaneEquation P} {s : ℝ}

/-- The curve comes arbitrarily close to this contact on the indicated
side of the plane. The parameter may approach from either direction. -/
def Access (K : Knot) {P : Set Space} (E : PlaneEquation P) (s : ℝ) (v : Space) : Prop :=
  ∃ t : ℝ, K.curve t = v ∧ ∃ᶠ x in 𝓝 t, 0 < s * (E.H (K.curve x) - E.d)

theorem access_curve {t : ℝ} :
    Access K E s (K.curve t) ↔ ∃ᶠ x in 𝓝 t, 0 < s * (E.H (K.curve x) - E.d) := by
  refine ⟨?_,fun h => ⟨t,rfl,h⟩⟩
  rintro ⟨u,he,freq⟩
  exact transfer_often (R := fun v => 0 < s * (E.H v - E.d)) he freq

/-- Positive and negative approaches each persist under spatial limits,
even when the lifts used to witness them have no common bound. -/
theorem access_compact (K : Knot) (E : PlaneEquation P) (s : ℝ) :
    IsCompact {v | Access K E s v} := by
  have sub : {v | Access K E s v} ⊆ range K.curve := fun _ ⟨t,eq,_⟩ => ⟨t,eq⟩
  have eq : K.curve ⁻¹' {v | Access K E s v} =
      closure {x | 0 < s * (E.H (K.curve x) - E.d)} :=
    by
    ext t
    rw [mem_preimage,mem_setOf,access_curve,mem_closure_iff_frequently]
    rfl
  rw [← turn_image K sub 0,eq]
  exact (isCompact_Icc.inter_right isClosed_closure).image K.continuous

theorem active_iff_access {v : Space} (on : v ∈ P) (hit : v ∈ range K.curve) :
    v ∈ K.activeImage P ↔ Access K E 1 v ∨ Access K E (-1) v := by
  obtain ⟨t,rfl⟩ := hit
  have plane : P = {x | E.H x - E.d = 0} := by
    simpa only [sub_eq_zero] using E.plane
  rw [plane] at on
  have eq := K.curve_mem_activeImage_zero_iff (h := fun x => E.H x - E.d) (t := t) on
  rw [← plane] at eq
  simp only [access_curve,Displacement.upAt,Displacement.downAt,mem_closure_iff_frequently,
    Function.comp_apply,mem_setOf_eq,one_mul,neg_one_mul,neg_pos] at eq ⊢
  exact eq

theorem active_access (hp : IsClosed P) {v : Space} (h : v ∈ K.activeImage P) :
    Access K E 1 v ∨ Access K E (-1) v :=
  (active_iff_access (E := E) (K.activeImage_subset hp h) (image_subset_range _ _ h)).mp h

/-- An inactive hit can be moved off a line carrying no straight subarc
while keeping the perturbed point in the plane. -/
theorem inactive_movable {l : LineParam} {t : ℝ} (hp : IsClosed P)
    (on : K.curve t ∈ P) (inactive : K.curve t ∉ K.activeImage P)
    (good : through K l ∉ rationalLines K) :
    ∃ᶠ u in 𝓝 t, u ∈ interior (K.curve ⁻¹' P) ∧ K.curve u ∉ through K l := by
  exact mem_closure_iff_frequently.mp
    (ScaleArray.Cluster.off_line good (flat_of_inactive hp on inactive))

end Mixed

open Mixed
variable {E : PlaneEquation A.P}

namespace MixedEnds
variable (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K) (ready : A.Ready m)
include mix no ready

end MixedEnds
end
end Tame.Ray.Box
end

/-! ## SweepRestrict -/
section

/-!
# A positive mixed hit and its partners

When the other hit is nearer and departs negatively, neither sign is
possible at the later mixed hit. When the mixed hit is nearer and
departs positively, the other angular columns are nonnegative.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {rev : Bool} {m : ℕ}

structure ScaleArray.SweepRestrict (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (m n k : ℕ) : Prop where
  below : ∀ z : (A.test m n k).S,
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    A.mark z (!rev) < A.mark z rev →
    (A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1) →
    ¬ (A.test m n k).side E.H E.d z.val (sweepAxis rev) 1 ∧
    ¬ (A.test m n k).side E.H E.d z.val (sweepAxis rev) (-1)
  above : ∀ z : (A.test m n k).S,
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    A.mark z rev < A.mark z (!rev) →
    (A.test m n k).side E.H E.d z.val (sweepAxis rev) 1 →
    (A.test m n k).sweepNonneg E z (!rev)

namespace MixedEnds

variable (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K) (ready : A.Ready m)
include mix no ready

theorem sweep_restrict (n : ℕ) :
    ∀ᶠ k in atTop, A.SweepRestrict E rev m n k := by
  filter_upwards [ready.opposite no mix.distinct n E rev (mix.final _),
    ready.axis no mix.distinct n E.flip,ready.axis no mix.distinct n E] with k opp back ax
  constructor
  · intro z inside lt vh
    constructor
    · intro dh
      have signed : A.Signed E (if rev then 1 else -1) (-(if rev then 1 else -1)) 0 5 z := by
        refine ⟨inside,by decide,?_⟩
        cases rev
        · simpa [sweepAxis,Model.orient] using And.intro dh vh
        · simpa [sweepAxis,Model.orient] using And.intro vh dh
      have gap := ((opp 0 5 z signed).2 mix).2.1
      exact lt_asymm lt ((lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap)
    · intro dh
      apply (ax (!rev) 0 5 z _ (by simpa using lt)).1 (by simpa using mix.other)
      refine ⟨inside,by decide,?_⟩
      cases rev
      · simpa [sweepAxis,Model.orient] using And.intro dh vh
      · simpa [sweepAxis,Model.orient] using And.intro vh dh
  · intro z inside lt dh
    rw [sweepNonneg, Bool.not_not]
    intro j ne sj
    have turn (i : Fin 6) (s : (A.test m n k).side E.H E.d z.val i (-Model.orient i)) :
        (A.test m n k).side E.flip.H E.flip.d z.val i (Model.orient i) := by
      simpa only [side,PlaneEquation.flip,LinearMap.neg_apply,
        show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by rw [neg_sub_neg,neg_sub],
        neg_mul,mul_neg] using s
    have first := turn (sweepAxis rev) (by cases rev <;> simpa [sweepAxis,Model.orient] using dh)
    have other := turn j sj
    cases rev
    · apply (back false 0 j z _ lt).1 mix.initial
      exact ⟨inside,Fin.pos_of_ne_zero ne,by simpa [sweepAxis] using first,by simpa using other⟩
    apply (back true j 5 z _ lt).1 mix.initial
    exact ⟨inside,(show ∀ i : Fin 6, i ≠ 5 → i < 5 by decide) _ ne,
      by simpa using other,by simpa [sweepAxis] using first⟩

end MixedEnds
end
end Tame.Ray.Box
end

/-! ## SweepBracket -/
section

/-!
# Signs in a bracket of three hits

Adapted from the parallel MixedBracket development, using the sweep
restriction for all six columns and its red-nearer counterpart.

The two ordered records need only share the spatial hit of the other
color. A positive departure at the first mixed hit excludes a positive
departure at the shared hit. A negative departure at the shared hit
forces the last mixed hit to be inactive.
-/
namespace Tame.Ray.Box
open Set Topology Filter Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}

open Mixed
variable {E : PlaneEquation A.P}

theorem Mixed.access_hit (b : Bool) {u : ℝ} (z : (A.test m n k).S) :
    Access K E u (A.hitPoint b z) ↔
      (A.test m n k).side E.H E.d z.val (ConeTest.sweepAxis b) u := by
  unfold ScaleArray.hitPoint
  rw [access_curve]
  cases b <;> symm <;> apply mem_closure_iff_frequently

end
end Tame.Ray.Box
end

/-! ## SweepDistance -/
section

/-! The station is a distance along the unit ray. The strict test already
puts the actual contact within one quarter of the station gap of that ray. -/
namespace Tame.Ray.Box.ScaleArray
open Set Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem sweep_distance {m n k : ℕ} (z : (A.test m n k).S) (i : Bool) :
    |A.mark z i - dist (A.hitPoint i z) (((A.test m n k).base z).val 2)| < (A.R 0).σ / 4 := by
  let D := A.test m n k
  let F := secant K z.val.1.1
  have close : dist (A.hitPoint i z) (F (A.mark z i)) < D.η := by
    have reg : D.Regular := (A.control.marked _).reg
    have fit := (reg.real _ z.property).fit
    have h := reg.interior _ z.property
    unfold ConeTest.strict StrictAt at h
    simp only [sample,model_red,model_blue] at h
    cases i
    · exact (congrArg (fun X => dist X (F (A.mark z false))) fit.red).symm.trans_lt h.1
    exact (congrArg (fun X => dist X (F (A.mark z true))) fit.blue).symm.trans_lt h.2
  have e : dist (F (A.mark z i)) ((D.base z).val 2) = A.mark z i := by
    change dist (secant K _ _) (second K z.val.1.1) = _
    rw [← secant_zero, (secant_isometry K D.ht z.val.1.1).dist_eq, Real.dist_eq, sub_zero]
    exact abs_of_nonneg (D.stationOf i z).property.1
  have d := abs_dist_sub_le (F (A.mark z i)) (A.hitPoint i z) ((D.base z).val 2)
  rw [e, dist_comm (F _)] at d
  exact (d.trans_lt close).trans_le
    ((A.control.common (cell m n k)).2.2.2.2.trans_le A.control.radius_bound)

end
end Tame.Ray.Box.ScaleArray
end

/-! ## SweepFiber -/
section

/-!
# A neighborhood of all bases carrying the positive endpoint

For every other-color station over a base carrying P, splice it with P
before using the sign exclusions. All statements about a later mixed
hit refer to its own record, with exactly the same base and other hit.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ} {m n k : ℕ}

namespace Sweep

def later (A : ScaleArray K L) (rev : Bool) (t y : ℝ) (z : (A.test m n k).S) : Prop :=
  A.hitPoint rev z ∈ A.J ∪ point K rev '' Icc t y

def good (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (t y : ℝ)
    (T₀ : (A.test m n k).B → ℝ) (z : (A.test m n k).S) : Prop :=
  Window (T₀ ((A.test m n k).base z)) (A.mark z (!rev)) (A.mark z rev)
    (later A rev t y z)
    ((A.test m n k).side E.H E.d z.val (sweepAxis (!rev)) (-1))
    ((A.test m n k).side E.H E.d z.val (sweepAxis rev) 1)
    ((A.test m n k).sweepNonneg E z (!rev))

theorem good_open (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool)
    (t y : ℝ) (T₀ : (A.test m n k).B → ℝ) (c : Continuous T₀) :
    IsOpen {z | good A E rev t y T₀ z} := by
  let D := A.test m n k
  have mark (b : Bool) : Continuous (fun z : D.S => A.mark z b) :=
    (D.value_cont b).comp continuous_subtype_val
  have closed (i : Fin 6) (u : ℝ) : IsClosed {z : D.S | D.side E.H E.d z.val i u} :=
    isClosed_closure.preimage ((D.time_cont i).comp continuous_subtype_val)
  have lc : IsClosed {z : D.S | later A rev t y z} :=
    (A.right_closed.union
      (isCompact_Icc.image (point_cont K rev)).isClosed).preimage (A.hitPoint_cont rev m n k)
  have ro : IsOpen {z : D.S | D.sweepNonneg E z (!rev)} := by
    simp only [sweepNonneg,setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
    exact (closed i _).isOpen_compl
  exact window_open (c.comp D.base_cont) (mark (!rev)) (mark rev) lc
    (closed _ _) (closed _ _) ro

/-- The two actual records share all four frame vertices and the
other-color hit including its station. The first mixed point is fixed. -/
structure Alternating (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (t y : ℝ) (p z : (A.test m n k).S) : Prop where
  first : (A.test m n k).base p ∈ connectedComponent (A.b (cell m n k))
  last : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))
  base : (A.test m n k).base p = (A.test m n k).base z
  station : A.mark p (!rev) = A.mark z (!rev)
  fixed : A.hitPoint rev p = point K rev t
  before : A.mark p rev < A.mark p (!rev)
  after : A.mark z (!rev) < A.mark z rev
  distinct : A.hitPoint rev z ≠ point K rev t
  location : later A rev t y z
  positive : (A.test m n k).side E.H E.d p.val (sweepAxis rev) 1
  single : (Access K E (-1) (A.hitPoint (!rev) z) ∧ A.hitPoint rev z ∉ K.activeImage A.P) ∨
    (Access K E 1 (A.hitPoint rev z) ∧ A.hitPoint (!rev) z ∉ K.activeImage A.P)

def Blocked (A : ScaleArray K L) (E : PlaneEquation A.P)
    (rev : Bool) (t y : ℝ) (m n k : ℕ) : Prop :=
  ∃ p z : (A.test m n k).S, Alternating A E rev t y p z

end Sweep

open Sweep

theorem Persistent.at_fiber (h : Persistent A E rev x y t) (splice : A.Spliced)
    (bounds : A.SweepRestrict E rev m n k)
    (T₀ : (A.test m n k).B → ℝ)
    (acc : ∀ (z : (A.test m n k).S) (i : Bool), A.hitPoint i z = point K rev t →
      |A.mark z i - T₀ ((A.test m n k).base z)| < (A.R 0).σ / 4)
    (safe : ¬ Blocked A E rev t y m n k)
    (w : (A.test m n k).S)
    (hw : (A.test m n k).base w ∈ connectedComponent (A.b (cell m n k)))
    (pw : A.hitPoint rev w = point K rev t)
    (z : (A.test m n k).S) (ez : (A.test m n k).base z = (A.test m n k).base w) :
    good A E rev t y T₀ z := by
  let D := A.test m n k
  obtain ⟨p,bp,rp,pp,keep⟩ := splice E rev z w ez
  have hp : D.base p ∈ connectedComponent (A.b (cell m n k)) := (bp.trans ez).symm ▸ hw
  have hz : D.base z ∈ connectedComponent (A.b (cell m n k)) := ez.symm ▸ hw
  have fixed := pp.trans pw
  have pos : D.side E.H E.d p.val (sweepAxis rev) 1 := h.positive_side p fixed
  have gp := A.sweep_gap p rev
  rw [rp] at gp
  have pp' := acc p rev fixed
  rw [bp] at pp'
  have hs := A.control.pos.2.1
  have ne : sweepAxis (!rev) ≠ sweepAxis rev := by cases rev <;> decide
  have nonneg (lt : A.mark p rev < A.mark z (!rev)) : D.sweepNonneg E z (!rev) := by
    have nn := bounds.above p hp (lt.trans_eq rp.symm) pos
    rw [sweepNonneg,Bool.not_not] at nn ⊢
    exact fun i hi si => nn i hi ((keep i hi _).mpr si)
  unfold good
  rcases near_order hs pp' gp with ⟨lt,low⟩ | ⟨lt,high⟩
  · exact .inl ⟨low,fun neg =>
      (bounds.below p hp (rp.trans_lt lt) ((keep _ ne _).mpr neg)).1 pos⟩
  refine .inr ⟨high,nonneg lt,?_⟩
  have gz := A.sweep_gap z rev
  rcases (sub_ne_zero.mp (abs_pos.mp (hs.trans_le gz))).lt_or_gt with gt|gt
  · exact .inl gt
  refine .inr (or_iff_not_imp_left.mpr fun later' => ?_)
  have after := not_not.mp later'
  have first := lt.trans_eq rp.symm
  have diff : A.hitPoint rev z ≠ point K rev t := fun e =>
    (near_order hs (acc z rev e) gz).elim (fun q => high.not_gt q.2) (fun q => gt.not_gt q.1)
  refine not_or.mp fun bad => safe ⟨p,z,hp,hz,bp,rp,fixed,first,gt,diff,after,pos,?_⟩
  have closed := listed_closed A.pin.listed
  rcases bad with red|blue
  · refine .inl ⟨(access_hit _ _).mpr red,fun act => ?_⟩
    have none := bounds.below z hz gt red
    exact (active_access (E := E) closed act).elim
      (fun u => none.1 ((access_hit _ _).mp u)) (fun u => none.2 ((access_hit _ _).mp u))
  refine .inr ⟨(access_hit _ _).mpr blue,fun act => ?_⟩
  have nn := nonneg lt
  rw [sweepNonneg,Bool.not_not] at nn
  have no := nn _ ne
  rw [show -Model.orient (sweepAxis (!rev)) = 1 by cases rev <;> simp [sweepAxis,Model.orient]] at no
  exact (active_access (E := E) closed act).elim (fun u => no ((access_hit _ _).mp u))
    (fun u => (bounds.below z hz gt ((access_hit _ _).mp u)).1 blue)

end
end Tame.Ray.Box.Mixed
end

/-! ## SweepThresholdLimit -/
section

/-!
# Keeping a compact part of the rear section in the six-point order

The rear endpoints may coalesce. Clamp a given limiting time to the
moving interval to keep all intermediate points in the closed section.
A strict buffer from the two adjacent contacts then lets the same
compact set serve every sufficiently close tuple.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology
noncomputable section
variable {K : Knot} {J : Set Space} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}

/-- Membership in the closed section persists on the entire limiting
arc, including endpoints and the case of a degenerate interval. -/
theorem rear_limit (cv : Tendsto v atTop (𝓝 u)) (closed : IsClosed J)
    (arc : ∀ n, ∀ f ∈ uIcc (v n 2) (v n 3), K.curve f ∈ J) :
    ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ J := by
  intro f hf
  let clamp (w : Fin 6 → ℝ) := max (min (w 2) (w 3)) (min f (max (w 2) (w 3)))
  have cont : Continuous clamp := ((continuous_apply 2).min (continuous_apply 3)).max
    (continuous_const.min ((continuous_apply 2).max (continuous_apply 3)))
  have eq : clamp u = f := by
    unfold clamp
    rw [min_eq_left hf.2,max_eq_right hf.1]
  have lim := (K.continuous.comp cont).continuousAt.tendsto.comp cv
  have hit : K.curve (clamp u) ∈ J := closed.mem_of_tendsto lim (Eventually.of_forall fun n =>
    arc n _ ⟨le_max_left _ _,max_le min_le_max (min_le_right _ _)⟩)
  rwa [eq] at hit

theorem order_limit {rev : Bool} (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ n, if rev then StrictMono (v n) ∧ v n 5 < v n 0 + 1
      else StrictAnti (v n) ∧ v n 0 < v n 5 + 1) :
    if rev then Monotone u ∧ u 5 ≤ u 0 + 1 else Antitone u ∧ u 0 ≤ u 5 + 1 := by
  have ct := tendsto_pi_nhds.mp cv
  cases rev
  · exact ⟨isClosed_antitone.mem_of_tendsto cv (Eventually.of_forall fun n => (ord n).1.antitone),
      le_of_tendsto_of_tendsto' (ct 0) ((ct 5).add_const 1) (fun n => (ord n).2.le)⟩
  exact ⟨isClosed_monotone.mem_of_tendsto cv (Eventually.of_forall fun n => (ord n).1.monotone),
    le_of_tendsto_of_tendsto' (ct 5) ((ct 0).add_const 1) (fun n => (ord n).2.le)⟩

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepRearGrowth -/
section

/-!
# Control of the line growth on the rear arc

The two rear clocks retain the original orientation inside the test.
Taking their minimum and maximum recovers that orientation after either
choice of traversal, including in the limit.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Metric Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem rear_growth (z : (A.test m n k).S) :
    ∃ b : LineParam, |increase K b (A.clock6 z 3) (A.clock6 z 4 - A.clock6 z 3)| ≤
      2 * rate A.H m := by
  let D := A.test m n k
  let x := z.val.1
  let g := growth K D.hw D.hs x true
  let c := D.C true x
  have eq : g * c = rate A.H m :=
    (z.property.1 true).trans ((congrFun (A.control.levels _) true).trans
      (tripleLevels_second _ _ _ _))
  have cb : c ∈ Icc (3/4:ℝ) (5/4) := (A.control.marked _).bc true x
  refine ⟨wz K D.hw D.hs x,?_⟩
  rw [show A.clock6 z 4 - A.clock6 z 3 = gap D.w x true from add_sub_cancel_left _ _]
  exact (small_increase eq cb (rate_pos A.pos m) (ε := 2 * rate A.H m) (by linarith)).le

theorem rear_growth_limit {x y e : ℕ → ℝ} {a b δ : ℝ}
    (cx : Tendsto x atTop (𝓝 a)) (cy : Tendsto y atTop (𝓝 b)) (ce : Tendsto e atTop (𝓝 δ))
    (good : ∀ i, ∃ l : LineParam, |increase K l (x i) (y i - x i)| ≤ e i) :
    ∃ l : LineParam, |increase K l a (b-a)| ≤ δ := by
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  choose l hl using good
  obtain ⟨p,φ,mono,lim⟩ := CompactSpace.tendsto_subseq l
  have cont := increase_cont (K := K) (continuous_fst (X := LineParam) (Y := ℝ × ℝ))
    continuous_snd.fst (continuous_snd.snd.sub continuous_snd.fst)
  have cv := (cont.tendsto (p,a,b)).comp
    (lim.prodMk_nhds ((cx.prodMk_nhds cy).comp mono.tendsto_atTop))
  exact ⟨p,le_of_tendsto_of_tendsto' cv.abs (ce.comp mono.tendsto_atTop) fun i => hl (φ i)⟩

end
end Tame.Ray.Box.ScaleArray
end

/-! ## SweepThresholdLift -/
section

/-!
# Lifting the six times of an alternating pair

Cut the turn at the first time of the last record. The original rear
clocks lie inside this turn, so the whole interval between them stays
in the rear section. Place the fixed positive endpoint in the same
turn. Reversing the order preserves both the interval and its growth.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Topology Filter
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ} {m n k : ℕ}

structure Lifted (A : ScaleArray K L) (m : ℕ) (rev : Bool) (P : Space) (u : Fin 6 → ℝ) : Prop where
  ord : if rev then StrictMono u ∧ u 5 < u 0 + 1 else StrictAnti u ∧ u 0 < u 5 + 1
  bounds : ∀ i, u i ∈ Icc (0:ℝ) 2
  first : K.curve (u 0) ∈ A.I
  last : K.curve (u 5) = P
  arc : ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ A.J
  growth : ∃ b : LineParam, |increase K b (min (u 2) (u 3))
      (max (u 2) (u 3) - min (u 2) (u 3))| ≤ 2 * rate A.H m

theorem Alternating.lifted {p z : (A.test m n k).S}
    (a : Alternating A E rev t y p z) (h : Persistent A E rev x y t) :
    ∃ u : Fin 6 → ℝ, Lifted A m rev (point K rev t) u ∧
      K.curve (u 0) = ((A.test m n k).base z).val 0 ∧
      K.curve (u 1) = A.hitPoint (!rev) z ∧
      K.curve (u 2) = (if rev then ((A.test m n k).base z).val 2 else ((A.test m n k).base z).val 3) ∧
      K.curve (u 3) = (if rev then ((A.test m n k).base z).val 3 else ((A.test m n k).base z).val 2) ∧
      K.curve (u 4) = A.hitPoint rev z := by
  obtain ⟨q,hit,move,whereAt⟩ := h.arm.place_hit z a.last
  have ht : t < q := by
    by_contra! le
    apply a.distinct
    apply h.arm.common_hit h.interior _ a.location
    rcases whereAt with ⟨_,hi,_⟩|mid|⟨late,_⟩
    · exact Or.inl hi
    · exact Or.inr ⟨q,⟨mid.1,le⟩,hit⟩
    exact (late.not_ge (le.trans h.interior.2.le)).elim
  obtain ⟨v,hv,eq⟩ := move t ⟨h.interior.1,ht⟩
  let w := A.clock6 z
  obtain ⟨h₀,h₂,h₃,h₄,h₅⟩ := A.clock_order z
  obtain ⟨hi,_,hj,hj'⟩ := A.pin.ends _ _ a.last
  have off : K.curve (w 0) ∉ A.J := A.pin.left.outside A.pin.right h.arm.distinct hi
  have arc : ∀ f ∈ uIcc (w 3) (w 4), K.curve f ∈ A.J :=
    A.pin.right.in_turn (listed_closed A.pin.listed) off hj hj'
      ⟨h₀.trans h₂,h₃.trans (h₄.trans h₅)⟩ ⟨(h₀.trans h₂).trans h₃,h₄.trans h₅⟩
  have start : w 0 ∈ Icc (0:ℝ) 1 := z.val.1.1.1.property
  have bound : Icc (w 0) (w 0+1) ⊆ Icc (0:ℝ) 2 :=
    Icc_subset_Icc start.1 ((add_le_add_left start.2 1).trans_eq one_add_one_eq_two)
  have growth : ∃ b, |increase K b (min (w 3) (w 4))
      (max (w 3) (w 4) - min (w 3) (w 4))| ≤ 2 * rate A.H m := by
    rw [min_eq_left h₃.le,max_eq_right h₃.le]
    exact A.rear_growth z
  cases rev
  · change v ∈ Ioo (w 0 + 0) (w 2 + 0) at hv
    rw [add_zero,add_zero] at hv
    let u : Fin 6 → ℝ := ![w 0 + 1,w 5,w 4,w 3,w 2,v]
    have anti : StrictAnti u := six_decreasing h₅ h₄ h₃ h₂ hv.2
    rw [uIcc_comm] at arc
    rw [min_comm,max_comm] at growth
    refine ⟨u,⟨⟨anti,add_lt_add_left hv.1 1⟩,?_,(K.periodic _).symm ▸ hi,eq,arc,growth⟩,
      K.periodic _,rfl,rfl,rfl,rfl⟩
    exact fun i => bound ⟨hv.1.le.trans (anti.antitone (show i ≤ 5 from Fin.le_last _)),
      anti.antitone (Fin.zero_le _)⟩
  change v ∈ Ioo (-(w 0 + 1)) (-(w 5 + 0)) at hv
  rw [add_zero] at hv
  let u : Fin 6 → ℝ := ![w 0,w 2,w 3,w 4,w 5,-v]
  have h₆ : w 5 < -v := by simpa using neg_lt_neg hv.2
  have mono : StrictMono u := six_increasing h₀ h₂ h₃ h₄ h₆
  have endlt : -v < w 0 + 1 := neg_lt.mp hv.1
  refine ⟨u,⟨⟨mono,endlt⟩,?_,hi,eq,arc,growth⟩,rfl,rfl,rfl,rfl,rfl⟩
  exact fun i => bound ⟨mono.monotone (Fin.zero_le _),
    (mono.monotone (show i ≤ 5 from Fin.le_last _)).trans endlt.le⟩

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepTripleUniform -/
section

/-! Uniformity in the entire station interval. -/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

theorem uniform (K : Knot) (c p μ κ R : ℝ) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, ∀ t ∈ Icc (0 : Clock) (fun _ => 3), ∀ r ∈ Icc (0 : ℝ) R,
      ∀ e : Model.Point, |t 1 - t 0| < δ → ‖e‖ < δ →
        ‖moved K c p μ κ b (t 1 - t 0,e) (t,r) - moved K c p μ κ b 0 (t,r)‖ ≤ ε := by
  let B := Icc (0 : Clock) (fun _ => 3) ×ˢ Icc (0 : ℝ) R
  have compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have near : ∀ᶠ u : ℝ × Model.Point in 𝓝 0, ∀ b, ∀ x ∈ B,
      ‖moved K c p μ κ b u x - moved K c p μ κ b 0 x‖ ≤ ε := by
    rw [eventually_all]
    intro b
    apply compact.eventually_forall_of_forall_eventually
    intro x _
    have cv := moved_cont K c p μ κ b hc
    have ct := (cv.sub (cv.comp (continuous_const (y := 0) |>.prodMk continuous_snd))).norm
    apply Eventually.mono ((ct.tendsto (0,x)).eventually_lt_const ?_) (fun _ h => h.le)
    simpa using he
  obtain ⟨δ,pos,bound⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ,pos,fun b t ht r hr e gap err => bound (a := (t 1 - t 0,e)) ?_ b (t,r) ⟨ht,hr⟩⟩
  simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using max_lt gap err

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleLimits -/
section

/-!
# First-order limits for moving three-hit configurations

The two axes need only converge. In particular the frame may move much
faster than μ. Errors of size at most μ² in the three curve points do not
change the projected limits. Coordinates may be fixed after extraction.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

structure Approximates (A U T P V G : Space) (μ a v g : ℝ) : Prop where
  first : ‖P - outer A U T μ a‖ ≤ μ^2
  middle : ‖V - innerHit A U T μ v‖ ≤ μ^2
  last : ‖G - outer A U T μ g‖ ≤ μ^2

variable {μ : ℕ → ℝ} {X Y : ℕ → Space}

theorem error_limit (pos : ∀ i, 0 < μ i) (small : Tendsto μ atTop (𝓝 0))
    (h : ∀ i, ‖X i - Y i‖ ≤ μ i ^ 2) :
    Tendsto (fun i => (μ i)⁻¹ • (X i - Y i)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun i => norm_nonneg _) _ small
  intro i
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos i))]
  calc
    _ ≤ (μ i)⁻¹ * μ i ^ 2 := mul_le_mul_of_nonneg_left (h i) (inv_pos.mpr (pos i)).le
    _ = μ i := by rw [sq,← mul_assoc,inv_mul_cancel₀ (pos i).ne',one_mul]

private theorem true_limit {Y₀ : Space} (small : Tendsto μ atTop (𝓝 0))
    (h : ∀ i, ‖X i - Y i‖ ≤ μ i ^ 2) (cy : Tendsto Y atTop (𝓝 Y₀)) :
    Tendsto X atTop (𝓝 Y₀) := by
  have b : Tendsto (fun i => X i - Y i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun i => norm_nonneg _) h (by simpa using small.pow 2)
  simpa using b.add cy

variable {A U T P V G : ℕ → Space} {a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}

structure Converges (A U T P V G : ℕ → Space) (μ a v g : ℕ → ℝ)
    (A₀ U₀ T₀ : Space) (a₀ v₀ g₀ : ℝ) : Prop where
  approx : ∀ i, Approximates (A i) (U i) (T i) (P i) (V i) (G i) (μ i) (a i) (v i) (g i)
  pos : ∀ i, 0 < μ i
  small : Tendsto μ atTop (𝓝 0)
  anchor : Tendsto A atTop (𝓝 A₀)
  axis : Tendsto U atTop (𝓝 U₀)
  transverse : Tendsto T atTop (𝓝 T₀)
  first : Tendsto a atTop (𝓝 a₀)
  middle : Tendsto v atTop (𝓝 v₀)
  last : Tendsto g atTop (𝓝 g₀)

namespace Converges
variable (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
include h

private theorem lat {s : ℕ → ℝ} {s₀ : ℝ} (cs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun i => Model.ξ (μ i) (s i) • T i) atTop (𝓝 0) := by
  simpa [Model.ξ] using ((h.small.mul cs).sub
    ((h.small.mul (cs.sub_const 1)).div_const 4)).smul h.transverse

theorem out {s : ℕ → ℝ} {s₀ : ℝ} (cs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun i => outer (A i) (U i) (T i) (μ i) (s i)) atTop (𝓝 (A₀ + s₀ • U₀)) := by
  simpa only [sub_zero] using! (h.anchor.add (cs.smul h.axis)).sub (h.lat cs)

theorem first_hit : Tendsto P atTop (𝓝 (A₀ + a₀ • U₀)) :=
  true_limit h.small (fun i => (h.approx i).first) (h.out h.first)

theorem last_hit : Tendsto G atTop (𝓝 (A₀ + g₀ • U₀)) :=
  true_limit h.small (fun i => (h.approx i).last) (h.out h.last)

theorem middle_hit : Tendsto V atTop (𝓝 (A₀ + v₀ • U₀)) := by
  apply true_limit h.small (fun i => (h.approx i).middle)
  simpa only [add_zero] using! (h.anchor.add (h.middle.smul h.axis)).add (h.lat h.middle)

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleFit -/
section

/-!
# Taking three contacts on the original curve

The three witnesses may have different clocks, stations and errors. Only
their four spatial vertices must agree. In particular no choice of a lift
of the circular parameter is required at the seam.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Split Lift
noncomputable section

def frame (K : Knot) (t : Clock) := fun j : Fin 4 => K.curve (t (frameIndex j))

def hit (K : Knot) (t : Clock) (b : Bool) := K.curve (t (if b then 5 else 2))

variable {K : Knot} {c p μ : ℝ} {t : Clock}

def reference (c p μ : ℝ) (B : Fin 4 → Space) (b : Bool) (r : ℝ) :=
  ideal (B 0) (B 2) (B 3) b p μ (stationFactor c (B 0) (B 2) r)

def close (K : Knot) (c p μ : ℝ) (t : Clock) (b : Bool) (r : ℝ) : Prop :=
  ‖hit K t b - reference c p μ (frame K t) b r‖ ≤ μ^2

/-- An alternating triple uses a common longitudinal direction, transverse
axis and denominator, including when the outer contacts are red. -/
theorem common_frame {u w : Clock} {b : Bool} {a v g : ℝ}
    (P : close K c p μ t b a) (V : close K c p μ u (!b) v) (G : close K c p μ w b g)
    (uv : frame K u = frame K t) (wv : frame K w = frame K t) :
    let B := frame K t
    Approximates (B 0) (longitudinal (B 0) (B 2) (B 3) p) (transverse (B 2) (B 3) b)
      (hit K t b) (hit K u (!b)) (hit K w b) μ (stationFactor c (B 0) (B 2) a)
      (stationFactor c (B 0) (B 2) v) (stationFactor c (B 0) (B 2) g) := by
  unfold close at V G
  rw [uv] at V
  rw [wv] at G
  unfold reference at V
  rw [ideal_other] at V
  exact ⟨P,V,G⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleArea -/
section

/-! Longitudinal projections of the three contacts and the anchor. -/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

namespace Converges
variable {A U T P V G : ℕ → Space} {μ a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}
  (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
  (l : Space →ₗ[ℝ] ℝ)
include h

theorem anchor_long :
    Tendsto (fun i => l (A i - P i)) atTop (𝓝 (-(a₀*l U₀))) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.anchor.sub h.first_hit)
  simpa only [Function.comp_apply,sub_add_cancel_left,map_neg,map_smul,smul_eq_mul,
    sub_add_eq_sub_sub,sub_self,zero_sub] using! hh

theorem long_last :
    Tendsto (fun i => l (G i - P i)) atTop (𝓝 ((g₀-a₀) * l U₀)) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.last_hit.sub h.first_hit)
  simpa only [Function.comp_apply,add_sub_add_left_eq_sub,← sub_smul,map_smul,smul_eq_mul] using! hh

theorem long_middle :
    Tendsto (fun i => l (V i - P i)) atTop (𝓝 ((v₀-a₀) * l U₀)) := by
  have hh := (l.continuous_of_finiteDimensional.tendsto _).comp (h.middle_hit.sub h.first_hit)
  simpa only [Function.comp_apply,add_sub_add_left_eq_sub,← sub_smul,map_smul,smul_eq_mul] using! hh

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleSlopes -/
section

/-!
# Fixed-coordinate form of the three-hit calculation

The first limit measures how far the anchor lies above PG. The second
measures the slope difference between PV and PG. Only the longitudinal
separations need to be nonzero.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

namespace Converges
variable {A U T P V G : ℕ → Space} {μ a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}
  (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
  (l x : Space →ₗ[ℝ] ℝ)
include h

set_option maxHeartbeats 900000 in
theorem offsets (hl : 0 < l U₀) (hx : x U₀ = 0) (hg : a₀ < g₀) :
    Tendsto (fun i => (x (A i - P i) - slope l x (P i) (G i) * l (A i - P i)) / μ i)
      atTop (𝓝 (x T₀ / 4)) ∧
    Tendsto (fun i => (x (V i - P i) - slope l x (P i) (G i) * l (V i - P i)) / μ i)
      atTop (𝓝 ((3*v₀+1)/2 * x T₀)) := by
  let m (i) := slope l x (P i) (G i)
  let F (i) := x - m i • l
  let L (i) := (μ i)⁻¹ • F i
  have gl := mul_pos (sub_pos.mpr hg) hl
  have cm : Tendsto m atTop (𝓝 0) := by
    simpa only [hx,mul_zero,zero_div] using! (h.long_last x).div (h.long_last l) gl.ne'
  have eval {Y : ℕ → Space} {y : Space} (cy : Tendsto Y atTop (𝓝 y)) :
      Tendsto (fun i => F i (Y i)) atTop (𝓝 (x y)) := by
    simpa only [zero_mul,sub_zero] using!
      ((x.continuous_of_finiteDimensional.tendsto _).comp cy).sub
        (cm.mul ((l.continuous_of_finiteDimensional.tendsto _).comp cy))
  have err {X Y : ℕ → Space} (e : ∀ i, ‖X i - Y i‖ ≤ μ i ^ 2) :
      Tendsto (fun i => L i (X i - Y i)) atTop (𝓝 0) := by
    simpa only [map_smul,map_zero] using! eval (error_limit h.pos h.small e)
  have transverse : Tendsto (fun i => μ i * L i (T i)) atTop (𝓝 (x T₀)) := by
    apply (eval h.transverse).congr
    intro i
    change _ = μ i * ((μ i)⁻¹ * F i (T i))
    rw [mul_inv_cancel_left₀ (h.pos i).ne']
  let b (i) := L i (A i - P i) - μ i * L i (T i) / 4
  let d (i) := L i (U i) - 3 * (μ i * L i (T i)) / 4
  have vanishes {Y : ℕ → Space} (s : ℕ → ℝ)
      (e : ∀ i, ‖Y i - outer (A i) (U i) (T i) (μ i) (s i)‖ ≤ μ i ^ 2)
      (z : ∀ᶠ i in atTop, L i (Y i - P i) = 0) :
      Tendsto (fun i => b i + s i * d i) atTop (𝓝 0) := by
    have E := (err e).neg
    rw [neg_zero] at E
    apply E.congr'
    filter_upwards [z] with i hi
    rw [← show L i (outer (A i) (U i) (T i) (μ i) (s i) - P i) = b i + s i * d i from
      outer_affine .., ← sub_add_sub_cancel (outer ..) (Y i) (P i), map_add,hi,add_zero,← map_neg,neg_sub]
  have e₁ := vanishes a (fun i => (h.approx i).first) (Eventually.of_forall fun i => by
    rw [sub_self,map_zero])
  have e₂ := vanishes g (fun i => (h.approx i).last) (by
    filter_upwards [(h.long_last l).eventually_const_lt gl] with i hi
    change (μ i)⁻¹ * (x (G i - P i) - x (G i - P i) / l (G i - P i) * l (G i - P i)) = 0
    rw [div_mul_cancel₀ _ hi.ne',sub_self,mul_zero])
  have cd : Tendsto d atTop (𝓝 0) := by
    have c := (e₂.sub e₁).div (h.last.sub h.first) (sub_pos.mpr hg).ne'
    rw [sub_zero,zero_div] at c
    apply c.congr'
    filter_upwards [(h.last.sub h.first).eventually_const_lt (sub_pos.mpr hg)] with i hi
    simp only [Pi.div_apply,add_sub_add_left_eq_sub,← sub_mul,mul_div_cancel_left₀ _ hi.ne']
  have cb : Tendsto b atTop (𝓝 0) := by
    simpa only [add_sub_cancel_right,mul_zero,sub_zero] using e₁.sub (h.first.mul cd)
  have anchor : Tendsto (fun i => L i (A i - P i)) atTop (𝓝 (x T₀ / 4)) := by
    simpa only [b,sub_add_cancel,zero_add] using cb.add (transverse.div_const 4)
  have middle : Tendsto (fun i => L i (V i - P i)) atTop (𝓝 ((3*v₀+1)/2 * x T₀)) := by
    have c := (err (fun i => (h.approx i).middle)).add
      (((((h.middle.const_mul 3).add_const 1).div_const 2).mul transverse).add (cb.add (h.middle.mul cd)))
    simp only [mul_zero,add_zero,zero_add] at c
    apply c.congr'
    apply Eventually.of_forall
    intro i
    simp only [b,d,← outer_affine,← middle_offset (L i) (A i) (U i),← map_add,sub_add_sub_cancel]
  simpa only [L,F,m,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,← div_eq_inv_mul]
    using And.intro anchor middle

theorem slope_gap_limit (hl : 0 < l U₀) (hx : x U₀ = 0) (hv : a₀ < v₀) (hg : a₀ < g₀) :
    Tendsto (fun i => (slope l x (P i) (V i) - slope l x (P i) (G i)) / μ i)
      atTop (𝓝 ((3*v₀+1)/2 * x T₀ / ((v₀-a₀) * l U₀))) := by
  have ev := mul_pos (sub_pos.mpr hv) hl
  apply ((h.offsets l x hl hx hg).2.div (h.long_middle l) ev.ne').congr'
  filter_upwards [(h.long_middle l).eventually_const_lt ev] with i pos
  change 0 < l (V i - P i) at pos
  simp only [Pi.div_apply]
  rw [div_right_comm,sub_div,mul_div_cancel_right₀ _ pos.ne']
  rfl

theorem same_side (hl : 0 < l U₀) (ha : 1 ≤ a₀) (hv : a₀ < v₀) (hg : v₀ < g₀)
    (hx : x U₀ = 0) (hd : 0 < x T₀) :
    ∀ᶠ i in atTop, l (A i - P i) < 0 ∧ 0 < l (V i - P i) ∧ l (V i - P i) < l (G i - P i) ∧
      0 < x (A i - P i) - slope l x (P i) (G i) * l (A i - P i) ∧
      slope l x (P i) (G i) < slope l x (P i) (V i) := by
  have ea := (h.anchor_long l).eventually
    (gt_mem_nhds (neg_lt_zero.mpr (mul_pos (lt_of_lt_of_le zero_lt_one ha) hl)))
  have ev := (h.long_middle l).eventually (lt_mem_nhds (mul_pos (sub_pos.mpr hv) hl))
  have eg := (h.long_last l).sub (h.long_middle l)
  have sep : 0 < (g₀-a₀)*l U₀ - (v₀-a₀)*l U₀ :=
    sub_pos.mpr (mul_lt_mul_of_pos_right (sub_lt_sub_right hg _) hl)
  have off := (h.offsets l x hl hx (hv.trans hg)).1.eventually_const_lt
    (div_pos hd (by norm_num))
  have gap := (h.slope_gap_limit l x hl hx hv (hv.trans hg)).eventually_const_lt
    (div_pos (mul_pos (by linarith) hd) (mul_pos (sub_pos.mpr hv) hl))
  filter_upwards [ea,ev,eg.eventually (lt_mem_nhds sep),off,gap] with i hi hj hk he hf
  exact ⟨hi,hj,sub_pos.mp hk,(div_pos_iff_of_pos_right (h.pos i)).mp he,
    sub_pos.mp ((div_pos_iff_of_pos_right (h.pos i)).mp hf)⟩

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleStraight -/
section

/-!
# Straight and one-sided anchor neighborhoods

If the anchors lie on the limiting axis, the slope of PG divided by μ
has a positive limit. Its sum with the normalized gap controls PV.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology
noncomputable section

namespace Converges
variable {A U T P V G : ℕ → Space} {μ a v g : ℕ → ℝ}
  {A₀ U₀ T₀ : Space} {a₀ v₀ g₀ : ℝ}
  (h : Converges A U T P V G μ a v g A₀ U₀ T₀ a₀ v₀ g₀)
  (l x : Space →ₗ[ℝ] ℝ)
include h

theorem straight_limit (hl : 0 < l U₀) (hx : x U₀ = 0) (ha : 1 ≤ a₀) (hg : a₀ < g₀)
    (axis : ∀ᶠ i in atTop, x (A i - P i) = 0) :
    Tendsto (fun i => slope l x (P i) (G i) / μ i) atTop
      (𝓝 (x T₀ / 4 / (a₀ * l U₀))) := by
  have pos := mul_pos (lt_of_lt_of_le zero_lt_one ha) hl
  have hh := (h.anchor_long l).neg
  rw [neg_neg] at hh
  apply (((h.offsets l x hl hx hg).1).div hh pos.ne').congr'
  filter_upwards [axis,hh.eventually_const_lt pos] with i hi neq
  change 0 < -l (A i - P i) at neq
  have ne := (neg_pos.mp neq).ne
  simp only [Pi.div_apply,hi,zero_sub]
  field_simp

theorem straight_bounds (hl : 0 < l U₀) (hx : x U₀ = 0) (ha : 1 ≤ a₀) (hv : a₀ < v₀) (hg : v₀ < g₀)
    (hd : 0 < x T₀) (axis : ∀ᶠ i in atTop, x (A i - P i) = 0) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ i in atTop, c * μ i < slope l x (P i) (G i) ∧
      slope l x (P i) (G i) < slope l x (P i) (V i) ∧ slope l x (P i) (V i) < C * μ i := by
  let r := x T₀ / 4 / (a₀ * l U₀)
  let s := (3*v₀+1)/2 * x T₀ / ((v₀-a₀) * l U₀)
  have pr : 0 < r := div_pos (div_pos hd (by positivity))
    (mul_pos (lt_of_lt_of_le zero_lt_one ha) hl)
  have ps : 0 < s := div_pos (mul_pos (by linarith) hd)
    (mul_pos (sub_pos.mpr hv) hl)
  have cr := h.straight_limit l x hl hx ha (hv.trans hg) axis
  have cq : Tendsto (fun i => slope l x (P i) (V i) / μ i) atTop (𝓝 (s+r)) := by
    simpa only [← add_div,sub_add_cancel] using (h.slope_gap_limit l x hl hx hv (hv.trans hg)).add cr
  refine ⟨r/2,s+r+1,half_pos pr,by linarith,?_⟩
  filter_upwards [cr.eventually_const_lt (half_lt_self pr),
    cq.eventually_lt_const (lt_add_one (s+r)),h.same_side l x hl ha hv hg hx hd] with i lo hi side
  exact ⟨(lt_div_iff₀ (h.pos i)).mp lo,side.2.2.2.2,(div_lt_iff₀ (h.pos i)).mp hi⟩

end Converges
end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleExtract -/
section

/-!
# Diagonal extraction of an alternating triple

Keep the time lifts and the station factors in one compact box.
The same subsequence then gives the frame vertices and the first-order
estimates used for every choice of projections.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

structure Triple where
  A : Space
  W : Space
  Z : Space
  P : Space
  V : Space
  G : Space
  a : ℝ
  v : ℝ
  g : ℝ

def Triple.U (z : Triple) (p : ℝ) := longitudinal z.A z.W z.Z p
def Triple.T (z : Triple) (b : Bool) := transverse z.W z.Z b

structure Valid (p : ℝ) (b : Bool) (d m u μ : ℝ) (z : Triple) : Prop where
  axis : d ≤ ‖z.U p‖
  start : 1 + m ≤ z.a
  left : z.a + m ≤ z.v
  right : z.v + m ≤ z.g
  last : z.g ≤ u
  approx : Approximates z.A (z.U p) (z.T b) z.P z.V z.G μ z.a z.v z.g

structure Limit (p : ℝ) (b : Bool) (μ : ℕ → ℝ) (z : ℕ → Triple) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  A : Space
  W : Space
  Z : Space
  a : ℝ
  v : ℝ
  g : ℝ
  ca : Tendsto (fun i => (z (φ i)).A) atTop (𝓝 A)
  cw : Tendsto (fun i => (z (φ i)).W) atTop (𝓝 W)
  cz : Tendsto (fun i => (z (φ i)).Z) atTop (𝓝 Z)
  nonzero : longitudinal A W Z p ≠ 0
  order : 1 < a ∧ a < v ∧ v < g
  tracks : Converges (fun i => (z (φ i)).A) (fun i => (z (φ i)).U p) (fun i => (z (φ i)).T b)
    (fun i => (z (φ i)).P) (fun i => (z (φ i)).V) (fun i => (z (φ i)).G)
    (μ ∘ φ) (fun i => (z (φ i)).a) (fun i => (z (φ i)).v) (fun i => (z (φ i)).g)
    A (longitudinal A W Z p) (transverse W Z b) a v g

theorem extract {K : Knot} {p : ℝ} {b : Bool} {d m u : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {s : ℕ → Fin 6 → ℝ} (hd : 0 < d) (hm : 0 < m)
    (pos : ∀ i, 0 < μ i) (small : Tendsto μ atTop (𝓝 0))
    (h : ∀ i, Valid p b d m u (μ i) (z i))
    (bounds : ∀ i j, s i j ∈ Icc (0:ℝ) 2)
    (anchor : ∀ i, K.curve (s i 0) = (z i).A)
    (rear : ∀ i, K.curve (s i 2) = if b then (z i).W else (z i).Z)
    (tip : ∀ i, K.curve (s i 3) = if b then (z i).Z else (z i).W) :
    ∃ (r : Limit p b μ z) (y : Fin 6 → ℝ), Tendsto (s ∘ r.φ) atTop (𝓝 y) ∧
      K.curve (y 0) = r.A ∧
      ((K.curve (y 2) = r.W ∧ K.curve (y 3) = r.Z) ∨
        (K.curve (y 2) = r.Z ∧ K.curve (y 3) = r.W)) := by
  let B := Icc (0 : Fin 6 → ℝ) (fun _ => 2) ×ˢ Icc (1:ℝ) u ×ˢ Icc (1:ℝ) u ×ˢ Icc (1:ℝ) u
  have cmp : IsCompact B := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let f (i : ℕ) := (s i,(z i).a,(z i).v,(z i).g)
  have step {x y : ℝ} (h : x + m ≤ y) : x < y := (lt_add_of_pos_right _ hm).trans_le h
  have mem (i) : f i ∈ B := by
    have hi := h i
    have low := (step hi.start).le
    have middle := low.trans (step hi.left).le
    have high := (step hi.right).le.trans hi.last
    exact ⟨⟨fun j => (bounds i j).1,fun j => (bounds i j).2⟩,
      ⟨low,(step hi.left).le.trans high⟩,⟨middle,high⟩,⟨middle.trans (step hi.right).le,hi.last⟩⟩
  obtain ⟨⟨y,a,v,g⟩,_,φ,mono,cv⟩ := cmp.tendsto_subseq (x := f) mem
  have sy : Tendsto (s ∘ φ) atTop (𝓝 y) := cv.fst_nhds
  have contact (j : Fin 6) :
      Tendsto (fun i => K.curve (s (φ i) j)) atTop (𝓝 (K.curve (y j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp sy j)
  let A := K.curve (y 0)
  let W := K.curve (y (if b then 2 else 3))
  let Z := K.curve (y (if b then 3 else 2))
  have ca : Tendsto (fun i => (z (φ i)).A) atTop (𝓝 A) := (contact 0).congr fun _ => anchor _
  have cw : Tendsto (fun i => (z (φ i)).W) atTop (𝓝 W) := by
    cases b
    · exact (contact 3).congr fun _ => tip _
    · exact (contact 2).congr fun _ => rear _
  have cz : Tendsto (fun i => (z (φ i)).Z) atTop (𝓝 Z) := by
    cases b
    · exact (contact 2).congr fun _ => rear _
    · exact (contact 3).congr fun _ => tip _
  have sa : Tendsto (fun i => (z (φ i)).a) atTop (𝓝 a) := cv.snd_nhds.fst_nhds
  have sv : Tendsto (fun i => (z (φ i)).v) atTop (𝓝 v) := cv.snd_nhds.snd_nhds.fst_nhds
  have sg : Tendsto (fun i => (z (φ i)).g) atTop (𝓝 g) := cv.snd_nhds.snd_nhds.snd_nhds
  have cp : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  have cu : Tendsto (fun i => (z (φ i)).U p) atTop (𝓝 (longitudinal A W Z p)) :=
    ((((tendsto_const_nhds (x := (1:ℝ))).sub cp).smul cw).add (cp.smul cz)).sub ca
  have ct : Tendsto (fun i => (z (φ i)).T b) atTop (𝓝 (transverse W Z b)) := by
    cases b
    · exact (cz.sub cw).neg
    · exact cz.sub cw
  have ne := norm_pos_iff.mp (hd.trans_le (ge_of_tendsto' cu.norm (fun i => (h (φ i)).axis)))
  have start : 1+m ≤ a := ge_of_tendsto' sa fun i => (h (φ i)).start
  have left := le_of_tendsto_of_tendsto' (sa.add_const m) sv (fun i => (h (φ i)).left)
  have right := le_of_tendsto_of_tendsto' (sv.add_const m) sg (fun i => (h (φ i)).right)
  refine ⟨⟨φ,mono,A,W,Z,a,v,g,ca,cw,cz,ne,⟨step start,step left,step right⟩,
    ⟨fun i => (h (φ i)).approx,fun i => pos (φ i),small.comp mono.tendsto_atTop,
      ca,cu,ct,sa,sv,sg⟩⟩,y,sy,rfl,?_⟩
  cases b
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepThresholdTopology -/
section

/-! The limiting V and G are both farther along the limiting line
than P. If either one belonged to the limiting rear arc, the segment
from the rear blend to it would contain P. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {rev : Bool} {m : ℕ} {P : Space} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}
    {μ : ℕ → ℝ} {z : ℕ → Triple} {p : ℝ}

/-- The axial order is the affine image of an interval of scalars. -/
theorem axis_inside {B U : Space} {a b : ℝ} (ha : 1 < a) (hb : a ≤ b) :
    B + a • U ∈ segment ℝ (B + U) (B + b • U) := by
  let f : ℝ →ᵃ[ℝ] Space := AffineMap.lineMap B (B+U)
  have e (t) : f t = B + t • U := by
    rw [show f t = _ from AffineMap.lineMap_apply_module' _ _ _,add_sub_cancel_left,add_comm]
  have m : a ∈ segment ℝ (1:ℝ) b := by
    rw [segment_eq_Icc (ha.le.trans hb)]
    exact ⟨ha.le,hb⟩
  have h := mem_image_of_mem f m
  rwa [image_segment,e,e,e,one_smul] at h

structure RearLimit (K : Knot) (J : Set Space) (u : Fin 6 → ℝ) (W Z P : Space) : Prop where
  inside : K.curve '' uIcc (u 2) (u 3) ⊆ J
  left : u 1 ≠ u 2
  right : u 3 ≠ u 4
  rear : W ∈ K.curve '' uIcc (u 2) (u 3)
  tip : Z ∈ K.curve '' uIcc (u 2) (u 3)
  clear : ∀ Y ∈ segment ℝ W Z, ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F

theorem rear_of_lifts (s : Limit p rev μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P)
    (cv : Tendsto v atTop (𝓝 u)) (lifts : ∀ i, Lifted A m rev P (v i))
    (rear : (K.curve (u 2) = s.W ∧ K.curve (u 3) = s.Z) ∨
      (K.curve (u 2) = s.Z ∧ K.curve (u 3) = s.W))
    (eq₁ : K.curve (u 1) = s.A + s.v • longitudinal s.A s.W s.Z p)
    (eq₄ : K.curve (u 4) = s.A + s.g • longitudinal s.A s.W s.Z p)
    (clear : ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
      ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F) :
    RearLimit K A.J u s.W s.Z P := by
  let U := longitudinal s.A s.W s.Z p
  let C := K.curve '' uIcc (u 2) (u 3)
  have fst : K.curve (u 2) ∈ C := mem_image_of_mem _ left_mem_uIcc
  have snd : K.curve (u 3) ∈ C := mem_image_of_mem _ right_mem_uIcc
  have hy : s.W ∈ C ∧ s.Z ∈ C ∧ segment ℝ s.W s.Z = segment ℝ (K.curve (u 2)) (K.curve (u 3)) := by
    rcases rear with ⟨hw,hz⟩|⟨hz,hw⟩
    · exact ⟨hw ▸ fst,hz ▸ snd,by rw [hw,hz]⟩
    exact ⟨hw ▸ snd,hz ▸ fst,by rw [hw,hz,segment_symm]⟩
  have out : ∀ Y ∈ segment ℝ s.W s.Z, ∀ F ∈ C, P ∉ segment ℝ Y F := by
    rw [hy.2.2]
    exact clear
  have blend : s.A + U ∈ segment ℝ s.W s.Z := by
    unfold U longitudinal
    rw [add_sub_cancel]
    exact ⟨1-p,p,(sub_pos.mpr hs).le,hp.le,sub_add_cancel _ _,rfl⟩
  have pre : P = s.A + s.a • U := tendsto_nhds_unique tendsto_const_nhds
    (s.tracks.first_hit.congr fun i => fixed _)
  refine ⟨?_,?_,?_,hy.1,hy.2.1,out⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact rear_limit cv A.right_closed (fun i => (lifts i).arc) _ hf
  · intro e
    apply out _ blend _ fst
    rw [pre,← e,eq₁]
    exact axis_inside s.order.1 s.order.2.1.le
  intro e
  apply out _ blend _ snd
  rw [pre,e,eq₄]
  exact axis_inside s.order.1 (s.order.2.1.trans s.order.2.2).le

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepRearDiagonal -/
section

/-!
# Excluding segments on a rear arc of a diagonal limit

Use the closed section itself to constrain the arc. At zero growth
that arc is convex, so no two successive blends on it can reach a
point outside the section. Compactness makes this uniform.
-/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Mixed.Sweep Metric Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)}

abbrev RearData := (Fin 6 → ℝ) × LineParam × (Fin 3 → Time)

theorem rear_diagonal (A : ScaleArray K L) {p : ℝ} (off : K.curve p ∉ A.J) :
    ∀ᶠ m in atTop, ∀ (v : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ), Tendsto v atTop (𝓝 u) →
      (∀ n i, v n i ∈ Icc (0:ℝ) 2) →
      (∀ n, ∀ f ∈ uIcc (v n 2) (v n 3), K.curve f ∈ A.J) →
      (∀ n, ∃ b : LineParam, |increase K b (min (v n 2) (v n 3))
        (max (v n 2) (v n 3)-min (v n 2) (v n 3))| ≤ 2 * rate A.H m) →
      ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
        ∀ F ∈ K.curve '' uIcc (u 2) (u 3), K.curve p ∉ segment ℝ Y F := by
  let : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let box := Icc (0 : Fin 6 → ℝ) (fun _ => 2)
  let good := {u : Fin 6 → ℝ | ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ A.J}
  have closed : IsClosed good :=
    isSeqClosed_iff_isClosed.mp fun _ _ h c => rear_limit c A.right_closed h
  let t (i : Fin 3) (q : RearData) := (q.2.2 i).val
  let a (q : RearData) := q.1 2
  let d (q : RearData) := q.1 3
  let X q := K.curve (a q + t 0 q • (d q - a q))
  let Y q := K.curve (a q) + t 1 q • (K.curve (d q) - K.curve (a q))
  let R q := Y q + t 2 q • (X q - Y q)
  have ct (i : Fin 3) : Continuous (t i) :=
    ((continuous_apply i).comp continuous_snd.snd).subtype_val
  have ca : Continuous a := (continuous_apply 2).comp continuous_fst
  have cd : Continuous d := (continuous_apply 3).comp continuous_fst
  have cx : Continuous X := K.continuous.comp (ca.add ((ct 0).smul (cd.sub ca)))
  have cy : Continuous Y := (K.continuous.comp ca).add
    ((ct 1).smul ((K.continuous.comp cd).sub (K.continuous.comp ca)))
  have cr : Continuous R := cy.add ((ct 2).smul (cx.sub cy))
  let bad := ((box ∩ good) ×ˢ (univ : Set (LineParam × (Fin 3 → Time)))) ∩
    {q | R q = K.curve p}
  have compact : IsCompact bad := ((isCompact_Icc.inter_right closed).prod isCompact_univ).inter_right
    (isClosed_eq cr continuous_const)
  let g (q : RearData) := increase K q.2.1 (min (a q) (d q))
    (max (a q) (d q) - min (a q) (d q))
  have cg : Continuous g := increase_cont continuous_snd.fst (ca.min cd) ((ca.max cd).sub (ca.min cd))
  have away : (0:ℝ) ∉ g '' bad := by
    rintro ⟨q,⟨⟨⟨_,arc⟩,_⟩,eq⟩,zero⟩
    let C := K.curve '' uIcc (a q) (d q)
    have cv : Convex ℝ C := by
      have h := convex_of_zero (sub_nonneg.mpr min_le_max)
        (K := K) (l := q.2.1) (t := min (a q) (d q)) zero
      rw [add_sub_cancel] at h
      exact h
    have x : X q ∈ C := by
      refine mem_image_of_mem _ ?_
      rw [← segment_eq_uIcc,segment_eq_image']
      exact ⟨_,(q.2.2 0).property,rfl⟩
    have y : Y q ∈ C := by
      apply cv.segment_subset (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)
      rw [segment_eq_image']
      exact ⟨_,(q.2.2 1).property,rfl⟩
    apply off
    apply (show C ⊆ A.J from image_subset_iff.mpr arc)
    apply cv.segment_subset y x
    rw [segment_eq_image']
    exact ⟨_,(q.2.2 2).property,eq⟩
  obtain ⟨ε,he,inc⟩ := Metric.isOpen_iff.mp
    (compact.image cg).isClosed.isOpen_compl 0 away
  have lim : Tendsto (fun m => 2 * rate A.H m) atTop (𝓝 0) := by
    simpa using (rate_tendsto A.H).const_mul 2
  filter_upwards [lim.eventually_lt_const he] with m small v u cv bound arc growth
  have c := tendsto_pi_nhds.mp cv
  obtain ⟨b,hb⟩ := rear_growth_limit ((c 2).min (c 3)) ((c 2).max (c 3))
    (tendsto_const_nhds (x := 2 * rate A.H m)) growth
  have mem : u ∈ box := isClosed_Icc.mem_of_tendsto cv (Eventually.of_forall fun n =>
    ⟨fun i => (bound n i).1,fun i => (bound n i).2⟩)
  intro B hB F hF hit
  obtain ⟨f,hf,rfl⟩ := hF
  rw [← segment_eq_uIcc,segment_eq_image'] at hf
  rw [segment_eq_image'] at hB hit
  obtain ⟨r,hr,rfl⟩ := hf
  obtain ⟨s,hs,rfl⟩ := hB
  obtain ⟨j,hj,e⟩ := hit
  let q : RearData := (u,b,![⟨r,hr⟩,⟨s,hs⟩,⟨j,hj⟩])
  apply inc (show g q ∈ ball 0 ε from by
    rw [mem_ball,Real.dist_eq,sub_zero]; exact hb.trans_lt small)
  exact ⟨q,⟨⟨⟨mem,closed.mem_of_tendsto cv (Eventually.of_forall arc)⟩,mem_univ _⟩,e⟩,rfl⟩

end
end Tame.Ray.Box.ScaleArray
end

/-! ## SweepOrder -/
section

/-!
# Comparing signed distances to the station threshold

On the later part the two coefficients are T − R and T − B. Their
order already agrees with the nearer-axis test. On the earlier part
the mixed coefficient is fixed at −1.
-/
namespace Tame.Ray.Box.Mixed.Sweep

theorem order_impossible {σ T₀ T R B d : ℝ}
    {inside later redMinus bluePlus blueMinus redOK : Prop}
    (hs : 0 < σ) (gap : σ ≤ |B - R|) (above : T₀ ≤ T)
    (outside : ¬inside → R < T ∧ B < T)
    (win : inside → Window T₀ R B later redMinus bluePlus redOK)
    (blue : (d = -1 ∧ (bluePlus → |B - T| < σ/4)) ∨
      (later ∧ d = T - B ∧ ¬blueMinus))
    (red : redOK → 0 ≤ T - R)
    (positive : 0 < T - R → 0 < d → d = T - B → blueMinus)
    (negative : 0 < T - R → d < 0 → B < R ∧ bluePlus)
    (horizontal : R < B → 0 < T - R → d = 0 → redMinus)
    (vertical : redOK → T - R = 0 → (0 < d → blueMinus) ∧ (d < 0 → bluePlus)) :
    False := by
  have rt : R ≤ T := by
    by_cases i : inside
    · rcases win i with low|high
      · exact low.1.le.trans above
      exact sub_nonneg.mp (red high.2.1)
    exact (outside i).1.le
  have vert (e : T = R) : (0 < d → blueMinus) ∧ (d < 0 → bluePlus) := by
    have i : inside := by_contra fun h => (outside h).1.ne e.symm
    have high := (win i).resolve_left fun low => (low.1.trans_le above).ne e.symm
    exact vertical high.2.1 (sub_eq_zero.mpr e)
  have minus (hd : d < 0) : bluePlus ∧ (B < R ∨ T = R) := by
    rcases rt.eq_or_lt with e|l
    · exact ⟨(vert e.symm).2 hd,.inr e.symm⟩
    obtain ⟨lt,p⟩ := negative (sub_pos.mpr l) hd
    exact ⟨p,.inl lt⟩
  rcases blue with ⟨hd,near⟩|⟨late,hd,avoid⟩
  · obtain ⟨p,m⟩ := minus (hd.trans_lt neg_one_lt_zero)
    obtain ⟨rb,rt'⟩ := (near_order hs (near p) gap).resolve_right fun h => rt.not_gt h.2
    exact m.elim rb.not_gt rt'.ne'
  rcases lt_or_ge B T with b|b
  · have p := hd.symm ▸ sub_pos.mpr b
    apply avoid
    rcases rt.eq_or_lt with eq|l
    · exact (vert eq.symm).1 p
    exact positive (sub_pos.mpr l) p hd
  have i : inside := by_contra fun h => b.not_gt (outside h).2
  have rb := lt_of_le_of_ne (rt.trans b) (sub_ne_zero.mp (abs_pos.mp (hs.trans_le gap))).symm
  have clear : ¬redMinus ∧ (T = R → ¬bluePlus) := by
    rcases win i with low|high
    · exact ⟨low.2,fun e => ((low.1.trans_le above).ne e.symm).elim⟩
    obtain ⟨a,c⟩ := (high.2.2.resolve_left (not_lt.mpr rb.le)).resolve_left (not_not.mpr late)
    exact ⟨a,fun _ => c⟩
  rcases b.eq_or_lt with eq|l
  · exact clear.1 (horizontal rb (sub_pos.mpr (rb.trans_eq eq.symm)) (hd.trans (sub_eq_zero.mpr eq)))
  obtain ⟨p,h⟩ := minus (hd.trans_lt (sub_neg.mpr l))
  exact clear.2 (h.resolve_left (not_lt.mpr rb.le)) p

end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepContradiction -/
section

/-!
# Applying the station sweep to actual records

On a late test suppose the order restrictions hold near the bases of P.
Use the signed distance to a common threshold as the station field.
The two evaluated distances have the required order automatically.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ConeTest
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ} {m n k : ℕ}

open Sweep

theorem Persistent.force_alternating (h : Persistent A E rev x y t)
    (seam : A.Seamed) (splice : A.Spliced)
    (bounds : A.SweepRestrict E rev m n k) (rows : A.SweepRecords E rev m n k) :
    Blocked A E rev t y m n k := by
  by_contra safe
  let D := A.test m n k
  let T₀ (b : D.B) := dist (point K rev t) (b.val 2)
  have c : Continuous T₀ := continuous_const.dist
    ((continuous_apply _).comp continuous_subtype_val)
  have acc (z : D.S) (i : Bool) (e : A.hitPoint i z = point K rev t) :
      |A.mark z i - T₀ (D.base z)| < (A.R 0).σ / 4 := by
    unfold T₀
    rw [← e]
    exact A.sweep_distance z i
  let : CompactSpace D.S := isCompact_iff_compactSpace.mp D.compact
  obtain ⟨U,oU,ok⟩ := whole_fiber D.base_cont (good_open A E rev t y T₀ c)
  have incl (w : D.S) (hw : D.base w ∈ connectedComponent (A.b (cell m n k)))
      (pw : A.hitPoint rev w = point K rev t) :
      D.base w ∈ U ∧ |A.mark w rev - T₀ (D.base w)| < (A.R 0).σ / 4 := by
    exact ⟨(ok _).mpr (h.at_fiber splice bounds T₀ acc safe w hw pw),acc w rev pw⟩
  let C := connectedComponent (A.b (cell m n k))
  have compact : IsCompact {z : D.S | D.base z ∈ C} :=
    (isClosed_connectedComponent.preimage D.base_cont).isCompact
  have cm : Continuous (fun z : D.S => A.mark z rev) :=
    (D.value_cont rev).comp continuous_subtype_val
  obtain ⟨r,T,marker,ct,above,out,near⟩ := threshold compact
    (A.hitPoint_cont rev m n k) (point_cont K rev) D.base_cont cm c oU h.positive
    (δ := (A.R 0).σ/4) incl (lastStation K + 1)
  obtain ⟨z,hz,b,X,Y,d,lt,ax,hit,left,right⟩ := h.arm.sweep_at seam
    ⟨h.interior.1.trans marker.1.1,marker.1.2⟩ marker.2 (fun v s => T v - s)
    ((ct.comp continuous_fst).sub continuous_snd)
  let v := D.base z
  have reg : D.Regular := (A.control.marked _).reg
  have univ : D.Universal (A.b (cell m n k)) A.P E := A.pin.universal _ E
  have signed := rows z hz ax lt hit
  have before (e : b = rev) : A.mark z rev < A.mark z (!rev) := e ▸ lt
  have after (e : b ≠ rev) : A.mark z (!rev) < A.mark z rev := by
    have flip : b = (!rev) := (Bool.not_eq.mpr e.symm).symm
    rwa [flip,Bool.not_not] at lt
  have win (i : v ∈ U) : good A E rev t y T₀ z := (ok _).mp i z rfl
  refine order_impossible (T := T v) (d := d)
    (blueMinus := D.side E.H E.d z.val (sweepAxis rev) (-1)) A.control.pos.2.1
    (A.sweep_gap z rev)
    (above v) ?_ win ?_ (D.sweep_red univ z hz reg ax hit) ?_ ?_ ?_ ?_
  · intro hn
    have bound (i : Bool) : A.mark z i < T v :=
      ((D.stationOf i z).property.2.trans_lt (lt_add_one _)).trans_le (out v hn)
    exact ⟨bound _,bound _⟩
  · rcases h.split_hit marker.1 z hz with ⟨loc,sign⟩ | ⟨loc,neg⟩
    · exact .inl ⟨left loc,fun pos => near z hz (sign pos)⟩
    exact .inr ⟨union_subset_union_right _
      (image_mono (Icc_subset_Icc marker.1.1.le le_rfl)) loc,right loc,neg⟩
  · intro hr hd e
    obtain ⟨_,i,j,row⟩ := (signed hr).1 hd (by
      rw [e]
      split
      · exact sub_le_sub_left (before ‹_›).le _
      · exact sub_le_sub_left (after ‹_›).le _)
    exact row.sweep_side
  · intro hr hd
    obtain ⟨eq,i,j,row⟩ := (signed hr).2.1 hd
    exact ⟨before eq,by simpa only [neg_neg] using row.sweep_side⟩
  · exact fun l hr e => (signed hr).2.2 e fun eq => lt_asymm l (before eq)
  intro nn zero
  constructor
  · intro hd
    exact D.sweep_vert univ z hz reg ax hit zero (s := 1) (.inl rfl) (by rw [one_mul]; exact hd) nn
  intro hd
  simpa only [neg_neg] using D.sweep_vert univ z hz reg ax hit zero (s := -1) (.inr rfl)
    (by rw [neg_one_mul]; exact neg_pos.mpr hd) nn

end
end Tame.Ray.Box.Mixed
end

/-! ## SweepTripleRow -/
section

/-!
# Uniform spatial errors on the actual recorded contacts

The estimate is simultaneous for all records in a test. The errors and
the closing front gap are chosen after the row parameters have been fixed.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem frame_base (z : (A.test m n k).S) :
    frame K (A.clock6 z) = ((A.test m n k).base z).val := by
  funext i
  exact six_frame K (A.test m n k).hw (A.test m n k).hs z.val.1 z.val.2.1 z.val.2.2.1 i

def accurate (m n k : ℕ) : Prop :=
  ∀ z : (A.test m n k).S, ∀ b, close K (A.R 0).c (A.p m) (A.μ m n) (A.clock6 z) b (A.mark z b)

theorem row_accurate (m n : ℕ) : ∀ᶠ k in atTop, accurate A m n k := by
  obtain ⟨δ,hδ,near⟩ := uniform K (A.R 0).c (A.p m) (A.μ m n) (A.κ m n)
    (lastStation K) (A.R 0).hc (sq_pos_of_pos (A.sizes m n).2.2.1)
  filter_upwards [A.gap_zero m n δ hδ,A.errors_zero m n hδ] with k gap_lt err
  intro z b
  let D := A.test m n k
  have bt := A.clock_bounds z
  have gap : |A.clock6 z 1 - A.clock6 z 0| < δ := by
    change |z.val.1.1.1.val + (offset D.hw D.hs z.val.1 false).val - z.val.1.1.1.val| < δ
    rw [add_sub_cancel_left,abs_of_nonneg (offset D.hw D.hs z.val.1 false).property.1]
    exact gap_lt z
  have mem : A.mark z b ∈ Icc 0 (lastStation K) := (D.stationOf b z).property
  let e := D.E b z.val.1 (A.mark z b)
  have est := near b _ bt _ mem e gap (err b z.val.1 _ mem)
  rw [collapsed] at est
  unfold close hit
  rw [A.moved_hit z b]
  exact est

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepDistanceBounds -/
section

/-!
# Uniform longitudinal and station bounds before passing to limits

The lower bound on the distance between the first and third vertices
survives a small displacement of the third vertex toward the fourth.
All three station factors use the same denominator on a common frame.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split Metric
noncomputable section
variable {K : Knot}

private theorem axis_bound (K : Knot) {τ : ℝ} (ht : 0 < τ)
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ x : FrameBase τ,
      let v := vertices K 0 x
      d ≤ ‖longitudinal (v 0) (v 2) (v 3) (p m)‖ := by
  let F (q : ℝ × FrameBase τ) :=
    let v := vertices K 0 q.2
    ‖longitudinal (v 0) (v 2) (v 3) q.1‖
  have V (i : Fin 4) : Continuous (fun q : ℝ × FrameBase τ => vertices K 0 q.2 i) :=
    (continuous_apply _).comp ((vertices_continuous K 0).comp continuous_snd)
  have cv : Continuous F :=
    ((((continuous_const.sub continuous_fst).smul (V 2)).add (continuous_fst.smul (V 3))).sub (V 0)).norm
  have pos (x : FrameBase τ) (_ : x ∈ univ) : 0 < F (0,x) := by
    simpa only [F,longitudinal,sub_zero,one_smul,zero_smul,add_zero] using!
      norm_pos_iff.mpr (secant_nonzero K ht x.1)
  obtain ⟨d,hd,low⟩ := isCompact_univ.exists_forall_le'
    (cv.comp (continuous_const.prodMk continuous_id)).continuousOn pos
  have near : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ (univ : Set (FrameBase τ)), d/2 < F (r,x) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    exact fun x hx => (cv.tendsto (0,x)).eventually_const_lt ((half_lt_self hd).trans_le (low x hx))
  exact ⟨d/2,half_pos hd,(hp.eventually near).mono fun m h x => (h x (mem_univ _)).le⟩

variable {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

theorem longitudinal_bound :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, ∀ n k, ∀ z : (A.test m n k).S,
      let v := ((A.test m n k).base z).val
      d ≤ ‖longitudinal (v 0) (v 2) (v 3) (A.p m)‖ := by
  obtain ⟨d,hd,bound⟩ := axis_bound K (A.R 0).ht A.p_zero
  refine ⟨d,hd,?_⟩
  filter_upwards [bound] with m hm n k z
  have h := hm (atZero A.control.toSeries (cell m n k) z)
  dsimp only at h
  rw [atZero_vertices] at h
  exact h

theorem factor_bound (z : (A.test m n k).S) (i : Bool) :
    let v := ((A.test m n k).base z).val
    stationFactor (A.R 0).c (v 0) (v 2) (A.mark z i) ∈ Icc (1 + A.margin) A.upper := by
  exact A.factor_mem (A.clock6 z) ((A.raw_bounds z).1 i)

theorem factor_gap (z : (A.test m n k).S) (i : Bool) (lt : A.mark z i < A.mark z (!i)) :
    let v := ((A.test m n k).base z).val
    stationFactor (A.R 0).c (v 0) (v 2) (A.mark z i) + A.margin ≤
      stationFactor (A.R 0).c (v 0) (v 2) (A.mark z (!i)) := by
  have h := A.factor_apart (A.clock6 z) (A.sweep_gap z i)
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (A.factor_strictMono _ lt))] at h
  exact (le_sub_iff_add_le'.mp h)

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleRaw -/
section

/-!
# The alternating triple on a diagonal of raw tests

The first record supplies P. The second supplies V and G. They have the
same four spatial vertices and the same intermediate raw station. These
two equalities suffice to compare all three stations in a single frame.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) {m n k : ℕ}

def reading (rev : Bool) (p z : (A.test m n k).S) : Triple :=
  let B := ((A.test m n k).base z).val
  let s := stationFactor (A.R 0).c (B 0) (B 2)
  ⟨B 0,B 2,B 3,hit K (A.clock6 p) rev,hit K (A.clock6 z) (!rev),hit K (A.clock6 z) rev,
    s (A.mark p rev),s (A.mark z (!rev)),s (A.mark z rev)⟩

theorem valid_reading (rev : Bool) (p z : (A.test m n k).S) {d : ℝ}
    (long : let B := ((A.test m n k).base z).val
            d ≤ ‖longitudinal (B 0) (B 2) (B 3) (A.p m)‖)
    (ok : accurate A m n k)
    (base : (A.test m n k).base p = (A.test m n k).base z)
    (station : A.mark p (!rev) = A.mark z (!rev))
    (before : A.mark p rev < A.mark p (!rev))
    (after : A.mark z (!rev) < A.mark z rev) :
    Valid (A.p m) rev d A.margin A.upper (A.μ m n) (reading A rev p z) := by
  have shared : frame K (A.clock6 z) = frame K (A.clock6 p) := by
    rw [frame_base,frame_base,base]
  have model := common_frame (ok p rev) (ok z (!rev)) (ok z rev) shared shared
  rw [frame_base,base] at model
  have start := factor_bound A p rev
  have left := factor_gap A p rev before
  have right := factor_gap A z (!rev) (by simpa only [Bool.not_not] using after)
  rw [base] at start
  rw [base,station] at left
  simp only [Bool.not_not] at right
  exact ⟨long,start.1,left,right,(factor_bound A z rev).2,model⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepSequence -/
section

/-!
# One alternating sample at each middle scale

Choose the two records together. Only their alternating order, the
one inactive hit and the accuracy bound enter the limit argument.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ} {m n k : ℕ}

open Sweep

theorem Persistent.samples (h : Persistent A E rev x y t)
    (seam : A.Seamed) (splice : A.Spliced) (no : ¬ Minor.HasCertificate K) :
    ∀ᶠ m in atTop, ∀ n, ∃ k, ∃ p z : (A.test m n k).S,
      Alternating A E rev t y p z ∧ ScaleArray.Sweep.accurate A m n k := by
  filter_upwards [A.ready] with m ready n
  obtain ⟨k,bounds,rows,acc⟩ := ((h.mixed.sweep_restrict no ready n).and
    ((h.mixed.sweep_records no ready n).and (ScaleArray.Sweep.row_accurate A m n))).exists
  obtain ⟨p,z,a⟩ := h.force_alternating seam splice bounds rows
  exact ⟨k,p,z,a,acc⟩

end
end Tame.Ray.Box.Mixed
end

/-! ## SweepLimitCross -/
section

/-!
# The position of the fixed hit on the longitudinal axis
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

variable {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple}
  {P : Space}

theorem Limit.fixed_position (s : Limit p b μ z) (fixed : ∀ i, (z i).P = P) :
    P = s.A + s.a • longitudinal s.A s.W s.Z p := by
  have cp : Tendsto (fun i => (z (s.φ i)).P) atTop (𝓝 P) := by
    simp only [fixed]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique cp s.tracks.first_hit

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepCrossing -/
section

/-!
# Opposite signs at the two rear vertices
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section
variable {C : Set Space} {P : Space} {x : Space →ₗ[ℝ] ℝ}

/-- For a genuinely transverse limiting frame the two rear vertices
already give the required sign change. -/
theorem straddle_of_blend {W Z : Space} {p : ℝ} (hw : W ∈ C) (hz : Z ∈ C)
    (hp : 0 < p) (hs : p < 1) (blend : x ((1-p) • W + p • Z - P) = 0)
    (off : x (Z-W) ≠ 0) :
    (∃ A ∈ C, x (A-P) < 0) ∧ (∃ B ∈ C, 0 < x (B-P)) := by
  have a : x (W-P) = -p * x (Z-W) := by
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at blend ⊢
    linear_combination blend
  have b : x (Z-P) = (1-p) * x (Z-W) := by
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at blend ⊢
    linear_combination blend
  rcases off.lt_or_gt with h|h
  · exact ⟨⟨Z,hz,b.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hs) h)⟩,
      ⟨W,hw,a.symm ▸ mul_pos_of_neg_of_neg (neg_lt_zero.mpr hp) h⟩⟩
  exact ⟨⟨W,hw,a.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) h)⟩,
    ⟨Z,hz,b.symm ▸ mul_pos (sub_pos.mpr hs) h⟩⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SliceFrame -/
section

/-!
# A frame cut by a transverse line

D is constant along FG and separates E from that line. The coordinate
L separates F and G. The height H supplies the remaining direction.
-/
namespace Tame.Triangle

theorem slice_frame {E F G M : Space} {H L D : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (off : H M ≠ d) (he : H E = d) (hf : H F = d) (hg : H G = d)
    (line : D F = D G) (apart : D E ≠ D G) (sep : L F ≠ L G) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ ∧
    ∀ x y : Space, H x = H y → L x = L y → D x = D y → x = y := by
  have g : G ≠ F := fun h => sep (congrArg L h.symm)
  have dz : D (G-F) = 0 := by rw [map_sub,line,sub_self]
  have de : D (E-F) ≠ 0 := by rw [map_sub,line]; exact sub_ne_zero.mpr apart
  refine ⟨Arc.span_triangle he hf hg off g (Arc.off_span D dz de),?_⟩
  intro x y height station cross
  have nh : H ≠ 0 := by
    rintro rfl
    exact off he
  exact Arc.separate_axes nh (by simp [hf,hg]) (by simp [he,hf]) dz de
    (show L (G-F) ≠ 0 by rw [map_sub]; exact sub_ne_zero.mpr sep.symm) x y station cross height

end Tame.Triangle
end

/-! ## SweepBehindAxis -/
section

/-!
# Converting the rear segment exclusion to a strict crossing

On the common plane the longitudinal and transverse forms determine the
point. If a point of the rear arc is on the axis at or ahead of P, then
P is on the segment joining the blended rear position to that point.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Topology Triangle
noncomputable section
variable {C : Set Space} {P M O : Space} {H l x : Space →ₗ[ℝ] ℝ} {d : ℝ}

theorem behind_of_exclusion (off : H O ≠ d) (plane : ∀ F ∈ C, H F = d)
    (hp : H P = d) (hm : H M = d)
    (front : l (M-P) < 0) (axis : x (M-P) = 0) (side : ∃ A ∈ C, x (A-P) < 0)
    (excluded : ∀ F ∈ C, P ∉ segment ℝ M F) :
    ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0 := by
  obtain ⟨A,ha,neg⟩ := side
  rw [map_sub] at axis front neg
  have h := sub_neg.mp front
  have inj := (slice_frame (L := l) (D := x) off (plane A ha) hm hp
    (sub_eq_zero.mp axis) (sub_neg.mp neg).ne h.ne).2
  intro F hf on
  rw [map_sub] at on ⊢
  by_contra! bad
  have a : 0 < l P - l M := sub_pos.mpr h
  have b : 0 < l F - l M := sub_pos.mpr (h.trans_le (sub_nonneg.mp bad))
  apply excluded F hf
  rw [segment_eq_image']
  refine ⟨(l P-l M)/(l F-l M),⟨(div_pos a b).le,
    (div_le_one b).mpr (sub_le_sub (sub_nonneg.mp bad) le_rfl)⟩,?_⟩
  apply inj
  · rw [map_add,map_smul,map_sub,plane F hf,hm,hp,sub_self,smul_zero,add_zero]
  · rw [map_add,map_smul,map_sub,smul_eq_mul,div_mul_cancel₀ _ b.ne',add_sub_cancel]
  rw [map_add,map_smul,map_sub,sub_eq_zero.mp on,sub_eq_zero.mp axis,sub_self,smul_zero,add_zero]

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepLimitBehind -/
section

/-! The limit's longitudinal axis passes through the blended rear vertex.
For a transverse frame, the two rear endpoints supply opposite signs on
this axis and the segment exclusion places every axial intersection
strictly behind P. -/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set
noncomputable section

theorem Limit.behind {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {P M : Space} {C : Set Space} {H l x : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (s : Limit p b μ z) (hp : 0 < p) (hs : p < 1)
    (fixed : ∀ i, (z i).P = P) (off : H M ≠ d) (base : H P = d)
    (plane : ∀ F ∈ C, H F = d) (hw : s.W ∈ C) (hz : s.Z ∈ C)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < x (transverse s.W s.Z b))
    (exclude : ∀ Y ∈ segment ℝ s.W s.Z, ∀ F ∈ C, P ∉ segment ℝ Y F) :
    ((∃ A ∈ C, x (A-P) < 0) ∧ (∃ B ∈ C, 0 < x (B-P))) ∧
    ∀ F ∈ C, x (F-P) = 0 → l (F-P) < 0 := by
  let R := (1-p) • s.W + p • s.Z
  let U := longitudinal s.A s.W s.Z p
  have rel : R-P = (1-s.a) • U := by
    rw [s.fixed_position fixed]
    unfold U R longitudinal
    module
  have long : l (R-P) < 0 := by
    rw [rel,map_smul,smul_eq_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr s.order.1) hl
  have cross : x (R-P) = 0 := by
    rw [rel,map_smul,show x U = 0 from ax,smul_zero]
  have apart : x (s.Z-s.W) ≠ 0 := by
    intro e
    cases b <;> simp only [transverse,Bool.false_eq_true,↓reduceIte,map_neg,e,neg_zero,
      lt_self_iff_false] at hd
  have on : H R = d := by
    simp only [R,map_add,map_smul,smul_eq_mul,plane s.W hw,plane s.Z hz]
    ring
  have belong : R ∈ segment ℝ s.W s.Z := ⟨1-p,p,(sub_pos.mpr hs).le,hp.le,sub_add_cancel _ _,rfl⟩
  have sides := straddle_of_blend hw hz hp hs cross apart
  exact ⟨sides,behind_of_exclusion off plane base on long cross sides.1 (exclude R belong)⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepThresholdCoherent -/
section

/-!
# Limiting rear arc and actual ordered records on the same subsequence

The same extraction gives the original line estimates and all
admitted signs. The segment exclusion is uniform in the choice of
the rear blend. For transverse frames it puts every axial intersection
of the limiting rear arc strictly behind P.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ}

namespace Sweep

structure Coherent (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (P : Space)
    {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple} (r : Limit p rev μ z)
    (v : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ) : Prop where
  hp : 0 < p
  hs : p < 1
  fixed : ∀ i, (z i).P = P
  planeP : P ∈ A.P
  anchors : ∀ i, (z i).A ∈ A.I
  on : ∀ i, (z i).V ∈ A.P ∧ (z i).G ∈ A.P
  pos : Access K E 1 P
  danger : ∀ i, Access K E (-1) (z i).V ∨ Access K E 1 (z i).G
  cv : Tendsto v atTop (𝓝 u)
  ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1
  a : ∀ i, K.curve (v i 0) = (z (r.φ i)).A
  q : ∀ i, K.curve (v i 1) = (z (r.φ i)).V
  g : ∀ i, K.curve (v i 4) = (z (r.φ i)).G
  t : ∀ i, K.curve (v i 5) = P
  contacts : K.curve (u 0) = r.A ∧ K.curve (u 1) = r.A + r.v • longitudinal r.A r.W r.Z p ∧
    K.curve (u 4) = r.A + r.g • longitudinal r.A r.W r.Z p ∧ K.curve (u 5) = P
  rear : RearLimit K A.J u r.W r.Z P

theorem Coherent.behind {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    (c : Coherent A E rev P r v u) {l X : Space →ₗ[ℝ] ℝ}
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev)) :
    ((∃ B ∈ K.curve '' uIcc (u 2) (u 3), X (B-P) < 0) ∧
      (∃ B ∈ K.curve '' uIcc (u 2) (u 3), 0 < X (B-P))) ∧
    ∀ F ∈ K.curve '' uIcc (u 2) (u 3), X (F-P) = 0 → l (F-P) < 0 := by
  have eq {Y : Space} (h : Y ∈ A.P) : E.H Y = E.d := by
    rw [E.plane] at h
    exact h
  have off : E.H (P + E.n) ≠ E.d := by
    rw [map_add,eq c.planeP,E.normalized]
    exact ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
  exact r.behind c.hp c.hs c.fixed off (eq c.planeP)
    (fun _ h => eq (A.pin.right.on_plane (c.rear.inside h))) c.rear.rear c.rear.tip
    hl ax hd c.rear.clear

end Sweep

end
end Tame.Ray.Box.Mixed
end

/-! ## SliceCoordinates -/
section

/-!
# From the slice inequality to an actual crossing

Take the origin at P. In the plane, Y has coordinates (y,z), G has
coordinates (t,rt) and Q has coordinates (v,qv). The linear form cutForm
is constant on the line YG. Only the position of F along that line
and the position of Y within EP remain to be checked.
-/
namespace Tame.Triangle
open Set
noncomputable section

def cutForm (L X : Space →ₗ[ℝ] ℝ) (y z t r : ℝ) : Space →ₗ[ℝ] ℝ :=
  (t-y) • X - (r*t-z) • L

theorem cutForm_apply (L X : Space →ₗ[ℝ] ℝ) (y z t r : ℝ) (V : Space) :
    cutForm L X y z t r V = (t-y)*X V - (r*t-z)*L V := rfl

theorem slice_geometry {E Q F G P M Y : Space} {H L X : Space →ₗ[ℝ] ℝ} {d : ℝ}
    (off : H M ≠ d) (he : H E = d) (hq : H Q = d) (hf : H F = d)
    (hg : H G = d) (hp : H P = d) {u y v t q r z : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (edge : Y = u • E + (1-u) • P)
    (ly : L (Y-P) = y) (xy : X (Y-P) = z) (lv : L (Q-P) = v)
    (xv : X (Q-P) = q*v) (lg : L (G-P) = t) (xg : X (G-P) = r*t)
    (cut : cutForm L X y z t r (F-P) = t*(z-r*y))
    (lf : L (F-P) < y) (hy : y < v) (hv : 0 < v) (ht : v < t)
    (slice : (q-r)*v ∈ uIoo 0 ((z-r*y)*(t-v)/(t-y))) :
    Nonempty (Marker E Q F G P) ∧ Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  let D := cutForm L X y z t r
  have dy : D (Y-P) = t*(z-r*y) := by rw [cutForm_apply,xy,ly]; ring
  have dg : D (G-P) = t*(z-r*y) := by rw [cutForm_apply,xg,lg]; ring
  have neq : z-r*y ≠ 0 := by
    intro eq
    simp [eq] at slice
  have diff : D G ≠ D P :=
    sub_ne_zero.mp (by rw [← map_sub,dg]; exact mul_ne_zero (hv.trans ht).ne' neq)
  have on_line {Z} (hz : D (Z-P) = t*(z-r*y)) : D Z = D G := by
    simpa only [map_sub,sub_left_inj] using hz.trans dg.symm
  have cy := on_line dy
  have center := on_line cut
  have de : D E ≠ D G := by
    intro same
    have e := cy
    rw [edge,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,same] at e
    apply diff
    apply mul_left_cancel₀ (sub_pos.mpr hu.2).ne'
    linear_combination -e
  have hfg : L F ≠ L G := by
    intro eq
    have le := lf.trans (hy.trans ht)
    rw [← lg,map_sub,map_sub,eq] at le
    exact lt_irrefl _ le
  obtain ⟨span,inj⟩ := slice_frame off he hf hg center de hfg
  obtain ⟨b,hb,st⟩ := fraction lf (hy.trans ht)
  have on (B : Space →ₗ[ℝ] ℝ) (U V : Space) (s u h : ℝ)
      (su : s+u=1) (a : B U = h) (b : B V = h) : B (s • U + u • V) = h := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,a,b,← add_mul,su,one_mul]
  have hyH : H Y = d := edge.symm ▸ on H E P _ _ _ (add_sub_cancel ..) he hp
  have mix : Y = (1-b) • F + b • G := by
    apply inj
    · exact hyH.trans (on H F G _ _ _ (sub_add_cancel ..) hf hg).symm
    · apply (sub_left_inj (a := L P)).mp
      rw [← map_sub,← map_sub,ly,chord_coord,lg,add_comm]
      exact st.symm
    · exact cy.trans (on D F G _ _ _ (sub_add_cancel ..) center rfl).symm
  let R := X - r • L
  have sep (a b : Space) (l : L a = L b) (x : R a = R b) (h : H a = H b) : a = b := by
    simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,l,sub_left_inj] at x
    exact inj a b h l (by rw [cutForm_apply,cutForm_apply,l,x])
  have gy : R (G-P) = 0 := by simp [R,xg,lg]
  obtain ⟨i,j,k,hi,hj,hk,total,inside⟩ := in_slice (X := Y) (Y := G) (Z := P) (Q := Q)
    sep (by simp [hyH,hp]) (by simp [hg,hp]) (by simp) (by simp [hq,hp]) gy
    (by simp) (by rwa [ly,lv]) (by simpa [lv] using hv) (by rwa [lv,lg]) (by
      simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,xv,lv,ly,lg,xy,← sub_mul]
      exact slice)
  have cross : (1-(1-u)) • E + (1-u) • P = (1-b) • F + b • G := by
    rw [sub_sub_cancel,←edge,mix]
  have pierce : (1-(1:ℝ)) • E + (1:ℝ) • Q = i • ((1-b) • F + b • G) + j • G + k • P := by
    rw [sub_self,zero_smul,zero_add,one_smul,←mix,inside]
  obtain ⟨v,d,core,nv,nd,zv,zd,ev,ed⟩ := crossing_rows (sub_pos.mpr hu.2)
    (sub_lt_self _ hu.1) hb.1 hb.2 zero_lt_one hi hj hk total cross pierce
  exact ⟨⟨⟨v,d,core,nv,nd,by simpa using zv,zd,ev,ed⟩⟩,span⟩

end
end Tame.Triangle
end

/-! ## ArcSample -/
section

/-!
# A geometric test on the input curve

The five lifted parameters are e, a, f, b, p. The first and last are
fixed. The parameter f may be any point of a specified rear arc. The
test asks only for plane contacts, departure signs, and cyclic order.
-/
namespace Tame.Triangle
open Filter Topology Set Ray.Box.ScaleArray.Sweep
noncomputable section

def SignedFive (K : Knot) (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (p : Fin 5 → ℝ) : Prop :=
  (∀ a, H (K.curve (p a)) = d) ∧
  ∃ (m : ℝ) (b : Bool), Inserted b m p ∧ d < H (K.curve m) ∧ TestSigns b (H ∘ K.curve) d p

theorem SignedFive.trefoil {K : Knot} {H L X : Space →ₗ[ℝ] ℝ} {P : Space}
    {d e a f b p u y z : ℝ} (sg : SignedFive K H d ![e,a,f,b,p])
    (hp : K.curve p = P) (hu : u ∈ Ioo (0:ℝ) 1)
    (ly : u * L (K.curve e - P) = y) (xy : u * X (K.curve e - P) = z) :
    let v := L (K.curve a - P)
    let t := L (K.curve b - P)
    let q := slope L X P (K.curve a)
    let r := slope L X P (K.curve b)
    cutForm L X y z t r (K.curve f - P) = t*(z-r*y) ∧ L (K.curve f - P) < y →
    y < v → 0 < v → v < t → (q-r)*v ∈ uIoo 0 ((z-r*y)*(t-v)/(t-y)) →
    Minor.HasCertificate K := by
  intro v t q r cut hy hv ht slice
  have xv : X (K.curve a - P) = q*v := (div_mul_cancel₀ _ hv.ne').symm
  have xg : X (K.curve b - P) = r*t := (div_mul_cancel₀ _ (hv.trans ht).ne').symm
  subst P
  obtain ⟨plane,m,c,ord,above,signs⟩ := sg
  let Y := u • K.curve e + (1-u) • K.curve p
  have diff : Y - K.curve p = u • (K.curve e - K.curve p) := by dsimp [Y]; module
  have geo := slice_geometry (L := L) (X := X) (Y := Y) (P := K.curve p)
    (E := K.curve e) (Q := K.curve a) (G := K.curve b) (F := K.curve f)
    above.ne' (plane 0) (plane 1) (plane 2) (plane 3) (plane 4) hu rfl (by rw [diff,map_smul,smul_eq_mul]; exact ly)
    (by rw [diff,map_smul,smul_eq_mul]; exact xy) rfl xv rfl xg cut.1 cut.2 hy hv ht slice
  exact StrictAt.trefoil (K := K) (p := ![e,a,f,b,p]) (m := m) geo ord plane above signs

end
end Tame.Triangle
end

/-! ## MixedMarker -/
section

/-!
# The marker is supplied by the rear component

Access is defined in space, so this proof also permits a different lift
of the curve parameter and either orientation of the pentagon.
-/
namespace Tame.Ray.Box.MixedEnds
open Set Filter Topology Triangle Mixed
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {rev : Bool} {p : Fin 5 → ℝ}
  (mix : MixedEnds A E rev)
include mix

private theorem marker_between {x y : ℝ} (xy : x < y ∧ y < x+1 ∨ y < x ∧ x < y+1)
    (out : K.curve x ∉ A.J) (fin : K.curve y ∈ A.J) :
    ∃ m ∈ uIoo x y, E.d < E.H (K.curve m) := by
  rcases xy with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact (mix.final false x ((x+y)/2) y ⟨by linarith,by linarith,hi⟩ out fin).1
  exact (mix.final true x ((x+y)/2) y ⟨by linarith,by linarith,hi⟩ out fin).1

theorem outside_J {t : ℝ} (neg : Access K E (-1) (K.curve t)) : K.curve t ∉ A.J := by
  have low : ∃ᶠ s in 𝓝 t, E.H (K.curve s) < E.d := by
    simpa [access_curve,neg_sub,sub_pos] using neg
  intro on
  obtain ⟨_,lt,le⟩ := (low.and_eventually (mix.near_J _ on)).exists
  exact lt.not_ge le

theorem signed_five (ord : FiveOrder p) (fin : K.curve (p 2) ∈ A.J)
    (he : K.curve (p 0) ∈ A.P) (hq : K.curve (p 1) ∈ A.P)
    (hg : K.curve (p 3) ∈ A.P) (hp : K.curve (p 4) ∈ A.P)
    (pos : Access K E 1 (K.curve (p 4))) (out : K.curve (p 0) ∉ A.J ∨ K.curve (p 1) ∉ A.J)
    (signs : Access K E (-1) (K.curve (p 1)) ∨ Access K E 1 (K.curve (p 3))) :
    SignedFive K E.H E.d p := by
  have plane (i : Fin 5) : E.H (K.curve (p i)) = E.d := by
    have hf := A.pin.right.on_plane fin
    rw [E.plane] at he hq hf hg hp
    fin_cases i <;> assumption
  have high : ∃ᶠ s in 𝓝 (p 4), E.d < E.H (K.curve s) := by
    simpa [access_curve,sub_pos] using pos
  refine ⟨plane,?_⟩
  have tail := mix.marker_between (ord.pair (by decide : (1:Fin 5)<2)) (fin := fin)
  rcases signs with neg | other
  · obtain ⟨m,hm,h⟩ := tail (mix.outside_J neg)
    refine ⟨m,false,ord.marked hm,h,Or.inl ⟨?_,Or.inr (Or.inr (Or.inr high))⟩⟩
    simpa [access_curve,neg_sub,sub_pos] using neg
  have ready (b) : TestSigns b (E.H ∘ K.curve) E.d p := by
    refine Or.inr (Or.inl ⟨Or.inr ?_,Or.inr high⟩)
    simpa [access_curve,sub_pos] using other
  rcases out with o | o
  · obtain ⟨m,hm,h⟩ := mix.marker_between (ord.pair (by decide : (0:Fin 5)<2)) o fin
    have ne : m ≠ p 1 := by rintro rfl; exact h.ne' (plane 1)
    have loc : m ∈ uIoo (p 0) (p 1) ∨ m ∈ uIoo (p 1) (p 2) := by
      simp only [uIoo_eq_union,mem_union,mem_Ioo] at hm ⊢
      grind
    rcases loc with left|right
    · exact ⟨m,true,ord.before left,h,ready true⟩
    exact ⟨m,false,ord.marked right,h,ready false⟩
  obtain ⟨m,hm,h⟩ := tail o
  exact ⟨m,false,ord.marked hm,h,ready false⟩

end Tame.Ray.Box.MixedEnds
end

/-! ## ArcLate -/
section

/-!
# Contacts on moving intervals

A strict condition valid locally at each point of a limiting interval
holds eventually on the whole moving interval. This includes the case
where the limiting interval has just one point.
-/
namespace Tame.Arc
open Set Filter Topology

theorem eventually_on_uIcc {ι : Type*} {L : Filter ι} {r s : ι → ℝ} {r₀ s₀ : ℝ}
    (cr : Tendsto r L (𝓝 r₀)) (cs : Tendsto s L (𝓝 s₀))
    {P : ι → ℝ → Prop} (h : ∀ t ∈ uIcc r₀ s₀, ∀ᶠ p : ι × ℝ in L ×ˢ 𝓝 t, P p.1 p.2) :
    ∀ᶠ i in L, ∀ t ∈ uIcc (r i) (s i), P i t := by
  have near : {p : ι × ℝ | P p.1 p.2} ∈ L ×ˢ 𝓝ˢ (uIcc r₀ s₀) :=
    isCompact_uIcc.mem_prod_nhdsSet_of_forall h
  obtain ⟨I,hI,U,hU,sub⟩ := mem_prod_iff.mp near
  have hR := tendsto_smallSets_iff.mp (cr.uIcc tendsto_const_nhds) U
    (nhds_le_nhdsSet left_mem_uIcc hU)
  have hS := tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc cs) U
    (nhds_le_nhdsSet right_mem_uIcc hU)
  filter_upwards [hI,hR,hS] with i hi hr hs t ht
  apply sub (show (i,t) ∈ I ×ˢ U from ⟨hi,?_⟩)
  exact (union_subset hr (union_subset (subset_of_mem_nhdsSet hU) hs))
    ((uIcc_subset_uIcc_union_uIcc (b := r₀)).trans
      (union_subset_union_right _ uIcc_subset_uIcc_union_uIcc) ht)

/-- Strict station bounds at all limiting contacts suffice for every
contact at every late index. There is no bound on the number of contacts. -/
theorem late_contacts {r s m : ℕ → ℝ} {r₀ s₀ m₀ : ℝ}
    {x f : ℕ → ℝ → ℝ} {x₀ f₀ : ℝ → ℝ}
    (cr : Tendsto r atTop (𝓝 r₀)) (cs : Tendsto s atTop (𝓝 s₀))
    (cm : Tendsto m atTop (𝓝 m₀))
    (cx : ∀ t : ℝ, Tendsto (fun p : ℕ × ℝ => x p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (x₀ t)))
    (cf : ∀ t : ℝ, Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (f₀ t)))
    (ok : ∀ z ∈ uIcc r₀ s₀, x₀ z = 0 → 0 < f₀ z ∧ f₀ z < m₀) :
    ∀ᶠ i in atTop, ∀ z ∈ uIcc (r i) (s i), x i z = 0 → 0 < f i z ∧ f i z < m i := by
  apply eventually_on_uIcc cr cs
  intro z hz
  by_cases zero : x₀ z = 0
  · obtain ⟨lo,hi⟩ := ok z hz zero
    exact (((cf z).eventually_const_lt lo).and
      ((cf z).eventually_lt (cm.comp tendsto_fst) hi)).mono fun _ h _ => h
  exact ((cx z).eventually_ne zero).mono fun _ h e => (h e).elim

end Tame.Arc
end

/-! ## CutLimit -/
section

/-!
# The crossing persists for nearby lines

The limiting line can meet the arc on a complicated closed set. Compactness
keeps every sufficiently late contact strictly before the moving station.
The strict endpoint inequalities provide at least one such contact.
-/
namespace Tame.Triangle
open Set Filter Topology
variable {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
  {w g Y Z T : ℝ} {ι : Type*} {F : Filter ι} {y z t r : ι → ℝ}

theorem cut_limit (cH : Continuous H) (cy : Tendsto y F (𝓝 Y))
    (cz : Tendsto z F (𝓝 Z)) (ct : Tendsto t F (𝓝 T))
    (cr : Tendsto r F (𝓝 0))
    (straddle : T*(Z-0*Y) ∈ uIoo (cutForm L X Y Z T 0 (H w-P)) (cutForm L X Y Z T 0 (H g-P)))
    (below : ∀ f ∈ uIcc w g, cutForm L X Y Z T 0 (H f-P) = T*(Z-0*Y) → L (H f-P) < Y) :
    ∀ᶠ n in F, ∃ f ∈ uIcc w g,
      cutForm L X (y n) (z n) (t n) (r n) (H f-P) = t n*(z n-r n*y n) ∧ L (H f-P) < y n := by
  have level := ct.mul (cz.sub (cr.mul cy))
  have cut (f : ℝ) : Tendsto
      (fun n => cutForm L X (y n) (z n) (t n) (r n) (H f-P)) F
      (𝓝 (cutForm L X Y Z T 0 (H f-P))) :=
    ((ct.sub cy).mul_const _).sub (((cr.mul ct).sub cz).mul_const _)
  have inside : ∀ᶠ n in F, t n*(z n-r n*y n) ∈
      uIoo (cutForm L X (y n) (z n) (t n) (r n) (H w-P))
        (cutForm L X (y n) (z n) (t n) (r n) (H g-P)) := by
    rw [uIoo_eq_union] at straddle
    rcases straddle with ⟨l,h⟩|⟨l,h⟩
    · exact (((cut w).eventually_lt level l).and (level.eventually_lt (cut g) h)).mono
        fun _ p => mem_uIoo_of_lt p.1 p.2
    exact (((cut g).eventually_lt level l).and (level.eventually_lt (cut w) h)).mono
      fun _ p => mem_uIoo_of_gt p.1 p.2
  have bound : ∀ᶠ n in F, ∀ f ∈ uIcc w g, cutForm L X (y n) (z n) (t n) (r n) (H f-P) =
      t n*(z n-r n*y n) → L (H f-P) < y n := by
    apply Arc.eventually_on_uIcc tendsto_const_nhds tendsto_const_nhds
    intro f hf
    have ch : Tendsto (fun p : ι × ℝ => H p.2 - P) (F ×ˢ 𝓝 f) (𝓝 (H f-P)) :=
      ((cH.tendsto f).comp tendsto_snd).sub_const _
    have cl := (L.continuous_of_finiteDimensional.tendsto _).comp ch
    by_cases eq : cutForm L X Y Z T 0 (H f-P) = T*(Z-0*Y)
    · exact (cl.eventually_lt (cy.comp tendsto_fst) (below f hf eq)).mono fun _ h _ => h
    have cx := (X.continuous_of_finiteDimensional.tendsto _).comp ch
    have both := ((((ct.sub cy).comp tendsto_fst).mul cx).sub
      ((((cr.mul ct).sub cz).comp tendsto_fst).mul cl)).sub (level.comp tendsto_fst)
    exact (both.eventually_ne (sub_ne_zero.mpr eq)).mono fun _ h he => (h (sub_eq_zero.mpr he)).elim
  filter_upwards [inside,bound] with n cross good
  let D := cutForm L X (y n) (z n) (t n) (r n)
  have c : Continuous (fun f => D (H f-P)) :=
    D.continuous_of_finiteDimensional.comp (cH.sub continuous_const)
  obtain ⟨f,hf,e⟩ := intermediate_value_uIcc (a := w) (b := g) c.continuousOn (uIoo_subset_uIcc_self cross)
  exact ⟨f,hf,e,good f hf e⟩

end Tame.Triangle
end

/-! ## AxisContact -/
section

/-!
# Crossings near the limiting axis

The same strict conditions cover a point approaching the axis and a small
fixed displacement from it. The allowed size of that fixed displacement
is chosen before the sequences of stations and slopes.
-/
namespace Tame.Triangle
open Set Filter Topology

def AxisContact (H : ℝ → Space) (L X : Space →ₗ[ℝ] ℝ) (P : Space) (w g Y : ℝ) : Prop :=
  (0:ℝ) ∈ uIoo (X (H w-P)) (X (H g-P)) ∧
    ∀ f ∈ uIcc w g, X (H f-P) = 0 → L (H f-P) < Y

namespace AxisContact
variable {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
  {w g Y T : ℝ} {ι : Type*} {F : Filter ι} {t r : ι → ℝ}

private theorem at_axis (h : AxisContact H L X P w g Y) (lt : Y < T) :
    T*(0-0*Y) ∈ uIoo (cutForm L X Y 0 T 0 (H w-P)) (cutForm L X Y 0 T 0 (H g-P)) ∧
    ∀ f ∈ uIcc w g, cutForm L X Y 0 T 0 (H f-P) = T*(0-0*Y) → L (H f-P) < Y := by
  have ht := sub_pos.mpr lt
  simp only [cutForm_apply,zero_mul,sub_zero,mul_zero]
  constructor
  · have b := h.1
    rw [uIoo_eq_union] at b
    rcases b with ⟨l,u⟩ | ⟨l,u⟩
    · exact mem_uIoo_of_lt (mul_neg_of_pos_of_neg ht l) (mul_pos ht u)
    exact mem_uIoo_of_gt (mul_neg_of_pos_of_neg ht l) (mul_pos ht u)
  exact fun f hf e => h.2 f hf ((mul_eq_zero.mp e).resolve_left ht.ne')

/-- Choose the station first. Every sufficiently late record then crosses. -/
theorem cuts (h : AxisContact H L X P w g Y) (cH : Continuous H)
    {u : ℝ} {y z : ℝ → ℝ} (cy : Tendsto y (𝓝 u) (𝓝 Y)) (cz : Tendsto z (𝓝 u) (𝓝 0))
    (ct : Tendsto t F (𝓝 T)) (cr : Tendsto r F (𝓝 0)) (lt : Y < T) :
    ∀ᶠ a in 𝓝 u, ∀ᶠ n in F, ∃ f ∈ uIcc w g,
      cutForm L X (y a) (z a) (t n) (r n) (H f-P) = t n*(z a-r n*y a) ∧ L (H f-P) < y a :=
  (cut_limit (F := 𝓝 u ×ˢ F) cH (cy.comp tendsto_fst) (cz.comp tendsto_fst)
    (ct.comp tendsto_snd) (cr.comp tendsto_snd) (h.at_axis lt).1 (h.at_axis lt).2).curry

theorem deviation (h : AxisContact H L X P w g 0) (cH : Continuous H)
    (ht : 0 < T) (ℓ x : ℝ) (ct : Tendsto t F (𝓝 T)) (cr : Tendsto r F (𝓝 0)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo (0:ℝ) 1 ∧ ∀ᶠ n in F, ∃ f ∈ uIcc w g,
        cutForm L X (u*ℓ) (u*x) (t n) (r n) (H f-P) =
          t n*(u*x-r n*(u*ℓ)) ∧ L (H f-P) < u*ℓ := by
  have mul (a : ℝ) : Tendsto (fun u : ℝ => u*a) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const a
  exact Eventually.and (Ioo_mem_nhdsGT one_pos)
    ((h.cuts cH (mul ℓ) (mul x) ct cr ht).filter_mono nhdsWithin_le_nhds)

end AxisContact
end Tame.Triangle
end

/-! ## RatioSlice -/
section

/-!
# A crossing obtained from a uniform lower bound on slope ratios

With the transverse coordinate of Y equal to zero the bounds for the
open slice have an equivalent formulation in terms of q/r. The lower
threshold vanishes as the stations of Q and Y approach the same point.
-/
namespace Tame.Triangle
open Filter Topology Set

theorem ratio_slice {y v t q r : ℝ} (hy : 0 < y) (hyv : y < v) (hvt : v < t)
    (hr : 0 < r) (lo : t * (v-y) / (v * (t-y)) < q/r) (hi : q/r < 1) :
    (q-r) * v ∈ uIoo 0 ((0 - r*y) * (t-v) / (t-y)) := by
  have hv := hy.trans hyv
  have hty := sub_pos.mpr (hyv.trans hvt)
  have cross := (div_lt_div_iff₀ (mul_pos hv hty) hr).mp lo
  have diff : q < r := by simpa only [one_mul] using (div_lt_iff₀ hr).mp hi
  have edge : (0 - r*y) * (t-v) / (t-y) < (q-r) * v := by
    apply (div_lt_iff₀ hty).mpr
    linarith only [cross]
  exact mem_uIoo_of_gt edge (mul_neg_of_neg_of_pos (sub_neg.mpr diff) hv)

/-- Pick any fixed station sufficiently close to V from below. -/
theorem ratio_slice_eventually {V T d : ℝ} {v t q r : ℕ → ℝ}
    (hV : 0 < V) (hVT : V < T) (hd : 0 < d)
    (cv : Tendsto v atTop (𝓝 V)) (ct : Tendsto t atTop (𝓝 T))
    (rat : ∀ n, 0 < r n ∧ q n / r n ∈ Ioo d 1) :
    ∀ᶠ y in 𝓝[<] V, y ∈ Ioo (0:ℝ) V ∧
      ∀ᶠ n in atTop, y < v n ∧ v n < t n ∧
        (q n - r n) * v n ∈ uIoo 0 ((0 - r n * y) * (t n - v n) / (t n - y)) := by
  have snd : Tendsto Prod.snd (𝓝 V ×ˢ (atTop : Filter ℕ)) atTop := tendsto_snd
  have a := cv.comp snd
  have b := ct.comp snd
  have y : Tendsto Prod.fst (𝓝 V ×ˢ (atTop : Filter ℕ)) (𝓝 V) := tendsto_fst
  have limit := (b.mul (a.sub y)).div (a.mul (b.sub y)) (mul_pos hV (sub_pos.mpr hVT)).ne'
  simp only [sub_self,mul_zero,zero_div] at limit
  have small := (limit.eventually_lt_const hd).curry
  filter_upwards [Ioo_mem_nhdsLT hV,small.filter_mono nhdsWithin_le_nhds] with y hy below
  refine ⟨hy,?_⟩
  filter_upwards [cv.eventually_const_lt hy.2,cv.eventually_lt ct hVT,below] with n hyv hvt cut
  exact ⟨hyv,hvt,ratio_slice hy.1 hyv hvt (rat n).1 (cut.trans (rat n).2.1) (rat n).2.2⟩

end Tame.Triangle
end

/-! ## DeviationSlice -/
section

/-!
# A fixed point away from the limiting line

If the slope difference has the same sign as the transverse coordinate
of E, any sufficiently small fixed fraction of EP gives a strict slice
for all sufficiently late indices. The proof treats either orientation
of the transverse coordinate.
-/
namespace Tame.Triangle
open Filter Topology Set

private theorem between_by_sign {a b x : ℝ} (ha : 0 < a * x) (hb : 0 < (b-a) * x) :
    a ∈ uIoo 0 b := by
  rcases mul_pos_iff.mp ha with ⟨pa,px⟩ | ⟨na,nx⟩
  · exact mem_uIoo_of_lt pa (sub_pos.mp (pos_of_mul_pos_left hb px.le))
  · exact mem_uIoo_of_gt (sub_neg.mp (neg_of_mul_pos_left hb nx.le)) na

theorem fixed_deviation_slice {ℓ x V T u : ℝ} {ι : Type*} {F : Filter ι} {v t q r : ι → ℝ}
    (hV : 0 < V) (hVT : V < T) (hx : x ≠ 0)
    (cv : Tendsto v F (𝓝 V)) (ct : Tendsto t F (𝓝 T))
    (cq : Tendsto q F (𝓝 0)) (cr : Tendsto r F (𝓝 0))
    (hu : 0 < u) (hy : u * ℓ < V) :
    ∀ᶠ n in F, 0 < (q n - r n)*x → u * ℓ < v n ∧ 0 < v n ∧ v n < t n ∧
      (q n - r n) * v n ∈ uIoo 0
        ((u*x - r n * (u*ℓ)) * (t n - v n) / (t n - u*ℓ)) := by
  have hden := sub_pos.mpr (hy.trans hVT)
  have right : Tendsto
      (fun n => (u*x - r n * (u*ℓ)) * (t n - v n) / (t n - u*ℓ))
      F (𝓝 (u*x * (T-V) / (T-u*ℓ))) := by
    simpa only [zero_mul,sub_zero] using!
      (((tendsto_const_nhds (x := u*x)).sub (cr.mul_const (u*ℓ))).mul (ct.sub cv)).div
        (ct.sub (tendsto_const_nhds (x := u*ℓ))) hden.ne'
  have left : Tendsto (fun n => (q n - r n) * v n) F (𝓝 0) := by
    simpa only [sub_zero,zero_mul] using (cq.sub cr).mul cv
  have away : 0 < (u*x * (T-V) / (T-u*ℓ) - 0) * x := by
    rw [sub_zero,div_mul_eq_mul_div,mul_right_comm (u*x),mul_assoc u]
    exact div_pos (mul_pos (mul_pos hu (mul_self_pos.mpr hx)) (sub_pos.mpr hVT)) hden
  filter_upwards [cv.eventually_const_lt hy,cv.eventually_const_lt hV,cv.eventually_lt ct hVT,
    ((right.sub left).mul_const x).eventually_const_lt away] with n hyv hv hvt hb hs
  refine ⟨hyv,hv,hvt,between_by_sign ?_ hb⟩
  rw [mul_right_comm]
  exact mul_pos hs hv

end Tame.Triangle
end

/-! ## ArcLimit -/
section

/-!
# A transverse deviation determines a usable rear point

Both moving contacts may approach their limiting stations from either side.
The sign and order tests use the parameter supplied by the crossing.
-/
namespace Tame.Triangle
open Set Filter Topology Ray.Box.ScaleArray.Sweep

theorem station_limits {K : Knot} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
    {ι : Type*} {F : Filter ι} {v : ι → ℝ} {V : ℝ} (cv : Tendsto v F (𝓝 V))
    (zero : X (K.curve V-P) = 0) (pos : 0 < L (K.curve V-P)) :
    Tendsto (fun i => L (K.curve (v i)-P)) F (𝓝 (L (K.curve V-P))) ∧
    Tendsto (fun i => slope L X P (K.curve (v i))) F (𝓝 0) := by
  have diff := ((K.continuous.tendsto V).comp cv).sub_const P
  have long := (L.continuous_of_finiteDimensional.tendsto _).comp diff
  refine ⟨long,?_⟩
  simpa only [Function.comp_apply,zero,zero_div] using!
    ((X.continuous_of_finiteDimensional.tendsto _).comp diff).div long pos.ne'

theorem AxisContact.deviation_point {K : Knot} {H L X : Space →ₗ[ℝ] ℝ}
    {P : Space} {d w g e Q G : ℝ} {ι : Type*} {F : Filter ι} {a b p : ι → ℝ}
    (axis : AxisContact K.curve L X P w g 0)
    (hp : ∀ i, K.curve (p i) = P)
    (aq : X (K.curve Q-P) = 0) (ag : X (K.curve G-P) = 0)
    (hv : 0 < L (K.curve Q-P)) (ht : L (K.curve Q-P) < L (K.curve G-P))
    (ca : Tendsto a F (𝓝 Q)) (cb : Tendsto b F (𝓝 G)) :
    ∀ᶠ i in F, 0 < (slope L X P (K.curve (a i)) - slope L X P (K.curve (b i))) * X (K.curve e-P) →
      ∃ f ∈ uIcc w g,
        SignedFive K H d ![e,a i,f,b i,p i] → Minor.HasCertificate K := by
  obtain ⟨cv,cq⟩ := station_limits ca aq hv
  obtain ⟨ct,cr⟩ := station_limits cb ag (hv.trans ht)
  by_cases hx : X (K.curve e-P) = 0
  · simp [hx]
  have tiny : ∀ᶠ u in 𝓝[>] (0:ℝ), u * L (K.curve e-P) < L (K.curve Q-P) :=
    ((continuous_id.mul continuous_const).tendsto (0:ℝ)).eventually_lt_const
      (by simpa using hv) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨u,lo,hu,cuts⟩ := (tiny.and
    (axis.deviation K.continuous (hv.trans ht) (L (K.curve e-P)) (X (K.curve e-P)) ct cr)).exists
  filter_upwards [fixed_deviation_slice hv ht hx cv ct cq cr hu.1 lo,cuts] with i ready hit side
  obtain ⟨hy,hv',ht',hs⟩ := ready side
  obtain ⟨f,hf,cut⟩ := hit
  refine ⟨f,hf,fun sg => ?_⟩
  exact sg.trefoil (L := L) (X := X) (hp i) hu rfl rfl cut hy hv' ht' hs

end Tame.Triangle
end

/-! ## SweepLimitOrder -/
section

/-! # One open ordering of the limiting contacts

The reference point and the two moving hits lie at distinct stations on
the limiting line. Thus the cyclic gaps needed to insert a rear point
persist when either or both of the first two times are changed. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.axis_contact (c : Coherent A E rev P r v u)
    {l X : Space →ₗ[ℝ] ℝ}
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev)) :
    ∃ w g : ℝ, uIcc w g ⊆ uIcc (u 2) (u 3) ∧ AxisContact K.curve l X P w g 0 := by
  obtain ⟨⟨⟨_,⟨w,hw,rfl⟩,neg⟩,_,⟨g,hg,rfl⟩,pos⟩,behind⟩ := c.behind hl ax hd
  have sub : uIcc w g ⊆ uIcc (u 2) (u 3) := uIcc_subset_uIcc hw hg
  exact ⟨w,g,sub,mem_uIoo_of_lt neg pos,fun f hf =>
    behind _ ⟨f,sub hf,rfl⟩⟩

theorem Coherent.gaps (c : Coherent A E rev P r v u) :
    (if rev then u 0 < u 1 else u 1 < u 0) ∧
    (if rev then u 1 < u 2 else u 2 < u 1) ∧
    (if rev then u 2 ≤ u 3 else u 3 ≤ u 2) ∧
    (if rev then u 3 < u 4 ∧ u 4 < u 5 else u 5 < u 4 ∧ u 4 < u 3) ∧
    (if rev then u 5 < u 0 + 1 else u 0 < u 5 + 1) := by
  obtain ⟨a,q,g,t⟩ := c.contacts
  have left : u 0 ≠ u 1 := by
    intro h
    rw [h,q] at a
    exact smul_ne_zero (zero_lt_one.trans (r.order.1.trans r.order.2.1)).ne' r.nonzero
      (add_eq_left.mp a)
  have right : u 4 ≠ u 5 := by
    intro h
    rw [h,t,r.fixed_position c.fixed] at g
    exact (r.order.2.1.trans r.order.2.2).ne
      (smul_left_injective ℝ r.nonzero (add_left_cancel g))
  have edge : K.curve (u 0) ≠ K.curve (u 5) := by
    rw [a,t,r.fixed_position c.fixed]
    exact fun e => smul_ne_zero (zero_lt_one.trans r.order.1).ne' r.nonzero
      (add_eq_left.mp e.symm)
  have ord := order_limit (rev := rev) c.cv c.ord
  cases rev
  · have d : Antitone u := ord.1
    exact ⟨(d (by decide)).lt_of_ne left.symm,(d (by decide)).lt_of_ne c.rear.left.symm,
      d (by decide),⟨(d (by decide)).lt_of_ne right.symm,(d (by decide)).lt_of_ne c.rear.right.symm⟩,
      ord.2.lt_of_ne (fun e => edge ((congrArg K.curve e).trans (K.periodic _)))⟩
  have d : Monotone u := ord.1
  exact ⟨(d (by decide)).lt_of_ne left,(d (by decide)).lt_of_ne c.rear.left,
    d (by decide),⟨(d (by decide)).lt_of_ne c.rear.right,(d (by decide)).lt_of_ne right⟩,
    ord.2.lt_of_ne (fun e => edge ((K.periodic _).symm.trans (congrArg K.curve e.symm)))⟩

theorem Coherent.fixed_end (c : Coherent A E rev P r v u) : ∀ᶠ n in atTop, v n 5 = u 5 := by
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp c.cv 5) _ zero_lt_one] with n h
  have eq := (c.t n).trans c.contacts.2.2.2.symm
  rw [Real.dist_eq,abs_sub_lt_iff] at h
  exact knot_eq_of_close K eq (sub_lt_iff_lt_add'.mp h.1) (sub_lt_iff_lt_add'.mp h.2)

theorem Coherent.insert_rear (c : Coherent A E rev P r v u) {a q b : ℝ}
    (wrap : if rev then u 5 < a+1 else a < u 5+1) (start : if rev then a < q else q < a)
    (next : if rev then q < u 2 else u 2 < q)
    (last : if rev then u 3 < b ∧ b < u 5 else u 5 < b ∧ b < u 3)
    (f : ℝ) (hf : f ∈ uIcc (u 2) (u 3)) : FiveOrder ![a,q,f,b,u 5] := by
  have gaps := c.gaps
  cases rev
  · rw [uIcc_of_ge gaps.2.2.1] at hf
    exact FiveOrder.backward start (hf.2.trans_lt next)
      (last.2.trans_le hf.1) last.1 wrap
  rw [uIcc_of_le gaps.2.2.1] at hf
  exact FiveOrder.forward start (next.trans_le hf.1)
    (hf.2.trans_lt last.1) last.2 wrap

theorem Coherent.positions (c : Coherent A E rev P r v u) :
    ∀ᶠ i in atTop, (if rev then u 5 < v i 1 + 1 else v i 1 < u 5 + 1) ∧
      (if rev then v i 1 < u 2 else u 2 < v i 1) ∧
      (if rev then u 3 < v i 4 ∧ v i 4 < u 5 else u 5 < v i 4 ∧ v i 4 < u 3) ∧
      v i 5 = u 5 := by
  have a := tendsto_pi_nhds.mp c.cv 1
  have b := tendsto_pi_nhds.mp c.cv 4
  have h := c.gaps
  cases rev
  · exact (a.eventually_lt_const (h.1.trans h.2.2.2.2)).and
      ((a.eventually_const_lt h.2.1).and
        (((b.eventually_const_lt h.2.2.2.1.1).and (b.eventually_lt_const h.2.2.2.1.2)).and c.fixed_end))
  exact ((a.add_const 1).eventually_const_lt (h.2.2.2.2.trans (add_lt_add_left h.1 1))).and
    ((a.eventually_lt_const h.2.1).and
      (((b.eventually_const_lt h.2.2.2.1.1).and (b.eventually_lt_const h.2.2.2.1.2)).and c.fixed_end))

theorem Coherent.wrap (c : Coherent A E rev P r v u) :
    if rev then u 5 < u 1 + 1 else u 1 < u 5 + 1 := by
  have h := c.gaps
  cases rev
  · exact h.1.trans h.2.2.2.2
  exact h.2.2.2.2.trans (add_lt_add_left h.1 1)

/-- Separate the first two limiting times by one cut. Every point between the
second time and its approximation stays on the same side of that cut. -/
theorem Coherent.rear_order (c : Coherent A E rev P r v u) :
    ∃ B ∈ 𝓝 (u 0), ∀ᶠ i in atTop, ∀ a ∈ B, ∀ q ∈ uIcc (u 1) (v i 1),
      ∀ f ∈ uIcc (u 2) (u 3), FiveOrder ![a,q,f,v i 4,v i 5] := by
  have cv (j) := tendsto_pi_nhds.mp c.cv j
  have gaps := c.gaps
  cases rev
  · obtain ⟨s,l,r⟩ := exists_between gaps.1
    have q := Ioo_mem_nhds gaps.2.1 l
    refine ⟨_,Ioo_mem_nhds r gaps.2.2.2.2,?_⟩
    filter_upwards [c.positions,(cv 1).eventually (eventually_mem_set.mpr q)] with i p hi a ha b hb
    have z := ordConnected_Ioo.uIcc_subset (mem_of_mem_nhds q) hi hb
    rw [p.2.2.2]
    exact c.insert_rear ha.2 (z.2.trans ha.1) z.1 p.2.2.1
  obtain ⟨s,l,r⟩ := exists_between gaps.1
  have q := Ioo_mem_nhds r gaps.2.1
  refine ⟨_,Ioo_mem_nhds (sub_lt_iff_lt_add.mpr gaps.2.2.2.2) l,?_⟩
  filter_upwards [c.positions,(cv 1).eventually (eventually_mem_set.mpr q)] with i p hi a ha b hb
  have z := ordConnected_Ioo.uIcc_subset (mem_of_mem_nhds q) hi hb
  rw [p.2.2.2]
  exact c.insert_rear (sub_lt_iff_lt_add.mp ha.1) (ha.2.trans z.1) z.2 p.2.2.1

theorem Coherent.stations (c : Coherent A E rev P r v u) {l X : Space →ₗ[ℝ] ℝ}
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0) :
    X (K.curve (u 1)-P) = 0 ∧ X (K.curve (u 4)-P) = 0 ∧
      0 < l (K.curve (u 1)-P) ∧ l (K.curve (u 1)-P) < l (K.curve (u 4)-P) := by
  let U := longitudinal r.A r.W r.Z p
  have rel (j : ℝ) : r.A + j • U - P = (j-r.a) • U := by
    rw [r.fixed_position c.fixed]
    exact (add_sub_add_left_eq_sub _ _ _).trans (sub_smul _ _ _).symm
  obtain ⟨_,vq,vg,_⟩ := c.contacts
  rw [vq,vg,rel,rel,map_smul,map_smul,map_smul,map_smul,ax,smul_zero,smul_zero]
  exact ⟨rfl,rfl,mul_pos (sub_pos.mpr r.order.2.1) hl,
    mul_lt_mul_of_pos_right (sub_lt_sub_right r.order.2.2 _) hl⟩

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepFlatAnchor -/
section

/-!
# The first section is locally straight

At a noncollinear limit the moving pairs rule out one transverse side.
Freezing the intermediate point at its limit then rules out the other.
Closedness of negative access handles both possible types of the pair,
without fixing its type in advance.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ} {C : Set Space} {P : Space}
    {l x : Space →ₗ[ℝ] ℝ}

variable {s : Limit p rev μ z}

/-- The moving and frozen middle marks use the same transverse comparison. -/
private theorem Coherent.block (c : Coherent A E rev P s v u)
    (mix : MixedEnds A E rev) (no : ¬ Minor.HasCertificate K)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < x (transverse s.W s.Z rev))
    {e : ℝ} (he : K.curve e ∈ A.P) {q : ℕ → ℝ} (hq : ∀ i, K.curve (q i) ∈ A.P)
    (cv : Tendsto q atTop (𝓝 (u 1)))
    (sg : ∀ᶠ i in atTop, 0 < x (K.curve e-P) *
      (slope l x P (K.curve (q i)) - slope l x P (K.curve (v i 4)))) :
    ∀ᶠ i in atTop, K.curve e ∉ A.J ∨ K.curve (q i) ∉ A.J →
      Access K E (-1) (K.curve (q i)) ∨ Access K E 1 (K.curve (v i 4)) →
      ∃ f ∈ uIcc (u 2) (u 3), ¬ FiveOrder ![e,q i,f,v i 4,v i 5] := by
  obtain ⟨w,g,sub,axis⟩ := c.axis_contact hl ax hd
  obtain ⟨aq,ag,hv,ht⟩ := c.stations hl ax
  have cross := axis.deviation_point (H := E.H) (d := E.d) (e := e)
    (p := fun i => v i 5) c.t aq ag hv ht cv (tendsto_pi_nhds.mp c.cv 4)
  filter_upwards [cross,sg] with i hit side out signs
  rw [mul_comm] at side
  obtain ⟨f,hf,blocked⟩ := hit side
  refine ⟨f,sub hf,fun ord => ?_⟩
  have fj : K.curve f ∈ A.J := c.rear.inside (mem_image_of_mem _ (sub hf))
  have hg : K.curve (v i 4) ∈ A.P := by rw [c.g]; exact (c.on _).2
  exact no (blocked (mix.signed_five ord fj he (hq i) hg
    ((c.t i).symm ▸ c.planeP) ((c.t i).symm ▸ c.pos) out signs))

theorem Coherent.above (c : Coherent A E rev P s v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < x (transverse s.W s.Z rev))
    {e : ℝ} (he : K.curve e ∈ A.P) (up : 0 < x (K.curve e-P)) :
    ∀ᶠ i in atTop, K.curve e ∉ A.J ∨ K.curve (v i 1) ∉ A.J →
      ∃ f ∈ uIcc (u 2) (u 3), ¬ FiveOrder ![e,v i 1,f,v i 4,v i 5] := by
  have hq (i) : K.curve (v i 1) ∈ A.P := by rw [c.q]; exact (c.on _).1
  have same := s.tracks.same_side l x hl s.order.1.le s.order.2.1 s.order.2.2 ax hd
  refine (c.block mix no hl ax hd he hq (tendsto_pi_nhds.mp c.cv 1) ?_).mono ?_
  · filter_upwards [same] with i hi
    rw [c.fixed] at hi
    rw [c.q,c.g]
    exact mul_pos up (sub_pos.mpr hi.2.2.2.2)
  exact fun i miss out => miss out (by rw [c.q,c.g]; exact c.danger _)

theorem Coherent.flat_anchor (c : Coherent A E rev P s v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    (hl : 0 < l (longitudinal s.A s.W s.Z p))
    (ax : x (longitudinal s.A s.W s.Z p) = 0)
    (hd : 0 < x (transverse s.W s.Z rev)) :
    (∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I → x (K.curve e-P) = 0) ∧
    ∀ᶠ i in atTop, 0 < x (K.curve (v i 1)-P) := by
  obtain ⟨B,near,ordered⟩ := c.rear_order
  have upper : ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I → x (K.curve e-P) ≤ 0 := by
    filter_upwards [near] with e he hi
    by_contra! up
    obtain ⟨i,miss,lift⟩ :=
      ((c.above mix no hl ax hd (A.pin.left.on_plane hi) up).and ordered).exists
    obtain ⟨f,hf,bad⟩ := miss (.inl (A.pin.left.outside A.pin.right mix.distinct hi))
    exact bad (lift e he _ right_mem_uIcc f hf)
  have same := s.tracks.same_side l x hl s.order.1.le s.order.2.1 s.order.2.2 ax hd
  have pos : ∀ᶠ i in atTop, 0 < slope l x P (K.curve (v i 4)) ∧ 0 < x (K.curve (v i 1)-P) := by
    filter_upwards [(tendsto_pi_nhds.mp c.cv 0).eventually upper,
      same] with i hi hs
    rw [c.fixed] at hs
    have side := hi (by rw [c.a]; exact c.anchors _)
    rw [c.a] at side
    have hg := pos_of_mul_neg_left ((sub_pos.mp hs.2.2.2.1).trans_le side) hs.1.le
    rw [c.g,c.q]
    exact ⟨hg,(div_pos_iff_of_pos_right hs.2.1).mp (hg.trans hs.2.2.2.2)⟩
  refine ⟨?_,pos.mono fun _ h => h.2⟩
  have cq := (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1)
  have qOn : K.curve (u 1) ∈ A.P :=
    (listed_closed A.pin.listed).mem_of_tendsto cq (Eventually.of_forall fun i => by
      change K.curve (v i 1) ∈ A.P
      rw [c.q]; exact (c.on _).1)
  have signs : ∀ᶠ i in atTop,
      Access K E (-1) (K.curve (u 1)) ∨ Access K E 1 (K.curve (v i 4)) := by
    by_cases red : Access K E (-1) (K.curve (u 1))
    · exact Eventually.of_forall fun _ => Or.inl red
    filter_upwards [cq.eventually ((access_compact K E (-1)).isClosed.isOpen_compl.eventually_mem red)]
      with i hi
    change ¬ Access K E (-1) (K.curve (v i 1)) at hi
    rw [c.q] at hi
    rw [c.g]
    exact Or.inr ((c.danger _).resolve_left hi)
  filter_upwards [near,upper] with e he hi first
  apply le_antisymm (hi first)
  by_contra! neg
  have sg : ∀ᶠ i in atTop, 0 < x (K.curve e-P) *
      (slope l x P (K.curve (u 1)) - slope l x P (K.curve (v i 4))) := by
    filter_upwards [pos] with i h
    rw [ScaleArray.Sweep.slope,(c.stations hl ax).1,zero_div,zero_sub]
    exact mul_pos_of_neg_of_neg neg (neg_lt_zero.mpr h.1)
  obtain ⟨i,miss,lift,sign⟩ := ((c.block mix no hl ax hd (A.pin.left.on_plane first)
    (q := fun _ => u 1) (fun _ => qOn) tendsto_const_nhds sg).and (ordered.and signs)).exists
  obtain ⟨f,hf,bad⟩ := miss (.inl (A.pin.left.outside A.pin.right mix.distinct first)) sign
  exact bad (lift e he _ left_mem_uIcc f hf)

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepTripleAxes -/
section

/-!
# The direction of a straight limit

The sign of one longitudinal coordinate is eventually positive.
Collinearity then fixes the normalized direction exactly.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

def unitAxis (U : Space) := ‖U‖⁻¹ • U

theorem axis_const {X : ℕ → Space} {U : Space} {a : ℝ}
    (hu : U ≠ 0) (ha : 0 < a) (cx : Tendsto X atTop (𝓝 (a • U)))
    (line : ∀ᶠ i in atTop, X i ∈ Submodule.span ℝ {U}) :
    ∀ᶠ i in atTop, unitAxis (X i) = unitAxis U := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  have cl : Tendsto (fun i => l (X i)) atTop (𝓝 a) := by
    simpa only [map_smul,smul_eq_mul,hl,mul_one] using!
      (l.continuous_of_finiteDimensional.tendsto _).comp cx
  filter_upwards [line,cl.eventually_const_lt ha] with i hi pos
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi
  have pr : 0 < r := by simpa only [← hr,map_smul,smul_eq_mul,hl,mul_one] using pos
  unfold unitAxis
  rw [← hr,norm_smul_of_nonneg pr.le,smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ pr.ne',mul_one]

variable {p : ℝ} {b : Bool} {μ : ℕ → ℝ} {z : ℕ → Triple} {P : Space}

theorem Limit.axis_const (s : Limit p b μ z) (fixed : ∀ i, (z i).P = P)
    (line : ∀ᶠ i in atTop, P - (z (s.φ i)).A ∈
      Submodule.span ℝ {longitudinal s.A s.W s.Z p}) :
    ∀ᶠ i in atTop, unitAxis (P - (z (s.φ i)).A) = unitAxis (longitudinal s.A s.W s.Z p) := by
  have ct := s.tracks.first_hit.sub s.ca
  simp only [fixed,add_sub_cancel_left] at ct
  exact Sweep.axis_const s.nonzero (zero_lt_one.trans s.order.1) ct line


end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepTripleLabels -/
section

/-!
# A transverse coordinate on an oriented axis

When a direction is off the axis, subtracting its longitudinal
part leaves a nonzero coordinate. Choose its sign to make it positive.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Filter Topology Set
noncomputable section

abbrev SideIndex := Fin 3 × Bool

def along (D : Space) : Space →ₗ[ℝ] ℝ := by
  classical
  exact if h : D ≠ 0 then Classical.choose (Module.Projective.exists_dual_eq_one ℝ h) else 0

theorem along_one {D : Space} (h : D ≠ 0) : along D D = 1 := by
  rw [along,dif_pos h]
  exact Classical.choose_spec (Module.Projective.exists_dual_eq_one ℝ h)

theorem along_axis {U : Space} (h : U ≠ 0) : along (unitAxis U) U = ‖U‖ := by
  have pos := norm_pos_iff.mpr h
  have e : unitAxis U ≠ 0 := smul_ne_zero (inv_pos.mpr pos).ne' h
  have he : ‖U‖ • unitAxis U = U := by rw [unitAxis,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  calc
    _ = along (unitAxis U) (‖U‖ • unitAxis U) := by rw [he]
    _ = _ := by rw [map_smul,along_one e,smul_eq_mul,mul_one]

def across (D : Space) (j : SideIndex) : Space →ₗ[ℝ] ℝ :=
  let f := EuclideanSpace.projₗ j.1 - (D j.1) • along D
  if j.2 then f else -f

theorem across_axis {U : Space} (h : U ≠ 0) (j : SideIndex) : across (unitAxis U) j U = 0 := by
  obtain ⟨i,b⟩ := j
  have pos := norm_pos_iff.mpr h
  have eq : (unitAxis U) i * ‖U‖ = U i := by
    change (‖U‖⁻¹ * U i) * ‖U‖ = _
    field_simp
  cases b <;> simp [across,along_axis h,eq,EuclideanSpace.projₗ]

theorem transverse_positive {U T : Space} (off : T ∉ Submodule.span ℝ {U}) :
    ∃ j : SideIndex, 0 < across (unitAxis U) j T := by
  by_contra! bad
  apply off
  let D := unitAxis U
  have eq : T = (along D T) • D := by
    ext i
    have p := bad (i,true)
    have n := bad (i,false)
    change T i - D i * along D T ≤ 0 at p
    change -(T i - D i * along D T) ≤ 0 at n
    change T i = along D T * D i
    linarith
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)))

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepFlatSample -/
section

/-! On a transverse limiting frame every point of the first section
sufficiently near the limiting anchor is on the same line through P. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.flat (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    (off : transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z p}) :
    ∀ᶠ e in 𝓝 (u 0), K.curve e ∈ A.I →
      K.curve e - P ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p} := by
  let U := longitudinal r.A r.W r.Z p
  let D := unitAxis U
  have hl : 0 < along D U := (along_axis r.nonzero).trans_gt (norm_pos_iff.mpr r.nonzero)
  obtain ⟨j,pos⟩ := transverse_positive off
  let x := across D j
  have ax : x U = 0 := across_axis r.nonzero j
  have on := A.pin.left.on_plane (A.left_closed.mem_of_tendsto r.ca
    (Eventually.of_forall fun i => c.anchors _))
  have hu : E.H U = 0 := by
    have eq := E.diff on c.planeP
    rw [r.fixed_position c.fixed,add_sub_cancel_left,map_smul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (zero_lt_one.trans r.order.1).ne'
  obtain ⟨Y,hy,side⟩ := (c.behind hl ax pos).1.2
  have ht := E.diff c.planeP (A.pin.right.on_plane (c.rear.inside hy))
  filter_upwards [(c.flat_anchor mix no hl ax pos).1] with e hit hi
  exact Arc.lateral_zero E.nonzero hu r.nonzero ax ht side.ne'
    (E.diff c.planeP (A.pin.left.on_plane hi)) (hit hi)

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## SweepScalePairs -/
section

/-!
# Choosing the two scales from local estimates

A countable family of labels occurring along every subsequence has a
finite subfamily covering a tail. The finite block argument then gives a
single label occurring at arbitrarily large fixed dyadic separations.
Only the slope estimates for that label are needed.
-/
namespace Tame.Triangle
open Filter Set Topology

theorem repeated_label {α : Type*} [Countable α] [Nonempty α] (good : α → ℕ → Prop)
    (cover : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ a, ∃ᶠ n in atTop, good a (φ n))
    : ∃ a, ∃ᶠ g : ℕ in atTop, ∃ i : ℕ → ℕ, StrictMono i ∧
      ∀ n, good a (i n) ∧ good a (i n + g) := by
  classical
  obtain ⟨f,onto⟩ := exists_surjective_nat α
  have finite : ∃ M : ℕ, ∀ᶠ n in atTop, ∃ j ≤ M, good (f j) n := by
    by_contra! fail
    obtain ⟨φ,m,no⟩ := extraction_forall_of_frequently fail
    obtain ⟨a,h⟩ := cover φ m
    obtain ⟨j,rfl⟩ := onto a
    obtain ⟨n,hn,le⟩ := (h.and_eventually (eventually_ge_atTop j)).exists
    exact no n j le hn
  obtain ⟨M,h⟩ := finite
  have often : ∃ᶠ g : ℕ in atTop, ∃ a : Fin (M+1), ∃ i : ℕ → ℕ, StrictMono i ∧
      ∀ n, good (f a) (i n) ∧ good (f a) (i n + g) := by
    refine frequently_atTop.mpr fun J => ?_
    have blocks : ∃ᶠ n in atTop, ∃ b : Fin (M+2) → Fin (M+1),
        ∀ p, good (f (b p)) (n+p.val*J) := by
      obtain ⟨N,t⟩ := eventually_atTop.mp h
      apply Eventually.frequently
      filter_upwards [eventually_ge_atTop N] with n hn
      refine Classical.axiomOfChoice (r := fun (p : Fin (M+2)) (j : Fin (M+1)) =>
        good (f j) (n+p.val*J)) ?_
      intro p
      obtain ⟨j,hj,ok⟩ := t (n+p.val*J) (hn.trans (Nat.le_add_right _ _))
      exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,ok⟩
    obtain ⟨b,recur⟩ := frequently_exists.mp blocks
    obtain ⟨p,q,lt,e⟩ : ∃ p q, p < q ∧ b p = b q := by
      obtain ⟨u,v,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp)
      rcases ne.lt_or_gt with t|t
      · exact ⟨u,v,t,same⟩
      exact ⟨v,u,t,same.symm⟩
    obtain ⟨φ,mono,hit⟩ := extraction_of_frequently_atTop recur
    refine ⟨(q.val-p.val)*J, Nat.le_mul_of_pos_left J (Nat.sub_pos_of_lt lt), b p,
      fun n => φ n + p.val*J,fun _ _ l => Nat.add_lt_add_right (mono l) _,fun n => ⟨hit n p,?_⟩⟩
    rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le lt.le,e]
    exact hit n q
  obtain ⟨a,ha⟩ := frequently_exists.mp often
  exact ⟨f a,ha⟩

/-- An interior lower bound is all that the strict slice uses. -/
theorem ratio_bounds {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {g : ℕ}
    (far : C < 2^g * c) {μ ν q r : ℝ} (pos : 0 < μ) (eq : ν = μ / 2^g)
    (a : c * μ < r) (b : r < C * μ) (u : c * ν < q) (v : q < C * ν) :
    0 < r ∧ (c / 2^g) / C < q / r ∧ q / r < 1 := by
  have pr := (mul_pos hc pos).trans a
  have move (t : ℝ) : t * ν = (t / 2^g) * μ := by rw [eq]; ring
  rw [move] at u v
  refine ⟨pr,(lt_div_iff₀ pr).mpr ?_,(div_lt_one pr).mpr ?_⟩
  · calc
      _ < (c / 2^g / C) * (C * μ) := mul_lt_mul_of_pos_left b (by positivity)
      _ = (c / 2^g) * μ := by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']
      _ < _ := u
  exact v.trans (((mul_lt_mul_of_pos_right ((div_lt_iff₀' (by positivity)).mpr far) pos)).trans a)

end Tame.Triangle
end

/-! ## SweepReciprocal -/
section

/-!
# Choosing the middle scales by repeated halving

A fixed index gap now gives a fixed ratio of scales in every row.
-/
namespace Tame.Ray.Box
open Set Filter Topology Split
noncomputable section

def ScaleArray.Dyadic {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L) : Prop :=
  ∀ m n g, A.μ m (n + g) = A.μ m n / 2^g

theorem triple_shapes_spaced {a : ℝ} (ha : 0 < a) :
    ∃ (q : ℕ → Shape) (p : ℕ → ℝ) (μ κ : ℕ → ℕ → ℝ),
      (∀ n, (q n).Safe a) ∧
      (∀ m n k, (q (cell m n k)).p = p m ∧ (q (cell m n k)).μ = μ m n ∧
        (q (cell m n k)).κ.val = κ m n) ∧
      Tendsto p atTop (𝓝 0) ∧ (∀ m, Tendsto (μ m) atTop (𝓝 0)) ∧
      (∀ m n, κ m n ≤ (μ m n)^2) ∧ (∀ m n, μ m n ≤ (p m)^2) ∧
      (∀ m n g, μ m (n+g) = μ m n / 2^g) := by
  let B := min (a/2) (1/4)
  have hB : 0 < B := lt_min (half_pos ha) (by norm_num)
  let p := rate B
  let μ (m n : ℕ) := (p m ^ 2) / 2^n
  let κ (m n : ℕ) := μ m n ^ 2
  have pp (m) : 0 < p m := rate_pos hB m
  have bp (m) : p m ≤ B := div_le_self hB.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have pa (m) : p m < a := ((bp m).trans (min_le_left _ _)).trans_lt (half_lt_self ha)
  have ph (m) : p m < 1/2 := ((bp m).trans (min_le_right _ _)).trans_lt (by norm_num)
  have pm (m n) : 0 < μ m n := div_pos (sq_pos_of_pos (pp m)) (by positivity)
  have bm (m n) : μ m n ≤ p m ^ 2 :=
    div_le_self (sq_nonneg _) (one_le_pow₀ (by norm_num))
  have small (m n) : 2 * μ m n < p m := by
    linarith [bm m n, mul_lt_mul_of_pos_right (ph m) (pp m)]
  have kp (m n) : κ m n < p m := by
    have h : μ m n < p m := by linarith [pm m n,small m n]
    have low : μ m n < 1 := h.trans ((ph m).trans (by norm_num))
    exact (show μ m n ^ 2 < μ m n by
      rw [sq]
      exact mul_lt_of_lt_one_right (pm m n) low).trans h
  let shape (m n : ℕ) : Shape :=
    ⟨p m,μ m n,κ m n,sq_nonneg _,((kp m n).trans ((ph m).trans (by norm_num))).le⟩
  have safe (m n) : (shape m n).Safe a :=
    ⟨⟨pp m,pa m⟩,ph m,pm m n,small m n,
      ⟨sq_pos_of_pos (pm m n),(kp m n).trans (pa m)⟩,(kp m n).trans (ph m)⟩
  let q (j : ℕ) := shape (Nat.unpair j).1 (Nat.unpair (Nat.unpair j).2).1
  refine ⟨q,p,μ,κ,fun _ => safe _ _,?_,rate_tendsto _,
    fun _ => tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)),
    fun _ _ => le_rfl,bm,?_⟩
  · intro m n k
    simp [cell,q,shape,μ,κ]
  intro m n g
  simp only [μ,pow_add]
  rw [div_mul_eq_div_div]

end
end Tame.Ray.Box
end

/-! ## PairTail -/
section

/-! A single choice of lifts for the whole row. Extracting later keeps
the same lifts, so compactness can control both members of a pair. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ} {x y t : ℝ}

structure RowLifts (A : ScaleArray K L) (E : PlaneEquation A.P) (m : ℕ)
    (rev : Bool) (z : ℕ → Triple) (P : Space) (v : ℕ → Fin 6 → ℝ) : Prop where
  fixed : ∀ n, (z n).P = P
  planeP : P ∈ A.P
  on : ∀ n, (z n).V ∈ A.P ∧ (z n).G ∈ A.P
  pos : Access K E 1 P
  danger : ∀ n, Access K E (-1) (z n).V ∨ Access K E 1 (z n).G
  data : ∀ n, Lifted A m rev P (v n)
  a : ∀ n, K.curve (v n 0) = (z n).A
  q : ∀ n, K.curve (v n 1) = (z n).V
  w : ∀ n, K.curve (v n 2) = if rev then (z n).W else (z n).Z
  z' : ∀ n, K.curve (v n 3) = if rev then (z n).Z else (z n).W
  g : ∀ n, K.curve (v n 4) = (z n).G
  clear : ∀ (w : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ), Tendsto w atTop (𝓝 u) →
    (∀ n, Lifted A m rev P (w n)) →
      ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
      ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F

theorem rows (h : Persistent A E rev x y t) :
    ∀ᶠ m in atTop, ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
      (∀ n, Alternating A E rev t y (p n) (z n)) →
      ∃ v, RowLifts A E m rev (fun n => reading A rev (p n) (z n)) (point K rev t) v := by
  have off : K.curve (orientTime rev t) ∉ A.J :=
    (h.arm.outside t h.interior).2
  filter_upwards [A.rear_diagonal off] with m clear k p z sample
  let Z : ℕ → Triple := fun n => reading A rev (p n) (z n)
  have fixed (i) : (Z i).P = point K rev t := (sample i).fixed
  choose v data ha hv hw hz hg using fun n => (sample n).lifted h
  refine ⟨v,fixed,?_,?_,?_,?_,data,ha,hv,hw,hz,hg,?_⟩
  · rw [←fixed 0]
    exact (A.hits_on rev ⟨p 0,(sample 0).first,rfl⟩ E).2
  · exact fun i => ⟨(A.hits_on (!rev) ⟨z i,(sample i).last,rfl⟩ E).2,
      (A.hits_on rev ⟨z i,(sample i).last,rfl⟩ E).2⟩
  · rw [←fixed 0]
    exact (access_hit rev (p 0)).mpr (sample 0).positive
  · exact fun i => (sample i).single.imp And.left And.left
  exact fun w u cv d => clear w u cv (fun i => (d i).bounds) (fun i => (d i).arc)
    (fun i => (d i).growth)

theorem RowLifts.extract (h : RowLifts A E m rev z P v) {k : ℕ → ℕ} {d : ℝ}
    (hd : 0 < d) (mk : StrictMono k)
    (valid : ∀ n, Valid (A.p m) rev d A.margin A.upper (A.μ m n) (z n)) :
    ∃ (r : Limit (A.p m) rev (A.μ m ∘ k) (z ∘ k)) (u : Fin 6 → ℝ),
      Coherent A E rev P r (v ∘ k ∘ r.φ) u := by
  obtain ⟨r,u,cv,ea,rear⟩ := ScaleArray.Sweep.extract (K := K) (z := z ∘ k)
    (s := v ∘ k) (p := A.p m) (b := rev) hd A.margin_pos
    (fun i => (A.sizes m (k i)).2.2.1) ((A.μ_zero m).comp mk.tendsto_atTop)
    (fun i => valid (k i)) (fun i => (h.data (k i)).bounds)
    (fun i => h.a _) (fun i => h.w _) (fun i => h.z' _)
  let w := v ∘ k ∘ r.φ
  have data (i) : Lifted A m rev P (w i) := h.data _
  have exclude := h.clear w u cv data
  obtain ⟨hp,hs,_⟩ := A.sizes m 0
  have small : A.p m < 1 := hs.trans (by norm_num)
  have anchors (i) : (z (k i)).A ∈ A.I := (h.a _ ▸ (h.data (k i)).first)
  have ct (i : Fin 6) : Tendsto (fun n => K.curve (w n i)) atTop (𝓝 (K.curve (u i))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp cv i)
  have ev := tendsto_nhds_unique (ct 1) (r.tracks.middle_hit.congr (fun i => (h.q _).symm))
  have eg := tendsto_nhds_unique (ct 4) (r.tracks.last_hit.congr (fun i => (h.g _).symm))
  have et := tendsto_nhds_unique (ct 5) (tendsto_const_nhds.congr fun i => (data i).last.symm)
  refine ⟨r,u,hp,small,fun i => h.fixed _,h.planeP,anchors,fun i => h.on _,h.pos,
    fun i => h.danger _,cv,fun i => (data i).ord,fun i => h.a _,fun i => h.q _,
    fun i => h.g _,fun i => (data i).last,⟨ea,ev,eg,et⟩,?_⟩
  exact rear_of_lifts r hp small (fun i => h.fixed _) cv data rear ev eg exclude

def StraightRows (A : ScaleArray K L) (E : PlaneEquation A.P) (m : ℕ) (rev : Bool)
    (z : ℕ → Triple) (P : Space) (v : ℕ → Fin 6 → ℝ) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k →
    ∃ (r : Limit (A.p m) rev (A.μ m ∘ k) (z ∘ k)) (u : Fin 6 → ℝ),
      Coherent A E rev P r (v ∘ k ∘ r.φ) u ∧
      transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)} ∧
      ∀ᶠ i in atTop, P - (z (k (r.φ i))).A ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)}

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## PairTailGap -/
section

/-! The last time is fixed within a turn. A single rational cut
separates the third and fourth times on the chosen subsequence. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {p : ℝ} {μ : ℕ → ℝ} {r : Limit p rev μ z}

theorem Coherent.time_cut (c : Coherent A E rev P r v u) :
    ∃ w : ℚ, ∀ᶠ n in atTop, v n 5 = u 5 ∧
      (if rev then v n 3 < w ∧ (w:ℝ) < v n 4 else v n 4 < w ∧ (w:ℝ) < v n 3) := by
  have x := tendsto_pi_nhds.mp c.cv 3
  have y := tendsto_pi_nhds.mp c.cv 4
  have gaps := c.gaps
  cases rev
  · obtain ⟨w,l,h⟩ := exists_rat_btwn gaps.2.2.2.1.2
    exact ⟨w,c.fixed_end.and ((y.eventually_lt_const l).and (x.eventually_const_lt h))⟩
  obtain ⟨w,l,h⟩ := exists_rat_btwn gaps.2.2.2.1.1
  exact ⟨w,c.fixed_end.and ((x.eventually_lt_const l).and (y.eventually_const_lt h))⟩

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## PairTailOrder -/
section

/-!
# One choice of labels for all three inequalities

Keep the axis and the final time of a reference record. A transverse
coordinate and rational bounds fix the sign and control the slopes.
Two rational stations separate the near and far contacts. One rational
time separates the last rear endpoint from the following hit.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ}

abbrev RowLabel := ℕ × SideIndex × Bool × ℚ × ℚ × ℚ × ℚ × ℚ

def rowTest (P : Space) (rev : Bool) (μ : ℕ → ℝ) (z : ℕ → Triple)
    (v : ℕ → Fin 6 → ℝ) (color : ℕ → Bool) (a : RowLabel) (n : ℕ) : Prop :=
  let (i,j,b,c,C,s,t,w) := a
  let D := unitAxis (P - (z i).A)
  let l := along D
  let x := across D j
  unitAxis (P - (z n).A) = D ∧ v n 5 = v i 5 ∧ color n = b ∧
    (0:ℝ) < c ∧ (c:ℝ) < C ∧ (c:ℝ) < x ((z n).T rev) ∧
    c * μ n < slope l x P (z n).G ∧ slope l x P (z n).G < slope l x P (z n).V ∧
    slope l x P (z n).V < C * μ n ∧
    l ((z n).V-P) < s ∧ (s:ℝ) < t ∧ (t:ℝ) < l ((z n).G-P) ∧
    (if rev then v n 3 < w ∧ (w:ℝ) < v n 4 else v n 4 < w ∧ (w:ℝ) < v n 3)

theorem RowLifts.labels (h : RowLifts A E m rev z P v)
    (straight : StraightRows A E m rev z P v)
    (color : ℕ → Bool) (k : ℕ → ℕ) (mk : StrictMono k) :
    ∃ a, ∃ᶠ n in atTop, rowTest P rev (A.μ m) z v color a (k n) := by
  obtain ⟨r,u,y,off,line⟩ := straight k mk
  let U := longitudinal r.A r.W r.Z (A.p m)
  let D := unitAxis U
  let l := along D
  obtain ⟨j,pos⟩ := transverse_positive off
  let x := across D j
  have hl : 0 < l U := (norm_pos_iff.mpr r.nonzero).trans_eq (along_axis r.nonzero).symm
  have hx : x U = 0 := across_axis r.nonzero j
  have axis : ∀ᶠ i in atTop, x ((z (k (r.φ i))).A - (z (k (r.φ i))).P) = 0 := by
    filter_upwards [line] with i hi
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hi
    rw [h.fixed,← neg_sub,← ha,map_neg,map_smul,show x (longitudinal r.A r.W r.Z _) = 0 from hx,
      smul_zero,neg_zero]
  obtain ⟨lo,hi,hlo,gap,bounds⟩ := r.tracks.straight_bounds l x hl hx r.order.1.le
    r.order.2.1 r.order.2.2 pos axis
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (lt_min hlo pos)
  obtain ⟨C,hC,_⟩ := exists_rat_btwn (lt_add_one hi)
  have cC := (hc'.trans_le (min_le_left _ _)).trans (gap.trans hC)
  have sep := mul_lt_mul_of_pos_right (sub_lt_sub_right r.order.2.2 r.a) hl
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn sep
  obtain ⟨t,st,ht⟩ := exists_rat_btwn hs'
  have side := ((x.continuous_of_finiteDimensional.tendsto _).comp
    r.tracks.transverse).eventually_const_lt (hc'.trans_le (min_le_right _ _))
  have early := (r.tracks.long_middle l).eventually_lt_const hs
  have late := (r.tracks.long_last l).eventually_const_lt ht
  have dir := (r.axis_const y.fixed line)
  obtain ⟨w,times⟩ := y.time_cut
  obtain ⟨i,di,ei,_⟩ := (dir.and times).exists
  obtain ⟨b,hb⟩ : ∃ b, ∃ᶠ n in atTop, color (k (r.φ n)) = b :=
    frequently_exists.mp (Frequently.of_forall fun _ => ⟨_,rfl⟩)
  refine ⟨(k (r.φ i),j,b,c,C,s,t,w),r.mono.tendsto_atTop.frequently ?_⟩
  have all := (side.and (bounds.and (early.and late)))
  apply (hb.and_eventually (dir.and (times.and all))).mono
  rintro n ⟨col,dn,⟨en,cut⟩,sign,⟨p,q,r'⟩,b₁,b₂⟩
  simp only [rowTest]
  change unitAxis (P - (z (k (r.φ i))).A) = D at di
  rw [di]
  simp only [Function.comp_apply,h.fixed] at p q r' b₁ b₂
  have pm := (A.sizes m (k (r.φ n))).2.2.1
  exact ⟨dn,en.trans ei.symm,col,hc,cC,sign,
    (mul_lt_mul_of_pos_right (hc'.trans_le (min_le_left _ _)) pm).trans p,
    q,r'.trans (mul_lt_mul_of_pos_right hC pm),b₁,st,b₂,cut⟩

end
end Tame.Ray.Box.Mixed.Sweep

end

/-! ## ApproachEarly -/
section

/-! If the middle contact precedes its limit, freeze this contact and
use a later record to form the forbidden pentagon. A moving middle
contact outside J supplies the extra sign condition. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.eventually_after (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    {l X : Space →ₗ[ℝ] ℝ} (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev))
    (outside : ∃ᶠ i in atTop, (z (r.φ i)).V ∉ A.J) :
    ∀ᶠ i in atTop, if rev then u 1 < v i 1 else v i 1 < u 1 := by
  have qUp := (c.flat_anchor mix no hl ax hd).2
  have zero := (c.stations hl ax).1
  have ct := tendsto_pi_nhds.mp c.cv 1
  filter_upwards [qUp,c.positions] with j up before
  have ne : v j 1 ≠ u 1 := by intro e; rw [e,zero] at up; exact lt_irrefl _ up
  by_contra fail
  have early : ∀ᶠ i in atTop, if rev then v j 1 < v i 1 else v i 1 < v j 1 := by
    cases rev
    · exact ct.eventually_lt_const ((not_lt.mp fail).lt_of_ne ne.symm)
    exact ct.eventually_const_lt ((not_lt.mp fail).lt_of_ne ne)
  have plane : K.curve (v j 1) ∈ A.P := by rw [c.q]; exact (c.on _).1
  obtain ⟨i,out,miss,pos,past⟩ := (outside.and_eventually
    ((c.above mix no hl ax hd plane up).and (c.positions.and early))).exists
  obtain ⟨f,hf,bad⟩ := miss (.inr (by rw [c.q]; exact out))
  rw [pos.2.2.2] at bad
  exact bad (c.insert_rear before.1 past pos.2.1 pos.2.2.1 f hf)

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## NegativeStation -/
section

/-!
# Selecting Q inside a subarc that crosses the slope of G

Along the shrinking arc the signed displacement is positive at one
end and negative at the other. The upper boundary of the slice is
positive throughout. Connectedness forces overlap of the two open tests.
-/
namespace Tame.Triangle
open Set Filter Topology

theorem negative_station {H : ℝ → Space} {L X : Space →ₗ[ℝ] ℝ} {P : Space}
    {a b y t r : ℝ} (ch : Continuous H) (hy : y < 0) (hr : 0 < r)
    (bounds : ∀ f ∈ uIcc a b, 0 < L (H f - P) ∧ L (H f - P) < t)
    (ha : X (H a - P) = 0) (hb : r * L (H b - P) < X (H b - P)) :
    ∃ f ∈ uIcc a b, y < L (H f - P) ∧ 0 < L (H f - P) ∧ L (H f - P) < t ∧
      (X (H f - P) / L (H f - P) - r) * L (H f - P) ∈ uIoo 0
        ((0-r*y) * (t - L (H f - P)) / (t-y)) := by
  let v (f : ℝ) := L (H f - P)
  let x (f : ℝ) := X (H f - P) - r*v f
  let edge (f : ℝ) := (0-r*y) * (t-v f) / (t-y)
  have cv : Continuous v := L.continuous_of_finiteDimensional.comp (ch.sub continuous_const)
  have cx : Continuous x :=
    (X.continuous_of_finiteDimensional.comp (ch.sub continuous_const)).sub (continuous_const.mul cv)
  have ce : Continuous edge := (continuous_const.mul (continuous_const.sub cv)).div_const _
  have pos (f) (hf : f ∈ uIcc a b) : 0 < edge f := by
    obtain ⟨p,q⟩ := bounds f hf
    exact div_pos (mul_pos (sub_pos.mpr (mul_neg_of_pos_of_neg hr hy)) (sub_pos.mpr q))
      (sub_pos.mpr (hy.trans (p.trans q)))
  have left : x a < 0 := sub_neg.mpr (ha.trans_lt (mul_pos hr (bounds a left_mem_uIcc).1))
  obtain ⟨f,hf,lo,hi⟩ := isPreconnected_uIcc _ _ (isOpen_lt continuous_const cx)
    (isOpen_lt cx ce) (fun f hf => (lt_or_ge 0 (x f)).imp_right (fun h => h.trans_lt (pos f hf)))
    ⟨b,right_mem_uIcc,sub_pos.mpr hb⟩ ⟨a,left_mem_uIcc,left.trans (pos a left_mem_uIcc)⟩
  obtain ⟨p,q⟩ := bounds f hf
  refine ⟨f,hf,hy.trans p,p,q,?_⟩
  rw [sub_mul _ r,div_mul_cancel₀ _ p.ne']
  exact mem_uIoo_of_lt lo hi

end Tame.Triangle
end

/-! ## JAxis -/
section

/-! A transverse frame supplies one rear subarc on which all axial
contacts have negative station relative to the fixed point. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.shrinking_signs (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (lim : K.curve (u 1) ∈ A.J) :
    ∀ᶠ i in atTop, K.curve (v i 1) ∈ A.J →
      ∀ q ∈ uIcc (u 1) (v i 1), ∀ f ∈ uIcc (u 2) (u 3),
      SignedFive K E.H E.d ![v i 0,q,f,v i 4,v i 5] := by
  have head (i) : K.curve (v i 0) ∈ A.I := by rw [c.a]; exact c.anchors _
  have out (i) := A.pin.left.outside A.pin.right mix.distinct (head i)
  -- Choose a fixed cut off the rear section. Every nearby second contact
  -- lies in the same turn about this cut, in either orientation.
  have mem : K.curve (v 0 0) ∈ range K.curve := mem_range_self _
  rw [← K.periodic.image_Ioc zero_lt_one (u 1-1),sub_add_cancel] at mem
  obtain ⟨t,⟨lo,le⟩,e⟩ := mem
  have off : K.curve t ∉ A.J := e.symm ▸ out 0
  have turn : u 1 ∈ Ioo t (t+1) :=
    ⟨le.lt_of_ne (fun eq => off (eq.symm ▸ lim)),sub_lt_iff_lt_add.mp lo⟩
  obtain ⟨B,near,order⟩ := c.rear_order
  filter_upwards [order,(tendsto_pi_nhds.mp c.cv 0) near,
    (tendsto_pi_nhds.mp c.cv 1) (isOpen_Ioo.mem_nhds turn)] with i pick mi yi hi q hq f hf
  have hqJ := A.pin.right.in_turn (listed_closed A.pin.listed) off lim hi turn yi q hq
  have fin := c.rear.inside (mem_image_of_mem _ hf)
  have high : Access K E 1 (K.curve (v i 4)) := by
    rw [c.g]
    apply (c.danger _).resolve_left
    rw [← c.q]
    exact fun neg => mix.outside_J neg hi
  have hg : K.curve (v i 4) ∈ A.P := by rw [c.g]; exact (c.on _).2
  exact mix.signed_five (pick _ mi q hq f hf) fin (A.pin.left.on_plane (head i))
    (A.pin.right.on_plane hqJ) hg ((c.t i).symm ▸ c.planeP) ((c.t i).symm ▸ c.pos)
    (Or.inl (out i)) (Or.inr high)

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## ApproachUsable -/
section

/-!
# Combining two records at a transverse limit

Let the middle contact shrink towards its limiting position. Use that
position as the first vertex. The transverse rear endpoints give a
subinterval crossing the axis, retained in every mixed pentagon.
The final moving contact may come from a different record.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {l X : Space →ₗ[ℝ] ℝ} {b : ℕ → ℝ}

theorem Coherent.paired_exit {G : ℕ → Space} {T d : ℝ} (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev))
    (avoids : ∀ᶠ i in atTop, (z (r.φ i)).V ∉ A.J)
    (cross : ∀ i, K.curve (b i) = G i ∧ G i ∈ A.P ∧
      (Access K E (-1) (z (r.φ i)).V ∨ Access K E 1 (G i)) ∧
      (if rev then u 3 < b i ∧ b i < u 5 else u 5 < b i ∧ b i < u 3))
    (lo : 0 < d) (hT : l (K.curve (u 1)-P) < T)
    (cv : Tendsto (fun i => l ((z (r.φ i)).V-P)) atTop (𝓝 (l (K.curve (u 1)-P))))
    (ct : Tendsto (fun i => l (G i-P)) atTop (𝓝 T))
    (cr : Tendsto (fun i => slope l X P (G i)) atTop (𝓝 0))
    (rat : ∀ i, 0 < slope l X P (G i) ∧
      slope l X P (z (r.φ i)).V / slope l X P (G i) ∈ Ioo d 1) :
    Minor.HasCertificate K := by
  obtain ⟨w,g,interval,contact⟩ := c.axis_contact hl ax hd
  obtain ⟨zero,_,high,_⟩ := c.stations hl ax
  have inside (f) (hf : f ∈ uIcc w g) : K.curve f ∈ A.J :=
    c.rear.inside ⟨f,interval hf,rfl⟩
  have e₅ := c.contacts.2.2.2
  have first : K.curve (u 1) ∈ A.P :=
    (listed_closed A.pin.listed).mem_of_tendsto
      ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1)) (Eventually.of_forall fun i => by
        change K.curve (v i 1) ∈ A.P
        rw [c.q]; exact (c.on _).1)
  let V := l (K.curve (u 1)-P)
  have axis : AxisContact K.curve l X P w g V :=
    ⟨contact.1,fun f hf e => (contact.2 f hf e).trans high⟩
  have across := axis.cuts (y := fun t => t) K.continuous (tendsto_id (x := 𝓝 V))
    (tendsto_const_nhds (x := (0:ℝ))) ct cr hT
  have slices := ratio_slice_eventually high hT lo cv ct
    (q := fun i => slope l X P (z (r.φ i)).V) (r := fun i => slope l X P (G i)) rat
  obtain ⟨y,⟨⟨pos,ly⟩,late⟩,cuts⟩ :=
    (slices.and (across.filter_mono nhdsWithin_le_nhds)).exists
  have after := c.eventually_after mix no hl ax hd avoids.frequently
  obtain ⟨i,⟨hy,ht,slice⟩,⟨f,hf,cut⟩,past,out,ord⟩ := (late.and (cuts.and (after.and
    (avoids.and c.positions)))).exists
  obtain ⟨eg,mg,signs,between⟩ := cross i
  rw [← eg,← c.q i] at signs
  have position := c.insert_rear c.wrap past ord.2.1 between f (interval hf)
  have sg := mix.signed_five position (inside f hf) first
    ((c.q i).symm ▸ (c.on _).1) (eg.symm ▸ mg) (e₅.symm ▸ c.planeP)
    (e₅.symm ▸ c.pos) (Or.inr ((c.q i).symm ▸ out)) signs
  have hv := pos.trans hy
  rw [← eg] at cut ht slice
  rw [← c.q i] at hy hv ht slice
  exact sg.trefoil (L := l) (X := X) (u := y / V) (y := y) (z := 0) e₅
    ⟨div_pos pos high,(div_lt_one high).mpr ly⟩ (div_mul_cancel₀ _ high.ne')
    (by rw [zero,mul_zero]) cut hy hv ht slice

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## JExit -/
section

/-! A fixed small negative station handles arbitrarily many returns to
the rear component. The two vertices move on the original knot. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

theorem Coherent.eventually_outside (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    {l X : Space →ₗ[ℝ] ℝ} (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev)) :
    ∀ᶠ i in atTop, (z (r.φ i)).V ∉ A.J := by
  simp only [← c.q]
  by_cases lim : K.curve (u 1) ∈ A.J
  case neg =>
    exact ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1)).eventually
      (A.right_closed.isOpen_compl.eventually_mem lim)
  obtain ⟨ha,hg,hV,hVT⟩ := c.stations hl ax
  obtain ⟨ct,cb⟩ := station_limits (K := K) (tendsto_pi_nhds.mp c.cv 4) hg (hV.trans hVT)
  obtain ⟨w,g,sub,axis⟩ := c.axis_contact hl ax hd
  have neg := neg_lt_zero.mpr (mul_pos (zero_lt_one.trans r.order.1) hl)
  have cross := axis.cuts (y := id) K.continuous tendsto_id tendsto_const_nhds ct cb (hV.trans hVT)
  obtain ⟨y,⟨lower,hy⟩,cuts⟩ :=
    ((show ∀ᶠ y in 𝓝[<] (0:ℝ), y ∈ Ioo _ 0 from Ioo_mem_nhdsLT neg).and
      (cross.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m,vm,mt⟩ := exists_between hVT
  have cv : Continuous (fun f => l (K.curve f-P)) :=
    l.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  have near := tendsto_smallSets_iff.mp
    (tendsto_const_nhds.uIcc (tendsto_pi_nhds.mp c.cv 1)) _ ((cv.tendsto _) (Ioo_mem_nhds hV vm))
  have same := r.tracks.same_side l X hl r.order.1.le r.order.2.1 r.order.2.2 ax hd
  have left := (r.tracks.anchor_long l).eventually_lt_const lower
  have flat := (tendsto_pi_nhds.mp c.cv 0).eventually (c.flat_anchor mix no hl ax hd).1
  filter_upwards [same,left,flat,c.shrinking_signs mix lim,cuts,near,ct.eventually_const_lt mt]
    with i hs lo line signs hit bounds hi on
  have zero := line (by rw [c.a]; exact c.anchors _)
  rw [c.fixed,← c.a,← c.q,← c.g] at hs
  rw [c.fixed,← c.a] at lo
  have pos := pos_of_mul_neg_left ((sub_pos.mp hs.2.2.2.1).trans_eq zero) hs.1.le
  obtain ⟨a,hq,hyv,hv,ht,slice⟩ :=
    negative_station K.continuous hy pos (fun f hf => by
      have h : l (K.curve f-P) ∈ Ioo 0 m := bounds hf
      exact ⟨h.1,h.2.trans hi⟩) ha ((lt_div_iff₀ hs.2.1).mp hs.2.2.2.2)
  obtain ⟨f,hf,cut⟩ := hit
  have sg := signs on a hq f (sub hf)
  have negA := lo.trans hy
  apply no
  refine sg.trefoil (L := l) (X := X) (u := y / l (K.curve (v i 0)-P)) (y := y) (z := 0)
    (c.t i) ⟨div_pos_of_neg_of_neg hy negA,(div_lt_iff_of_neg negA).mpr (by simpa using lo)⟩
    (div_mul_cancel₀ _ negA.ne) (by rw [zero,mul_zero]) cut hyv hv ht slice

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## PairTailFinish -/
section

/-! Choose the two records with the same sign and rational cuts.
The earlier record supplies the far contact and the later one the
near contact. Only the latter needs a limiting frame. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ}

private theorem mixed_times {w : ℚ} {t : ℝ} {u : Fin 6 → ℝ} {i k : ℕ → ℕ}
    (cv : Tendsto (v ∘ k) atTop (𝓝 u))
    (last : ∀ n, v (i n) 5 = t ∧ v (k n) 5 = t)
    (ord : ∀ n, if rev then StrictMono (v n) ∧ v n 5 < v n 0 + 1
      else StrictAnti (v n) ∧ v n 0 < v n 5 + 1)
    (early : ∀ n, if rev then v (i n) 3 < w ∧ (w:ℝ) < v (i n) 4
        else v (i n) 4 < w ∧ (w:ℝ) < v (i n) 3)
    (late : ∀ n, if rev then v (k n) 3 < w ∧ (w:ℝ) < v (k n) 4
        else v (k n) 4 < w ∧ (w:ℝ) < v (k n) 3) (n) :
    if rev then u 3 < v (i n) 4 ∧ v (i n) 4 < u 5 else u 5 < v (i n) 4 ∧ v (i n) 4 < u 3 := by
  have eq : u 5 = t := tendsto_nhds_unique (tendsto_pi_nhds.mp cv 5)
    (tendsto_const_nhds.congr (fun m => (last m).2.symm))
  have c := tendsto_pi_nhds.mp cv 3
  rw [eq,← (last n).1]
  cases rev
  · have lo : (w:ℝ) ≤ u 3 := ge_of_tendsto' c (fun m => (late m).2.le)
    exact ⟨(ord _).1 (by decide : (4:Fin 6) < 5),(early n).1.trans_le lo⟩
  have hi : u 3 ≤ (w:ℝ) := le_of_tendsto' c (fun m => (late m).1.le)
  exact ⟨hi.trans_lt (early n).2,(ord _).1 (by decide : (4:Fin 6) < 5)⟩

set_option maxHeartbeats 1600000 in
theorem RowLifts.finish (h : RowLifts A E m rev z P v) (mix : MixedEnds A E rev)
    (rate : A.Dyadic) (straight : StraightRows A E m rev z P v)
    : Minor.HasCertificate K := by
  by_contra no
  classical
  let color (n : ℕ) : Bool := decide (Access K E (-1) (z n).V)
  obtain ⟨⟨a,j,b,c,C,s,t,w⟩,recur⟩ := repeated_label _ (h.labels straight color)
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((C:ℝ) / c) (by norm_num : (1:ℝ) < 2)
  obtain ⟨g,⟨i,mi,pair⟩,gap⟩ := (recur.and_eventually (eventually_ge_atTop J)).exists
  let k (n : ℕ) := i n + g
  have mk : StrictMono k := fun _ _ lt => Nat.add_lt_add_right (mi lt) g
  let D := unitAxis (P - (z a).A)
  let l := along D
  let x := across D j
  have compact := (knot_compact K).image
    (show Continuous (fun Y => l (Y-P)) from
      l.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  obtain ⟨T,_,f,mf,ct₀⟩ := compact.tendsto_subseq
    (x := fun n => l ((z (i n)).G-P)) (fun n => ⟨_,⟨v (i n) 4,h.g _⟩,rfl⟩)
  obtain ⟨r,u,y,off,line⟩ := straight (k ∘ f) (mk.comp mf)
  let φ := f ∘ r.φ
  let I := i ∘ φ
  let B := k ∘ φ
  have early (n) := (pair (φ n)).1
  have late (n) := (pair (φ n)).2
  simp only [rowTest,forall_and] at early late
  obtain ⟨_,lastI,signI,hc,cC,_,lowI,ordI,highI,_,st,farI,cutI⟩ := early
  obtain ⟨axis,lastB,signB,_,_,side,lowB,ordB,highB,nearB,_,_,cutB⟩ := late
  have hC := (hc 0).trans (cC 0)
  have far := (div_lt_iff₀ (hc 0)).mp (hJ.trans_le (pow_le_pow_right₀ (by norm_num) gap))
  let U := longitudinal r.A r.W r.Z (A.p m)
  let R := transverse r.W r.Z rev
  have dir : D = unitAxis U := by
    obtain ⟨n,e⟩ := ((r.axis_const y.fixed line)).exists
    exact (axis n).symm.trans e
  have hl : 0 < l U := by
    unfold l
    rw [dir,along_axis r.nonzero]
    exact norm_pos_iff.mpr r.nonzero
  have hx : x U = 0 := by unfold x; rw [dir,across_axis r.nonzero]
  have positive : 0 < x R := by
    have lim := (x.continuous_of_finiteDimensional.tendsto _).comp r.tracks.transverse
    have pos : (c:ℝ) ≤ x R := ge_of_tendsto' lim (fun n => (side n).le)
    exact (hc 0).trans_le pos
  have times := mixed_times (v := v) (i := I) (k := B) (w := w) (t := v a 5) (rev := rev)
    y.cv (fun n => ⟨lastI n,lastB n⟩) (fun n => (h.data n).ord) cutI cutB
  let Y (n) := v (I n) 4
  have cross (n) : K.curve (Y n) = (z (I n)).G ∧ (z (I n)).G ∈ A.P ∧
      (Access K E (-1) (z (B n)).V ∨ Access K E 1 (z (I n)).G) ∧
      (if rev then u 3 < Y n ∧ Y n < u 5 else u 5 < Y n ∧ Y n < u 3) := by
    refine ⟨h.g _,(h.on _).2,?_,times n⟩
    rcases h.danger (I n) with neg|pos
    · have eq := (signB n).trans (signI n).symm
      exact .inl (of_decide_eq_true (eq.trans (decide_eq_true neg)))
    exact .inr pos
  let V := l (K.curve (u 1)-P)
  have cv : Tendsto (fun n => l ((z (B n)).V-P)) atTop (𝓝 V) := by
    have m' := (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp y.cv 1)
    exact ((l.continuous_of_finiteDimensional.tendsto _).comp (m'.sub_const P)).congr
      (fun n => congrArg (fun Z => l (Z-P)) (y.q n))
  have ct : Tendsto (fun n => l ((z (I n)).G-P)) atTop (𝓝 T) :=
    ct₀.comp r.mono.tendsto_atTop
  have vt : V < T := by
    have le : V ≤ s := le_of_tendsto' cv (fun n => (nearB n).le)
    have ge : (t:ℝ) ≤ T := ge_of_tendsto' ct (fun n => (farI n).le)
    exact (le.trans_lt (st 0)).trans_le ge
  have rat (n) : 0 < slope l x P (z (I n)).G ∧
      slope l x P (z (B n)).V / slope l x P (z (I n)).G ∈ Ioo (c / 2^g / (C:ℝ)) 1 := by
    exact ratio_bounds (hc 0) hC far (A.sizes m (I n)).2.2.1 (rate m (I n) g)
      (lowI n) ((ordI n).trans (highI n)) ((lowB n).trans (ordB n)) (highB n)
  have cr : Tendsto (fun n => slope l x P (z (I n)).G) atTop (𝓝 0) := by
    have mono : StrictMono I := mi.comp (mf.comp r.mono)
    have lim := ((A.μ_zero m).comp mono.tendsto_atTop).const_mul (C:ℝ)
    rw [mul_zero] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun n => (rat n).1.le) (fun n => ((ordI n).trans (highI n)).le)
  exact no (y.paired_exit (b := Y) (G := fun n => (z (I n)).G) mix no hl hx positive
    (y.eventually_outside mix no hl hx positive) cross (by have := hc 0; positivity) vt cv ct cr rat)

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## FlatLimitAxis -/
section

/-!
# The collinear diagonal inherits the prescribed line exclusions

The two rear vertices remain distinct because the rear level stays
positive. Their chord therefore identifies the limiting model axis
with the line of the boundary key.
-/
namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

theorem flat_axis {B W Z : Space} {b : Bool} {p : ℝ}
    (h : transverse W Z b ∈ Submodule.span ℝ {longitudinal B W Z p}) :
    W ∈ axisLine B (longitudinal B W Z p) ∧ Z ∈ axisLine B (longitudinal B W Z p) := by
  let U := longitudinal B W Z p
  let S := Submodule.span ℝ {U}
  have d : Z-W ∈ S := by
    cases b
    · exact neg_mem_iff.mp h
    exact h
  have w : W - B ∈ S := by
    rw [show W - B = U - p • (Z-W) by unfold U longitudinal; module]
    exact S.sub_mem (Submodule.subset_span (mem_singleton _)) (S.smul_mem _ d)
  exact ⟨w,by
    change Z-B ∈ S
    rw [show Z-B = (Z-W)+(W-B) by abel]
    exact S.add_mem d w⟩

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {m : ℕ} {k : ℕ → ℕ} {p z : ∀ n, (A.test m n (k n)).S} {rev : Bool}

theorem Limit.flat_line
    (r : Limit (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n)))
    (flat : transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)}) :
    r.W ≠ r.Z ∧ ∃ l : LineParam,
      through K l = axisLine r.A (longitudinal r.A r.W r.Z (A.p m)) ∧
      through K l ∉ L ∧ through K l ∉ rationalLines K := by
  obtain ⟨φ,y,l,mono,cv,zero,rear,w,t,safe⟩ := A.control.array_limit A.pos A.small
    m (fun j => Nat.pair (r.φ j) (k (r.φ j)))
    (tendsto_atTop_mono (fun j => Nat.left_le_pair _ _) r.mono.tendsto_atTop)
    (fun j => z (r.φ j))
  let x := y.1
  have lim (i : Fin 4) : Tendsto
      (fun j => ((A.test m (r.φ (φ j)) (k (r.φ (φ j)))).base (z (r.φ (φ j)))).val i)
      atTop (𝓝 (vertices K 0 x i)) := by
    have c := (((continuous_apply i).comp (vertices_continuous K 0)).tendsto x).comp cv.fst_nhds
    exact c.congr' (Eventually.of_forall fun j => congrFun
      (atZero_vertices A.control.toSeries (cell m (r.φ (φ j)) (k (r.φ (φ j)))) (z (r.φ (φ j)))) i)
  have a : vertices K 0 x 0 = r.A := tendsto_nhds_unique (lim 0) (r.ca.comp mono.tendsto_atTop)
  have b : vertices K 0 x 2 = r.W := tendsto_nhds_unique (lim 2) (r.cw.comp mono.tendsto_atTop)
  have c : vertices K 0 x 3 = r.Z := tendsto_nhds_unique (lim 3) (r.cz.comp mono.tendsto_atTop)
  have ne : r.W ≠ r.Z := by
    rw [← b,← c]
    change K.curve (start x true) ≠ K.curve (start x true + gap 0 x true)
    rw [show gap 0 x true = (x.2 true).val by simp [gap]]
    exact knot_distinct K (by linarith [rear.1]) (by linarith [rear.2])
  rw [b] at w
  rw [c] at t
  obtain ⟨wa,za⟩ := flat_axis flat
  have eq : through K l = axisLine r.A (longitudinal r.A r.W r.Z (A.p m)) :=
    (chord_line w t ne).symm.trans (chord_line wa za ne)
  have anchor : vertices K 0 x 0 ∈ through K l := by rw [a,eq]; simp [axisLine]
  have front : vertices K 0 x 1 = vertices K 0 x 0 := by
    change K.curve (start x false + gap 0 x false) = K.curve (start x false)
    simp [gap,x,zero]
  have ok := safe (by
    intro i
    fin_cases i
    · exact anchor
    · rw [show (⟨1,by decide⟩ : Fin 4) = 1 from rfl,front]
      exact anchor
    · exact b.symm ▸ w
    · exact c.symm ▸ t)
  exact ⟨ne,l,eq,ok.avoids,ok.good⟩

end
end Tame.Ray.Box.ScaleArray.Sweep
end

/-! ## SweepEndpointList -/
section

/-!
# Countably many possible fixed positive endpoints

Before choosing any tests, list the candidate endpoints using a listed
plane, a traversal, and two rational parameters. One rational parameter
selects a side of the plane. The other gives a starting time for the
first approach to that side. No choice of an equation for the plane
enters the list.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {E : PlaneEquation A.P} {rev : Bool} {x y t : ℝ}

private theorem side_test {P : Set Space} (eq : PlaneEquation P) {Z : Space}
    (hz : eq.d < eq.H Z) (X : Space) :
    Disjoint (segment ℝ X Z) P ↔ eq.d < eq.H X := by
  constructor
  · intro miss
    by_contra! low
    obtain ⟨Y,hy,atY⟩ := (convex_segment X Z : Convex ℝ (segment ℝ X Z)).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      eq.H.continuous_of_finiteDimensional.continuousOn (show eq.d ∈ Icc (eq.H X) (eq.H Z)
        from ⟨low,hz.le⟩)
    exact disjoint_left.mp miss hy (by rw [eq.plane]; exact atY)
  intro high
  refine disjoint_left.mpr fun Y hy y => ?_
  have gt : eq.d < eq.H Y := (convex_halfSpace_gt eq.H.isLinear eq.d).segment_subset high hz hy
  rw [eq.plane] at y
  exact gt.ne' y

def startAt (K : Knot) (P : Set Space) (r : Bool) (a q : ℚ) : Set ℝ :=
  {u | (a : ℝ) ≤ u ∧ Disjoint (segment ℝ (point K r u) (point K r q)) P}

def endpoints (K : Knot) : Set Space :=
  range (fun i : ↥(Support.planes K) × Bool × ℚ × ℚ =>
    point K i.2.1 (sInf (startAt K i.1.val i.2.1 i.2.2.1 i.2.2.2)))

theorem countable_endpoints (K : Knot) : (endpoints K).Countable := by
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  exact countable_range _

theorem Persistent.mem_endpoints (h : Persistent A E rev x y t) :
    point K rev t ∈ endpoints K := by
  obtain ⟨a,xa,at'⟩ := exists_rat_btwn h.interior.1
  obtain ⟨v,_,hv⟩ := h.positive.exists
  have cont : Continuous (height K E rev) :=
    (E.H.continuous_of_finiteDimensional.comp (point_cont K rev)).sub continuous_const
  obtain ⟨u,w,⟨uv,vw⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((cont.tendsto v).eventually_const_lt hv)
  obtain ⟨q,uq,qw⟩ := exists_rat_btwn (uv.trans vw)
  have hq : E.d < E.H (point K rev q) := sub_pos.mp (sub ⟨uq,qw⟩)
  let B := startAt K A.P rev a q
  have lower : t ∈ lowerBounds B := by
    rintro w ⟨aw,miss⟩
    by_contra! lt
    have high := (side_test E hq _).mp miss
    exact high.not_ge (sub_nonpos.mp (h.before _ ⟨xa.trans_le aw,lt⟩))
  have hits : ∃ᶠ w in 𝓝 t, w ∈ B :=
    h.positive.mono fun w hw => ⟨at'.le.trans hw.1.1.le,
      (side_test E hq _).mpr (sub_pos.mp hw.2)⟩
  have eq : sInf B = t := by
    refine le_antisymm ?_ (le_csInf hits.exists lower)
    by_contra! lt
    obtain ⟨w,hw,low⟩ := (hits.and_eventually (gt_mem_nhds lt)).exists
    exact (csInf_le (show BddBelow B from ⟨t,lower⟩) hw).not_gt low
  exact ⟨(⟨A.P,A.pin.listed⟩,rev,a,q),congrArg (point K rev) eq⟩

end
end Tame.Ray.Box.Mixed
end

/-! ## FlatLimitSides -/
section

/-!
# One supporting contact and a prescribed point

For a fixed point P, the lines through P with a one-sided planar
contact away from P form a countable family. Apply the two-point
support comparison with one slot held constant. This also works at
contacts of arbitrarily high order.
-/
namespace Tame.Ray.Box.FlatLimit
open Set Filter Topology TopologicalSpace Rear Rear.Sides
noncomputable section
variable {K : Knot} {H : Set Space} {P : Space} {t : ℝ}

abbrev TestIndex := Fin 3 × (Fin 3 → Bool) × (Fin 3 → Bool) × ↥(countableBasis ℝ)

def supporting (X Y : ℝ → Space) (j : TestIndex) : Set (Set Space) :=
  {L | ∃ s ∈ j.2.2.2.val, X s j.1 < Y s j.1 ∧
    (∀ q ∈ j.2.2.2.val, Tests j.1 j.2.1 j.2.2.1 (X s) (Y s) (X q) (Y q)) ∧
    L = axisLine (X s) (Y s - X s)}

theorem small (X Y : ℝ → Space) : (⋃ j, supporting X Y j).Countable := by
  letI : Countable (countableBasis ℝ) := (countable_countableBasis _).to_subtype
  apply countable_iUnion
  intro j
  apply Set.Subsingleton.countable
  rintro _ ⟨p,hp,lt,tp,rfl⟩ _ ⟨q,hq,lt',tq,rfl⟩
  exact Sides.compare lt lt' (tp q hq) (tq p hp)

theorem cover {X Y : ℝ → Space} {i : Fin 3} {u v : Fin 3 → Bool}
    (lt : X t i < Y t i) (near : ∀ᶠ s in 𝓝 t, Tests i u v (X t) (Y t) (X s) (Y s)) :
    axisLine (X t) (Y t - X t) ∈ ⋃ j, supporting X Y j := by
  obtain ⟨U,hu,p,sub⟩ := (isBasis_countableBasis ℝ).exists_closure_subset near
  exact mem_iUnion.mpr ⟨(i,u,v,⟨U,hu⟩),t,p,lt,fun _ m => sub (subset_closure m),rfl⟩

def supportLines (K : Knot) (P : Space) :=
  (⋃ j, supporting (fun _ => P) K.curve j) ∪ (⋃ j, supporting K.curve (fun _ => P) j)

theorem weak_mem (A : PlaneEquation H) (hp : P ∈ H) (ne : P ≠ K.curve t)
    (h : WeakPlaneSide K H P t) :
    axisLine P (K.curve t - P) ∈ supportLines K P := by
  obtain ⟨i,hi⟩ : ∃ i, P i ≠ K.curve t i := by
    by_contra! e
    exact ne (by ext j; exact e j)
  have ci : Continuous (fun s : ℝ => K.curve s i) :=
    (coord i).continuous_of_finiteDimensional.comp K.continuous
  rcases hi.lt_or_gt with lt|lt
  · left
    choose v hv using fun k => transfer A hp ne h (form i k P (K.curve t)) _ rfl (equal i k _ _ lt)
    apply cover (X := fun _ => P) (Y := K.curve) (u := fun _ => true) (v := v) lt
    filter_upwards [(ci.tendsto t).eventually_const_lt lt,eventually_all.mpr hv] with s hs sig
    exact ⟨hs,lt,fun k => ⟨by simp [sign],sig k⟩⟩
  right
  have a : P ∈ axisLine (K.curve t) (P - K.curve t) := Submodule.subset_span (mem_singleton _)
  have b : K.curve t ∈ axisLine (K.curve t) (P - K.curve t) := by simp [axisLine]
  rw [chord_line a b ne]
  choose u hu using fun k => transfer A hp ne h (form i k (K.curve t) P) _ (equal i k _ _ lt) rfl
  apply cover (X := K.curve) (Y := fun _ => P) (u := u) (v := fun _ => true) lt
  filter_upwards [(ci.tendsto t).eventually_lt_const lt,eventually_all.mpr hu] with s hs sig
  exact ⟨lt,hs,fun k => ⟨sig k,by simp [sign,equal i k _ _ lt]⟩⟩

theorem countable_sections (K : Knot) (H : Set Space) :
    {I | SectionInterval K H I}.Countable := by
  let f (q : ℚ) := connectedComponentIn (range K.curve ∩ H) (K.curve q)
  apply (countable_range f).mono
  intro I h
  have hh : SectionInterval K H I := h
  obtain ⟨s,_,e,_,non⟩ := hh
  let C := connectedComponentIn (K.curve ⁻¹' H) s
  have diff : ¬ C.Subsingleton := fun sub => non (e.symm ▸ sub.image _)
  obtain ⟨u,hu,v,hv,ne⟩ := not_subsingleton_iff.mp diff
  have pick (a b : ℝ) (ha : a ∈ C) (hb : b ∈ C) (lt : a < b) : I ∈ range f := by
    obtain ⟨q,l,r⟩ := exists_rat_btwn lt
    have hq : (q : ℝ) ∈ C := isPreconnected_connectedComponentIn.ordConnected.out ha hb ⟨l.le,r.le⟩
    have hit : K.curve q ∈ I := by rw [e]; exact mem_image_of_mem _ hq
    exact ⟨q,(SectionInterval.join h hit).symm⟩
  exact ne.lt_or_gt.elim (pick u v hu hv) (pick v u hv hu)

end
end Tame.Ray.Box.FlatLimit
end

/-! ## FlatLimitAvoid -/
section

/-!
# Every section contact straddles a generic line through an endpoint

For each candidate P, exclude its supporting lines and its lines to
the two ends of every nontrivial section. The resulting countable set
is fixed before the scale array is chosen.
-/
namespace Tame.Ray.Box.FlatLimit
open Set Filter Topology Rear
noncomputable section
variable {K : Knot} {H I : Set Space} {P : Space} {t : ℝ}

def exclusions (K : Knot) : Set (Set Space) :=
  ⋃ P ∈ Mixed.endpoints K, supportLines K P ∪
    ⋃ H ∈ Support.planes K, ⋃ I ∈ {I | SectionInterval K H I},
      (fun Y => axisLine P (Y-P)) '' (I ∩ K.activeImage H)

theorem countable_exclusions (K : Knot) : (exclusions K).Countable := by
  apply (Mixed.countable_endpoints K).biUnion
  intro P _
  apply Countable.union ((small _ _).union (small _ _))
  apply (Support.countable_planes K).biUnion
  intro H hp
  apply (countable_sections K H).biUnion
  intro I hi
  exact (section_active_finite hp hi).countable.image _

theorem straddles {B U : Space}
    (away : axisLine B U ∉ exclusions K) (hp : P ∈ Mixed.endpoints K)
    (listed : H ∈ Support.planes K) (hi : SectionInterval K H I)
    (plane : P ∈ H) (off : P ∉ I) (hit : K.curve t ∈ I)
    (p : P ∈ axisLine B U) (x : K.curve t ∈ axisLine B U) :
    Straddles K H P t := by
  have ne : P ≠ K.curve t := fun e => off (e.symm ▸ hit)
  by_contra fail
  apply away
  rw [← chord_line p x ne]
  apply mem_biUnion hp
  rcases active_or_weak (listed_closed listed) (hi.on_plane hit) fail with active|weak
  · right
    exact mem_biUnion listed (mem_biUnion (show I ∈ {I | SectionInterval K H I} from hi)
      ⟨_,⟨hit,active⟩,rfl⟩)
  obtain ⟨A⟩ := plane_equation (K := K) ⟨H,listed⟩
  exact Or.inl (weak_mem A plane ne weak)

theorem both (hi : SectionInterval K H I) (hit : K.curve t ∈ I)
    (h : Straddles K H P t) {X : Space →ₗ[ℝ] ℝ} (eq : X (K.curve t - P) = 0)
    (non : ∃ C ∈ H, X (C-P) ≠ 0) :
    (∃ᶠ e in 𝓝 t, K.curve e ∈ I ∧ X (K.curve e - P) < 0) ∧
    (∃ᶠ e in 𝓝 t, K.curve e ∈ I ∧ 0 < X (K.curve e - P)) := by
  have near := hi.near hit h.1
  constructor
  · intro bad
    obtain ⟨e,⟨mem,no⟩,_,neg⟩ := (h.2 X eq non _ (near.and bad)).1
    exact no ⟨mem,neg⟩
  intro bad
  obtain ⟨e,⟨mem,no⟩,_,pos⟩ := (h.2 X eq non _ (near.and bad)).2
  exact no ⟨mem,pos⟩

end
end Tame.Ray.Box.FlatLimit
end

/-! ## FlatLimitGeometry -/
section

/-!
# Straddling of the anchor and the rear at a collinear limit

All exclusions are specified before choosing the scales. The rear
point is lifted strictly between the two limiting marked times.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}

structure FlatGeometry (A : ScaleArray K L) (P U : Space) (u : Fin 6 → ℝ)
    (f : ℝ) (l : LineParam) (D X : Space →ₗ[ℝ] ℝ) : Prop where
  good : through K l ∉ rationalLines K
  line : ∀ B ∈ A.P, X (B-P) = 0 → B ∈ through K l
  first : K.curve (u 0) ∈ A.I
  rear : K.curve f ∈ A.J
  lift : f ∈ uIcc (u 2) (u 3)
  anchor : Straddles K A.P P (u 0)
  back : Straddles K A.P P f
  norm : D U = 1
  lateral : X U = 0
  non : ∃ C ∈ A.P, X (C-P) ≠ 0
  ax : X (K.curve (u 0)-P) = 0
  wx : X (K.curve f-P) = 0
  behind : D (K.curve f-P) < 0

private theorem short_rear {B U W : Space} {a : ℝ} {D : Space →ₗ[ℝ] ℝ}
    (d : D U = 1) (lt : 1 < a) (w : W ∈ axisLine B U)
    (clear : B + a • U ∉ segment ℝ (B+U) W) :
    D (W - (B + a • U)) < 0 := by
  obtain ⟨b,eq⟩ := Submodule.mem_span_singleton.mp w
  have e : W = B + b • U := by rw [eq,add_sub_cancel]
  rw [e] at clear ⊢
  simp only [add_sub_add_left_eq_sub,map_sub,map_smul,smul_eq_mul,d,mul_one,sub_neg]
  exact lt_of_not_ge fun ab => clear (axis_inside lt ab)

theorem Coherent.flat_geometry (c : Coherent A E rev P r v u)
    (ep : P ∈ endpoints K) (oi : P ∉ A.I) (oj : P ∉ A.J)
    (flat : transverse r.W r.Z rev ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z p})
    {l : LineParam} (eq : through K l = axisLine r.A (longitudinal r.A r.W r.Z p))
    (away : through K l ∉ FlatLimit.exclusions K) (good : through K l ∉ rationalLines K) :
    ∃ f D X, FlatGeometry A P (longitudinal r.A r.W r.Z p) u f l D X := by
  let U := longitudinal r.A r.W r.Z p
  have fix : P = r.A + r.a • U := r.fixed_position c.fixed
  have pa : P ∈ axisLine r.A U := by
    change P - r.A ∈ Submodule.span ℝ {U}
    rw [fix,add_sub_cancel_left]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have ca := c.contacts.1
  have ai : r.A ∈ A.I := A.left_closed.mem_of_tendsto
    r.ca (Eventually.of_forall fun _ => c.anchors _)
  have hit : K.curve (u 0) ∈ A.I := ca.symm ▸ ai
  obtain ⟨f,mem,ef⟩ := c.rear.rear
  have fj : K.curve f ∈ A.J := ef.symm ▸ c.rear.inside c.rear.rear
  rw [eq] at away
  have sa := FlatLimit.straddles away ep A.pin.listed A.pin.left c.planeP oi hit pa
    (by rw [ca]; simp [axisLine])
  have w : r.W ∈ axisLine r.A U := (flat_axis flat).1
  have sf := FlatLimit.straddles away ep A.pin.listed A.pin.right c.planeP oj fj pa (ef.symm ▸ w)
  obtain ⟨D,d⟩ := Module.Projective.exists_dual_eq_one ℝ r.nonzero
  have hu : E.H U = 0 := by
    have h := E.diff (A.pin.left.on_plane ai) c.planeP
    rw [fix,add_sub_cancel_left,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (zero_lt_one.trans r.order.1).ne'
  obtain ⟨X,xu,non,ker⟩ := E.lateral c.planeP hu r.nonzero
  have line (Y) (y : Y ∈ A.P) (x : X (Y-P) = 0) : Y ∈ through K l := by
    rw [eq]
    change Y - r.A ∈ Submodule.span ℝ {U}
    rw [← sub_add_sub_cancel Y P r.A]
    exact Submodule.add_mem _ (ker _ (E.diff c.planeP y) x) pa
  have zero (Y) (y : Y ∈ axisLine r.A U) : X (Y-P) = 0 := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp y
    rw [fix,← sub_sub,← ha,map_sub,map_smul,map_smul,xu,smul_zero,smul_zero,sub_zero]
  refine ⟨f,D,X,good,line,hit,fj,mem,sa,sf,d,xu,non,zero _ (by rw [ca]; simp [axisLine]),
    zero _ (ef.symm ▸ w),?_⟩
  have blend : r.A + U ∈ segment ℝ r.W r.Z := by
    unfold U longitudinal
    rw [add_sub_cancel]
    exact ⟨1-p,p,(sub_pos.mpr c.hs).le,c.hp.le,sub_add_cancel _ _,rfl⟩
  rw [ef,fix]
  exact short_rear d r.order.1 w (fix ▸ c.rear.clear _ blend _ c.rear.rear)

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## FlatLimitBracket -/
section

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {P : Space} {u : Fin 6 → ℝ}

structure FlatBracket (A : ScaleArray K L) (P : Space) (u : Fin 6 → ℝ)
    (w g ep en : ℝ) (l : LineParam) (D X : Space →ₗ[ℝ] ℝ) : Prop where
  good : through K l ∉ rationalLines K
  line : ∀ B ∈ A.P, X (B-P) = 0 → B ∈ through K l
  fixed : K.curve (u 5) = P
  axis : AxisContact K.curve D X P w g 0
  rear : ∀ f ∈ uIcc w g, K.curve f ∈ A.J
  pos : K.curve ep ∈ A.I ∧ 0 < X (K.curve ep-P)
  neg : K.curve en ∈ A.I ∧ X (K.curve en-P) < 0
  ax : X (K.curve (u 1)-P) = 0
  bx : X (K.curve (u 4)-P) = 0
  va : 0 < D (K.curve (u 1)-P)
  vb : D (K.curve (u 1)-P) < D (K.curve (u 4)-P)
  order : ∀ᶠ q : ℝ × ℝ in 𝓝 (u 1,u 4), ∀ f ∈ uIcc w g,
    FiveOrder ![ep,q.1,f,q.2,u 5] ∧ FiveOrder ![en,q.1,f,q.2,u 5]

end
end Tame.Ray.Box.Mixed.Sweep
end

/-! ## FlatLimitOrder -/
section

/-!
# Uniform order of independently perturbed contacts

A strict order at the limit is open. Work with an actual product
neighborhood so that the middle and the last moving contact need not
come from the same sample.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology ScaleArray.Sweep Rear Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P U : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {f : ℝ} {l : LineParam} {D X : Space →ₗ[ℝ] ℝ}

theorem FlatGeometry.bracket (h : FlatGeometry A P U u f l D X)
    (ord : FiveOrder ![u 0,u 1,f,u 4,u 5]) (fixed : K.curve (u 5) = P)
    (ax : X (K.curve (u 1)-P) = 0) (bx : X (K.curve (u 4)-P) = 0)
    (va : 0 < D (K.curve (u 1)-P)) (vb : D (K.curve (u 1)-P) < D (K.curve (u 4)-P)) :
    ∃ w g ep en, FlatBracket A P u w g ep en l D X := by
  let F (s : ℝ × ℝ × (ℝ × ℝ)) : Fin 5 → ℝ := ![s.1,s.2.2.1,s.2.1,s.2.2.2,u 5]
  have cf : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  have near := (cf.tendsto (u 0,f,u 1,u 4)).eventually ord.stable
  rw [nhds_prod_eq,nhds_prod_eq] at near
  obtain ⟨I,hi,Q,hq,sub⟩ := mem_prod_iff.mp near
  obtain ⟨J,hj,V,hv,sub'⟩ := mem_prod_iff.mp hq
  obtain ⟨neg,pos⟩ := FlatLimit.both A.pin.left h.first h.anchor h.ax h.non
  obtain ⟨ep,pe,pi⟩ := (pos.and_eventually (show ∀ᶠ y in 𝓝 (u 0), y ∈ I from hi)).exists
  obtain ⟨en,ne,ni⟩ := (neg.and_eventually (show ∀ᶠ y in 𝓝 (u 0), y ∈ I from hi)).exists
  have behind : ∀ᶠ s in 𝓝 f, D (K.curve s - P) < 0 :=
    ((D.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)).tendsto f
      ).eventually_lt_const h.behind
  obtain ⟨a,b,ab,small⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hj ((A.pin.right.near h.rear h.back.1).and behind))
  obtain ⟨⟨w,hw,_,xw⟩,g,hg,_,xg⟩ := h.back.2 X h.wx h.non (Ioo a b) (Ioo_mem_nhds ab.1 ab.2)
  have all := (ordConnected_Ioo.uIcc_subset hw hg).trans small
  refine ⟨w,g,ep,en,h.good,h.line,fixed,⟨mem_uIoo_of_lt xw xg,fun _ hy _ => (all hy).2.2⟩,
    fun _ hy => (all hy).2.1,pe,ne,ax,bx,va,vb,?_⟩
  filter_upwards [hv] with q hq'
  intro y hy
  have tmp : (y,q) ∈ Q := sub' ⟨(all hy).1,hq'⟩
  exact ⟨sub (show (ep,y,q) ∈ I ×ˢ Q from ⟨pi,tmp⟩),
    sub (show (en,y,q) ∈ I ×ˢ Q from ⟨ni,tmp⟩)⟩

end
end Tame.Ray.Box.Mixed.Sweep
end

end
