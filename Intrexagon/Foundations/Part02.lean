module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Path
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma
public import Intrexagon.Foundations.Part01

@[expose] public section

/-! ## FacetDegree -/
section

/-!
# Number of nonzero coordinates at a double point

At the end of a face pair one point belongs to an open edge and
the other to an open triangle. Away from all coordinate zeros the
supports determine both triangles.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x : (V → ℝ) × (V → ℝ)}

private theorem coeffs_full_core {z : V → ℝ} (hz : z ∈ K.core S)
    (full : ∀ i ∈ S, z i ≠ 0) : coeffs z = S := by
  ext i
  rw [coeffs_mem]
  exact ⟨fun n => by_contra (fun out => n (hz.2 _ out)),full i⟩

private theorem coeffs_partial_core {z : V → ℝ} (hz : z ∈ K.core S)
    (hs : S.card = 3) (some : ∃ i ∈ S, z i = 0 ∧ ∀ j ∈ S, j ≠ i → z j ≠ 0) :
    (coeffs z).card = 2 := by
  obtain ⟨i,hi,zero,rest⟩ := some
  have eq : coeffs z = S.erase i := by
    ext j
    rw [coeffs_mem,Finset.mem_erase]
    exact ⟨fun n => ⟨fun e => n (e.symm ▸ zero),by_contra (fun out => n (hz.2 _ out))⟩,
      fun h => rest j h.2 h.1⟩
  rw [eq,Finset.card_erase_of_mem hi,hs]

theorem pair_full_support (hx : x ∈ facePair K v S T)
    (missing : ¬ ((∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0))) :
    coeffs x.1 = S ∧ coeffs x.2 = T :=
  ⟨coeffs_full_core hx.1 (fun i hi e => missing (.inl ⟨i,hi,e⟩)),
    coeffs_full_core hx.2.1 (fun i hi e => missing (.inr ⟨i,hi,e⟩))⟩

theorem pair_support_count (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (missing : (∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0)) :
    ((coeffs x.1).card = 2 ∧ (coeffs x.2).card = 3) ∨
    ((coeffs x.1).card = 3 ∧ (coeffs x.2).card = 2) := by
  rcases missing with ⟨i,hi,z⟩|⟨i,hi,z⟩
  · obtain ⟨l,r⟩ := left_zero gen ok hs ht hx hi z
    exact .inl ⟨coeffs_partial_core hx.1 hs ⟨i,hi,z,l⟩,by rw [coeffs_full_core hx.2.1 r,ht]⟩
  obtain ⟨r,l⟩ := left_zero gen ok.flip ht hs (flip_pair hx) hi z
  exact .inr ⟨by rw [coeffs_full_core hx.1 l,hs],coeffs_partial_core hx.2.1 ht ⟨i,hi,z,r⟩⟩

end
end WeakSakuma.Position
end
end

/-! ## PairDirection -/
section

/-! # Feasible motions of two intersecting triangles

There are six barycentric weights, two mass equations and three equations
for coincident images. The kernel supplies a nonzero simultaneous motion.
At a point with positive barycentric weights, both directions are feasible.
Choose the sign in the kernel itself, before extending by zero.
-/

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower Module Topology Filter
noncomputable section
variable {V : Type} [Fintype V] {v : V → R3} {K : Tower.Complex V}
    {S T : Finset V} {x : (V → ℝ) × (V → ℝ)}

theorem motion_combine (v : V → R3) (x y : V → ℝ) (r : ℝ) :
    combine v (x + r • y) = combine v x + r • combine v y := by
  simpa only [one_smul] using mix_combine v 1 r x y

theorem near_core {u z : V → ℝ} {U : Set ℝ} (pre : present K S) (hz : z ∈ K.core S)
    (sub : supported S u) (mass : ∑ i, u i = 0)
    (sign : ∀ i ∈ S, z i = 0 → ∀ t ∈ U, 0 ≤ t * u i) :
    ∀ᶠ t : ℝ in 𝓝[U] 0, z + t • u ∈ K.core S := by
  have ge : ∀ᶠ t : ℝ in 𝓝[U] 0, ∀ i, 0 ≤ z i + t * u i := by
    apply eventually_all.mpr
    intro i
    by_cases h : z i = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h,zero_add]
      by_cases hi : i ∈ S
      · exact sign i hi h t ht
      simp [sub i hi]
    have c : Continuous (fun t : ℝ => z i + t * u i) := by fun_prop
    have p := lt_of_le_of_ne (K.nonneg _ hz.1 i) (Ne.symm h)
    exact (c.continuousWithinAt.eventually (lt_mem_nhds (by simpa using p))).mono fun _ ht => ht.le
  obtain ⟨w,hw,full⟩ := pre
  apply ge.mono
  intro t ht
  have off : supported S (z + t • u) := fun i hi => by simp [hz.2 i hi,sub i hi]
  refine ⟨K.face _ hw _ ht ?_ (fun i hi => off i (fun mem => full i mem hi)),off⟩
  simp [Finset.sum_add_distrib,← Finset.mul_sum,mass,K.total z hz.1]

/-- If every coordinate except possibly i is positive, the ith one can
increase. Choose the sign of a kernel vector at i. Equality would force
the whole pair to be stationary by transversality. -/
theorem grow (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    {i : V} (hi : i ∈ S) (l : ∀ j ∈ S, j ≠ i → x.1 j ≠ 0) (r : ∀ j ∈ T, x.2 j ≠ 0) :
    ∃ y ∈ facePair K v S T, x.1 i < y.1 i := by
  classical
  let extend (A : Finset V) : (↥A → ℝ) →ₗ[ℝ] (V → ℝ) :=
    LinearMap.pi fun i => if h : i ∈ A then LinearMap.proj (⟨i,h⟩ : ↥A) else 0
  have sub (A : Finset V) (u : ↥A → ℝ) : supported A (extend A u) :=
    fun i hi => by simp [extend,hi]
  have retract (A : Finset V) (u : ↥A → ℝ) (zero : extend A u = 0) : u = 0 := by
    funext i
    simpa [extend,i.property] using congrFun zero i.val
  let M : ((↥S → ℝ) × (↥T → ℝ)) →ₗ[ℝ] R3 × ℝ × ℝ := {
    toFun := fun u => (combine v (extend S u.1) - combine v (extend T u.2),
      ∑ i, extend S u.1 i, ∑ i, extend T u.2 i)
    map_add' := by
      intro a b
      simp [combine,add_smul,Finset.sum_add_distrib,add_sub_add_comm]
    map_smul' := by
      intro a b
      simp [combine,mul_smul,Finset.smul_sum,Finset.mul_sum,smul_sub] }
  obtain ⟨d,hd,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) (by norm_num [finrank_prod,finrank_pi,R3,hs,ht]))
  obtain ⟨u,hu,nu,sg⟩ : ∃ u ∈ LinearMap.ker M, u ≠ 0 ∧ 0 ≤ u.1 ⟨i,hi⟩ := by
    rcases le_total 0 (d.1 ⟨i,hi⟩) with h|h
    · exact ⟨d,hd,ne,h⟩
    exact ⟨-d,(LinearMap.ker M).neg_mem hd,neg_ne_zero.mpr ne,neg_nonneg.mpr h⟩
  let w : (V → ℝ) × (V → ℝ) := (extend S u.1,extend T u.2)
  have nw : w ≠ 0 := fun e =>
    nu (Prod.ext (retract S _ (congrArg Prod.fst e)) (retract T _ (congrArg Prod.snd e)))
  have p : 0 ≤ w.1 i := by simpa [w,extend,hi] using sg
  have e := LinearMap.mem_ker.mp hu
  have a := near_core (U := Ioi 0) ok.1 hx.1 (sub S u.1) (congrArg (fun x => x.2.1) e)
    (fun j hj z t ht => mul_nonneg (le_of_lt ht)
      ((show i = j from Eq.symm (by_contra fun ne => l j hj ne z)) ▸ p))
  have b := near_core (U := Ioi 0) ok.2.1 hx.2.1 (sub T u.2) (congrArg (fun x => x.2.2) e)
    (fun j hj z => (r j hj z).elim)
  obtain ⟨t,pos,h₁,h₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (a.and b)).exists
  have mem : x + t • w ∈ facePair K v S T := by
    refine ⟨h₁,h₂,?_⟩
    have move : combine v w.1 = combine v w.2 := sub_eq_zero.mp (congrArg Prod.fst e)
    change combine v (x.1 + t • w.1) = combine v (x.2 + t • w.2)
    rw [motion_combine,motion_combine,hx.2.2,move]
  refine ⟨_,mem,lt_of_le_of_ne (le_add_of_nonneg_right (mul_nonneg pos.le p)) ?_⟩
  intro eq
  exact (smul_ne_zero pos.ne' nw) (add_eq_left.mp (pair_eq gen ok hs ht hi hx mem eq).symm)

end
end WeakSakuma.Position
end
end

/-! ## TriangleInterval -/
section

/-! # Nondegeneracy of a transverse triangle pair

An endpoint maximizes some coordinate, since the two masses agree.
That coordinate can increase whenever all the others are positive.
In particular, if one coordinate vanishes it can increase.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower Topology Filter
noncomputable section
variable {V : Type} [Fintype V] {W : Set V} {v : V → R3}
    {K : Tower.Complex V} {S T : Finset V} {x a b : (V → ℝ) × (V → ℝ)}

omit [Fintype V] in
private theorem coord {i : V} (m : x ∈ segment ℝ a b) :
    x.1 i ∈ uIcc (a.1 i) (b.1 i) := by
  obtain ⟨s,t,u,w,p,rfl⟩ := m
  rw [← segment_eq_uIcc]
  exact ⟨s,t,u,w,p,rfl⟩

theorem pair_endpoints (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (eq : facePair K v S T = segment ℝ a b) :
    (x = a ∨ x = b) ↔ (∃ i ∈ S, x.1 i = 0) ∨ (∃ i ∈ T, x.2 i = 0) := by
  have ha : a ∈ facePair K v S T := by rw [eq]; exact left_mem_segment ..
  have hb : b ∈ facePair K v S T := by rw [eq]; exact right_mem_segment ..
  constructor
  · intro e
    by_contra! full
    obtain ⟨z,hz,e'⟩ : ∃ z ∈ facePair K v S T, facePair K v S T = segment ℝ x z :=
      e.elim (fun h => ⟨b,hb,by rw [h,eq]⟩) (fun h => ⟨a,ha,by rw [h,eq,segment_symm]⟩)
    obtain ⟨i,hi,le⟩ := Finset.exists_le_of_sum_le (f := z.1) (g := x.1)
      (Finset.card_pos.mp (show 0 < S.card by rw [hs]; decide))
      ((K.mass_one _ hz.1).trans (K.mass_one _ hx.1).symm).le
    obtain ⟨y,hy,gt⟩ := grow gen ok hs ht hx hi (fun j m _ => full.1 j m) full.2
    have w := coord (i := i) (show y ∈ segment ℝ x z by rwa [← e'])
    exact gt.not_ge (by rw [uIcc_of_ge le] at w; exact w.2)
  have zero_end {S T : Finset V} {x a b : (V → ℝ) × (V → ℝ)}
      (ok : admissible K W S T) (s : S.card = 3) (t : T.card = 3)
      (hx : x ∈ facePair K v S T) (ha : a ∈ facePair K v S T) (hb : b ∈ facePair K v S T)
      (m : x ∈ segment ℝ a b) (z : ∃ i ∈ S, x.1 i = 0) : x = a ∨ x = b := by
    obtain ⟨i,hi,zero⟩ := z
    rcases mem_uIcc.mp (coord (i := i) m) with h|h
    · exact .inl (pair_eq gen ok s t hi hx ha ((zero.trans_le (K.nonneg _ ha.1.1 i)).antisymm h.1))
    exact .inr (pair_eq gen ok s t hi hx hb ((zero.trans_le (K.nonneg _ hb.1.1 i)).antisymm h.1))
  have m : x ∈ segment ℝ a b := by rwa [← eq]
  rintro (z|z)
  · exact zero_end ok hs ht hx ha hb m z
  refine Or.imp (fun e => Prod.swap_injective e) (fun e => Prod.swap_injective e) ?_
  apply zero_end ok.flip ht hs (flip_pair hx) (flip_pair ha) (flip_pair hb) _ z
  obtain ⟨s,t,u,v,w,rfl⟩ := m
  exact ⟨s,t,u,v,w,rfl⟩

theorem pair_not_singleton (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (eq : facePair K v S T = segment ℝ a a) : False := by
  have ha : a ∈ facePair K v S T := by rw [eq]; exact left_mem_segment ..
  have all : ∀ x ∈ facePair K v S T, x = a := by simp [eq,segment_same]
  rcases (pair_endpoints gen ok hs ht ha eq).mp (.inl rfl) with ⟨i,hi,z⟩|⟨i,hi,z⟩
  · obtain ⟨l,r⟩ := left_zero gen ok hs ht ha hi z
    obtain ⟨y,hy,lt⟩ := grow gen ok hs ht ha hi l r
    exact lt.ne (congrArg (fun t => t.1 i) (all _ hy).symm)
  obtain ⟨l,r⟩ := left_zero gen ok.flip ht hs (flip_pair ha) hi z
  obtain ⟨y,hy,lt⟩ := grow gen ok.flip ht hs (flip_pair ha) hi l r
  exact lt.ne (congrArg (fun t => t.2 i) (all _ (flip_pair hy)).symm)

end
end WeakSakuma.Position
end
end

/-! ## CompactSegment -/
section

/-!
# Compact convex sets with an injective linear coordinate

The extrema determine the two endpoints, possibly equal. Interpolating
in the coordinate and using injectivity recovers every point of the set.
-/

@[expose] public section
namespace WeakSakuma.Position
open Set

theorem compact_segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}
    (ne : B.Nonempty) (co : IsCompact B) (cv : Convex ℝ B)
    (L : E →L[ℝ] ℝ) (inj : Set.InjOn L B) :
    ∃ x y, B = segment ℝ x y := by
  obtain ⟨x,hx,lo⟩ := co.exists_isMinOn ne L.continuous.continuousOn
  obtain ⟨y,hy,hi⟩ := co.exists_isMaxOn ne L.continuous.continuousOn
  refine ⟨x,y,Set.Subset.antisymm ?_ (cv.segment_subset hx hy)⟩
  intro z hz
  have mem : L z ∈ segment ℝ (L x) (L y) := by
    rw [segment_eq_Icc (lo hy)]
    exact ⟨lo hz,hi hz⟩
  obtain ⟨u,v,hu,hv,total,eq⟩ := mem
  exact ⟨u,v,hu,hv,total,inj (cv hx hy hu hv total) hz (by rw [map_add,map_smul,map_smul,eq])⟩

end WeakSakuma.Position
end
end

/-! ## FaceSegments -/
section

/-!
# The segments through a point of the double locus

Only pairs of full triangles are indexed. In the interior of a segment
the two sets of positive coordinates recover its label uniquely.
At an endpoint their sizes are two and three in some order. Hence
exactly two labels occur there and both segments end there.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {B : Set (Coords V)}

def blocks (K : Tower.Complex V) (B : Set (Coords V)) : Set (Finset V × Finset V) :=
  {P | ∃ x ∈ B, P ∈ stations K x}

abbrev Pieces (K : Tower.Complex V) (B : Set (Coords V)) := ↥(blocks K B)

namespace CollisionData
variable (h : CollisionData K v W B)

theorem info (j : Pieces K B) (d : CollisionData K v W B) :
    admissible K W j.val.1 j.val.2 ∧ j.val.1.card = 3 ∧ j.val.2.card = 3 ∧
    (facePair K v j.val.1 j.val.2).Nonempty ∧ facePair K v j.val.1 j.val.2 ⊆ B := by
  obtain ⟨x,hx,p⟩ := j.property
  obtain ⟨ok,a,b⟩ := d.valid x hx _ p
  exact ⟨ok,p.1.1,p.2.1,⟨x,a⟩,b⟩

include h in
theorem station_iff (j : Pieces K B) (x : Coords V) (hx : x ∈ B) :
    j.val ∈ stations K x ↔ x ∈ facePair K v j.val.1 j.val.2 := by
  refine ⟨fun st => (h.valid x hx _ st).2.1,fun m => ?_⟩
  obtain ⟨ok,s,t,_⟩ := h.info j
  refine ⟨⟨s,?_,ok.1⟩,⟨t,?_,ok.2.1⟩⟩
  · intro i hi
    exact by_contra fun a => (coeffs_mem.mp hi) (m.1.2 _ a)
  · intro i hi
    exact by_contra fun a => (coeffs_mem.mp hi) (m.2.1.2 _ a)

include h in
theorem incident_count {x : Coords V} (hx : x ∈ B) :
    {j : Pieces K B | x ∈ facePair K v j.val.1 j.val.2}.ncard = (stations K x).ncard :=
  Set.ncard_congr (fun j _ => j.val)
    (fun j hj => (h.station_iff j x hx).mpr hj) (fun _ _ _ _ => Subtype.ext)
    (fun p hp => ⟨⟨p,x,hx,hp⟩,(h.valid x hx _ hp).2.1,rfl⟩)

theorem pieces_exist (d : CollisionData K v W B) :
    ∃ a b : Pieces K B → Coords V, ∀ j,
      facePair K v j.val.1 j.val.2 = segment ℝ (a j) (b j) := by
  have piece (j : Pieces K B) :
      ∃ x y, facePair K v j.val.1 j.val.2 = segment ℝ x y := by
    obtain ⟨ok,s,t,ne,_⟩ := d.info j
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < j.val.1.card by rw [s]; decide)
    let L : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact compact_segment ne (facePair_compact K v _ _) (facePair_convex v ok.1 ok.2.1)
      (L.comp (ContinuousLinearMap.fst ℝ _ _)) (fun _ hx _ hy eq => pair_eq d.generic ok s t hi hx hy eq)
  choose a b hab using piece
  exact ⟨a,b,hab⟩

end CollisionData

structure Decomposition (K : Tower.Complex V) (v : V → R3) (W : Set V) (B : Set (Coords V)) where
  data : CollisionData K v W B
  a : Pieces K B → Coords V
  b : Pieces K B → Coords V
  seg : ∀ j, facePair K v j.val.1 j.val.2 = segment ℝ (a j) (b j)

namespace Decomposition
variable (D : Decomposition K v W B)

theorem cover : B = ⋃ j, segment ℝ (D.a j) (D.b j) := by
  simp_rw [← D.seg]
  refine subset_antisymm ?_ (iUnion_subset fun j => (D.data.info j).2.2.2.2)
  intro x hx
  obtain ⟨p,hp⟩ := D.data.near x hx
  exact mem_iUnion.mpr ⟨⟨p,x,hx,hp⟩,(D.data.valid x hx p hp).2.1⟩

theorem ne (j) : D.a j ≠ D.b j := by
  obtain ⟨ok,s,t,_⟩ := D.data.info j
  exact fun e => pair_not_singleton D.data.generic ok s t ((D.seg j).trans (by rw [e]))

theorem meet (i j) (diff : i ≠ j) (x) (hi : x ∈ segment ℝ (D.a i) (D.b i))
    (hj : x ∈ segment ℝ (D.a j) (D.b j)) : x = D.a i ∨ x = D.b i := by
  rw [← D.seg] at hi hj
  obtain ⟨ok,s,t,_,sub⟩ := D.data.info i
  apply (pair_endpoints D.data.generic ok s t hi (D.seg i)).mpr
  by_contra h
  obtain ⟨a,b⟩ := pair_full_support hi h
  obtain ⟨p,q⟩ := (D.data.station_iff j _ (sub hi)).mpr hj
  apply diff
  apply Subtype.ext
  exact Prod.ext (Finset.eq_of_subset_of_card_le (a ▸ p.2.1) (p.1.trans s.symm).le)
    (Finset.eq_of_subset_of_card_le (b ▸ q.2.1) (q.1.trans t.symm).le)

theorem neighbor (i) (x : Coords V) (edge : x = D.a i ∨ x = D.b i) :
    ∃ j, j ≠ i ∧ (x = D.a j ∨ x = D.b j) ∧
      ∀ k, x = D.a k ∨ x = D.b k → k = i ∨ k = j := by
  have incl (j) (h : x = D.a j ∨ x = D.b j) : x ∈ segment ℝ (D.a j) (D.b j) :=
    h.elim (fun eq => eq.symm ▸ left_mem_segment ..) (fun eq => eq.symm ▸ right_mem_segment ..)
  have m := incl i edge
  rw [← D.seg] at m
  obtain ⟨ok,s,t,_,sub⟩ := D.data.info i
  have miss := (pair_endpoints D.data.generic ok s t m (D.seg i)).mp edge
  have count := D.data.count x (sub m) (pair_support_count D.data.generic ok s t m miss)
  let S := {j : Pieces K B | x ∈ facePair K v j.val.1 j.val.2}
  have n : S.ncard = 2 := (D.data.incident_count (sub m)).trans count
  have one : (S \ {i}).ncard = 1 := by rw [ncard_sdiff_singleton_of_mem (show i ∈ S from m),n]
  obtain ⟨j,eq⟩ := Set.ncard_eq_one.mp one
  have h : j ∈ S \ {i} := eq.symm ▸ mem_singleton _
  refine ⟨j,h.2,D.meet j i h.2 x ((D.seg j) ▸ h.1) (incl _ edge),fun k e => ?_⟩
  exact or_iff_not_imp_left.mpr fun ne =>
    (Set.ext_iff.mp eq k).mp ⟨show x ∈ facePair K v k.val.1 k.val.2 by rw [D.seg]; exact incl k e,ne⟩

end Decomposition
end
end WeakSakuma.Position
end
end

/-! ## CrossAlgebra -/
section

/-!
# Orientation of a crossing segment

If a nonzero displacement in the plane of u and v lies in the second
plane, the ordered scalar triple product of the two normals and the
displacement has a sign determined by the coefficient of v and the
oriented edge u. The length factor below uses the Euclidean sum of
squares, independently of the choice of norm for the topology.
-/
@[expose] public section
namespace WeakSakuma.Position
open Matrix
noncomputable section

def cross3 (u v : R3) : R3 :=
  (u.2.1*v.2.2 - u.2.2*v.2.1, u.2.2*v.1 - u.1*v.2.2, u.1*v.2.1 - u.2.1*v.1)

theorem axes_cross (x y : R3) : axes (cross3 x y) = axes x ⨯₃ axes y := rfl

def dot (u v : R3) : ℝ := axes u ⬝ᵥ axes v

theorem dot_pos {u : R3} (ne : u ≠ 0) : 0 < dot u u := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp
    (show axes u ≠ 0 from fun e => ne (axes_injective (e.trans (map_zero axes).symm)))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (axes u j))
    ⟨i,Finset.mem_univ i,mul_self_pos.mpr h⟩

theorem dot_combo (n x y : R3) (a b : ℝ) :
    dot n (a • x + b • y) = a * dot n x + b * dot n y := by
  simp only [dot,map_add,map_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem weighted_dot (s : ℝ) (x y z : R3) : dot (s • cross3 x y) z = s * vol x y z := by
  rw [vol_cycle,vol_cycle y z x,vol_axes,dot,map_smul,smul_dotProduct,axes_cross,dotProduct_comm]
  rfl

theorem plane_pairing (a b c : R3) (r s t : ℝ) :
    dot (r • cross3 a b) (s • a + t • c) = r * t * vol a b c := by
  have zero : vol a b a = 0 := by rw [vol_cycle,vol_repeat]
  rw [dot_combo,weighted_dot,weighted_dot,zero,mul_zero,mul_zero,zero_add,mul_left_comm t r,mul_assoc]

theorem cross3_swap (u v : R3) : cross3 v u = -cross3 u v := by
  apply axes_injective
  rw [map_neg,axes_cross,axes_cross,cross_anticomm]

theorem cross3_cycle (a b c : R3) : cross3 (c-b) (a-b) = cross3 (b-a) (c-a) := by
  apply axes_injective
  rw [axes_cross,axes_cross,← neg_sub b a,map_neg,← sub_sub_sub_cancel_right c b a,
    map_sub,map_sub,LinearMap.sub_apply,map_neg,map_neg,cross_self,neg_zero,sub_zero,cross_anticomm]

/-- In the product of the two frames, orthogonality leaves just one
nonzero term of the determinant. -/
theorem det_dot {D A B m n : R3} (md : dot m D = 0) (nd : dot n D = 0)
    (ma : dot m A = 0) :
    vol D A B * vol m n D = dot m B * -(dot n A * dot D D) := by
  let M (x y z : R3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![axes x,axes y,axes z]
  have det (x y z : R3) : (M x y z).det = vol x y z := by
    rw [vol_axes,triple_product_eq_det]
    rfl
  have product (i j : Fin 3) : (M m n D * (M D A B).transpose) i j =
      dot (![m,n,D] i) (![D,A,B] j) := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [mul_comm,← det,← det,← Matrix.det_transpose (M D A B),← Matrix.det_mul,
    Matrix.det_fin_three]
  simp [product,md,nd,ma]
  ring

/-- Contract the two cross products using the scalar quadruple product identity. -/
theorem cross3_motion (u v n : R3) (s r t : ℝ) {w : R3}
    (d : w = r • u + t • v) (flat : dot n w = 0) :
    t * vol (s • cross3 u v) n w = s * dot n u * dot w w := by
  have eq : r * dot n u + t * dot n v = 0 := by rw [← dot_combo,← d,flat]
  have norm : dot w w = r * dot w u + t * dot w v := by rw [← dot_combo,← d]
  rw [vol_axes,map_smul,axes_cross,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (axes u ⨯₃ axes v),cross_dot_cross,norm]
  unfold dot at *
  linear_combination -s * (axes w ⬝ᵥ axes u) * eq

end
end WeakSakuma.Position
end
end

/-! ## OrientedNormal -/
section

/-!
# The normal determined by an oriented source triangle

Weight the usual cross product by the orientation weight of the
parameter triangle. Both factors reverse sign under a transposition,
so the resulting vector depends only on the set of three vertices.
-/
@[expose] public section
namespace WeakSakuma.Position
open scoped Classical
noncomputable section
variable {V : Type} (u : Orientation V) (v : V → R3)

def weightedNormal (i j k : V) :=
  u.mag i j k • cross3 (v j - v i) (v k - v i)

private theorem weighted_swap (i j k : V) :
    weightedNormal u v i k j = weightedNormal u v i j k := by
  unfold weightedNormal
  rw [u.swap i j k,cross3_swap (v j - v i) (v k - v i),
    neg_smul,smul_neg,neg_neg]

private theorem weighted_cycle (i j k : V) :
    weightedNormal u v j k i = weightedNormal u v i j k := by
  unfold weightedNormal
  rw [u.cycle i j k,cross3_cycle (v i) (v j) (v k)]

private theorem weighted_eq (i j k a b c : V)
    (ha : a = i ∨ a = j ∨ a = k) (hb : b = i ∨ b = j ∨ b = k)
    (hc : c = i ∨ c = j ∨ c = k) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    weightedNormal u v a b c = weightedNormal u v i j k := by
  have s := weighted_swap u v i j k
  have t := weighted_cycle u v i j k
  have w := (weighted_cycle u v j k i).trans t
  have z := (weighted_swap u v j k i).trans t
  have h := (weighted_swap u v k i j).trans w
  rcases ha with e|e|e <;> subst a <;>
    rcases hb with e|e|e <;> subst b <;>
    rcases hc with e|e|e <;> subst c <;>
    first | contradiction | rfl | assumption

def realizesNormal (S : Finset V) (n : R3) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → n = weightedNormal u v a b c

def normalAt (S : Finset V) : R3 :=
  if h : ∃ n, realizesNormal u v S n then h.choose else 0

theorem normalAt_eq [DecidableEq V] {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    normalAt u v {i,j,k} = u.mag i j k • cross3 (v j - v i) (v k - v i) := by
  have h : ∃ n, realizesNormal u v {i,j,k} n := by
    refine ⟨weightedNormal u v i j k,?_⟩
    intro a ha b hb c hc ab ac bc
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
    exact (weighted_eq u v i j k a b c ha hb hc ab ac bc).symm
  rw [normalAt,dif_pos h]
  exact h.choose_spec i (by simp) j (by simp) k (by simp) ij ik jk

end
end WeakSakuma.Position
end
end

/-! ## PairSign -/
section

/-!
# A scalar orientation for ordered intersection segments

Use the common position on the first sheet. Reversing the segment
or exchanging sheets negates the orientation.
-/
@[expose] public section
namespace WeakSakuma.Position
noncomputable section
variable {V : Type} [Fintype V] (u : Orientation V) (v : V → R3)
    (S T : Finset V) (x y : (V → ℝ) × (V → ℝ))

def pairSign :=
  vol (normalAt u v S) (normalAt u v T)
    (combine v y.1 - combine v x.1)

theorem pairSign_neg : pairSign u v S T y x = -pairSign u v S T x y := by
  unfold pairSign
  rw [vol_cycle,vol_cycle,vol_rev,vol_cycle]

theorem pairSign_swap (hx : combine v x.1 = combine v x.2) (hy : combine v y.1 = combine v y.2) :
    pairSign u v T S x.swap y.swap = -pairSign u v S T x y := by
  change vol (normalAt u v T) (normalAt u v S)
    (combine v y.2 - combine v x.2) = _
  rw [← hy,← hx,pairSign,vol_cycle,vol_cycle,vol_axes,← cross_anticomm,dotProduct_neg,← vol_axes,vol_cycle]

end
end WeakSakuma.Position
end
end

/-! ## SignIdentity -/
section

/-!
# The endpoint sign of an ordered double segment

The first triangle has an edge ij and a third vertex k. At a point
on that edge the sign of an outgoing transverse chord can be read
from the orientation weights, the direction of ij and the second triangle.
Only the positive weight of k and squared length of the chord vary
when changing the outgoing chord in this segment.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T : Finset V} {x y : (V → ℝ) × (V → ℝ)}

theorem normal_cancel (u : Orientation V) (v : V → R3) {A : V → ℝ}
    (s : S.card = 3) (sum : ∑ i, A i = 0) (off : ∀ i ∉ S, A i = 0) :
    dot (normalAt u v S) (combine v A) = 0 := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp s
  rw [combine_base sum off,Finset.sum_pair jk,normalAt_eq u v ij ik jk,
    plane_pairing,vol_repeat,mul_zero]

theorem normal_chord (u : Orientation V) (v : V → R3) {p q : V → ℝ}
    (s : S.card = 3) (hp : p ∈ K.core S) (hq : q ∈ K.core S) :
    dot (normalAt u v S) (combine v q - combine v p) = 0 := by
  rw [← combine_sub]
  exact normal_cancel u v s (core_diff hp hq).1 (core_diff hp hq).2

theorem normal_edge_ne {u : Orientation V} {v : V → R3}
    (inj : u.Coherent K) (gen : Generic W v) {a b c i j : V}
    (ok : admissible K W S {a,b,c}) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    dot (normalAt u v {a,b,c}) (v j - v i) ≠ 0 := by
  rw [normalAt_eq u v ab ac bc,weighted_dot]
  exact mul_ne_zero (inj.ne ab ac bc ok.2.1) (gen.edge_plane ok hi hj ij ab ac bc)

theorem pairSign_identity [DecidableEq V] (u : Orientation V) (v : V → R3)
    {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ht : T.card = 3) (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) :
    y.1 k * pairSign u v {i,j,k} T x y =
      u.mag i j k * dot (normalAt u v T) (v j - v i) *
        dot (combine v y.1 - combine v x.1) (combine v y.1 - combine v x.1) := by
  have d := displacement v jk hx.1 hy.1
  rw [xk,sub_zero] at d
  rw [pairSign,normalAt_eq u v ij ik jk]
  apply cross3_motion _ _ _ _ _ _ d
  rw [hx.2.2,hy.2.2]
  exact normal_chord u v ht hx.2.1 hy.2.1

theorem pair_motion_pos {v : V → R3} (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (hy : y ∈ facePair K v S T) (ne : x ≠ y) :
    0 < dot (combine v y.1 - combine v x.1) (combine v y.1 - combine v x.1) := by
  apply dot_pos
  intro z
  have eq := (sub_eq_zero.mp z).symm
  have mid : (x.1,y.2) ∈ facePair K v S T := ⟨hx.1,hy.2.1,eq.trans hy.2.2⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact ne ((pair_eq gen ok hs ht hi hx mid rfl).trans
    (Prod.swap_injective (pair_eq gen ok.flip ht hs hj (flip_pair mid) (flip_pair hy) rfl)))

end
end WeakSakuma.Position
end
end

/-! ## SignTurn -/
section

/-!
# The common edge at a double point

Both the transverse frame and the sign comparison use the same edge.
The two pieces differ on exactly one of the sheets.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T S' T' : Finset V} {x y z : (V → ℝ) × (V → ℝ)}
    {u : Orientation V} {v : V → R3}

/-- A change in the first triangle occurs across a common edge.
Both signs and transverse frames use this same labelling. -/
theorem shared_edge (gen : Generic W v)
    (ok : admissible K W S T) (hs : S.card = 3) (ht : T.card = 3)
    (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : S ≠ S')
    (hx : x ∈ facePair K v S T) (hx' : x ∈ facePair K v S' T') :
    T = T' ∧ ∃ i j k l, S = {i,j,k} ∧ S' = {i,j,l} ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l ∧ x.1 i ≠ 0 ∧ x.1 j ≠ 0 := by
  obtain ⟨k,hk,nk⟩ := Finset.not_subset.mp (fun sub =>
    diff (Finset.eq_of_subset_of_card_le sub (hs'.trans hs.symm).le))
  obtain ⟨left,right⟩ := left_zero gen ok hs ht hx hk (hx'.1.2 _ nk)
  have same : T = T' := Finset.eq_of_subset_of_card_le
    (fun i hi => by_contra fun n => right i hi (hx'.2.1.2 i n)) (ht'.trans ht.symm).le
  have sub : S.erase k ⊆ S' := by
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact by_contra fun h => left i mem ne (hx'.1.2 i h)
  have card : (S.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk,hs]
  obtain ⟨l,nl,el⟩ := Finset.exists_eq_insert_iff.mpr ⟨sub,by rw [card,hs']⟩
  obtain ⟨i,j,ij,er⟩ := Finset.card_eq_two.mp card
  have ek := Finset.insert_erase hk
  have kl : k ≠ l := fun h => nk (h.symm ▸ el ▸ Finset.mem_insert_self _ _)
  have support (a : V) (h : a ∈ S.erase k) : a ≠ k ∧ a ≠ l ∧ x.1 a ≠ 0 :=
    ⟨(Finset.mem_erase.mp h).1,fun e => nl (e ▸ h),
      left a (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1⟩
  rw [er] at ek el support
  rw [Finset.insert_comm,Finset.pair_comm] at ek el
  obtain ⟨ik,il,xi⟩ := support i (by simp)
  obtain ⟨jk,jl,xj⟩ := support j (by simp)
  exact ⟨same,i,j,k,l,ek.symm,el.symm,ij,ik,jk,il,jl,kl,xi,xj⟩

end
end WeakSakuma.Position
end
end

/-! ## Tangent -/
section
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V]

def Tangent (x A : V → ℝ) : Prop := (∑ i, A i) = 0 ∧ (∀ i, x i = 0 → A i = 0)

def Positive (u : Orientation V) (v : V → R3) (S : Finset V) (A : V → ℝ) : Prop :=
  0 < dot (normalAt u v S) (combine v A)

def Frame (u : Orientation V) (v : V → R3) (S T : Finset V) (x F : Coords V) : Prop :=
  Tangent x.1 F.1 ∧ Tangent x.2 F.2 ∧ Positive u v T F.1 ∧ Positive u v S F.2

end
end WeakSakuma.Position
end
end

/-! ## FrameMotion -/
section

/-!
# Transverse motion at the vertices of the double locus

Only the frames at the endpoints enter the clipped displacement.
The heights along a segment are then controlled by convexity.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)} {S T : Finset V}

theorem Tangent.motion {x A : V → ℝ} (h : Tangent x A) (p : present K S) (hx : x ∈ K.core S) :
    ∀ᶠ r : ℝ in 𝓝 0, x + r • A ∈ K.core S := by
  simpa only [nhdsWithin_univ] using near_core (U := univ) (u := A) p hx
    (fun i hi => h.2 i (hx.2 i hi)) h.1 (fun i _ hi _ _ => by simp [h.2 i hi])

theorem Positive.mix {A B : V → ℝ} (h : Positive u v S A) (g : Positive u v S B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1) : Positive u v S (a • A + b • B) := by
  unfold Positive at *
  rw [mix_combine,dot_combo]
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_add] at ab
    simpa [← e,ab] using g
  exact add_pos_of_pos_of_nonneg (mul_pos e h) (mul_nonneg hb g.le)

namespace Decomposition
variable (D : Decomposition K v W Z)

def Field (u : Orientation V) (G : Coords V → Coords V) : Prop :=
  ∀ x i, x = D.a i ∨ x = D.b i → Frame u v i.val.1 i.val.2 x (G x)

end Decomposition
end
end WeakSakuma.Position
end
end

/-! ## FlatDirection -/
section

/-!
# A transverse direction on the flat sheet

At the edge of the bent sheet the two outgoing chords both lie on the
flat sheet. Each annihilates its own triangle normal and pairs nontrivially
with the other normal by general position. Weighting each chord by the
latter pairing gives a sum whose two pairings are positive squares.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {x y z : (V → ℝ) × (V → ℝ)} {u : Orientation V} {v : V → R3}

private theorem flat_chord {i j k : V} (jk : j ≠ k)
    {T : Finset V} (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) :
    combine v (y.2 - x.2) = (y.1 j - x.1 j) • (v j - v i) + y.1 k • (v k - v i) := by
  rw [combine_sub,← hy.2.2,← hx.2.2,displacement v jk hx.1 hy.1,xk,sub_zero]

private theorem flat_ray {i j k l : V} {T : Finset V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ok : admissible K W {i,j,k} T) (ok' : admissible K W {i,j,l} T)
    (ht : T.card = 3) (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) (xy : x ≠ y) :
    Tangent x.2 (y.2 - x.2) ∧
      dot (normalAt u v {i,j,k}) (combine v (y.2 - x.2)) = 0 ∧
      dot (normalAt u v {i,j,l}) (combine v (y.2 - x.2)) ≠ 0 := by
  have hs : ({i,j,k} : Finset V).card = 3 := by simp [ij,ik,jk]
  have yk : y.1 k ≠ 0 := fun eq =>
    xy (pair_eq gen ok hs ht (i := k) (by simp) hx hy (xk.trans eq.symm))
  have flat := (left_zero gen ok hs ht hx (i := k) (by simp) xk).2
  have base : i ≠ j ∧ i ≠ l ∧ i ≠ k := ⟨ij,il,ik⟩
  have det : vol (v j - v i) (v l - v i) (v k - v i) ≠ 0 :=
    gen ⟨j,l,k,i,i,i,ok.2.2.1 (by simp),ok'.2.2.1 (by simp),ok.2.2.1 (by simp),
      jl,jk,kl.symm,base,base,base⟩
  have ray := core_diff hx.2.1 hy.2.1
  refine ⟨⟨ray.1,fun m hm => ray.2 m (fun h => flat _ h hm)⟩,?_,?_⟩
  · rw [normalAt_eq u v ij ik jk,flat_chord jk hx hy xk,plane_pairing]
    rw [vol_repeat,mul_zero]
  · rw [normalAt_eq u v ij il jl,flat_chord jk hx hy xk,plane_pairing]
    exact mul_ne_zero (mul_ne_zero (inj.ne ij il jl ok'.1) yk) det

theorem flat_direction {i j k l a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) (ok' : admissible K W {i,j,l} {a,b,c})
    (hx : x ∈ facePair K v {i,j,k} {a,b,c}) (hy : y ∈ facePair K v {i,j,k} {a,b,c})
    (hx' : x ∈ facePair K v {i,j,l} {a,b,c}) (hz : z ∈ facePair K v {i,j,l} {a,b,c})
    (xy : x ≠ y) (xz : x ≠ z) :
    ∃ A : V → ℝ, Tangent x.2 A ∧ Positive u v {i,j,k} A ∧ Positive u v {i,j,l} A := by
  have ht : ({a,b,c} : Finset V).card = 3 := by simp [ab,ac,bc]
  have xk := hx'.1.2 k (by simp [Ne.symm ik,Ne.symm jk,kl])
  have xl := hx.1.2 l (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl])
  obtain ⟨ty,yk,yl⟩ := flat_ray inj gen ij ik jk il jl kl ok ok' ht hx hy xk xy
  obtain ⟨tz,zl,zk⟩ := flat_ray inj gen ij il jl ik jk kl.symm ok' ok ht hx' hz xl xz
  let r := dot (normalAt u v {i,j,l}) (combine v (y.2 - x.2))
  let s := dot (normalAt u v {i,j,k}) (combine v (z.2 - x.2))
  refine ⟨r • (y.2 - x.2) + s • (z.2 - x.2),⟨?_,?_⟩,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,ty.1,tz.1,mul_zero,add_zero]
  · intro m h
    simp only [Pi.add_apply,Pi.smul_apply,ty.2 m h,tz.2 m h,smul_zero,add_zero]
  · rw [Positive,mix_combine,dot_combo,yk,mul_zero,zero_add]
    exact mul_self_pos.mpr zk
  · rw [Positive,mix_combine,dot_combo,zl,mul_zero,add_zero]
    exact mul_self_pos.mpr yl

end
end WeakSakuma.Position
end
end

/-! ## VertexFrame -/
section

/-!
# A common transverse frame at a double-curve vertex

On the bent sheet, take the edge vector multiplied by its signed
pairing with the opposite normal. Its new pairing is a positive square.
The other sheet uses a direction in the common positive half-planes
of the two adjacent normals.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T S' T' : Finset V} {x y z : (V → ℝ) × (V → ℝ)}
    {u : Orientation V} {v : V → R3}

private theorem bent_direction {i j k a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) {p : V → ℝ} (hi : p i ≠ 0) (hj : p j ≠ 0) :
    ∃ A : V → ℝ, Tangent p A ∧ Positive u v {a,b,c} A := by
  let r := dot (normalAt u v {a,b,c}) (v j - v i)
  have rn : r ≠ 0 := normal_edge_ne inj gen ok (by simp) (by simp) ij ab ac bc
  let A : V → ℝ := fun n => (if n = j then r else 0) - (if n = i then r else 0)
  have tan : Tangent p A := by
    refine ⟨by simp [A,Finset.sum_sub_distrib],?_⟩
    intro n hn
    have ni : n ≠ i := fun e => hi (e ▸ hn)
    have nj : n ≠ j := fun e => hj (e ▸ hn)
    simp [A,ni,nj]
  have move : combine v A = r • (v j - v i) := by
    simp [A,combine,sub_smul,ite_smul,Finset.sum_sub_distrib,smul_sub]
  refine ⟨A,tan,?_⟩
  have scale (x y : R3) : dot x (r • y) = r * dot x y := by
    rw [dot,map_smul,dotProduct_smul]; rfl
  unfold Positive
  rw [move,scale]
  exact mul_self_pos.mpr rn

private theorem negative_product {s t a b A B d m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (areas : A * B < 0) (hd : d ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (left : a * s = A * d * m) (right : b * t = B * d * n) :
    s * t < 0 := by
  have neg : (a * b) * (s * t) < 0 := by
    calc
      _ = (a * s) * (b * t) := by ring
      _ = A * B * (d^2 * (m * n)) := by rw [left,right]; ring
      _ < 0 := mul_neg_of_neg_of_pos areas (mul_pos
        (sq_pos_of_ne_zero hd) (mul_pos hm hn))
  exact neg_of_mul_neg_right neg (mul_nonneg ha hb)

private theorem left_frame (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : S ≠ S')
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    (∃ F : Coords V, Frame u v S T x F ∧ Frame u v S' T' x F) ∧
      pairSign u v S T x y * pairSign u v S' T' x z < 0 := by
  obtain ⟨rfl,i,j,k,l,rfl,rfl,ij,ik,jk,il,jl,kl,xi,xj⟩ :=
    shared_edge gen ok hs ht hs' ht' diff hx hx'
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp ht
  obtain ⟨A,ta,pa⟩ := bent_direction inj gen ij ab ac bc ok xi xj
  obtain ⟨B,tb,pb,pb'⟩ := flat_direction inj gen ij ik jk il jl kl ab ac bc ok ok'
    hx hy hx' hz xy xz
  refine ⟨⟨(A,B),⟨ta,tb,pa,pb⟩,⟨ta,tb,pa,pb'⟩⟩,?_⟩
  have xk := hx'.1.2 k (by simp [Ne.symm ik,Ne.symm jk,kl])
  have xl := hx.1.2 l (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl])
  exact negative_product (K.nonneg _ hy.1.1 k) (K.nonneg _ hz.1.1 l)
    (inj.adj ij ik jk il jl kl ok.1 ok'.1)
    (normal_edge_ne inj gen (i := i) (j := j) ok (by simp) (by simp) ij ab ac bc)
    (pair_motion_pos gen ok hs ht hx hy xy)
    (pair_motion_pos gen ok' hs' ht hx' hz xz)
    (pairSign_identity u v ij ik jk ht hx hy xk)
    (pairSign_identity u v ij il jl ht hx' hz xl)

theorem vertex_frame (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : (S,T) ≠ (S',T'))
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    (∃ F : Coords V, Frame u v S T x F ∧ Frame u v S' T' x F) ∧
      pairSign u v S T x y * pairSign u v S' T' x z < 0 := by
  by_cases l : S = S'
  · have r : T ≠ T' := fun e => diff (Prod.ext l e)
    obtain ⟨⟨F,a,b⟩,h⟩ := left_frame inj gen ok.flip ok'.flip ht hs ht' hs' r (flip_pair hx) (flip_pair hy)
      (flip_pair hx') (flip_pair hz) (fun e => xy (Prod.swap_injective e))
      (fun e => xz (Prod.swap_injective e))
    rw [pairSign_swap _ _ _ _ _ _ hx.2.2 hy.2.2,pairSign_swap _ _ _ _ _ _ hx'.2.2 hz.2.2,
      neg_mul_neg] at h
    exact ⟨⟨F.swap,⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩,⟨b.2.1,b.1,b.2.2.2,b.2.2.1⟩⟩,h⟩
  exact left_frame inj gen ok ok' hs ht hs' ht' l hx hy hx' hz xy xz

end
end WeakSakuma.Position
end
end

/-! ## PhaseEdges -/
section

/-! # Angle increments of disjoint paths -/
@[expose] public section
namespace WeakSakuma.PhaseEdges
open Set Function Topology
noncomputable section

def inc (g : I → T) : ℝ := by
  classical
  exact if h : Continuous g then (real_lift g h).choose 1 - (real_lift g h).choose 0 else (0:ℝ)

theorem inc_of_lift {g : I → T} {a : I → ℝ} (ca : Continuous a)
    (eq : ∀ x, modOne (a x) = g x) : inc g = a 1 - a 0 := by
  have cg : Continuous g := (show modOne ∘ a = g from funext eq) ▸ modOne_cont.comp ca
  rw [inc,dif_pos cg]
  exact circle_lift_delta (real_lift g cg).choose_spec.1 ca
    (fun x => ((real_lift g cg).choose_spec.2 x).trans (eq x).symm)

theorem inc_mod {g : I → T} (cg : Continuous g) : modOne (inc g) = g 1 - g 0 := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  rw [inc_of_lift c e,show modOne (a 1 - a 0) = modOne (a 1) - modOne (a 0) from
    AddCircle.coe_sub _ _ _,e,e]

theorem inc_shift {g : I → T} (cg : Continuous g) (d : T) :
    inc (fun t => g t + d) = inc g := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective d
  have eq (t) : modOne (a t + r) = g t + d := by rw [modOne_add,e,show modOne r = d from hr]
  rw [inc_of_lift (c.add continuous_const) eq,inc_of_lift c e]
  simp only [Pi.add_apply]
  ring

theorem inc_rev {g : I → T} (cg : Continuous g) :
    inc (g ∘ unitInterval.symm) = -inc g := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  rw [inc_of_lift (g := g ∘ unitInterval.symm) (c.comp unitInterval.continuous_symm) (fun t => e _),inc_of_lift c e]
  simp

theorem inc_rect {g : I × I → T} (cg : Continuous g) :
    inc (fun t => g (t,0)) + inc (fun t => g (1,t)) =
      inc (fun t => g (0,t)) + inc (fun t => g (t,1)) := by
  obtain ⟨a,c,e⟩ := real_lift g cg
  have hor (x : I) : inc (fun t => g (t,x)) = a (1,x) - a (0,x) :=
    inc_of_lift (c.comp (continuous_id.prodMk continuous_const)) (fun t => e (t,x))
  have ver (x : I) : inc (fun t => g (x,t)) = a (x,1) - a (x,0) :=
    inc_of_lift (c.comp (continuous_const.prodMk continuous_id)) (fun t => e (x,t))
  rw [hor,ver,ver,hor]
  ring

/-- Opposite sides of the homotopy square agree, so the two loops
have the same real increment. -/
theorem circle_lift_transport (H : I × I → AddCircle (1 : ℝ)) (c : Continuous H)
    (e : ∀ s, H (s,1) = H (s,0)) {a : I → ℝ} {n : ℤ} (ca : Continuous a)
    (ha : ∀ t, (a t : AddCircle (1 : ℝ)) = H (0,t)) (ea : a 1 = a 0 + n) :
    ∃ b : I → ℝ, Continuous b ∧ (∀ t, (b t : AddCircle (1 : ℝ)) = H (1,t)) ∧
      b 1 = b 0 + n := by
  obtain ⟨b,cb,hb⟩ := real_lift (fun t => H (1,t))
    (c.comp (continuous_const.prodMk continuous_id))
  have h := inc_rect c
  rw [funext e,add_comm (inc (fun t => H (0,t)))] at h
  have d := add_left_cancel h
  rw [inc_of_lift cb hb,inc_of_lift ca ha,ea,add_sub_cancel_left] at d
  exact ⟨b,cb,hb,sub_eq_iff_eq_add'.mp d⟩

def unit (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z,by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

def arg (z : ℂ) : T := if h : z ≠ 0 then angleMap.symm (unit z h) else 0

theorem arg_cont {X : Type} [TopologicalSpace X] {f : X → ℂ}
    (c : Continuous f) (ne : ∀ x, f x ≠ 0) : Continuous fun x => arg (f x) := by
  simp only [arg,dif_pos (ne _)]
  exact angleMap.symm.continuous.comp
    (((c.norm.inv₀ fun x => norm_ne_zero_iff.mpr (ne x)).smul c).subtype_mk _)

def turn : T := angleMap.symm (unit (-1) (by norm_num))

theorem turn_ne : turn ≠ 0 := by
  intro eq
  have h : (unit (-1) (by norm_num)) = angleMap 0 := (angleMap.apply_symm_apply _).symm.trans
    (congrArg angleMap eq)
  rw [angleMap,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero] at h
  have u := congrArg (fun x : Circle => (x : ℂ)) h
  norm_num [unit] at u

theorem arg_neg {z : ℂ} (hz : z ≠ 0) : arg (-z) = arg z + turn := by
  have neg : -z ≠ 0 := neg_ne_zero.mpr hz
  have add (x y : T) : angleMap (x+y) = angleMap x * angleMap y := by
    simp only [angleMap,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
  apply angleMap.injective
  simp only [arg,dif_pos hz,dif_pos neg,add,turn,angleMap.apply_symm_apply]
  apply Circle.ext
  change _ = ((unit z hz : Circle) : ℂ) * ((unit (-1) (by norm_num) : Circle) : ℂ)
  simp [unit]

end
end WeakSakuma.PhaseEdges
end
end

/-! ## DiskOrientation -/
section

/-!
# Coherent orientation without straight-line coordinates

For each ordered triple add the angle increments of its three edges
seen from the opposite vertices. The sum is a half-turn modulo one.
For adjacent triangles the sums cancel by two products of disjoint
edges and the triangles seen from the respective opposite vertices.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower PhaseEdges
noncomputable section

namespace OrientDisk
variable {V : Type} [DecidableEq V]

open Tower.Complex (vertex)

def line (x y : V → ℝ) (t : I) := (1-t.val) • x + t.val • y

omit [DecidableEq V] in
@[simp] theorem line_zero (x y : V → ℝ) : line x y 0 = x := by simp [line]
omit [DecidableEq V] in
@[simp] theorem line_one (x y : V → ℝ) : line x y 1 = y := by simp [line]

def edge (i j : V) := line (vertex i) (vertex j)

def view (f : (V → ℝ) → ℂ) (i j k : V) (t : I) :=
  arg (f (vertex i) - f (edge j k t))

def spin (f : (V → ℝ) → ℂ) (i j k : V) := inc (view f i j k)

def sign (f : (V → ℝ) → ℂ) (i j k : V) :=
  spin f i j k + spin f j k i + spin f k i j

theorem rev (f : (V → ℝ) → ℂ) (i j k : V) :
    spin f i k j = -spin f i j k := by
  have e : view f i k j = view f i j k ∘ unitInterval.symm := by
    funext t
    have p : edge k j t = edge j k (unitInterval.symm t) := by
      simp only [edge,line,unitInterval.coe_symm_eq,sub_sub_cancel,add_comm]
    simp only [comp_apply,view,p]
  rw [spin,spin,e]
  by_cases h : Continuous (view f i j k)
  · exact inc_rev h
  have h' : ¬ Continuous (view f i j k ∘ unitInterval.symm) := by
    intro c
    exact h (by simpa [Function.comp_def] using c.comp unitInterval.continuous_symm)
  simp only [inc,dif_neg h,dif_neg h',neg_zero]

theorem swap (f : (V → ℝ) → ℂ) (i j k : V) :
    sign f j i k = -sign f i j k := by
  rw [sign,sign,rev f j k i,rev f i j k,rev f k i j]
  ring

theorem rotate (f : (V → ℝ) → ℂ) (i j k : V) :
    sign f j k i = sign f i j k := by unfold sign;ring

variable [Fintype V] {K : Tower.Complex V} {f : (V → ℝ) → ℂ}
    (c : ContinuousOn f K.points) (inj : InjOn f K.points)
    {i j k l : V} {S R : Finset V}

omit [DecidableEq V] in
theorem line_mem (h : present K S) {x y} (a : x ∈ K.core S) (b : y ∈ K.core S) (t : I) :
    line x y t ∈ K.core S :=
  core_convex h a b (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)

theorem edge_mem (h : present K S) (a : i ∈ S) (b : j ∈ S) (t : I) :
    edge i j t ∈ K.core S := line_mem h (unit_core h a) (unit_core h b) t

omit [DecidableEq V] in
theorem sub_present (h : present K S) (s : R ⊆ S) : present K R := by
  obtain ⟨x,m,n⟩ := h
  exact ⟨x,m,fun i h => n i (s h)⟩

include inj in
theorem outside {x} (a : vertex i ∈ K.points) (b : x ∈ K.core S) (m : i ∉ S) :
    f (vertex i) - f x ≠ 0 := by
  intro e
  have h := congrFun (inj a b.1 (sub_eq_zero.mp e)) i
  simp [vertex,b.2 i m] at h

include c inj in
theorem look (p : present K S) (u : i ∈ S) (v : j ∈ S) (w : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) : Continuous (view f i j k) := by
  have h : present K {j,k} := sub_present p (R := {j,k}) (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  apply arg_cont (continuous_const.sub
    (c.comp_continuous (show Continuous (edge j k) by unfold edge line;fun_prop)
      (fun t => (edge_mem h (by simp) (by simp) t).1)))
  exact fun t => outside inj (unit_core p u).1 (edge_mem h (by simp) (by simp) t)
    (by simp [ij,ik])

include c inj in
theorem nonzero (p : present K {i,j,k}) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    sign f i j k ≠ 0 := by
  have e (a b : V) (ha : a ∈ ({i,j,k} : Finset V)) (hb : b ∈ ({i,j,k} : Finset V)) (n : a ≠ b) :
      arg (f (vertex b) - f (vertex a)) = arg (f (vertex a) - f (vertex b)) + PhaseEdges.turn := by
    rw [← neg_sub (f (vertex a)),arg_neg]
    exact outside inj (unit_core p ha).1
      (unit_core (sub_present p (R := {b}) (by simp [hb])) (by simp)) (by simp [n])
  have h : modOne (sign f i j k) = PhaseEdges.turn := by
    rw [sign,modOne_add,modOne_add,spin,spin,spin,
      inc_mod (look c inj p (by simp) (by simp) (by simp) ij ik),
      inc_mod (look c inj p (by simp) (by simp) (by simp) jk ij.symm),
      inc_mod (look c inj p (by simp) (by simp) (by simp) ik.symm jk.symm)]
    simp only [view,edge,line_zero,line_one]
    rw [e i j (by simp) (by simp) ij,e i k (by simp) (by simp) ik,
      e j k (by simp) (by simp) jk]
    abel
  exact fun eq => turn_ne (h.symm.trans (by rw [eq,modOne_zero]))

include c inj in
theorem square (p : present K {i,k}) (q : present K {j,l})
    (ij : i ≠ j) (il : i ≠ l) (kj : k ≠ j) (kl : k ≠ l) :
    spin f j i k + spin f k j l = spin f i j l + spin f l i k := by
  have a t := edge_mem (i:=i) (j:=k) p (by simp) (by simp) t
  have b t := edge_mem (i:=j) (j:=l) q (by simp) (by simp) t
  have ne (s t) : f (edge i k s) - f (edge j l t) ≠ 0 := by
    intro h
    have z := inj (a s).1 (b t).1 (sub_eq_zero.mp h)
    have m := K.mass_one _ (a s)
    rw [z] at m
    have e : Tower.Complex.mass {i,k} (edge j l t) = 0 :=
      Finset.sum_eq_zero (fun x hx => (b t).2 x (by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [ij,il,kj,kl]))
    exact zero_ne_one (e.symm.trans m)
  let g := fun x : I × I => arg (f (edge i k x.1) - f (edge j l x.2))
  have ca := c.comp_continuous (show Continuous (edge i k) by unfold edge line;fun_prop)
    (fun t => (a t).1)
  have cb := c.comp_continuous (show Continuous (edge j l) by unfold edge line;fun_prop)
    (fun t => (b t).1)
  have cg : Continuous g := arg_cont ((ca.comp continuous_fst).sub
    (cb.comp continuous_snd)) (fun x => ne _ _)
  have back (t) : inc (fun s => g (s,t)) =
      inc (fun s => arg (f (edge j l t) - f (edge i k s))) := by
    have d (s) : arg (f (edge j l t) - f (edge i k s)) = g (s,t) + PhaseEdges.turn := by
      rw [← neg_sub,arg_neg (ne s t)]
    rw [funext d]
    exact (inc_shift (g := fun s => g (s,t)) (cg.comp (continuous_id.prodMk continuous_const)) PhaseEdges.turn).symm
  have h := inc_rect cg
  rw [back,back] at h
  simpa only [g,edge,line_zero,line_one,spin,view] using! h

include c inj in
theorem triangle (p : present K {i,j,k}) (q : vertex l ∈ K.points)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    spin f l i j + spin f l j k = spin f l i k := by
  let u := fun z : I × I => line (vertex i) (edge j k z.2) z.1
  have h (z) : u z ∈ K.core {i,j,k} :=
    line_mem p (unit_core p (by simp)) (edge_mem p (by simp) (by simp) _) _
  have g := arg_cont (continuous_const.sub
    (c.comp_continuous (show Continuous u by unfold u edge line;fun_prop)
    (fun t => (h t).1))) (fun t => outside inj q (h t) (by simp [li,lj,lk]))
  have e := inc_rect g
  have z : inc (fun _ => arg (f (vertex l) - f (vertex i))) = 0 := by
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (arg (f (vertex l) - f (vertex i)))
    rw [inc_of_lift (a := fun _ => r) continuous_const (fun _ => hr)]
    simp
  simpa only [comp_apply,Pi.sub_apply,u,edge,line_zero,line_one,z,zero_add,spin,view] using! e

include c inj in
theorem adjacent (p : present K {i,j,k}) (q : present K {i,j,l}) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    sign f i j k = -sign f i j l := by
  have ik' : present K {i,k} := sub_present p (by intro x; simp; tauto)
  have jk' : present K {j,k} := sub_present p (by intro x; simp; tauto)
  have il' : present K {i,l} := sub_present q (by intro x; simp; tauto)
  have jl' : present K {j,l} := sub_present q (by intro x; simp; tauto)
  have a := square c inj ik' jl' ij il jk.symm kl
  have b := square c inj il' jk' ij ik jl.symm kl.symm
  have u := triangle c inj p (unit_core q (i:=l) (by simp)).1 il.symm jl.symm kl.symm
  have v := triangle c inj q (unit_core p (i:=k) (by simp)).1 ik.symm jk.symm kl
  rw [sign,sign,rev f j i k,rev f j i l]
  linarith

end OrientDisk

/-- A triangulated topological disk has coherent triangle signs with respect
to any homeomorphism to the standard disk. -/
theorem disk_orientation {V : Type} [Fintype V] {K : Tower.Complex V}
    (e : StandardDisk ≃ₜ ↥K.points) : ∃ u : Orientation V, u.Coherent K := by
  classical
  let f (x : V → ℝ) := if h : x ∈ K.points then (e.symm ⟨x,h⟩).val else (0:ℂ)
  have val (x) (h : x ∈ K.points) : f x = (e.symm ⟨x,h⟩).val := dif_pos h
  have c : ContinuousOn f K.points := by
    apply continuousOn_iff_continuous_restrict.mpr
    rw [show K.points.domRestrict f = Subtype.val ∘ e.symm from funext fun x => val x x.property]
    exact e.symm.continuous.subtype_val
  have inj : InjOn f K.points := by
    intro x hx y hy eq
    rw [val x hx,val y hy] at eq
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext eq))
  have sw (i j k) : OrientDisk.sign f i k j = -OrientDisk.sign f i j k := by
    rw [OrientDisk.rotate f j i k,OrientDisk.swap]
  refine ⟨⟨OrientDisk.sign f,sw,OrientDisk.rotate f⟩,?_,?_⟩
  · intro i j k ij ik jk p
    exact OrientDisk.nonzero c inj p ij ik jk
  intro i j k l ij ik jk il jl kl p q
  change OrientDisk.sign f i j k * OrientDisk.sign f i j l < 0
  rw [OrientDisk.adjacent c inj p q ij ik jk il jl kl,neg_mul,← sq]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (OrientDisk.nonzero c inj q ij il jl))

end
end WeakSakuma.Position
end
end

/-! ## OrientedFaces -/
section

/-!
# Orientation at an edge of the actual disk

The chord of a segment and the two ordered triangle normals define
a scalar sign. It changes on exchanging the sheets. At a common end
of two segments the outgoing signs differ, since the two triangles
of the bent sheet induce opposite signs on their common edge.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {B : Set (Coords V)}

namespace Decomposition
variable (D : Decomposition K v W B)

def sign (_D : Decomposition K v W B) (u : Orientation V) (i : Pieces K B) := pairSign u v i.val.1 i.val.2

theorem left (i) : D.a i ∈ facePair K v i.val.1 i.val.2 := by
  rw [D.seg]
  exact left_mem_segment ..

theorem right (i) : D.b i ∈ facePair K v i.val.1 i.val.2 := by
  rw [D.seg]
  exact right_mem_segment ..

def other (i : Pieces K B) : Pieces K B := by
  refine ⟨i.val.swap,?_⟩
  obtain ⟨x,hx,a,b⟩ := i.property
  exact ⟨x.swap,D.data.swap x hx,b,a⟩

theorem ends_swap (i) (x) (ep : x = D.a i ∨ x = D.b i) :
    x.swap = D.a (D.other i) ∨ x.swap = D.b (D.other i) := by
  have m : x ∈ facePair K v i.val.1 i.val.2 := by
    rcases ep with rfl | rfl
    · exact D.left i
    · exact D.right i
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  have n := (pair_endpoints D.data.generic ok s t m (D.seg i)).mp ep
  exact (pair_endpoints D.data.generic ok.flip t s (flip_pair m) (D.seg (D.other i))).mpr n.symm

theorem pair_of_ends (i x y) (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i) :
    x ∈ facePair K v i.val.1 i.val.2 ∧ y ∈ facePair K v i.val.1 i.val.2 ∧ x ≠ y := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨D.left i,D.right i,D.ne i⟩
  · exact ⟨D.right i,D.left i,(D.ne i).symm⟩

variable {u : Orientation V}

theorem adjacent (inj : u.Coherent K) (i j) (diff : i ≠ j) (x y z)
    (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (f : x = D.a j ∧ z = D.b j ∨ x = D.b j ∧ z = D.a j) :
    (∃ F, Frame u v i.val.1 i.val.2 x F ∧ Frame u v j.val.1 j.val.2 x F) ∧
      D.sign u i x y * D.sign u j x z < 0 := by
  obtain ⟨ok,s,t,_⟩ := D.data.info i
  obtain ⟨ok',s',t',_⟩ := D.data.info j
  obtain ⟨a,b,c⟩ := D.pair_of_ends i x y e
  obtain ⟨d,g,h⟩ := D.pair_of_ends j x z f
  exact vertex_frame inj D.data.generic ok ok' s t s' t' (fun eq => diff (Subtype.ext eq))
    a b d g c h


end Decomposition

end
end WeakSakuma.Position
end
end

/-! ## MixedFrame -/
section

/-!
# Independent transverse interpolation

Orthogonality to a face normal and positivity against the other normal
both persist under convex combinations. Apply the determinant product
directly to the two interpolated vectors. The unmixed endpoint case
also gives the signs needed to orient the double curves.
-/
@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    {D : Decomposition K v W Z} {G : Coords V → Coords V}

private theorem mixed_sign (h : D.Field u G) (i : Pieces K Z) {x y : Coords V}
    (ends : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    vol (combine v y.1 - combine v x.1)
      ((1-s) • combine v (G x).1 + s • combine v (G y).1)
      ((1-t) • combine v (G x).2 + t • combine v (G y).2) * D.sign u i x y < 0 := by
  have l := h x i (ends.imp And.left And.left)
  have r := h y i (ends.symm.imp And.right And.right)
  obtain ⟨ok,a,b,_⟩ := D.data.info i
  obtain ⟨hx,hy,ne⟩ := D.pair_of_ends i _ _ ends
  have cancel {S : Finset V} {p q A B : V → ℝ} (c : S.card = 3) (hp : p ∈ K.core S)
      (hq : q ∈ K.core S) (ta : Tangent p A) (tb : Tangent q B) (w : ℝ) :
      dot (normalAt u v S) ((1-w) • combine v A + w • combine v B) = 0 := by
    rw [dot_combo,normal_cancel u v c ta.1 (fun i hi => ta.2 i (hp.2 i hi)),
      normal_cancel u v c tb.1 (fun i hi => tb.2 i (hq.2 i hi)),mul_zero,mul_zero,add_zero]
  have nd : dot (normalAt u v i.val.2) (combine v y.1 - combine v x.1) = 0 := by
    rw [hx.2.2,hy.2.2]
    exact normal_chord u v b hx.2.1 hy.2.1
  rw [sign,pairSign,det_dot (normal_chord u v a hx.1 hy.1) nd
    (cancel a hx.1 hy.1 l.1 r.1 s),
    ← mix_combine,← mix_combine]
  exact mul_neg_of_pos_of_neg (l.2.2.2.mix r.2.2.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))
    (neg_lt_zero.mpr (mul_pos (l.2.2.1.mix r.2.2.1 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _))
      (pair_motion_pos D.data.generic ok a b hx hy ne)))

theorem Field.mixed (h : D.Field u G) (i : Pieces K Z) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, vol (combine v (D.b i).1 - combine v (D.a i).1)
      ((1-s) • combine v (G (D.a i)).1 + s • combine v (G (D.b i)).1)
      ((1-t) • combine v (G (D.a i)).2 + t • combine v (G (D.b i)).2) ≠ 0 :=
  fun _ hs _ ht => left_ne_zero_of_mul (mixed_sign h i (.inl ⟨rfl,rfl⟩) hs ht).ne

theorem Field.branch_sign (h : D.Field u G) (i : Pieces K Z) {x y : Coords V}
    (ends : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      D.sign u i x y < 0 := by
  have z : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  simpa only [sub_zero,one_smul,zero_smul,add_zero] using mixed_sign h i ends z z

theorem Field.turn (h : D.Field u G) (inj : u.Coherent K)
    (i j : Pieces K Z) (ne : i ≠ j) (x y z : Coords V)
    (e : x = D.a i ∧ y = D.b i ∨ x = D.b i ∧ y = D.a i)
    (f : x = D.a j ∧ z = D.b j ∨ x = D.b j ∧ z = D.a j) :
    vol (combine v y.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) *
      vol (combine v z.1 - combine v x.1) (combine v (G x).1) (combine v (G x).2) < 0 := by
  have neg := (D.adjacent inj i j ne x y z e f).2
  have p := mul_pos_of_neg_of_neg (h.branch_sign i e) (h.branch_sign j f)
  rw [mul_mul_mul_comm] at p
  exact lt_of_not_ge fun a => p.not_ge (mul_nonpos_of_nonneg_of_nonpos a neg.le)

end
end WeakSakuma.Position.Decomposition
end
end

/-! ## CycleParameter -/
section

/-!
# Parametrizing a simple closed polygon

The circle is obtained from n unit intervals. Both the angular and
linear parameters identify the terminal endpoint of an interval with
the beginning of the next. On the half-open intervals both are injective.
-/
@[expose] public section
namespace WeakSakuma.SegmentCycle
open Set Function Topology
noncomputable section
variable {n : ℕ} [NeZero n]

def angle (p : Fin n × I) : T := modOne ((p.1.val+p.2.val)/n)

omit [NeZero n] in
theorem angle_cont : Continuous (angle (n := n)) := by
  have ci : Continuous (fun i : Fin n => (i.val:ℝ)) := continuous_of_discreteTopology
  exact modOne_cont.comp
    (((ci.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)).div_const _)

theorem angle_surj : Surjective (angle (n := n)) := by
  intro x
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico x
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := t*n
  have ha : 0 ≤ a := mul_nonneg ht.1 h.le
  have ha' : a < n := (mul_lt_mul_of_pos_right ht.2 h).trans_eq (one_mul _)
  let i : Fin n := ⟨⌊a⌋₊,(Nat.floor_lt ha).mpr ha'⟩
  refine ⟨(i,⟨a-i.val,sub_nonneg.mpr (Nat.floor_le ha),
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one a)).le⟩),congrArg modOne ?_⟩
  change (i.val+(a-i.val))/(n:ℝ) = _
  rw [add_sub_cancel,div_eq_iff h.ne']

theorem angle_succ (i : Fin n) : angle (i,1) = angle (i+1,0) := by
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  change modOne ((i.val+1:ℝ)/n) = modOne (((i+1).val + 0 : ℝ)/n)
  rw [add_zero]
  by_cases c : i.val + 1 < n
  · rw [Fin.val_add_one_of_lt' c, Nat.cast_add,Nat.cast_one]
  have e : i.val + 1 = n := le_antisymm i.isLt (not_lt.mp c)
  have s : (i+1).val = 0 := by
    change (i.val + 1 % n) % n = 0
    rw [Nat.add_mod_mod,e,Nat.mod_self]
  rw [s,Nat.cast_zero,zero_div,modOne_zero,show (i.val:ℝ)+1 = n by exact_mod_cast e,
    div_self h.ne']
  exact AddCircle.coe_period _

def short (p : Fin n × I) : Prop := p.2.val < 1

theorem angle_inj {p q : Fin n × I} (hp : short p) (hq : short q)
    (eq : angle p = angle q) : p = q := by
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have bound (z : Fin n × I) (hz : short z) : (z.1.val+z.2.val)/n ∈ Ico (0:ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (by positivity) z.2.property.1) h.le,(div_lt_one h).mpr ?_⟩
    have i : (z.1.val:ℝ)+1 ≤ n := by exact_mod_cast z.1.isLt
    exact lt_of_lt_of_le (add_lt_add_right hz _) i
  have inj := AddCircle.injOn_coe_Ico (1:ℝ) 0
  rw [zero_add] at inj
  have e := (div_left_inj₀ h.ne').mp (inj (bound p hp) (bound q hq) eq)
  have index (z : Fin n × I) (a : short z) : ⌊(z.1.val:ℝ)+z.2.val⌋₊ = z.1.val :=
    (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) z.2.property.1)).mpr
      ⟨le_add_of_nonneg_right z.2.property.1,add_lt_add_right a _⟩
  have same : p.1 = q.1 := Fin.ext (by rw [← index p hp,← index q hq,e])
  rw [same] at e
  exact Prod.ext same (Subtype.ext (add_left_cancel e))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Fin n → E)

def point (p : Fin n × I) : E := s p.1 + p.2.val • (s (p.1+1)-s p.1)

theorem point_cont : Continuous (point s) := by
  have a : Continuous s := continuous_of_discreteTopology
  have b : Continuous (fun i : Fin n => s (i+1)-s i) := continuous_of_discreteTopology
  exact (a.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul (b.comp continuous_fst))

theorem point_range :
    range (point s) = ⋃ i, segment ℝ (s i) (s (i+1)) := by
  ext x
  simp only [segment_eq_image',mem_iUnion,mem_image,mem_range,Prod.exists,Subtype.exists,exists_prop,point]

theorem normalize (p : Fin n × I) :
    ∃ q, short q ∧ angle p = angle q ∧ point s p = point s q := by
  rcases p.2.property.2.eq_or_lt with e | lt
  · exact ⟨(p.1+1,0),zero_lt_one,
      (congrArg angle (show p = (p.1,1) from Prod.ext rfl (Subtype.ext e))).trans (angle_succ p.1),
      by simp [point,e]⟩
  exact ⟨p,lt,rfl,rfl⟩

theorem point_inj (ne : ∀ i, s i ≠ s (i+1)) (hs : Injective s)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (s i) (s (i+1)),
      x ∈ segment ℝ (s j) (s (j+1)) → x = s i ∨ x = s (i+1))
    {p q : Fin n × I} (hp : short p) (hq : short q)
    (eq : point s p = point s q) : p = q := by
  have inj (i : Fin n) : Injective (fun t : I => point s (i,t)) := by
    intro t u e
    exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.mpr (ne i).symm)
      (add_left_cancel e))
  have endpoint {r z : Fin n × I} (hr : short r) (e : point s r = point s z)
      (d : r.1 ≠ z.1) : point s r = s r.1 := by
    have mem (w : Fin n × I) : point s w ∈ segment ℝ (s w.1) (s (w.1+1)) := by
      rw [segment_eq_image']
      exact ⟨w.2.val,w.2.property,rfl⟩
    refine (meet _ _ d _ (mem r) (e.symm ▸ mem z)).resolve_right ?_
    intro last
    have bad : r.2 = 1 := inj r.1 (last.trans (by simp [point]))
    exact hr.ne (congrArg Subtype.val bad)
  have same : p.1 = q.1 := by
    by_contra d
    exact d (hs ((endpoint hp eq d).symm.trans (eq.trans (endpoint hq eq.symm (Ne.symm d)))))
  obtain ⟨i,t⟩ := p
  obtain ⟨j,u⟩ := q
  change i = j at same
  subst j
  exact Prod.ext rfl (inj i eq)

theorem circle (ne : ∀ i, s i ≠ s (i+1)) (hs : Injective s)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (s i) (s (i+1)),
      x ∈ segment ℝ (s j) (s (j+1)) → x = s i ∨ x = s (i+1)) :
    ∃ γ : T → E, IsEmbedding γ ∧ range γ = ⋃ i, segment ℝ (s i) (s (i+1)) := by
  have same (p q : Fin n × I) : angle p = angle q ↔ point s p = point s q := by
    obtain ⟨p',h,ep,fp⟩ := normalize s p
    obtain ⟨q',k,eq,fq⟩ := normalize s q
    rw [ep,eq,fp,fq]
    exact ⟨fun e => congrArg _ (angle_inj h k e),fun e => congrArg _ (point_inj s ne hs meet h k e)⟩
  obtain ⟨r,hr⟩ := (angle_surj (n := n)).hasRightInverse
  have eq : (point s ∘ r) ∘ angle = point s := funext fun p => (same _ _).mp (hr _)
  have quot := IsQuotientMap.of_surjective_continuous (angle_surj (n := n)) angle_cont
  have cg : Continuous (point s ∘ r) := quot.continuous_iff.mpr (by rw [eq]; exact point_cont s)
  have ig : Injective (point s ∘ r) := fun {x y} e =>
    (hr x).symm.trans (((same (r x) (r y)).mpr e).trans (hr y))
  refine ⟨_,(cg.isClosedEmbedding ig).isEmbedding,?_⟩
  rw [← (angle_surj (n := n)).range_comp (point s ∘ r),eq,point_range]

end
end WeakSakuma.SegmentCycle
end
end

/-! ## CycleGraph -/
section

/-!
# Ordering the edges of a degree two graph

A step first reverses an edge and then switches the edge at the
new vertex. A walk to a reversed edge would reflect to a fixed
vertex or edge. The two directions therefore form distinct periodic
orbits. Choose one of each pair and list its edges in cyclic order.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
open scoped Classical
noncomputable section

theorem cycle_graph {D : Type} [Finite D] (r s : D → D)
    (ri : Involutive r) (si : Involutive s) (rn : ∀ x, r x ≠ x) (sn : ∀ x, s x ≠ x) :
    ∃ (L : Type) (_ : Fintype L) (n : L → ℕ) (nz : ∀ l, NeZero (n l))
      (e : ∀ l, Fin (n l) → D),
      (∀ l, Injective (e l)) ∧
      (∀ l m, l ≠ m → Disjoint (range (e l)) (range (e m))) ∧
      (∀ x, ∃ l i, e l i = x ∨ e l i = r x) ∧
      (∀ l i m j, e l i ≠ r (e m j)) ∧
      ∀ l, letI := nz l
           ∀ i, e l (i+1) = s (r (e l i)) := by
  let f := s ∘ r
  have inj : Injective f := si.injective.comp ri.injective
  have back (x) : f (r (f x)) = r x := by simp only [f,comp_apply,ri _,si _]
  have never (n : ℕ) (x : D) : f^[n] x ≠ r x := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      match n with
      | 0 => exact (rn x).symm
      | 1 => exact sn (r x)
      | k+2 =>
        intro h
        rw [iterate_succ_apply',iterate_succ_apply] at h
        exact ih k (by omega) (f x) (inj (h.trans (back x).symm))
  let O := periodicOrbit f
  have per := inj.mem_periodicPts
  let C (x) : Set (Cycle D) := {O x,O (r x)}
  have flip (x) : C (r x) = C x := by simp only [C,ri _,pair_comm (O (r x)) (O x)]
  have step (x) : C (f x) = C x := by
    have h := periodicOrbit_apply_eq (per (r (f x)))
    rw [back] at h
    simp only [C,O,periodicOrbit_apply_eq (per x),h]
  let L := ↥(range C)
  let d (l : L) := l.property.choose
  have hd (l : L) : C (d l) = l.val := l.property.choose_spec
  let n (l) := minimalPeriod f (d l)
  have nz (l) : NeZero (n l) := ⟨(minimalPeriod_pos_of_mem_periodicPts (per _)).ne'⟩
  let e (l) (i : Fin (n l)) := f^[i.val] (d l)
  have tag (l i) : C (e l i) = l.val := by
    suffices h : ∀ k : ℕ, C (f^[k] (d l)) = l.val from h i.val
    intro k
    induction k with
    | zero => exact hd l
    | succ k ih => rw [iterate_succ_apply',step,ih]
  refine ⟨L,Fintype.ofFinite L,n,nz,e,?_,?_,?_,?_,?_⟩
  · exact fun l i j h => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := d l) i.isLt j.isLt).mp h)
  · intro l m ne
    apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    exact ne (Subtype.ext (by rw [← tag l i,← tag m j,h]))
  · intro x
    let l : L := ⟨C x,x,rfl⟩
    have hit (y) (hy : O (d l) = O y) : ∃ i, e l i = y := by
      have mem : y ∈ O (d l) := hy.symm ▸ self_mem_periodicOrbit (per y)
      obtain ⟨k,h⟩ := (mem_periodicOrbit_iff (per _)).mp mem
      exact ⟨⟨k % n l,Nat.mod_lt _ (NeZero.pos _)⟩,iterate_mod_minimalPeriod_eq.trans h⟩
    have hx : O (d l) ∈ C x := by
      change O (d l) ∈ l.val
      rw [← hd]
      exact mem_insert _ _
    rcases mem_insert_iff.mp hx with h|h
    · obtain ⟨i,hi⟩ := hit _ h
      exact ⟨l,i,.inl hi⟩
    obtain ⟨i,hi⟩ := hit _ (mem_singleton_iff.mp h)
    exact ⟨l,i,.inr hi⟩
  · intro l i m j h
    obtain rfl : l = m := Subtype.ext (by rw [← tag l i,← tag m j,h,flip])
    have hit : r (e l j) ∈ O (e l j) := by
      rw [← h]
      change e l i ∈ periodicOrbit f (f^[j.val] (d l))
      rw [periodicOrbit_apply_iterate_eq (per _) _]
      exact iterate_mem_periodicOrbit (per _) _
    obtain ⟨k,hk⟩ := (mem_periodicOrbit_iff (per _)).mp hit
    exact never k _ hk
  intro l i
  change f^[(i+1).val] (d l) = f (f^[i.val] (d l))
  rw [← iterate_succ_apply' f,Nat.succ_eq_add_one]
  have eq : (i+1).val = (i.val+1) % n l := Nat.add_mod_mod i.val 1 (n l)
  rw [eq]
  exact iterate_mod_minimalPeriod_eq

end
end WeakSakuma
end
end

/-! ## StarNerve -/
section


/-!
# The closed patch nerve of the top level

Enlarge the lifted patches to an open cover with the same finite intersections
and connected members. A point of the cover moves within one of its original
patches to the barycenter of its support. This puts it simultaneously in all
the original patches whose enlargements contained it. Consequently every
two-element-valued cocycle of the closed patch nerve is exact at termination.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower Terminal
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

/-- A point belongs to the enlargement if the label is positive there and
every lifted patch through the point meets the original lifted patch. -/
def enlarged (r : Projection L.stage B) (i : Fin n) : Set B.X :=
  {p | 0 < (r.q p).val (L.v i) ∧ ∀ j, p ∈ L.piece B j → (L.piece B i ∩ L.piece B j).Nonempty}

theorem projected (r : Projection L.stage B) {p : B.X} {i : Fin n}
    (hp : p ∈ L.piece B i) : r.q p ∈ L.patch i := by
  rw [← L.piece_target r i]
  exact ⟨p,hp,rfl⟩

theorem piece_sub (r : Projection L.stage B) (i : Fin n) : L.piece B i ⊆ L.enlarged r i :=
  fun p hp => ⟨L.pos.trans_le (L.projected r hp),fun _ h => ⟨p,hp,h⟩⟩

theorem mem_piece_of_meet (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} (h : (L.piece B i ∩ L.piece B j).Nonempty)
    {p : B.X} (hp : p ∈ L.piece B j) (hpi : r.q p ∈ L.patch i) : p ∈ L.piece B i := by
  rw [← L.piece_target r i] at hpi
  obtain ⟨q,hq,hqp⟩ := hpi
  exact (L.coincide_of_meet tr r h hq hp hqp) ▸ hq

theorem bw_center (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) (x : ↥K.points) :
    ∃ y : ↥K.points, (∀ v, x.val v = 0 → y.val v = 0) ∧
      ∀ v, 0 < x.val v → a < y.val v := by
  classical
  let S := Finset.univ.filter fun v => x.val v ≠ 0
  have eq : (↑S : Set V) = {v | x.val v ≠ 0} := by ext; simp [S]
  have count : S.card ≤ 4 := by
    rw [← Set.ncard_coe_finset,eq]
    exact dim _ x.property
  have ne : S.Nonempty := by
    by_contra h
    have hz (v) : x.val v = 0 := by
      by_contra hv
      exact h ⟨v,by simp [S,hv]⟩
    have total := K.total _ x.property
    simp [hz] at total
  have pos : (0:ℝ) < S.card := by exact_mod_cast ne.card_pos
  let y := fun v => if v ∈ S then (1 / S.card : ℝ) else 0
  have sub (v) (h : x.val v = 0) : y v = 0 := by simp [y,S,h]
  have mem : y ∈ K.points := by
    apply K.face _ x.property y _ _ sub
    · intro v
      unfold y
      split <;> positivity
    simp only [y,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel pos.ne'
  refine ⟨⟨y,mem⟩,sub,fun v hv => ?_⟩
  change a < y v
  rw [show y v = (1/S.card:ℝ) by simp [y,S,hv.ne']]
  exact small.trans_le (one_div_le_one_div_of_le pos (by exact_mod_cast count))

variable {L}

end
end WeakSakuma.StarGraph
end
end

/-! ## StarCells -/
section


/-!
# Finite polyhedral realization of every ascent level

For each lifted piece i, use the barycentric coordinate of its label
on the open enlargement of i and use zero elsewhere. On each lifted
piece this is a linear function of the original coordinates. The extra
coordinates separate the different preimages of the same base point.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

theorem enlarged_on_piece (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    {p : B.X} {j : Fin n} (hj : p ∈ L.piece B j) (i : Fin n) :
    p ∈ L.enlarged r i ↔ 0 < (r.q p).val (L.v i) ∧ (L.piece B i ∩ L.piece B j).Nonempty := by
  refine ⟨fun hp => ⟨hp.1,hp.2 _ hj⟩,?_⟩
  rintro ⟨pos,h⟩
  obtain ⟨y,_,big⟩ := bw_center small dim (r.q p)
  have mem : y ∈ L.patch j := (big _ (L.piece_sub r j hj).1).le
  rw [← L.piece_target r j] at mem
  obtain ⟨q,hq,eq⟩ := mem
  subst y
  refine ⟨pos,fun k hk => ⟨q,L.mem_piece_of_meet tr r h hq (big _ pos).le,?_⟩⟩
  exact L.mem_piece_of_meet tr r ⟨p,hk,hj⟩ hq (big _ (L.piece_sub r k hk).1).le

open scoped Classical in
def coordinates (r : Projection L.stage B) (p : B.X) : (V → ℝ) × (Fin n → ℝ) :=
  ((r.q p).val,fun i => if p ∈ L.enlarged r i then (r.q p).val (L.v i) else 0)

open scoped Classical in
def linearCopy (B : Stage ↥L.block) (j : Fin n) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) × (Fin n → ℝ) :=
  LinearMap.id.prod (LinearMap.pi fun i =>
    if (L.piece B i ∩ L.piece B j).Nonempty then LinearMap.proj (L.v i) else 0)

theorem linear_on_piece (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4)
    {p : B.X} {j : Fin n} (hj : p ∈ L.piece B j) :
    L.coordinates r p = L.linearCopy B j (r.q p).val := by
  classical
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [coordinates,linearCopy,LinearMap.prod_apply,
    L.enlarged_on_piece tr r small dim hj i]
  by_cases h : (L.piece B i ∩ L.piece B j).Nonempty
  · by_cases pos : 0 < (r.q p).val (L.v i)
    · simp [h,pos]
    have z := le_antisymm (le_of_not_gt pos) (K.nonneg _ (r.q p).property (L.v i))
    simp [h,z]
  simp [h]

theorem coordinates_continuous (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    Continuous (L.coordinates r) := by
  apply (locallyFinite_of_finite (L.piece B)).continuous
  · exact eq_univ_of_forall (fun p => mem_iUnion.mpr (L.piece_cover full p))
  · exact fun j => (L.piece_compact B j).isClosed
  intro j
  exact ((L.linearCopy B j).continuous_of_finiteDimensional.comp
    r.cont.subtype_val).continuousOn.congr fun _ h => L.linear_on_piece tr r small dim h

theorem coordinates_embedding (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) :
    IsClosedEmbedding (L.coordinates r) := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  letI : CompactSpace B.X := full.compact
  apply (L.coordinates_continuous full tr r small dim).isClosedEmbedding
  intro p q eq
  obtain ⟨i,hi⟩ := L.piece_cover full p
  obtain ⟨j,hj⟩ := L.piece_cover full q
  have same : r.q p = r.q q := Subtype.ext (congrArg Prod.fst eq)
  have h : q ∈ L.enlarged r i := by
    by_contra hq
    have eqi := congrFun (congrArg Prod.snd eq) i
    simp only [coordinates,if_pos (L.piece_sub r i hi),if_neg hq] at eqi
    exact (L.piece_sub r i hi).1.ne' eqi
  exact L.coincide_of_meet tr r (h.2 j hj) hi hj same

section Cell
variable (v : V) (a : ℝ) (s : Set V)

/-- An original simplex truncated to keep the coordinate v at least a. -/
def truncated (v : V) (a : ℝ) (s : Set V) : Set (V → ℝ) :=
  {x | (∀ w, 0 ≤ x w) ∧ (∑ w, x w) = 1 ∧ (∀ w ∉ s, x w = 0) ∧ a ≤ x v}

open scoped Classical in
def corner (v : V) (a : ℝ) (w u : V) : ℝ :=
  (if u = v then a else 0) + (if u = w then 1-a else 0)

theorem convex_truncated : Convex ℝ (truncated v a s) := by
  rintro x ⟨xn,xt,xs,xv⟩ y ⟨yn,yt,ys,yv⟩ b c hb hc hbc
  refine ⟨fun w => add_nonneg (mul_nonneg hb (xn w)) (mul_nonneg hc (yn w)),?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      xt,yt,mul_one,hbc]
  · intro w hw
    simp [xs w hw,ys w hw]
  have le := add_le_add (mul_le_mul_of_nonneg_left xv hb) (mul_le_mul_of_nonneg_left yv hc)
  rw [← add_mul,hbc,one_mul] at le
  exact le

theorem corner_mem (ha : 0 ≤ a) (hl : a < 1) (hv : v ∈ s) {w : V} (hw : w ∈ s) :
    corner v a w ∈ truncated v a s := by
  classical
  refine ⟨fun u => ?_,?_,fun u hu => ?_,?_⟩
  · exact add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg (sub_nonneg.mpr hl.le) le_rfl)
  · simp only [corner,Finset.sum_add_distrib]
    simp
  · have n : u ≠ v := fun h => hu (h.symm ▸ hv)
    have m : u ≠ w := fun h => hu (h.symm ▸ hw)
    simp [corner,n,m]
  simp only [corner,if_true]
  exact le_add_of_nonneg_right (ite_nonneg (sub_nonneg.mpr hl.le) le_rfl)

theorem truncated_hull (ha : 0 ≤ a) (hl : a < 1) (hv : v ∈ s) :
    truncated v a s = convexHull ℝ (corner v a '' s) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min (image_subset_iff.mpr
    fun _ hw => corner_mem v a s ha hl hv hw) (convex_truncated v a s))
  rintro x ⟨xn,xt,xs,xv⟩
  let b (u : V) := if u = v then a else 0
  let t (u : V) := (x u - b u) * (1-a)⁻¹
  have hpos : 0 < 1-a := sub_pos.mpr hl
  have nonneg (u : V) (_ : u ∈ s.toFinset) : 0 ≤ t u := by
    apply mul_nonneg _ (inv_nonneg.mpr hpos.le)
    unfold b
    split
    · subst u
      exact sub_nonneg.mpr xv
    exact sub_nonneg.mpr (xn _)
  have mass : ∑ u ∈ s.toFinset, x u = 1 :=
    (Finset.sum_subset (Finset.subset_univ _)
      (fun u _ h => xs u (by simpa using h))).trans xt
  have total : ∑ u ∈ s.toFinset, t u = 1 := by
    simp only [t,← Finset.sum_mul,Finset.sum_sub_distrib,mass]
    have sb : ∑ u ∈ s.toFinset, b u = a := by simp [b,hv]
    rw [sb,mul_inv_cancel₀ hpos.ne']
  have bary : ∑ u ∈ s.toFinset, t u • corner v a u = x := by
    funext w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,corner,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,total,one_mul]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq]
    by_cases h : w ∈ s
    · rw [if_pos (Set.mem_toFinset.mpr h)]
      change b w + (x w - b w) * (1 - a)⁻¹ * (1-a) = x w
      rw [mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one,add_sub_cancel]
    have n : w ≠ v := fun e => h (e.symm ▸ hv)
    simp [n,h,xs w h]
  rw [← bary]
  exact (convex_convexHull ℝ _).sum_mem nonneg total fun u hu =>
    subset_convexHull ℝ _ ⟨u,Set.mem_toFinset.mp hu,rfl⟩

end Cell


end
end WeakSakuma.StarGraph
end
end

/-! ## Frontier -/
section


/-!
# Local product at a truncated vertex star frontier

A direction common to the active coordinates, balanced by a larger coordinate,
makes the maximum of their excesses exactly the second product coordinate.
-/

@[expose] public section
namespace WeakSakuma.Frontier

open Set Topology
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V}

def height (A : Finset V) (hA : A.Nonempty) (a : ℝ) (x : V → ℝ) : ℝ :=
  A.sup' hA (fun i => x i - a)

def face (K : Tower.Complex V) (A : Finset V) (hA : A.Nonempty) (a : ℝ) : Set ↥K.points :=
  {x | height A hA a x.val = 0}

def region (K : Tower.Complex V) (A : Finset V) (a : ℝ) : Set ↥K.points :=
  {y | ∃ i ∈ A, a ≤ y.val i}

section Height

variable (A : Finset V) (hA : A.Nonempty) (a : ℝ)

omit [Fintype V] in
theorem continuous_height : Continuous (height A hA a) :=
  Continuous.finset_sup'_apply (f := fun i (y : V → ℝ) => y i - a) hA
    (fun i _ => (continuous_apply i).sub continuous_const)

omit [Fintype V] in
theorem height_eq (y : V → ℝ) : ∃ i ∈ A, height A hA a y = y i - a :=
  Finset.exists_mem_eq_sup' hA _

omit [Fintype V] in
theorem le_height (y : V → ℝ) {i : V} (hi : i ∈ A) : y i - a ≤ height A hA a y :=
  Finset.le_sup' (fun j => y j - a) hi

omit [Fintype V] in
theorem height_zero (x : V → ℝ) (hx : ∀ i ∈ A, x i = a) : height A hA a x = 0 := by
  obtain ⟨i,hi,he⟩ := height_eq A hA a x
  rw [he, hx i hi, sub_self]

theorem mem_region (y : ↥K.points) : y ∈ region K A a ↔ 0 ≤ height A hA a y.val := by
  constructor
  · rintro ⟨i,hi,hy⟩
    exact (sub_nonneg.mpr hy).trans (le_height A hA a y.val hi)
  · intro hy
    obtain ⟨i,hi,he⟩ := height_eq A hA a y.val
    rw [he] at hy
    exact ⟨i,hi,sub_nonneg.mp hy⟩

end Height

section Shift

variable [DecidableEq V] (A : Finset V) (w : V)

def dir (i : V) : ℝ :=
  (if i ∈ A then (1 : ℝ) else 0) - (if i = w then (A.card : ℝ) else 0)

def shift (y : V → ℝ) (t : ℝ) (i : V) := y i + t * dir A w i

def active : Set (V → ℝ) := {y | ∀ i ∈ insert w A, 0 < y i}

theorem dir_sum : ∑ i, dir A w i = 0 := by
  simp [dir,Finset.sum_sub_distrib,Finset.sum_ite_mem]

omit [Fintype V] in
theorem shift_active (hw : w ∉ A) (y : V → ℝ) (t : ℝ) {i : V} (hi : i ∈ A) :
    shift A w y t i = y i + t := by
  have ne : i ≠ w := fun e => hw (e ▸ hi)
  simp [shift,dir,hi,ne]

omit [Fintype V] in
theorem shift_inactive (y : V → ℝ) (t : ℝ) {i : V} (hi : i ∉ insert w A) :
    shift A w y t i = y i := by
  simp only [Finset.mem_insert,not_or] at hi
  simp [shift,dir,hi.1,hi.2]

omit [Fintype V] in
theorem shift_zero (y : V → ℝ) : shift A w y 0 = y := by
  ext i
  simp [shift]

omit [Fintype V] in
theorem shift_cancel (y : V → ℝ) (t : ℝ) : shift A w (shift A w y t) (-t) = y := by
  ext i
  simp [shift]

omit [Fintype V] in
theorem shift_undo (y : V → ℝ) (t : ℝ) : shift A w (shift A w y (-t)) t = y := by
  simpa only [neg_neg] using shift_cancel A w y (-t)

omit [Fintype V] in
theorem height_shift (hA : A.Nonempty) (a : ℝ) (hw : w ∉ A) (y : V → ℝ) (t : ℝ) :
    height A hA a (shift A w y t) = height A hA a y + t := by
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := height_eq A hA a (shift A w y t)
    rw [he,shift_active A w hw y t hi]
    linarith [le_height A hA a y hi]
  · obtain ⟨i,hi,he⟩ := height_eq A hA a y
    have e := le_height A hA a (shift A w y t) hi
    rw [shift_active A w hw y t hi] at e
    linarith

omit [Fintype V] in
theorem continuous_shift {X : Type*} [TopologicalSpace X] {y : X → V → ℝ} {t : X → ℝ}
    (cy : Continuous y) (ct : Continuous t) :
    Continuous fun x => shift A w (y x) (t x) :=
  continuous_pi fun i => ((continuous_apply i).comp cy).add (ct.mul continuous_const)

omit [Fintype V] in
theorem isOpen_active : IsOpen (active A w) := by
  have he : active A w = ⋂ i ∈ insert w A, {y : V → ℝ | 0 < y i} := by
    ext x
    simp [active]
  rw [he]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)

omit [Fintype V] in
theorem support_shift (y : V → ℝ) (t : ℝ) (hy : y ∈ active A w)
    (ht : shift A w y t ∈ active A w) (i : V) : shift A w y t i = 0 ↔ y i = 0 := by
  by_cases hi : i ∈ insert w A
  · exact iff_of_false (ht i hi).ne' (hy i hi).ne'
  rw [shift_inactive A w y t hi]

theorem mem_shift (y : ↥K.points) (t : ℝ) (hy : y.val ∈ active A w)
    (ht : shift A w y.val t ∈ active A w) : shift A w y.val t ∈ K.points := by
  refine K.face _ y.property _ ?_ ?_ fun i => (support_shift A w _ _ hy ht i).mpr
  · intro i
    by_cases hi : i ∈ insert w A
    · exact (ht i hi).le
    rw [shift_inactive A w _ _ hi]
    exact K.nonneg _ y.property i
  · simp only [shift,Finset.sum_add_distrib,← Finset.mul_sum,K.total _ y.property,
      dir_sum,mul_zero,add_zero]

end Shift

section Product

variable [DecidableEq V] (K : Tower.Complex V) (A : Finset V) (hA : A.Nonempty) (a : ℝ) (w : V)

def source : Set ↥K.points := {y | y.val ∈ active A w ∧
  shift A w y.val (-height A hA a y.val) ∈ active A w}

def target : Set (↥(face K A hA a) × ℝ) := {p | p.1.val.val ∈ active A w ∧
  shift A w p.1.val.val p.2 ∈ active A w}

theorem open_source : IsOpen (source K A hA a w) :=
  ((isOpen_active A w).preimage continuous_subtype_val).inter
    ((isOpen_active A w).preimage (continuous_shift A w continuous_subtype_val
      ((continuous_height A hA a).comp continuous_subtype_val).neg))

theorem open_target : IsOpen (target K A hA a w) := by
  have cy : Continuous (fun p : ↥(face K A hA a) × ℝ => p.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  exact ((isOpen_active A w).preimage cy).inter
    ((isOpen_active A w).preimage (continuous_shift A w cy continuous_snd))

theorem mem_source (ha : 0 < a) (x : ↥K.points) (hx : ∀ i ∈ A, x.val i = a)
    (hw : a < x.val w) : x ∈ source K A hA a w := by
  have h : x.val ∈ active A w := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha.trans hw
    · exact ha.trans_eq (hx i hi).symm
  refine ⟨h,?_⟩
  rw [height_zero A hA a _ hx,neg_zero,shift_zero]
  exact h

def forward (hw : w ∉ A) (y : ↥(source K A hA a w)) : ↥(target K A hA a w) :=
  ⟨(⟨⟨shift A w y.val.val (-height A hA a y.val.val),
         mem_shift A w y.val _ y.property.1 y.property.2⟩,by
      change height A hA a (shift A w y.val.val _) = 0
      rw [height_shift A w hA a hw,add_neg_cancel]⟩,
    height A hA a y.val.val), by
      refine ⟨y.property.2,?_⟩
      change shift A w (shift A w y.val.val (-height A hA a y.val.val))
        (height A hA a y.val.val) ∈ active A w
      rw [shift_undo]
      exact y.property.1⟩

def backward (hw : w ∉ A) (p : ↥(target K A hA a w)) : ↥(source K A hA a w) :=
  ⟨⟨shift A w p.val.1.val.val p.val.2,mem_shift A w p.val.1.val _ p.property.1 p.property.2⟩,by
    refine ⟨p.property.2,?_⟩
    change shift A w (shift A w p.val.1.val.val p.val.2)
      (-height A hA a (shift A w p.val.1.val.val p.val.2)) ∈ active A w
    have hp : height A hA a p.val.1.val.val = 0 := p.val.1.property
    rw [height_shift A w hA a hw,hp,zero_add,shift_cancel]
    exact p.property.1⟩

def product (hw : w ∉ A) : ↥(source K A hA a w) ≃ₜ ↥(target K A hA a w) where
  toFun := forward K A hA a w hw
  invFun := backward K A hA a w hw
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact shift_undo A w y.val.val (height A hA a y.val.val)
  right_inv p := by
    have hp : height A hA a p.val.1.val.val = 0 := p.val.1.property
    have ht : height A hA a (shift A w p.val.1.val.val p.val.2) = p.val.2 := by
      rw [height_shift A w hA a hw,hp,zero_add]
    apply Subtype.ext
    refine Prod.ext ?_ ht
    apply Subtype.ext
    apply Subtype.ext
    change shift A w (shift A w p.val.1.val.val p.val.2)
      (-height A hA a (shift A w p.val.1.val.val p.val.2)) = p.val.1.val.val
    rw [ht,shift_cancel]
  continuous_toFun := by
    have cy : Continuous (fun y : ↥(source K A hA a w) => y.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have ct := (continuous_height A hA a).comp cy
    exact ((((continuous_shift A w cy ct.neg).subtype_mk _).subtype_mk _).prodMk ct).subtype_mk _
  continuous_invFun := by
    have cy : Continuous (fun p : ↥(target K A hA a w) => p.val.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val.fst)
    exact ((continuous_shift A w cy continuous_subtype_val.snd).subtype_mk _).subtype_mk _

end Product

end
end WeakSakuma.Frontier
end
end

/-! ## Link -/
section


/-!
# The transverse chart from the ordinary edge link

The link of an edge is used in its unbounded conical realization. Only two
vertices of the smallest simplex are needed. A second transfer fixes the
coordinate of the first vertex. The total weight determines the other one.
The free coordinates lie in the cone on the link of this edge.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V}

def showsFace (i w : V) (p y : V → ℝ) : Prop :=
  ∀ v, y v = 0 ↔ v ≠ i ∧ v ≠ w ∧ p v = 0

/-- The coordinates away from the edge are nonnegative, with arbitrary
total weight. Their support joined to the edge must span a simplex. -/
def cone (K : Tower.Complex V) (i w : V) : Set (V → ℝ) :=
  {p | p i = 0 ∧ p w = 0 ∧ (∀ v, 0 ≤ p v) ∧ ∃ y : ↥K.points, showsFace i w p y.val}

def coneBoundary (D : Set ↥K.points) (i w : V) : Set ↥(cone K i w) :=
  {p | ∃ y ∈ D, showsFace i w p.val y.val}

/-- The old boundary is a union of faces. Each edge has the usual plane
or half-plane charts on the cone over its link. -/
structure EdgeCharts (K : Tower.Complex V) (D : Set ↥K.points) : Prop where
  support : ∀ x y : ↥K.points, (∀ v, x.val v = 0 ↔ y.val v = 0) → (x ∈ D ↔ y ∈ D)
  edge : ∀ i w : V, i ≠ w → ∀ p : ↥(cone K i w), SectionChart (coneBoundary D i w) p

section Eliminate

variable [DecidableEq V] (i w : V) (a : ℝ)

def forget (y : V → ℝ) (v : V) : ℝ := if v = i ∨ v = w then 0 else y v

def restore (p : V → ℝ) (v : V) : ℝ :=
  p v + (if v = i then a else 0) + (if v = w then 1 - a - ∑ u, p u else 0)

omit [Fintype V] in
theorem continuous_forget : Continuous (forget i w) := by
  refine continuous_pi fun v => ?_
  unfold forget
  split
  · exact continuous_const
  · exact continuous_apply _

theorem continuous_restore : Continuous (restore i w a) := by
  refine continuous_pi fun v => ?_
  unfold restore
  split <;> split <;> fun_prop

theorem restore_sum (p : V → ℝ) : ∑ v, restore i w a p v = 1 := by
  simp [restore,Finset.sum_add_distrib]
  ring

theorem restore_forget (h : i ≠ w) (y : V → ℝ) (hi : y i = a) (hy : ∑ v, y v = 1) :
    restore i w a (forget i w y) = y := by
  have dec : y = fun v => forget i w y v + (if v = i then a else 0) +
      (if v = w then y w else 0) := by
    ext v
    by_cases e : v = i
    · subst v; simp [forget,h,hi]
    by_cases f : v = w
    · subst v; simp [forget,h.symm]
    simp [forget,e,f]
  have eq : ∑ v, forget i w y v + a + y w = 1 := by
    rw [dec] at hy
    simpa [Finset.sum_add_distrib] using hy
  have eval : 1 - a - ∑ v, forget i w y v = y w := by linarith
  unfold restore
  simpa only [restore,eval] using dec.symm

theorem forget_restore (p : ↥(cone K i w)) : forget i w (restore i w a p.val) = p.val := by
  ext v
  by_cases e : v = i
  · subst v; simp [forget,p.property.1]
  by_cases f : v = w
  · subst v; simp [forget,p.property.2.1]
  simp [forget,restore,e,f]

omit [Fintype V] in
theorem forget_shows (y : V → ℝ) (hi : 0 < y i) (hw : 0 < y w) :
    showsFace i w (forget i w y) y := by
  intro v
  by_cases e : v = i
  · subst v; simp [hi.ne']
  by_cases f : v = w
  · subst v; simp [hw.ne']
  simp [forget,e,f]

theorem forget_mem (y : ↥K.points) (hi : 0 < y.val i) (hw : 0 < y.val w) :
    forget i w y.val ∈ cone K i w := by
  refine ⟨by simp [forget],by simp [forget],?_,y,forget_shows i w _ hi hw⟩
  intro v
  unfold forget
  split
  · exact le_rfl
  exact K.nonneg _ y.property _

theorem restore_mem (p : ↥(cone K i w)) (hi : 0 < restore i w a p.val i)
    (hw : 0 < restore i w a p.val w) : restore i w a p.val ∈ K.points := by
  obtain ⟨y,h⟩ := p.property.2.2.2
  refine K.face _ y.property _ ?_ (restore_sum i w a _) ?_
  · intro v
    by_cases e : v = i
    · exact e.symm ▸ hi.le
    by_cases f : v = w
    · exact f.symm ▸ hw.le
    simpa [restore,e,f] using p.property.2.2.1 v
  · intro v hv
    obtain ⟨e,f,g⟩ := (h v).mp hv
    simp [restore,e,f,g]

end Eliminate

section SectionTransfer

variable [DecidableEq V] (A : Finset V) (hA : A.Nonempty) (a : ℝ) (i w : V)

def fixCoord (y : V → ℝ) := shift A w y (a - y i)

def fixHeight (y : V → ℝ) := shift A w y (-height A hA a y)

omit [Fintype V] in
theorem continuous_fixCoord : Continuous (fixCoord A a i w) :=
  continuous_shift A w continuous_id (continuous_const.sub (continuous_apply i))

omit [Fintype V] in
theorem continuous_fixHeight : Continuous (fixHeight A hA a w) :=
  continuous_shift A w continuous_id (continuous_height A hA a).neg

omit [Fintype V] in
theorem fixCoord_apply (hi : i ∈ A) (hw : w ∉ A) (y : V → ℝ) : fixCoord A a i w y i = a := by
  unfold fixCoord
  rw [shift_active A w hw _ _ hi]
  ring

omit [Fintype V] in
theorem fixHeight_apply (hw : w ∉ A) (y : V → ℝ) : height A hA a (fixHeight A hA a w y) = 0 := by
  unfold fixHeight
  rw [height_shift A w hA a hw,add_neg_cancel]

omit [Fintype V] in
theorem height_coord (hw : w ∉ A) (y : V → ℝ) (hy : height A hA a y = 0) :
    fixHeight A hA a w (fixCoord A a i w y) = y := by
  unfold fixHeight fixCoord
  rw [height_shift A w hA a hw,hy,zero_add,shift_cancel]

omit [Fintype V] in
theorem coord_height (hi : i ∈ A) (hw : w ∉ A) (y : V → ℝ) (hy : y i = a) :
    fixCoord A a i w (fixHeight A hA a w y) = y := by
  unfold fixCoord fixHeight
  rw [shift_active A w hw _ _ hi,hy,sub_add_cancel_left,shift_cancel]

def sectionSource (K : Tower.Complex V) : Set ↥(face K A hA a) :=
  {y | y.val.val ∈ active A w ∧ fixCoord A a i w y.val.val ∈ active A w}

def sectionTarget (K : Tower.Complex V) : Set ↥(cone K i w) :=
  {p | restore i w a p.val ∈ active A w ∧
       fixHeight A hA a w (restore i w a p.val) ∈ active A w}

theorem open_sectionSource : IsOpen (sectionSource A hA a i w K) := by
  have c : Continuous (fun y : ↥(face K A hA a) => y.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((isOpen_active A w).preimage c).inter
    ((isOpen_active A w).preimage ((continuous_fixCoord A a i w).comp c))

theorem open_sectionTarget : IsOpen (sectionTarget A hA a i w K) := by
  have c : Continuous (fun p : ↥(cone K i w) => restore i w a p.val) :=
    (continuous_restore i w a).comp continuous_subtype_val
  exact ((isOpen_active A w).preimage c).inter
    ((isOpen_active A w).preimage ((continuous_fixHeight A hA a w).comp c))

theorem mem_sectionSource (ha : 0 < a) (x : ↥(face K A hA a))
    (hx : ∀ j ∈ A, x.val.val j = a) (hi : i ∈ A) (hw : a < x.val.val w) :
    x ∈ sectionSource A hA a i w K := by
  have h := (mem_source K A hA a w ha x.val hx hw).1
  refine ⟨h,?_⟩
  unfold fixCoord
  rw [hx i hi,sub_self,shift_zero]
  exact h

theorem fixed_mem (y : ↥(sectionSource A hA a i w K)) :
    fixCoord A a i w y.val.val.val ∈ K.points :=
  mem_shift A w y.val.val _ y.property.1 y.property.2

theorem fixed_restore (hi : i ∈ A) (hw : w ∉ A) (y : ↥(sectionSource A hA a i w K)) :
    restore i w a (forget i w (fixCoord A a i w y.val.val.val)) = fixCoord A a i w y.val.val.val :=
  restore_forget i w a (fun e => hw (e ▸ hi)) _ (fixCoord_apply A a i w hi hw _)
    (K.total _ (fixed_mem A hA a i w y))

theorem restored_mem (hi : i ∈ A) (p : ↥(sectionTarget A hA a i w K)) :
    restore i w a p.val.val ∈ K.points :=
  restore_mem i w a p.val (p.property.1 i (Finset.mem_insert_of_mem hi))
    (p.property.1 w (Finset.mem_insert_self _ _))

theorem restored_coord (hi : i ∈ A) (hw : w ∉ A) (p : ↥(sectionTarget A hA a i w K)) :
    fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val)) = restore i w a p.val.val := by
  have ne : i ≠ w := fun e => hw (e ▸ hi)
  apply coord_height A hA a i w hi hw
  simp [restore,p.val.property.1,ne]

end SectionTransfer

section LinkModel

variable [DecidableEq V] (K : Tower.Complex V)
    (A : Finset V) (hA : A.Nonempty) (a : ℝ) (i w : V) (hi : i ∈ A) (hw : w ∉ A)

def toLink (hi : i ∈ A) (hw : w ∉ A) (y : ↥(sectionSource A hA a i w K)) :
    ↥(sectionTarget A hA a i w K) :=
  ⟨⟨forget i w (fixCoord A a i w y.val.val.val),forget_mem i w
    ⟨_,fixed_mem A hA a i w y⟩ (y.property.2 i (Finset.mem_insert_of_mem hi))
    (y.property.2 w (Finset.mem_insert_self _ _))⟩,by
      change restore i w a (forget i w (fixCoord A a i w y.val.val.val)) ∈ active A w ∧
        fixHeight A hA a w (restore i w a (forget i w (fixCoord A a i w y.val.val.val))) ∈ active A w
      rw [fixed_restore A hA a i w hi hw y,height_coord A hA a i w hw _ y.val.property]
      exact ⟨y.property.2,y.property.1⟩⟩

def fromLink (hi : i ∈ A) (hw : w ∉ A) (p : ↥(sectionTarget A hA a i w K)) :
    ↥(sectionSource A hA a i w K) :=
  ⟨⟨⟨fixHeight A hA a w (restore i w a p.val.val),
      mem_shift A w ⟨_,restored_mem A hA a i w hi p⟩ _ p.property.1 p.property.2⟩,
      fixHeight_apply A hA a w hw _⟩,by
    refine ⟨p.property.2,?_⟩
    change fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val)) ∈ active A w
    rw [restored_coord A hA a i w hi hw p]
    exact p.property.1⟩

def linkModel (hi : i ∈ A) (hw : w ∉ A) :
    ↥(sectionSource A hA a i w K) ≃ₜ ↥(sectionTarget A hA a i w K) where
  toFun := toLink K A hA a i w hi hw
  invFun := fromLink K A hA a i w hi hw
  left_inv y := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    change fixHeight A hA a w (restore i w a (forget i w (fixCoord A a i w y.val.val.val))) =
      y.val.val.val
    rw [fixed_restore A hA a i w hi hw y,height_coord A hA a i w hw _ y.val.property]
  right_inv p := by
    refine Subtype.ext (Subtype.ext ?_)
    change forget i w (fixCoord A a i w (fixHeight A hA a w (restore i w a p.val.val))) = p.val.val
    rw [restored_coord A hA a i w hi hw p,forget_restore i w a p.val]
  continuous_toFun := by
    have c : Continuous (fun y : ↥(sectionSource A hA a i w K) => y.val.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (((continuous_forget i w).comp ((continuous_fixCoord A a i w).comp c)).subtype_mk
      _).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun p : ↥(sectionTarget A hA a i w K) => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((((continuous_fixHeight A hA a w).comp ((continuous_restore i w a).comp c)).subtype_mk
      _).subtype_mk _).subtype_mk _

include hi hw in
theorem linkModel_support (y : ↥(sectionSource A hA a i w K)) :
    showsFace i w (linkModel K A hA a i w hi hw y).val.val y.val.val.val :=
  fun v => (support_shift A w _ _ y.property.1 y.property.2 v).symm.trans
    (forget_shows i w _ (y.property.2 i (Finset.mem_insert_of_mem hi))
      (y.property.2 w (Finset.mem_insert_self _ _)) v)

end LinkModel

theorem section_transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} {D : Set Y} {U : Set X} {W : Set Y} {x : X}
    (op : IsOpen U) (hx : x ∈ U) (ow : IsOpen W) (e : ↥U ≃ₜ ↥W)
    (base : ∀ p : ↥U, p.val ∈ B ↔ (e p).val ∈ D)
    (h : SectionChart D (e ⟨x,hx⟩).val) : SectionChart B x := by
  obtain ⟨f,src,act⟩ := chart_on_open op hx (ow.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  have edge (p : X) (hp : p ∈ f.source) : p ∈ B ↔ f p ∈ D := by
    obtain ⟨hu,eq⟩ := act p hp
    rw [eq]
    exact base ⟨p,hu⟩
  have eq : f x = (e ⟨x,hx⟩).val := (act x src).choose_spec
  rw [← eq] at h
  rcases h with ⟨c,hc,hd⟩|⟨c,hc,hd⟩
  · left
    refine ⟨f.trans c,⟨src,hc⟩,disjoint_left.mpr ?_⟩
    intro p hp hB
    exact disjoint_left.mp hd hp.2 ((edge p hp.1).mp hB)
  exact Or.inr ⟨f.trans c,⟨src,hc⟩,fun p hp => (edge p hp.1).trans (hd _ hp.2)⟩

/-- Edge links suffice for the transverse chart, regardless of how many
active truncating hyperplanes meet at the point. -/
theorem section_of_edges {D : Set ↥K.points} (H : EdgeCharts K D)
    (A : Finset V) (hA : A.Nonempty) {a : ℝ} (ha : 0 < a)
    (x : ↥(face K A hA a)) (hx : ∀ i ∈ A, x.val.val i = a)
    (w : V) (hw : a < x.val.val w) : SectionChart (Subtype.val ⁻¹' D) x := by
  classical
  obtain ⟨i,hi⟩ := id hA
  have hn : w ∉ A := fun he => hw.ne' (hx w he)
  have ne : i ≠ w := fun e => hn (e ▸ hi)
  refine section_transport (open_sectionSource A hA a i w)
    (mem_sectionSource A hA a i w ha x hx hi hw) (open_sectionTarget A hA a i w)
    (linkModel K A hA a i w hi hn) ?_ (H.edge i w ne _)
  intro y
  have h := linkModel_support K A hA a i w hi hn y
  refine ⟨fun hv => ⟨y.val.val,hv,h⟩,?_⟩
  rintro ⟨z,hz,he⟩
  exact (H.support _ _ (fun v => (he v).trans (h v).symm)).mp hz

end
end WeakSakuma.Frontier
end
end

/-! ## EdgeLink -/
section


/-!
# Normalized edge links give all transverse charts

The normalized link is the usual simplicial one, of total weight one.
A homeomorphism with a circle or a closed semicircle extends radially to
the cone. In the interval case, only the endpoints belong to the old
boundary. The cone point lies on it too.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Filter
noncomputable section

section Radial

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {T : Set F}

/-- A radial coordinate on a cone, allowed to dominate the ambient norm. -/
structure Radius (S : Set E) where
  r : E → ℝ
  cont : Continuous r
  zero : (0 : E) ∈ S
  stable : ∀ x ∈ S, ∀ c : ℝ, 0 < c → c • x ∈ S
  homogeneous : ∀ x ∈ S, ∀ c : ℝ, 0 ≤ c → r (c • x) = c * r x
  bound : ∀ x ∈ S, ‖x‖ ≤ r x

namespace Radius

variable (R : Radius S) (Q : Radius T)

def unit : Set E := {x | x ∈ S ∧ R.r x = 1}

theorem at_zero : R.r 0 = 0 := by
  simpa using R.homogeneous 0 R.zero 0 le_rfl

theorem pos (x : ↥S) (hx : x.val ≠ 0) : 0 < R.r x.val :=
  (norm_pos_iff.mpr hx).trans_le (R.bound _ x.property)

def normalize (x : ↥S) (hx : x.val ≠ 0) : ↥R.unit :=
  ⟨(R.r x.val)⁻¹ • x.val,
    R.stable _ x.property _ (inv_pos.mpr (R.pos x hx)),by
    rw [R.homogeneous _ x.property _ (inv_pos.mpr (R.pos x hx)).le,inv_mul_cancel₀ (R.pos x hx).ne']⟩

open Classical in
def lift (e : ↥R.unit → ↥Q.unit) (x : ↥S) : ↥T :=
  if hx : x.val = 0 then ⟨0,Q.zero⟩ else
    ⟨R.r x.val • (e (R.normalize x hx)).val,Q.stable _ (e _).property.1 _ (R.pos x hx)⟩

theorem lift_zero (e : ↥R.unit → ↥Q.unit) (x : ↥S) (hx : x.val = 0) :
    (R.lift Q e x).val = 0 := by
  simp only [lift,dif_pos hx]

theorem lift_ne (e : ↥R.unit → ↥Q.unit) (x : ↥S) (hx : x.val ≠ 0) :
    (R.lift Q e x).val = R.r x.val • (e (R.normalize x hx)).val := by
  simp only [lift,dif_neg hx]

theorem lift_radius (e : ↥R.unit → ↥Q.unit) (x : ↥S) :
    Q.r (R.lift Q e x).val = R.r x.val := by
  by_cases hx : x.val = 0
  · rw [lift_zero _ _ _ _ hx,hx,R.at_zero,Q.at_zero]
  rw [lift_ne _ _ _ _ hx,Q.homogeneous _ (e _).property.1 _ (R.pos x hx).le,
    (e _).property.2,mul_one]

theorem lift_inv (e : ↥R.unit ≃ₜ ↥Q.unit) (x : ↥S) : Q.lift R e.symm (R.lift Q e x) = x := by
  apply Subtype.ext
  by_cases hx : x.val = 0
  · rw [lift_zero _ _ _ _ (lift_zero _ _ _ _ hx),hx]
  have ne : (R.lift Q e x).val ≠ 0 := by
    intro z
    have h := R.lift_radius Q e x
    rw [z,Q.at_zero] at h
    exact (R.pos x hx).ne h
  have normed : Q.normalize (R.lift Q e x) ne = e (R.normalize x hx) := by
    apply Subtype.ext
    change (Q.r (R.lift Q e x).val)⁻¹ • (R.lift Q e x).val = _
    rw [R.lift_radius, R.lift_ne Q e x hx, inv_smul_smul₀ (R.pos x hx).ne']
  rw [Q.lift_ne R e.symm _ ne,normed,e.symm_apply_apply,R.lift_radius]
  exact smul_inv_smul₀ (R.pos x hx).ne' x.val

theorem lift_continuous (e : ↥R.unit ≃ₜ ↥Q.unit) : Continuous (R.lift Q e) := by
  have cr : Continuous fun x : ↥S => R.r x.val := R.cont.comp continuous_subtype_val
  have open' : IsOpen {x : ↥S | x.val ≠ 0} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  by_cases hx : x.val = 0
  · unfold ContinuousAt
    change Tendsto (fun y => (R.lift Q e y).val) (𝓝 x) (𝓝 (R.lift Q e x).val)
    rw [R.lift_zero Q e x hx]
    refine squeeze_zero_norm (a := fun y : ↥S => R.r y.val) (fun y =>
      (Q.bound _ (R.lift Q e y).property).trans_eq (R.lift_radius Q e y)) ?_
    have h := cr.tendsto x
    rw [hx,R.at_zero] at h
    exact h
  apply open'.continuousOn_iff.mp _ hx
  apply continuousOn_iff_continuous_restrict.mpr
  have cv : Continuous fun y : ↥{p : ↥S | p.val ≠ 0} => y.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  have c := R.cont.comp cv
  have cn : Continuous fun y : ↥{p : ↥S | p.val ≠ 0} => R.normalize y.val y.property :=
    ((c.inv₀ (fun y => (R.pos y.val y.property).ne')).smul cv).subtype_mk _
  exact (c.smul (continuous_subtype_val.comp (e.continuous.comp cn))).congr fun y =>
    (R.lift_ne Q e y.val y.property).symm

def extend (e : ↥R.unit ≃ₜ ↥Q.unit) : ↥S ≃ₜ ↥T where
  toFun := R.lift Q e
  invFun := Q.lift R e.symm
  left_inv := R.lift_inv Q e
  right_inv := Q.lift_inv R e.symm
  continuous_toFun := R.lift_continuous Q e
  continuous_invFun := Q.lift_continuous R e.symm

end Radius
end Radial

/-- The square and its upper half serve as polygonal circle and interval. -/
def fullPlane : Radius (univ : Set (ℝ × ℝ)) where
  r := (‖·‖)
  cont := continuous_norm
  zero := mem_univ _
  stable := fun _ _ _ _ => mem_univ _
  homogeneous := fun x _ c hc => by rw [norm_smul,Real.norm_of_nonneg hc]
  bound := fun _ _ => le_rfl

def upperPlane : Radius ({p : ℝ × ℝ | 0 ≤ p.2} : Set (ℝ × ℝ)) where
  r := (‖·‖)
  cont := continuous_norm
  zero := by simp
  stable := fun _ hp _ hc => mul_nonneg hc.le hp
  homogeneous := fun x _ c hc => by rw [norm_smul,Real.norm_of_nonneg hc]
  bound := fun _ _ => le_rfl

variable {V : Type} [Fintype V] {K : Tower.Complex V} {D : Set ↥K.points} {i w : V}

def normalized (K : Tower.Complex V) (i w : V) : Set (V → ℝ) :=
  {p | p ∈ cone K i w ∧ ∑ v, p v = 1}

/-- The usual boundary subcomplex condition and normalized edge links.
In the boundary case, the two endpoints are exactly the boundary link. -/
structure EdgeLinks (K : Tower.Complex V) (D : Set ↥K.points) : Prop where
  closedFace : ∀ x y : ↥K.points, x ∈ D → (∀ v, x.val v = 0 → y.val v = 0) → y ∈ D
  link : ∀ i w : V, i ≠ w → (cone K i w).Nonempty →
    ((∀ x ∈ D, x.val i = 0 ∨ x.val w = 0) ∧
      Nonempty (↥(normalized K i w) ≃ₜ ↥fullPlane.unit)) ∨
    (∃ e : ↥(normalized K i w) ≃ₜ ↥upperPlane.unit, ∀ x : ↥(normalized K i w),
      (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w ↔ (e x).val.2 = 0)

theorem cone_zero (ne : i ≠ w) (h : (cone K i w).Nonempty) : (0 : V → ℝ) ∈ cone K i w := by
  classical
  obtain ⟨p,hp⟩ := h
  obtain ⟨y,hy⟩ := hp.2.2.2
  let z : V → ℝ := fun v => (if v = i then 1 / 2 else 0) + (if v = w then 1 / 2 else 0)
  have hz : z ∈ K.points := by
    apply K.face _ y.property
    · intro v
      unfold z
      split <;> split <;> norm_num
    · simp [z,Finset.sum_add_distrib]
      norm_num
    · intro v hv
      obtain ⟨e,f,_⟩ := (hy v).mp hv
      simp [z,e,f]
  refine ⟨rfl,rfl,fun _ => le_rfl,⟨z,hz⟩,?_⟩
  intro v
  by_cases e : v = i
  · subst v; norm_num [z,ne]
  by_cases f : v = w
  · subst v; norm_num [z,ne.symm]
  simp [z,e,f]

theorem cone_smul (p : V → ℝ) (hp : p ∈ cone K i w) (c : ℝ) (hc : 0 < c) :
    c • p ∈ cone K i w := by
  refine ⟨by simp [hp.1],by simp [hp.2.1],fun v => mul_nonneg hc.le (hp.2.2.1 v),?_⟩
  obtain ⟨y,hy⟩ := hp.2.2.2
  refine ⟨y,fun v => ?_⟩
  simp [hy v,hc.ne']

def coneRadius (ne : i ≠ w) (h : (cone K i w).Nonempty) : Radius (cone K i w) where
  r p := ∑ v, p v
  cont := by fun_prop
  zero := cone_zero ne h
  stable := cone_smul
  homogeneous := fun p _ c _ => by simp [Finset.mul_sum]
  bound p hp := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun v _ => hp.2.2.1 v))).mpr ?_
    intro v
    rw [Real.norm_of_nonneg (hp.2.2.1 v)]
    exact Finset.single_le_sum (fun u _ => hp.2.2.1 u) (Finset.mem_univ v)

theorem same_boundary {p q : ↥(cone K i w)} (he : ∀ v, p.val v = 0 ↔ q.val v = 0) :
    p ∈ coneBoundary D i w ↔ q ∈ coneBoundary D i w := by
  unfold coneBoundary showsFace
  simp only [mem_setOf_eq,he]

theorem apex_boundary (H : EdgeLinks K D) {p q : ↥(cone K i w)} (h : p ∈ coneBoundary D i w)
    (hq : q.val = 0) : q ∈ coneBoundary D i w := by
  obtain ⟨x,hx,h₁⟩ := h
  obtain ⟨y,h₂⟩ := q.property.2.2.2
  refine ⟨y,H.closedFace x y hx ?_,h₂⟩
  intro v hv
  obtain ⟨e,f,_⟩ := (h₁ v).mp hv
  exact (h₂ v).mpr ⟨e,f,by simp [hq]⟩

theorem half_boundary (H : EdgeLinks K D) (ne : i ≠ w) (h : (cone K i w).Nonempty)
    (e : ↥(normalized K i w) ≃ₜ ↥upperPlane.unit)
    (he : ∀ x : ↥(normalized K i w),
      (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w ↔ (e x).val.2 = 0)
    (p : ↥(cone K i w)) :
    p ∈ coneBoundary D i w ↔ ((coneRadius ne h).extend upperPlane e p).val.2 = 0 := by
  let R := coneRadius ne h
  change p ∈ coneBoundary D i w ↔ (R.lift upperPlane e p).val.2 = 0
  by_cases hp : p.val = 0
  · let t : ↥upperPlane.unit := ⟨(1,0),by simp [Radius.unit,upperPlane,Prod.norm_def]⟩
    have ht : (e (e.symm t)).val.2 = 0 := by rw [e.apply_symm_apply]
    rw [R.lift_zero upperPlane e p hp]
    exact iff_of_true (apex_boundary H ((he _).mpr ht) hp) rfl
  let x : ↥(normalized K i w) := R.normalize p hp
  have hb : p ∈ coneBoundary D i w ↔ (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w := by
    apply same_boundary
    intro v
    change p.val v = 0 ↔ ((R.r p.val)⁻¹ • p.val) v = 0
    simp [(R.pos p hp).ne']
  rw [hb,he,R.lift_ne upperPlane e p hp]
  change (e x).val.2 = 0 ↔ R.r p.val * (e x).val.2 = 0
  simp [(R.pos p hp).ne']

theorem EdgeLinks.charts (H : EdgeLinks K D) : EdgeCharts K D where
  support x y hs := ⟨fun hx => H.closedFace x y hx fun v => (hs v).mp,
    fun hy => H.closedFace y x hy fun v => (hs v).mpr⟩
  edge i w ne p := by
    have h : (cone K i w).Nonempty := ⟨p.val,p.property⟩
    rcases H.link i w ne h with ⟨hi,⟨e⟩⟩|⟨e,he⟩
    · let f := ((coneRadius ne h).extend fullPlane e).trans (Homeomorph.Set.univ _)
      refine Or.inl ⟨f.toOpenPartialHomeomorph,mem_univ _,disjoint_left.mpr ?_⟩
      rintro q _ ⟨y,hy,hp⟩
      rcases hi y hy with h₁ | h₂
      · exact ((hp i).mp h₁).1 rfl
      · exact ((hp w).mp h₂).2.1 rfl
    · exact Or.inr ⟨((coneRadius ne h).extend upperPlane e).toOpenPartialHomeomorph,mem_univ _,
        fun q _ => half_boundary H ne h e he q⟩

end
end WeakSakuma.Frontier
end
end

/-! ## Walk -/
section

/-!
# A parametrization of the upper half of the unit square boundary
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Metric Function unitInterval
noncomputable section

def loopEq (b : Bool) (x y : I) : Prop :=
  x = y ∨ b = true ∧ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0)

def arc (x : I) : ↥upperPlane.unit :=
  ⟨(max (-1 : ℝ) (min 1 (4*x.val-2)),min 1 (2-|4*x.val-2|)), by
    have hx := x.property.1
    have hy := x.property.2
    change 0 ≤ min 1 (2-|4*x.val-2|) ∧
      ‖(max (-1 : ℝ) (min 1 (4*x.val-2)),min 1 (2-|4*x.val-2|))‖ = 1
    rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs]
    have ub : |4*x.val-2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨le_min (by norm_num) (by linarith),?_⟩
    rw [abs_of_nonneg (le_min (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ 2 - |4*x.val-2| by linarith))]
    rcases le_total (4*x.val-2) (-1) with h|h
    · rw [min_eq_right (by linarith : 4*x.val-2 ≤ 1),max_eq_left h,abs_neg,abs_one,max_eq_left (min_le_left _ _)]
    rcases le_total (4*x.val-2) 1 with u|u
    · have m := abs_le.mpr ⟨h,u⟩
      rw [min_eq_right u,max_eq_right h,min_eq_left (by linarith : 1 ≤ 2-|4*x.val-2|),max_eq_right m]
    rw [min_eq_left u,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_one,max_eq_left (min_le_left _ _)]⟩

theorem arc_eq (x y : I) : arc x = arc y ↔ loopEq false x y := by
  have inv (t : I) : (arc t).val.1 * (2 - (arc t).val.2) = 4*t.val-2 := by
    simp only [arc]
    rcases le_total (4*t.val-2) (-1) with h|h
    · rw [min_eq_right (by linarith : 4*t.val-2 ≤ 1),max_eq_left h,abs_of_nonpos (by linarith),
        min_eq_right (by linarith)]
      ring
    rcases le_total (4*t.val-2) 1 with u|u
    · rw [min_eq_right u,max_eq_right h,min_eq_left (by have := abs_le.mpr ⟨h,u⟩; linarith)]
      ring
    rw [min_eq_left u,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_nonneg (by linarith),
        min_eq_right (by linarith)]
    ring
  simp only [loopEq,Bool.false_eq_true,false_and,or_false]
  refine ⟨fun h => Subtype.ext ?_,congrArg arc⟩
  have := inv x
  rw [h,inv] at this
  linarith

theorem arc_end (t : I) : (arc t).val.2 = 0 ↔ t = 0 ∨ t = 1 := by
  simp only [arc,Subtype.ext_iff]
  change _ ↔ t.val = 0 ∨ t.val = 1
  have := t.property.1
  have := t.property.2
  grind

theorem arc_surj : Surjective arc := by
  rintro ⟨⟨x,y⟩,h⟩
  change 0 ≤ y ∧ ‖(x,y)‖ = 1 at h
  rw [Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs] at h
  rcases h with ⟨hy,h⟩
  have xy : (-1 ≤ x ∧ x ≤ 1 ∧ y = 1) ∨ (x = -1 ∧ y ≤ 1) ∨ (x = 1 ∧ y ≤ 1) := by
    rw [abs_of_nonneg hy] at h
    obtain ⟨a,b⟩ := max_le_iff.mp h.le
    rcases le_total |x| y with e|e
    · exact .inl ⟨(abs_le.mp a).1,(abs_le.mp a).2,(max_eq_right e).symm.trans h⟩
    rcases le_total 0 x with hx|hx
    · exact .inr (.inr ⟨(abs_of_nonneg hx).symm.trans ((max_eq_left e).symm.trans h),b⟩)
    exact .inr (.inl ⟨by rw [max_eq_left e,abs_of_nonpos hx] at h; linarith,b⟩)
  rcases xy with ⟨a,b,c⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨⟨(x+2)/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*((x+2)/4)-2 = x by ring,min_eq_right b,max_eq_right a,min_eq_left (by have := abs_le.mpr ⟨a,b⟩; linarith)]
    exact ⟨rfl,c.symm⟩
  · refine ⟨⟨y/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*(y/4)-2 = y-2 by ring,min_eq_right (by linarith : y-2 ≤ 1),max_eq_left (by linarith : y-2 ≤ -1),abs_of_nonpos (by linarith),min_eq_right (by linarith)]
    exact ⟨a.symm,by ring⟩
  · refine ⟨⟨1-y/4,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    simp only [arc,Prod.mk.injEq]
    rw [show 4*(1-y/4)-2 = 2-y by ring,min_eq_left (by linarith : 1 ≤ 2-y),max_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_nonneg (by linarith),min_eq_right (by linarith)]
    exact ⟨a.symm,by ring⟩

end
end WeakSakuma.Frontier
end
end

/-! ## StarTarget -/
section


/-!
# The frontier of a union of lifted stars

A point of an ascent level has a full coordinate neighborhood in the
original space precisely when one of its incident labels is strict.
At all other points the incident labels determine a level set.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

/-- Distinct labels of the lifted patches containing a given point. -/
def labels (B : Stage ↥L.block) (x : B.X) : Finset V :=
  (finite_range fun i : {i // x ∈ L.piece B i} => L.v i.val).toFinset

theorem mem_labels {x : B.X} {v : V} :
    v ∈ L.labels B x ↔ ∃ i, x ∈ L.piece B i ∧ L.v i = v := by
  simp [labels]

theorem labels_nonempty (full : Full B) (x : B.X) : (L.labels B x).Nonempty := by
  obtain ⟨i,hi⟩ := L.piece_cover full x
  exact ⟨L.v i,L.mem_labels.mpr ⟨i,hi,rfl⟩⟩

theorem label_le (r : Projection L.stage B) (x : B.X) (v : V)
    (hv : v ∈ L.labels B x) : a ≤ (r.q x).val v := by
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  have mem : r.q x ∈ L.patch i := by
    rw [← L.piece_target r i]
    exact ⟨x,hi,rfl⟩
  exact mem

theorem mem_target (x : B.X) (y : ↥K.points) :
    y ∈ L.localTarget B x ↔ ∃ v ∈ L.labels B x, a ≤ y.val v := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨L.v i.val,L.mem_labels.mpr ⟨i.val,i.property,rfl⟩,hi⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩

/-- The segment to a vertex with large coordinate exits all incident
stars immediately if every distinguished coordinate is tied. -/
theorem target_interior (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (x : B.X) (y : ↥K.points) :
    y ∈ interior (L.localTarget B x) ↔ ∃ i, x ∈ L.piece B i ∧ a < y.val (L.v i) := by
  classical
  constructor
  · intro hy
    by_contra! h
    obtain ⟨w,hw⟩ := large y
    have nz := (L.pos.trans hw).ne'
    let p : ↥K.points := ⟨_,K.vertex_mem y.property nz⟩
    have sub : SameFace y p := same_of_sub fun v hv =>
      ite_eq_right (fun e : v = w => nz (e ▸ hv))
    have cont : Continuous (line y p sub) :=
      continuous_line continuous_const continuous_const continuous_id (fun _ => sub)
    have cl : (0:I) ∈ closure (Ioi 0) :=
      mem_closure_iff_nhdsWithin_neBot.mpr (nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩)
    obtain ⟨t,ht,pt⟩ := mem_closure_iff.mp cl _ (isOpen_interior.preimage cont)
      (by rw [mem_preimage,line_zero]; exact hy)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset (show line y p sub t ∈
      interior (L.localTarget B x) from ht))
    have le := h i.val i.property
    have ne : L.v i.val ≠ w := fun e => hw.not_ge (e ▸ le)
    have z : p.val (L.v i.val) = 0 := if_neg ne
    change a ≤ (1-t.val) * y.val (L.v i.val) + t.val * p.val (L.v i.val) at hi
    rw [z,mul_zero,add_zero] at hi
    have hh := hi.trans (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr t.property.2))
    linarith [mul_pos (show 0 < t.val from pt) L.pos]
  rintro ⟨i,hx,hi⟩
  let U : Set ↥K.points := {p | a < p.val (L.v i)}
  have op : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply (L.v i)).comp continuous_subtype_val)
  have sub : U ⊆ L.localTarget B x := fun p hp =>
    mem_iUnion.mpr ⟨⟨i,hx⟩,(show a < p.val (L.v i) from hp).le⟩
  exact interior_maximal sub op hi

theorem regular_iff (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X) :
    (∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) ↔
    ∃ i, x ∈ L.piece B i ∧ a < (r.q x).val (L.v i) := by
  rw [← L.target_interior large x (r.q x)]
  refine ⟨?_,L.chart_strict full tr r x⟩
  rintro ⟨e,he,eq⟩
  rw [← L.incident_target r x,eq]
  exact mem_interior_iff_mem_nhds.mpr (e.image_mem_nhds he (mem_interior_iff_mem_nhds.mp (L.incident_neighborhood full x)))

theorem labels_eq_of_irregular (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X)
    (hx : ¬ ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) :
    ∀ v ∈ L.labels B x, (r.q x).val v = a := by
  intro v hv
  refine le_antisymm (le_of_not_gt ?_) (L.label_le r x v hv)
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  exact fun h => hx ((L.regular_iff full tr r large x).mpr ⟨i,hi,h⟩)

theorem target_region (x : B.X) :
    L.localTarget B x = Frontier.region K (L.labels B x) a :=
  Set.ext (L.mem_target x)

theorem regular_nearby_iff (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (x p : B.X) (hp : p ∈ interior (L.incident B x)) :
    (∃ e : OpenPartialHomeomorph B.X ↥K.points, p ∈ e.source ∧ r.q = e) ↔
    0 < Frontier.height (L.labels B x) (L.labels_nonempty full x) a (r.q p).val := by
  rw [Frontier.height,Finset.lt_sup'_iff]
  constructor
  · rintro ⟨e,he,eq⟩
    have hh : r.q p ∈ interior (L.localTarget B x) := by
      rw [← L.incident_target r x,eq]
      exact mem_interior_iff_mem_nhds.mpr (e.image_mem_nhds he (mem_interior_iff_mem_nhds.mp hp))
    obtain ⟨i,hi,h⟩ := (L.target_interior large x _).mp hh
    exact ⟨L.v i,L.mem_labels.mpr ⟨i,hi,rfl⟩,sub_pos.mpr h⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  have strict := sub_pos.mp h
  have mem : r.q p ∈ L.patch i := strict.le
  rw [← L.piece_target r i] at mem
  obtain ⟨q,hq,hqp⟩ := mem
  have hinc : q ∈ L.incident B x := mem_iUnion.mpr ⟨⟨i,hi⟩,hq⟩
  obtain rfl := L.inj_incident tr r x (interior_subset hp) hinc hqp.symm
  exact (L.regular_iff full tr r large _).mpr ⟨i,hq,strict⟩

end
end WeakSakuma.StarGraph
end
end

/-! ## FrontierCharts -/
section


/-!
# Boundary charts on the levels of a tower of truncated stars

The boundary at each level is the complement of the points with a full
projection chart and interior image. Near a point without a full chart,
the incident star coordinates identify the new part of the boundary
with a zero section. Its intersection with the old boundary is a corner.
-/
@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section

variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block} {O : Set ↥K.points}

/-- A full chart pulls back the starting atlas. At tied labels the
same large coordinate defines the signed product chart and the
transverse chart of an edge link. -/
theorem boundary_charts (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (old : HasBoundaryCharts Oᶜ)
    (edges : Frontier.EdgeCharts K Oᶜ) :
    HasBoundaryCharts (regularPart r.q O)ᶜ := by
  classical
  intro x hx
  by_cases reg : ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e
  · have xb : r.q x ∈ Oᶜ := fun h => hx ⟨h,reg⟩
    obtain ⟨e,src,eq⟩ := reg
    refine BoundaryChartAt.pullback (e := e) (D := Oᶜ) src ?_ ?_
    · intro y hy
      rw [← show r.q y = e y from congrFun eq y]
      exact ⟨fun h h' => h ⟨h',e,hy,eq⟩,fun h h' => h h'.1⟩
    rw [← show r.q x = e x from congrFun eq x]
    exact old _ xb
  let A := L.labels B x
  have hA : A.Nonempty := L.labels_nonempty full x
  have tied : ∀ i ∈ A, (r.q x).val i = a := L.labels_eq_of_irregular full tr r large x reg
  obtain ⟨w,hw⟩ := large (r.q x)
  have hn : w ∉ A := fun h => hw.ne' (tied w h)
  let k := Frontier.product K A hA a w hn
  have model := L.chart tr r x
  rw [L.target_region x] at model
  obtain ⟨e,proj⟩ := model
  let F : Set ↥(Frontier.region K A a) :=
    {p | p.val ∈ Oᶜ ∨ Frontier.height A hA a p.val.val = 0}
  have nb := L.incident_neighborhood full x
  refine BoundaryChartAt.of_subspace (D := F) isOpen_interior nb interior_subset e ?_ ?_
  · intro p hp
    change ¬ (r.q p.val ∈ O ∧ ∃ d : OpenPartialHomeomorph B.X ↥K.points,
      p.val ∈ d.source ∧ r.q = d) ↔
      (e p).val ∈ Oᶜ ∨ Frontier.height A hA a (e p).val.val = 0
    have nn := (Frontier.mem_region A hA a (e p).val).mp (e p).property
    rw [L.regular_nearby_iff full tr r large x p.val hp,← proj p]
    constructor
    · intro h
      by_cases o : (e p).val ∈ O
      · exact .inr (le_antisymm (le_of_not_gt (fun lt => h ⟨o,lt⟩)) nn)
      exact .inl o
    rintro (h|h) ⟨o,lt⟩
    · exact h o
    exact lt.ne' h
  let z := e ⟨x,interior_subset nb⟩
  have ex : z.val = r.q x := proj _
  have zu : z.val ∈ Frontier.source K A hA a w := by
    rw [ex]
    exact Frontier.mem_source K A hA a w L.pos (r.q x) tied hw
  obtain ⟨g,src,act⟩ := chart_on_open (Frontier.open_source K A hA a w) zu
    ((Frontier.open_target K A hA a w).isOpenEmbedding_subtypeVal.comp k.isOpenEmbedding)
  refine BoundaryChartAt.of_product (z := z) (D := Subtype.val ⁻¹' Oᶜ) g src ?_ ?_ ?_
  · intro p hp
    rw [(act p hp).choose_spec]
    exact Frontier.mem_region A hA a p
  · intro p hp
    obtain ⟨hu,hg⟩ := act p.val hp
    rw [hg]
    exact or_congr (edges.support _ p.val
      (Frontier.support_shift A w _ _ hu.1 hu.2)).symm Iff.rfl
  rw [(act z.val src).choose_spec]
  change SectionChart _ (k ⟨z.val,zu⟩).val.1
  have center : (k ⟨z.val,zu⟩).val.1.val.val = (r.q x).val := by
    change Frontier.shift A w z.val.val (-Frontier.height A hA a z.val.val) = _
    rw [ex,Frontier.height_zero A hA a _ tied,neg_zero,Frontier.shift_zero]
  refine Frontier.section_of_edges edges A hA L.pos _ ?_ w ?_
  · rw [center]; exact tied
  rw [center]; exact hw

end
end WeakSakuma.StarGraph
end
end

/-! ## ExteriorBoundary -/
section


/-!
# The old boundary of a compact exterior

On the boundary of a sup norm ball one nonzero signed coordinate
determines a direction chart. Use the norm as an independent coordinate.
This also works at edges and vertices of the cube. The same construction
in a normal square and a local coordinate on the circle give the charts
on the tube, with the opposite sign for the inward direction.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial Metric
noncomputable section

namespace ExteriorBoundary

variable {E : Type} [NormedAddCommGroup E]

theorem norm_pos (u : E) : 0 < ‖((1:ℝ),u)‖ := by
  rw [Prod.norm_def,norm_one]
  exact lt_max_of_lt_left zero_lt_one

/-- The norm of the input is the last coordinate. -/
def polar (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    OpenPartialHomeomorph (ℝ × E) (E × ℝ) where
  source := {p | 0 < p.1}
  target := {p | 0 < p.2}
  toFun p := (p.1⁻¹ • p.2, ‖p‖)
  invFun p := (p.2 / ‖((1:ℝ),p.1)‖) • ((1:ℝ),p.1)
  map_source' := by
    intro p hp
    change 0 < p.1 at hp
    change 0 < ‖p‖
    rw [Prod.norm_def,Real.norm_of_nonneg hp.le]
    exact lt_max_of_lt_left hp
  map_target' := by
    intro p hp
    change 0 < p.2 at hp
    change 0 < (p.2 / ‖((1:ℝ),p.1)‖) * 1
    rw [mul_one]
    exact div_pos hp (norm_pos _)
  left_inv' := by
    intro p hp
    change 0 < p.1 at hp
    let q : ℝ × E := (1,p.1⁻¹ • p.2)
    have eq : p.1 • q = p := Prod.ext (mul_one _) (smul_inv_smul₀ hp.ne' _)
    change (‖p‖ / ‖q‖) • q = p
    have h : ‖p‖ / ‖q‖ = p.1 := by
      apply (div_eq_iff (norm_pos _).ne').mpr
      exact (congrArg norm eq).symm.trans (by rw [norm_smul,Real.norm_of_nonneg hp.le])
    rw [h,eq]
  right_inv' := by
    intro p hp
    let r := p.2 / ‖((1:ℝ),p.1)‖
    have pos : 0 < r := div_pos hp (norm_pos _)
    refine Prod.ext ?_ ?_
    · change (r * 1)⁻¹ • (r • p.1) = p.1
      rw [mul_one,inv_smul_smul₀ pos.ne']
    change ‖r • ((1:ℝ),p.1)‖ = p.2
    rw [norm_smul,Real.norm_of_nonneg pos.le]
    exact div_mul_cancel₀ _ (norm_pos _).ne'
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := isOpen_lt continuous_const continuous_snd
  continuousOn_toFun := by
    have c : ContinuousOn (fun p : ℝ × E => p.1⁻¹) {p | 0 < p.1} :=
      continuous_fst.continuousOn.inv₀ (fun p h => (show 0 < p.1 from h).ne')
    exact (c.smul continuous_snd.continuousOn).prodMk continuous_norm.continuousOn
  continuousOn_invFun := by
    have c : Continuous (fun p : E × ℝ => ((1:ℝ),p.1)) :=
      continuous_const.prodMk continuous_fst
    exact ((continuous_snd.div c.norm (fun _ => (norm_pos _).ne')).smul c).continuousOn

def reverse (E : Type) [NormedAddCommGroup E] : E ≃ₜ E where
  toFun p := -p
  invFun p := -p
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

theorem positive_axis {p : ℝ × E} (hp : p.1 ≠ 0) :
    ∃ e : (ℝ × E) ≃ₜ (ℝ × E), 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact ⟨reverse _,neg_pos.mpr h,fun _ => norm_neg _⟩
  exact ⟨Homeomorph.refl _,h,fun _ => rfl⟩

theorem square_axis {p : ℝ × ℝ} (hp : p ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  by_cases h : p.1 = 0
  · have ne : p.2 ≠ 0 := fun e => hp (Prod.ext h e)
    let k := Homeomorph.prodComm ℝ ℝ
    obtain ⟨e,a,b⟩ := positive_axis (p := k p) ne
    refine ⟨k.trans e,a,fun x => (b _).trans ?_⟩
    rw [Prod.norm_def,Prod.norm_def]
    exact max_comm _ _
  exact positive_axis h

theorem cube_axis {p : R3} (hp : p ≠ 0) :
    ∃ e : R3 ≃ₜ R3, 0 < (e p).1 ∧ ∀ x, ‖e x‖ = ‖x‖ := by
  by_cases h : p.1 = 0
  · have ne : p.2 ≠ 0 := fun e => hp (Prod.ext h e)
    obtain ⟨e,a,b⟩ := square_axis ne
    let k := ((Homeomorph.prodComm ℝ (ℝ × ℝ)).trans
      (e.prodCongr (Homeomorph.refl ℝ))).trans (Homeomorph.prodAssoc ℝ ℝ ℝ)
    refine ⟨k,a,fun x => ?_⟩
    change ‖((e x.2).1,(e x.2).2,x.1)‖ = ‖x‖
    rw [Prod.norm_def,Prod.norm_def,← max_assoc,← Prod.norm_def (e x.2),b,Prod.norm_def x,max_comm]
  exact positive_axis h

theorem angle (s : T) : ∃ c : OpenPartialHomeomorph T ℝ, s ∈ c.source := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨e,he,eq⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).isLocalHomeomorph a
  have h : e a = s := (congrFun eq a).symm.trans ha
  exact ⟨e.symm,h ▸ e.map_source he⟩

def subtract (r : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x-r
  invFun x := x+r
  left_inv := fun _ => sub_add_cancel _ _
  right_inv := fun _ => add_sub_cancel_right _ _
  continuous_toFun := continuous_id.sub continuous_const
  continuous_invFun := continuous_id.add continuous_const

theorem cube {x : R3} (ne : x ≠ 0) (R : ℝ) :
    ∃ c : OpenPartialHomeomorph R3 ((ℝ × ℝ) × ℝ), x ∈ c.source ∧
      ∀ p, (c p).2 = R - ‖p‖ := by
  obtain ⟨e,pos,iso⟩ := cube_axis ne
  let f := (Homeomorph.refl (ℝ × ℝ)).prodCongr ((subtract R).trans (reverse ℝ))
  refine ⟨(e.toOpenPartialHomeomorph.trans (polar (ℝ × ℝ))).trans f.toOpenPartialHomeomorph,
    ⟨⟨mem_univ _,pos⟩,mem_univ _⟩,?_⟩
  intro p
  change -(‖e p‖ - R) = _
  rw [neg_sub,iso]

theorem tube {x : Domain} (ne : x.2 ≠ 0) :
    ∃ c : OpenPartialHomeomorph Domain ((ℝ × ℝ) × ℝ), x ∈ c.source ∧
      ∀ p, (c p).2 = ‖p.2‖ - 1 := by
  obtain ⟨e,pos,iso⟩ := square_axis ne
  obtain ⟨c,mem⟩ := angle x.1
  let f := (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.trans
    ((Homeomorph.refl (ℝ × ℝ)).prodCongr (subtract 1))
  refine ⟨(c.prod (e.toOpenPartialHomeomorph.trans (polar ℝ))).trans f.toOpenPartialHomeomorph,
    ⟨⟨mem,mem_univ _,pos⟩,mem_univ _⟩,?_⟩
  intro p
  change ‖e p.2‖ - 1 = _
  rw [iso]

variable {F : Domain → R3} {R : ℝ}

theorem tube_inverse (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    ∃ e : OpenPartialHomeomorph R3 Domain, e.source = F '' OpenDouble ∧
      ∀ p ∈ e.source, e p ∈ OpenDouble ∧ F (e p) = p := by
  letI : CompactSpace ↥DoubleTube := isCompact_iff_compactSpace.mp compact_double
  letI : Nonempty ↥OpenDouble := ⟨⟨(0,0),by simp [OpenDouble]⟩⟩
  have op : IsOpen OpenDouble := isOpen_lt continuous_snd.norm continuous_const
  have sub : OpenDouble ⊆ DoubleTube := fun _ h => (show _ < (2:ℝ) from h).le
  have emb : IsEmbedding (DoubleTube.domRestrict F) :=
    ((cf.comp continuous_subtype_val).isClosedEmbedding
      (fun x y h => Subtype.ext (hi x.property y.property h))).isEmbedding
  have ee : IsOpenEmbedding (OpenDouble.domRestrict F) :=
    ⟨emb.comp (.inclusion sub),by rw [range_restrict]; exact ho⟩
  let i := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : OpenDouble → Domain)
  let j := ee.toOpenPartialHomeomorph _
  have eq : j.target = F '' OpenDouble := by
    simp only [j,IsOpenEmbedding.toOpenPartialHomeomorph_target,range_restrict]
  refine ⟨j.symm.trans i,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    change j.target ∩ j.symm ⁻¹' univ = _
    rw [preimage_univ,inter_univ,eq]
  intro p hp
  exact ⟨(j.symm p).property,j.right_inv hp.1⟩

theorem radial_cut {z : ↥(exterior F R)}
    (e : OpenPartialHomeomorph R3 ((ℝ × ℝ) × ℝ)) (src : z.val ∈ e.source)
    (cut : ∀ p ∈ e.source, p ∈ exterior F R ↔ 0 ≤ (e p).2)
    (strict : ∀ p ∈ e.source, p ∈ inside F R ↔ 0 < (e p).2) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  refine BoundaryChartAt.of_product (D := ∅) e src cut ?_
    (.inl ⟨OpenPartialHomeomorph.refl _,mem_univ _,disjoint_empty _⟩)
  intro p hp
  have h := (cut _ hp).mp p.property
  change (p.val ∉ inside F R) ↔ False ∨ _
  rw [strict _ hp,false_or,not_lt]
  exact ⟨fun a => le_antisymm a h,fun a => a.le⟩

theorem outer {z : ↥(exterior F R)} (cf : Continuous F) (hr : 0 < R)
    (hz : z.val ∉ F '' Tube) (notin : z.val ∉ inside F R) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  have ne : z.val ≠ 0 := fun eq => notin ⟨eq.symm ▸ mem_ball_self hr,hz⟩
  obtain ⟨c,src,coord⟩ := cube ne R
  let e := c.restrOpen _ (compact_tube.image cf).isClosed.isOpen_compl
  refine radial_cut e ⟨src,hz⟩ ?_ ?_
  · intro p hp
    have out : p ∉ F '' OpenTube :=
      fun h => hp.2 (image_mono (show OpenTube ⊆ Tube from
        fun q hq => (show ‖q.2‖ < 1 from hq).le) h)
    change (p ∈ closedBall (0:R3) R ∧ p ∉ F '' OpenTube) ↔ 0 ≤ (c p).2
    rw [and_iff_left out,coord,sub_nonneg,mem_closedBall,dist_zero_right]
  intro p hp
  change (p ∈ ball (0:R3) R ∧ p ∉ F '' Tube) ↔ 0 < (c p).2
  rw [and_iff_left (show p ∉ F '' Tube from hp.2),coord,sub_pos,mem_ball,dist_zero_right]

theorem tube_iff (hi : InjOn F DoubleTube) {p : Domain} (hp : p ∈ OpenDouble)
    {x : R3} (hx : F p = x) :
    (x ∈ F '' Tube ↔ ‖p.2‖ ≤ 1) ∧ (x ∈ F '' OpenTube ↔ ‖p.2‖ < 1) := by
  have same (q : Domain) (hq : ‖q.2‖ ≤ 1) (h : F q = x) : q = p :=
    hi (hq.trans one_lt_two.le) (show ‖p.2‖ < 2 from hp).le (h.trans hx.symm)
  constructor
  · constructor
    · rintro ⟨q,hq,e⟩
      rw [← same q hq e]
      exact hq
    exact fun h => ⟨p,h,hx⟩
  constructor
  · rintro ⟨q,hq,e⟩
    rw [← same q (show ‖q.2‖ < 1 from hq).le e]
    exact hq
  exact fun h => ⟨p,h,hx⟩

theorem inner {z : ↥(exterior F R)} (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (bound : F '' Tube ⊆ ball (0 : R3) R)
    (hz : z.val ∈ F '' Tube) :
    BoundaryChartAt ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ z := by
  obtain ⟨e,src,inv⟩ := tube_inverse cf hi ho
  have mem : z.val ∈ e.source := by
    rw [src]
    exact image_mono (show Tube ⊆ OpenDouble from
      fun p hp => (show ‖p.2‖ ≤ 1 from hp).trans_lt one_lt_two) hz
  have ne : (e z.val).2 ≠ 0 := by
    intro h
    apply z.property.2
    exact ⟨e z.val,by simp [OpenTube,h],(inv _ mem).2⟩
  obtain ⟨c,sc,coord⟩ := tube ne
  let k := (e.trans c).restrOpen _ (show IsOpen (ball (0:R3) R) from isOpen_ball)
  refine radial_cut k ⟨⟨mem,sc⟩,bound hz⟩ ?_ ?_
  · intro p hp
    obtain ⟨m,eq⟩ := inv p hp.1.1
    change (p ∈ closedBall (0:R3) R ∧ p ∉ F '' OpenTube) ↔ 0 ≤ (c (e p)).2
    rw [and_iff_right (ball_subset_closedBall hp.2),(tube_iff hi m eq).2,
      coord,sub_nonneg,not_lt]
  intro p hp
  obtain ⟨m,eq⟩ := inv p hp.1.1
  change (p ∈ ball (0:R3) R ∧ p ∉ F '' Tube) ↔ 0 < (c (e p)).2
  rw [and_iff_right hp.2,(tube_iff hi m eq).1,coord,sub_pos,not_le]

theorem charts (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R) :
    HasBoundaryCharts ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ := by
  intro z hz
  by_cases h : z.val ∈ F '' Tube
  · exact inner cf hi ho bound h
  have hr : 0 < R := dist_nonneg.trans_lt
    (mem_ball.mp (bound (slope_in F 0 0)))
  exact outer cf hr h hz

end ExteriorBoundary

/-- Every presentation inherits old boundary charts directly from
the given double tube and the bound on the compact tube. -/
theorem Presentation.boundary_charts {F : Domain → R3} {R : ℝ} (P : Presentation F R)
    (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R) : HasBoundaryCharts P.openPartᶜ := by
  let e := P.emb.toHomeomorph.trans (Homeomorph.setCongr P.image)
  intro p hp
  refine BoundaryChartAt.pullback (e := e.toOpenPartialHomeomorph)
    (D := ((Subtype.val : exterior F R → R3) ⁻¹' inside F R)ᶜ) (mem_univ _) (fun _ _ => Iff.rfl) ?_
  exact ExteriorBoundary.charts cf hi ho bound _ hp

end
end WeakSakuma
end
end

/-! ## Incidence -/
section

/-!
# Local combinatorics for a terminal level

The cut criterion for connectedness and the mod-two incidence matrix
are used by the boundary and link counts.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Module
noncomputable section

theorem connected_by_cuts {A : Type*} (R : A → A → Prop) (o : A)
    (cut : ∀ U : Set A, U.Nonempty → Uᶜ.Nonempty → ∃ i ∈ U, ∃ j ∉ U, R i j) :
    ∀ i, Relation.ReflTransGen R o i := by
  intro i
  by_contra h
  obtain ⟨x,hx,y,hy,e⟩ := cut {x | Relation.ReflTransGen R o x} ⟨o,.refl⟩ ⟨i,h⟩
  exact hy (Relation.ReflTransGen.tail hx e)

namespace Skeleton
variable {S : Skeleton}

def sidesOf (S : Skeleton) (t : Fin S.f) : Finset (Fin S.e) := {S.i t,S.j t,S.k t}

def Distinct (S : Skeleton) : Prop :=
  ∀ t, S.i t ≠ S.j t ∧ S.i t ≠ S.k t ∧ S.j t ≠ S.k t

theorem by_sides (h : S.Distinct) (x : Vec S.e) (t : Fin S.f) :
    S.d₁ x t = ∑ a ∈ S.sidesOf t, x a := by
  obtain ⟨a,b,c⟩ := h t
  change x (S.i t) + x (S.j t) + x (S.k t) = _
  simp [sidesOf,a,b,c,add_assoc]

theorem side_bit (h : S.Distinct) (a : Fin S.e) (t : Fin S.f) :
    S.d₁ (atom a) t = if a ∈ S.sidesOf t then 1 else 0 := by
  rw [by_sides h]
  simp [atom,Pi.basisFun_apply,Pi.single_apply]

end Skeleton
end
end WeakSakuma.Terminal
end
end

/-! ## SquarePL -/
section


/-!
# Finite affine formulas in two real variables

The predicate records only a finite list of candidate formulas.
It does not require a choice of cells, or even continuity of the function.
-/

@[expose] public section
namespace WeakSakuma

def FiniteAffine (S : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (c a b : ι → ℝ),
    ∀ x ∈ S, ∃ i, f x = c i + a i * x.1 + b i * x.2

end WeakSakuma

namespace Tame.Poly
open Set WeakSakuma

theorem plane_formula {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : (ℝ × ℝ) →ᵃ[ℝ] E) (x : ℝ × ℝ) :
    a x = a 0 + x.1 • a.linear (1,0) + x.2 • a.linear (0,1) := by
  have h : x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) = x := by ext <;> simp
  rw [show a x = a.linear x + a 0 from congrFun a.decomp x,
    add_assoc (a 0),← map_smul,← map_smul,← map_add,h,add_comm]

theorem finite_iff {S : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} :
    FiniteAffine S f ↔ Form S f := by
  constructor
  · rintro ⟨J,fin,c,a,b,t⟩
    have w := Writes.ident S id
    exact Writes.select (fun j x => c j + a j * x.1 + b j * x.2)
      (fun j => ((Writes.const S id (c j)).add (w.fst.mul (a j))).add (w.snd.mul (b j))) t
  rintro ⟨A,a,t⟩
  have := a.fintype
  refine ⟨A,inferInstance,fun r => r.val 0,fun r => r.val.linear (1,0),
    fun r => r.val.linear (0,1),?_⟩
  intro i m
  obtain ⟨b,j,e⟩ := t i m
  refine ⟨⟨b,j⟩,?_⟩
  change f i = b 0 + b.linear (1,0) * i.1 + b.linear (0,1) * i.2
  rw [e,id_eq,plane_formula b,smul_eq_mul,smul_eq_mul,mul_comm i.1,mul_comm i.2]

end Tame.Poly
end
end

/-! ## RimInverse -/
section


/-!
# Inverse parameters along the square

The mean of the coordinates reads the parameter on each half.
At the chosen origin the two formulas agree modulo one.
-/
@[expose] public section
namespace WeakSakuma
open Set Metric Tame.Poly

theorem squareRead_form (S : Set (ℝ × ℝ)) : Form S squareRead := by
  have w := Writes.ident S id
  have u := (w.fst.add w.snd).mul (2:ℝ)⁻¹
  have l := ((Writes.const S id (1:ℝ)).sub u).mul (4:ℝ)⁻¹
  have r := ((Writes.const S id (3:ℝ)).add u).mul (4:ℝ)⁻¹
  refine l.either r ?_
  intro x _
  simp only [squareRead,id_eq,inv_mul_eq_div]
  split <;> simp

theorem squareRead_rim {p : ℝ × ℝ} (hp : ‖p‖ = 1) :
    rim (modOne (squareRead p)) = p := by
  obtain ⟨h,e⟩ := squareRead_right hp
  exact (square_apply h).trans e

end WeakSakuma
end
end

/-! ## RimPieces -/
section

/-!
# Affine pieces of the wound square rim

On any compact angle interval only finitely many integer periods occur.
The same argument handles a signed winding and the complementary part
of a boundary arc.
-/

@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {D : Set B} {f : B → ℝ}

theorem frac_mem (t) : Int.fract t ∈ Icc (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem frac_form (p : Form D f) (k : IsCompact D) : Form D (Int.fract ∘ f) := by
  have h : ((fun x => ⌊f x⌋) '' D).Finite := by
    obtain ⟨A,n,w⟩ := p
    have r (a : B →ᵃ[ℝ] ℝ) : ((fun x => ⌊a x⌋) '' D).Finite := by
      have y := (k.image a.continuous_of_finiteDimensional).isBounded
      obtain ⟨b,i⟩ := y.subset_closedBall 0
      apply (finite_Icc ⌊-b⌋ ⌊b⌋).subset
      rintro _ ⟨x,m,rfl⟩
      have j := i (mem_image_of_mem a m)
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at j
      exact ⟨Int.floor_mono j.1,Int.floor_mono j.2⟩
    apply (n.biUnion (fun a _ => r a)).subset
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨a,i,j⟩ := w x m
    exact mem_biUnion i ⟨x,m,by simp [j]⟩
  let P := (fun x => ⌊f x⌋) '' D
  have := h.fintype
  have v : Form D (fun x => (⌊f x⌋ : ℝ)) :=
    Writes.select (fun i : P => fun _ => (i.val : ℝ)) (fun _ => Writes.const _ _ _)
      (fun x m => ⟨⟨_,mem_image_of_mem _ m⟩,rfl⟩)
  exact p.sub v

theorem rim_form (p : Form D f) (k : IsCompact D) :
    Form D (fun x => rim (modOne (f x))) := by
  have t := (frac_form p k).mul 4
  have c := Writes.const D id (1:ℝ)
  have u := c.sub t
  have v := t.sub (Writes.const D id (3:ℝ))
  have a := c.sub u.abs
  have b := c.sub v.abs
  refine ((u.sub a).prod (u.add a)).either ((v.add b).prod (v.sub b)) ?_
  intro x _
  have e : rim (modOne (f x)) = squareParam (Int.fract (f x)) :=
    (congrArg rim (show modOne (Int.fract (f x)) = modOne (f x)
      from AddCircle.coe_fract _).symm).trans (square_apply (frac_mem _))
  exact (le_total (Int.fract (f x)) (1/2)).imp
    (fun h => e.trans (square_upper h)) (fun h => e.trans (square_lower h))

theorem rim_unit : Form (Icc (0:ℝ) 1) (rim ∘ modOne) :=
  rim_form (Writes.ident _ id) isCompact_Icc

end
end Tame.Poly
end
end

/-! ## SquareAnnulus -/
section


/-!
# Piecewise linear direction on a square annulus

On each square level the map adds a clipped copy of each coordinate.
A maximal coordinate reaches an outer side and the other coordinate
moves strictly monotonically. The direction agrees with doubling on
the inner rim and with the identity on the outer rim.
-/
@[expose] public section
namespace Tame.Turnover
open Function
noncomputable section
variable {k h : ℝ}

/-- The same clipped dilation is used on a square and in the cubical shell. -/
def clip (k h t : ℝ) := max (t-h) (min (t+h) (k*t))

theorem clip_back (p : 0 < k) (n : 0 ≤ h) (t : ℝ) : clip k⁻¹ h (clip k h t) = t := by
  by_cases a : k*t ≤ t-h
  · rw [show clip k h t = t-h from max_eq_left ((min_le_right _ _).trans a),clip]
    rw [min_eq_left (by rw [sub_add_cancel,le_inv_mul_iff₀ p]; exact a),sub_add_cancel,
      max_eq_right ((sub_le_self _ n).trans (sub_le_self _ n))]
  by_cases b : t+h ≤ k*t
  · have e : clip k h t = t+h := by
      rw [clip,min_eq_left b,max_eq_right ((sub_le_self _ n).trans (le_add_of_nonneg_right n))]
    rw [e,clip,add_sub_cancel_right,max_eq_left]
    exact (min_le_right _ _).trans ((inv_mul_le_iff₀ p).mpr b)
  rw [show clip k h t = k*t from by
    rw [clip,min_eq_right (le_of_not_ge b),max_eq_right (le_of_not_ge a)]]
  rw [clip,inv_mul_cancel_left₀ p.ne',min_eq_right (sub_le_iff_le_add.mp (not_le.mp a).le),
    max_eq_right (sub_le_iff_le_add.mpr (not_le.mp b).le)]

theorem clip_strict (p : 0 < k) (h : ℝ) : StrictMono (clip k h) :=
  fun _ _ m => max_lt_max (sub_lt_sub_right m _) (min_lt_min (add_lt_add_left m _)
    (mul_lt_mul_of_pos_left m p))

theorem clip_mono (p : 0 < k) (h : ℝ) : Monotone (clip k h) :=
  (clip_strict p h).monotone

theorem clip_abs (p : 0 < k) (n : 0 ≤ h) (t : ℝ) : |clip k h t| = clip k h |t| := by
  have odd : clip k h (-t) = -clip k h t := by
    rw [clip,clip,← min_neg_neg,← max_neg_neg,mul_neg,
      max_min_distrib_left,max_eq_right ((sub_le_self _ n).trans (le_add_of_nonneg_right n)),
      neg_add_eq_sub,neg_sub,neg_add,← sub_eq_add_neg]
  rw [abs_eq_max_neg,← odd,← (clip_mono p h).map_max,abs_eq_max_neg]

def pairClip (k h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (clip k h x.1,clip k h x.2)

theorem pairClip_norm (p : 0 < k) (n : 0 ≤ h) (x : ℝ × ℝ) :
    ‖pairClip k h x‖ = clip k h ‖x‖ := by
  simp only [pairClip,Prod.norm_def,Real.norm_eq_abs,clip_abs p n,(clip_mono p h).map_max]

theorem pairClip_back (p : 0 < k) (n : 0 ≤ h) (x : ℝ × ℝ) :
    pairClip k⁻¹ h (pairClip k h x) = x :=
  Prod.ext (clip_back p n _) (clip_back p n _)

end
end Tame.Turnover

namespace WeakSakuma
open Function Tame.Turnover
noncomputable section

def annDir (x : ℝ × ℝ) := pairClip 2 (1-‖x‖) x

theorem annDir_cont : Continuous annDir := by unfold annDir pairClip clip; fun_prop

theorem annDir_inj {x y : ℝ × ℝ} (e : ‖x‖ = ‖y‖) (h : annDir x = annDir y) : x = y := by
  rw [annDir,annDir,e] at h
  have i := (clip_strict (k:=2) zero_lt_two (1-‖y‖)).injective
  exact Prod.ext (i (Prod.mk.inj h).1) (i (Prod.mk.inj h).2)

theorem ann_boundary {r : ℝ} (a : 1/2 ≤ r) (b : r ≤ 1) : clip 2 (1-r) r = 1 := by
  rw [clip,add_sub_cancel,min_eq_left ((div_le_iff₀' zero_lt_two).mp a),
    max_eq_right ((sub_le_self _ (sub_nonneg.mpr b)).trans b)]

theorem annDir_norm {x : ℝ × ℝ} (a : 1/2 ≤ ‖x‖) (b : ‖x‖ ≤ 1) : ‖annDir x‖ = 1 :=
  (pairClip_norm zero_lt_two (sub_nonneg.mpr b) x).trans (ann_boundary a b)

theorem ann_small {x : ℝ × ℝ} (h : ‖x‖ ≤ 1/2) : annDir x = (2:ℝ) • x := by
  have d : ‖x‖ ≤ 1-‖x‖ := le_sub_iff_add_le.mpr (by
    rw [← two_mul]; exact (le_div_iff₀' zero_lt_two).mp h)
  have q {t : ℝ} (l : ‖t‖ ≤ ‖x‖) : clip 2 (1-‖x‖) t = 2*t := by
    obtain ⟨a,b⟩ := abs_le.mp ((Real.norm_eq_abs t ▸ l).trans d)
    rw [clip,two_mul,min_eq_right (add_le_add_right b _),sub_eq_add_neg,
      max_eq_right (add_le_add_right a _)]
  exact Prod.ext (q (norm_fst_le x)) (q (norm_snd_le x))

theorem annDir_half {x : ℝ × ℝ} (h : ‖x‖ = 1/2) : annDir x = (2:ℝ) • x := ann_small h.le

theorem annDir_one {x : ℝ × ℝ} (h : ‖x‖ = 1) : annDir x = x := by
  simp [annDir,pairClip,h,clip]

end
end WeakSakuma
end
end

/-! ## PLStrip -/
section

/-!
# Finite affine formulas on the square and the rim

Substituting two finite affine coordinates preserves the property. An
affine angle on the unit interval also gives a finite family of formulas
for the coordinates of its image on the rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial
noncomputable section

abbrev Plane := ℝ × ℝ

def slab := {x : Plane | ‖x‖ ≤ 1}

theorem rim_subset_slab : range rim ⊆ slab := by
  rintro _ ⟨s,rfl⟩
  exact (rim_norm s).le

/-- Each of the three coordinates is selected from finite affine data. -/
def Formulas (S : Set Plane) (d : Plane → R3) :=
  FiniteAffine S (fun x => (d x).1) ∧ FiniteAffine S (fun x => (d x).2.1) ∧
  FiniteAffine S (fun x => (d x).2.2)

/-- The input product chart in unwrapped coordinates, restricted to the
unit tube. Continuity and injectivity are separate hypotheses. -/
def ChartCoordinate (g : Domain → ℝ) :=
  ∃ (ι : Type) (_ : Finite ι) (c l a b : ι → ℝ),
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : Plane, ‖y‖ ≤ 1 →
      ∃ i, g (modOne t,y) = c i + l i * t + a i * y.1 + b i * y.2

def ChartFormulas (F : Domain → R3) :=
  ChartCoordinate (fun z => (F z).1) ∧ ChartCoordinate (fun z => (F z).2.1) ∧
    ChartCoordinate (fun z => (F z).2.2)

end
end WeakSakuma

namespace Tame.Poly
open WeakSakuma Set

theorem formulas_iff {S : Set Plane} {f : Plane → R3} : Formulas S f ↔ Form S f := by
  simp only [Formulas,finite_iff]
  exact ⟨fun h => h.1.prod (h.2.1.prod h.2.2),fun h => ⟨h.fst,h.snd.fst,h.snd.snd⟩⟩

end Tame.Poly

namespace Tame.Subdivision
open Set Function WeakSakuma WeakSakuma.Radial Poly
noncomputable section
variable {F : Domain → R3} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {D : Set B} {f g : B → ℝ}

abbrev strip := Icc (0:ℝ) 1 ×ˢ range rim
def WrapPL (F : Domain → R3) := Form strip (fun x => F (modOne x.1,x.2))

def angles (F : Domain → R3) (x : T × T) := F (x.1,rim x.2)

theorem WrapPL.angle (w : WrapPL F) (p : Form D f) (q : Form D g) (k : IsCompact D) :
    Form D (fun x => angles F (modOne (f x),modOne (g x))) := by
  have n := (frac_form p k).prod (rim_form q k)
  exact (Form.comp w n (fun x _ => ⟨frac_mem _,mem_range_self _⟩)).congr
    (fun x _ => by simp [angles,modOne])

end
end Tame.Subdivision
end
end

/-! ## Ambient -/
section

/-! The round circle and coordinate projections in product coordinates. -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function
noncomputable section

/-- The unit circle in the horizontal plane. -/
def roundCircle : Set R3 := {x | x.1^2 + x.2.1^2 = 1 ∧ x.2.2 = 0}

namespace Ambient

variable {J : R3 → R3} {r : ℝ}

def length (x : R3) := ‖Complex.mk x.1 x.2.1‖

theorem is_round {x : R3} : x ∈ roundCircle ↔ length x = 1 ∧ x.2.2 = 0 := by
  have hs : x.1^2 + x.2.1^2 = length x ^ 2 := by
    rw [length, ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [pow_two]
  have n : 0 ≤ length x := norm_nonneg _
  change x.1 ^ 2 + x.2.1 ^ 2 = 1 ∧ _ ↔ _
  rw [hs]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> nlinarith)

def e₁ : R3 := (1,0,0)
def p₁ : R3 →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
def p₂ : R3 →ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
def p₃ : R3 →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

theorem pivot₁ {u : R3} (hu : u ≠ 0) :
    ∃ f : R3 →ₗ[ℝ] ℝ, f e₁ = 1 ∧ f u ≠ 0 := by
  by_cases x : u.1 = 0
  · by_cases y : u.2.1 = 0
    · refine ⟨p₁ + p₃,by change (1:ℝ)+0=1; simp,?_⟩
      change u.1 + u.2.2 ≠ 0
      rw [x,zero_add]
      exact fun z => hu (Prod.ext x (Prod.ext y z))
    exact ⟨p₁ + p₂,by change (1:ℝ)+0=1; simp,by change u.1 + u.2.1 ≠ 0; rwa [x,zero_add]⟩
  exact ⟨p₁,rfl,x⟩

end Ambient

end
end WeakSakuma
end
end

/-! ## CorePL -/
section

/-! Square fillings with prescribed boundary and interior. -/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial
noncomputable section

structure SquareFilling (a : T → R3) (U : Set R3) where
  d : Plane → R3
  cont : ContinuousOn d slab
  inj : InjOn d slab
  form : Formulas slab d
  edge : ∀ s, d (rim s) = a s
  inside : ∀ x : Plane, ‖x‖ < 1 → d x ∈ U

theorem SquareFilling.embedding {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    IsClosedEmbedding (slab.restrict D.d) := by
  have eq : slab = Metric.closedBall (0 : Plane) 1 := by
    ext x; simp [slab,Metric.mem_closedBall]
  letI : CompactSpace ↥slab := isCompact_iff_compactSpace.mp (by rw [eq]; exact isCompact_closedBall _ _)
  exact (continuousOn_iff_continuous_restrict.mp D.cont).isClosedEmbedding
    (fun x y h => Subtype.ext (D.inj x.property y.property h))

end
end WeakSakuma
end
end

/-! ## Statement -/
section

/-! Passing from a square filling of the slope to a spanning disk. -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ}

/-- The proper PL disk sought in the exterior, in square coordinates. -/
abbrev SlopeSquare (F : Domain → R3) (m : ℤ) :=
  SquareFilling (slope F m) (F '' Tube)ᶜ

theorem square_model :
    ∃ e : StandardDisk ≃ₜ ↥slab, (∀ s, (e (diskBoundary s)).val = rim s) ∧
      ∀ z, ‖z.val‖ < 1 → ‖(e z).val‖ < 1 := by
  have eq : Metric.closedBall (0 : Plane) 1 = slab := by
    ext x; simp [slab,Metric.mem_closedBall]
  obtain ⟨e,h⟩ := Terminal.HalfSquare.square_disk
  let g := e.trans (Homeomorph.setCongr eq)
  have bg (s) : (g (diskBoundary s)).val = rim s := congrArg Subtype.val (h s)
  refine ⟨g,bg,fun z hz => ?_⟩
  have le : ‖(g z).val‖ ≤ 1 := (g z).property
  apply le.lt_of_ne
  intro he
  have pos : 0 < ‖(g z).val‖ := by linarith
  have same : diskBoundary (angle (g z).val pos) = z := by
    apply g.injective
    apply Subtype.ext
    rw [bg,rim_angle,he,inv_one,one_smul]
  rw [← same,diskBoundary,diskPoint_norm] at hz
  simp at hz

theorem SquareFilling.spans {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    Spans a U := by
  obtain ⟨e,bg,inside⟩ := square_model
  refine ⟨slab.restrict D.d ∘ e,D.embedding.comp e.isClosedEmbedding,fun s => ?_,
    fun z hz => D.inside _ (inside z hz)⟩
  exact (congrArg D.d (bg s)).trans (D.edge s)

end
end WeakSakuma
end
end

/-! ## FiniteCells -/
section

/-!
# Sign-face triangulation in finite-dimensional real normed spaces

A label records both weak signs of each affine test. A point on a test
hyperplane has both signs, so subfaces have larger labels. The order
complex of the realized labels triangulates the compact region. Its
vertices have strictly decreasing tangent dimensions along each chain.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

structure AffineTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : E →ₗ[ℝ] ℝ
  c : ℝ

namespace AffineTest
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def eval (p : AffineTest E) (x : E) : ℝ := p.L x - p.c

theorem eval_cont [FiniteDimensional ℝ E] (p : AffineTest E) : Continuous p.eval :=
  p.L.continuous_of_finiteDimensional.sub continuous_const

theorem eval_mix (p : AffineTest E) (x y : E) {a b : ℝ} (h : a+b = 1) :
    p.eval (a • x + b • y) = a * p.eval x + b * p.eval y := by
  rw [eval,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval,eval]
  rw [show b = 1 - a by linarith]
  ring

/-- Weak signs at nearby points are weak signs at the limit. -/
theorem weak_near [FiniteDimensional ℝ E] {J : Type} [Finite J]
    (test : J → AffineTest E) (x : E) :
    ∀ᶠ z in 𝓝 x, ∀ j, (0 ≤ (test j).eval z → 0 ≤ (test j).eval x) ∧
      ((test j).eval z ≤ 0 → (test j).eval x ≤ 0) := by
  apply eventually_all.mpr
  intro j
  have c := (test j).eval_cont.continuousAt (x := x)
  rcases lt_trichotomy ((test j).eval x) 0 with h|h|h
  · exact (c.eventually (gt_mem_nhds h)).mono fun _ g =>
      ⟨fun ge => (g.not_ge ge).elim,fun _ => h.le⟩
  · exact Eventually.of_forall fun _ => ⟨fun _ => h.ge,fun _ => h.le⟩
  exact (c.eventually (lt_mem_nhds h)).mono fun _ g =>
    ⟨fun _ => h.le,fun le => (g.not_ge le).elim⟩

end AffineTest

structure FiniteCells (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : Type) [Fintype J] where
  test : J → AffineTest E
  region : Set E
  compact : IsCompact region
  saturated : ∀ x ∈ region, ∀ y : E,
    (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
    (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ region

namespace FiniteCells
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type} [Fintype J] (A : FiniteCells E J)

def label (x : E) : Set (J × Bool) :=
  {p | if p.2 then 0 ≤ (A.test p.1).eval x else (A.test p.1).eval x ≤ 0}

theorem sub_iff {x y : E} : A.label x ⊆ A.label y ↔
    (∀ i, 0 ≤ (A.test i).eval x → 0 ≤ (A.test i).eval y) ∧
    (∀ i, (A.test i).eval x ≤ 0 → (A.test i).eval y ≤ 0) := by
  constructor
  · exact fun h => ⟨fun i => @h (i,true),fun i => @h (i,false)⟩
  rintro ⟨pos,neg⟩ ⟨i,_|_⟩
  · exact neg i
  exact pos i

abbrev V := ↥(A.label '' A.region)

def center (i : A.V) := i.property.choose

theorem center_mem (i : A.V) : A.center i ∈ A.region := i.property.choose_spec.1
@[simp] theorem center_label (i : A.V) : A.label (A.center i) = i.val := i.property.choose_spec.2

theorem face_mem {i : A.V} {y : E} (h : i.val ⊆ A.label y) : y ∈ A.region := by
  rw [← A.center_label i] at h
  exact A.saturated _ (A.center_mem i) y ((A.sub_iff).mp h).1 ((A.sub_iff).mp h).2

noncomputable instance vertices : Fintype A.V := by
  classical
  exact Fintype.ofFinite _

def Coords (u : A.V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
    ∀ i j, u i ≠ 0 → u j ≠ 0 → i.val ⊆ j.val ∨ j.val ⊆ i.val

def K : Tower.Complex A.V where
  points := {u | A.Coords u}
  nonneg _ h := h.1
  total _ h := h.2.1
  face _ h _ n t f := ⟨n,t,fun i j a b => h.2.2 i j (mt (f i) a) (mt (f j) b)⟩

open scoped Classical in
theorem vertex_coords (i : A.V) : A.Coords (Tower.Complex.vertex i) := by
  refine ⟨Tower.Complex.vertex_nonneg _,Tower.Complex.vertex_mass _,?_⟩
  intro j k hj hk
  have nz (a) (h : Tower.Complex.vertex i a ≠ 0) : a = i := by_contra (fun ne => h (ite_eq_right ne))
  rw [nz j hj,nz k hk]
  exact Or.inl Subset.rfl

def point (u : A.V → ℝ) : E := ∑ i, u i • A.center i

/-! ## Uniqueness of barycentric coordinates -/

theorem eval_point {u : A.V → ℝ} (h : A.Coords u) (p : AffineTest E) :
    p.eval (A.point u) = ∑ i, u i * p.eval (A.center i) := by
  simp only [point,AffineTest.eval,map_sum,map_smul,smul_eq_mul,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,h.2.1,one_mul]

theorem first_coord {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  let S := {i : A.V | u i ≠ 0}
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.2.1.trans_ne one_ne_zero)
  have ne : S.Nonempty := ⟨j,hj⟩
  obtain ⟨i,hi,minimal⟩ := Set.Finite.exists_minimalFor (fun i : A.V => i.val) S
    (Set.toFinite S) ne
  exact ⟨i,hi,fun j hj => (h.2.2 i j hi hj).elim id (minimal hj)⟩

theorem point_label {u : A.V → ℝ} (h : A.Coords u) :
    ∃ i, u i ≠ 0 ∧ A.label (A.point u) = i.val ∧ ∀ j, u j ≠ 0 → i.val ⊆ j.val := by
  obtain ⟨i,hi,first⟩ := A.first_coord h
  have pos : 0 < u i := lt_of_le_of_ne (h.1 i) hi.symm
  have le (j) (hj : u j ≠ 0) : A.label (A.center i) ⊆ A.label (A.center j) := by
    simpa only [A.center_label] using first j hj
  have up (p) (hp : 0 ≤ (A.test p).eval (A.center i)) (j) :
      0 ≤ u j * (A.test p).eval (A.center j) := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonneg (h.1 j) (((A.sub_iff).mp (le j hj)).1 p hp)
  have down (p) (hp : (A.test p).eval (A.center i) ≤ 0) (j) :
      u j * (A.test p).eval (A.center j) ≤ 0 := by
    by_cases hj : u j = 0
    · simp [hj]
    exact mul_nonpos_of_nonneg_of_nonpos (h.1 j) (((A.sub_iff).mp (le j hj)).2 p hp)
  refine ⟨i,hi,?_,first⟩
  rw [← A.center_label i]
  apply Set.Subset.antisymm
  · apply A.sub_iff.mpr
    constructor
    · intro p hp
      by_contra! bad
      rw [A.eval_point h] at hp
      exact (Finset.sum_neg' (s := Finset.univ) (fun j _ => down p bad.le j)
        ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg pos bad⟩).not_ge hp
    intro p hp
    by_contra! bad
    rw [A.eval_point h] at hp
    exact (Finset.sum_pos' (s := Finset.univ) (fun j _ => up p bad.le j)
      ⟨i,Finset.mem_univ _,mul_pos pos bad⟩).not_ge hp
  apply A.sub_iff.mpr
  constructor
  · intro p hp
    rw [A.eval_point h]
    exact Finset.sum_nonneg fun j _ => up p hp j
  intro p hp
  rw [A.eval_point h]
  exact Finset.sum_nonpos fun j _ => down p hp j

theorem point_in_region {u : A.V → ℝ} (h : A.Coords u) : A.point u ∈ A.region := by
  obtain ⟨i,_,m,_⟩ := A.point_label h
  exact A.face_mem (i := i) m.symm.subset

theorem point_continuous : Continuous A.point :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem inj : Set.InjOn A.point A.K.points := by
  let e : ↥A.K.points → E := A.point ∘ Subtype.val
  have dis (z : ↥A.K.points × ↥A.K.points) (hz : z ∈ Position.separated A.K) :
      e z.1 ≠ e z.2 := by
    intro eq
    obtain ⟨i,hi,il,_⟩ := A.point_label (u := z.1.val) z.1.property
    obtain ⟨j,hj,jl,_⟩ := A.point_label (u := z.2.val) z.2.property
    have ij : i = j := Subtype.ext (il.symm.trans ((congrArg A.label eq).trans jl))
    subst j
    exact (hz i).elim hi hj
  have inj : Injective e := Position.injective_of_separated (q := id)
    injective_id.IsLocallyInjective (A.point_continuous.comp continuous_subtype_val)
    (p := A.center) (fun _ => rfl) dis
  exact fun x hx y hy eq => congrArg Subtype.val (inj (show e ⟨x,hx⟩ = e ⟨y,hy⟩ from eq))

/-! ## Radial descent to successively larger sign labels -/

theorem labels_near (x : E) : ∀ᶠ z in 𝓝 x, A.label z ⊆ A.label x :=
  (AffineTest.weak_near A.test x).mono fun _ h =>
    A.sub_iff.mpr ⟨fun i => (h i).1,fun i => (h i).2⟩

/-- Locus of a fixed list of weak signs. -/
theorem closed_constraints (I : Set (J × Bool)) :
    IsClosed {x | I ⊆ A.label x} :=
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
    (A.labels_near x).mono fun _ h g => hx (g.trans h))

/-- An existing inclusion reverses if no new test vanishes. -/
theorem reverse_of_active {x y : E} (h : A.label x ⊆ A.label y)
    (same : ∀ k, (A.test k).eval y = 0 → (A.test k).eval x = 0) :
    A.label y ⊆ A.label x := by
  obtain ⟨pos,neg⟩ := A.sub_iff.mp h
  apply A.sub_iff.mpr
  constructor
  · intro k hk
    by_contra! lt
    exact lt.ne (same k ((neg k lt.le).antisymm hk))
  intro k hk
  by_contra! lt
  exact lt.ne' (same k (hk.antisymm (pos k lt.le)))

open AffineMap

/-- A compact parametric face for the portion of the ray past x. -/
theorem compact_ray {x c : E} (hx : x ∈ A.region) (ne : x ≠ c) :
    IsCompact {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (lineMap c x t)} := by
  have comp := A.compact.of_isClosed_subset (A.closed_constraints (A.label x))
    fun y h => A.saturated _ hx y (A.sub_iff.mp h).1 (A.sub_iff.mp h).2
  have emb : IsClosedEmbedding (lineMap c x : ℝ →ᵃ[ℝ] E) := by
    simp_rw [show ⇑(lineMap c x : ℝ →ᵃ[ℝ] E) = fun t => t • (x-c) + c from
      funext fun _ => lineMap_apply_module' _ _ _]
    exact (Homeomorph.addRight c).isClosedEmbedding.comp
      (isClosedEmbedding_smul_left (𝕜 := ℝ) (sub_ne_zero.mpr ne))
  exact (emb.isCompact_preimage comp).inter_left isClosed_Ici

/-- In a continuous family only the tests vanishing at the base point
need checking. Strict signs persist in a common neighborhood. -/
theorem signs_near {α : Type*} [TopologicalSpace α] {a : α} {g : α → E}
    (c : Continuous g) (zero : ∀ j, (A.test j).eval (g a) = 0 → ∀ y, (A.test j).eval (g y) = 0) :
    ∀ᶠ y in 𝓝 a, A.label (g a) ⊆ A.label (g y) := by
  exact (c.continuousAt.eventually (A.labels_near (g a))).mono fun y h =>
    A.reverse_of_active h (fun j e => zero j e y)

/-- Radial descent in one closed face. -/
theorem larger_label {x c : E} (hx : x ∈ A.region) (ne : x ≠ c)
    (hc : A.label x = A.label c) :
    ∃ y ∈ A.region, A.label x ⊂ A.label y ∧
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (1-a) • c + a • y = x := by
  have one : (1:ℝ) ∈ {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (lineMap c x t)} := by
    simp
  obtain ⟨t,⟨ht,h⟩,largest⟩ := (A.compact_ray hx ne).exists_isGreatest ⟨1,one⟩
  have sub := A.sub_iff.mp h
  refine ⟨_,A.saturated _ hx _ sub.1 sub.2,ssubset_iff_subset_ne.mpr ⟨h,?_⟩,?_⟩
  · intro same
    have near : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    have keeps : ∀ᶠ s : ℝ in 𝓝 t, A.label x ⊆ A.label (lineMap c x s) := by
      nth_rw 1 [same]
      apply A.signs_near (g := lineMap c x) lineMap_continuous
      intro j e s
      obtain ⟨pos,neg⟩ := A.sub_iff.mp same.symm.subset
      have zx := (neg j e.le).antisymm (pos j e.ge)
      obtain ⟨pos,neg⟩ := A.sub_iff.mp hc.subset
      have zc := (neg j zx.le).antisymm (pos j zx.ge)
      rw [lineMap_apply_module,AffineTest.eval_mix _ _ _ (sub_add_cancel _ _),zc,zx]
      simp
    obtain ⟨s,ts,hs⟩ := (near.and (keeps.filter_mono nhdsWithin_le_nhds)).exists
    exact ts.not_ge (largest (show s ∈ _ from ⟨ht.trans ts.le,hs⟩))
  have pos := zero_lt_one.trans_le ht
  refine ⟨t⁻¹,inv_pos.mpr pos,inv_le_one_of_one_le₀ ht,?_⟩
  rw [← lineMap_apply_module,lineMap_lineMap_right,inv_mul_cancel₀ pos.ne',lineMap_apply_one]

/-- Extend barycentric coordinates by the least label in a chain. -/
theorem join_center (i : A.V) {u : A.V → ℝ} (hu : A.Coords u)
    (sub : ∀ j, u j ≠ 0 → i.val ⊆ j.val)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ v : A.V → ℝ, A.Coords v ∧ A.point v = (1-a) • A.center i + a • A.point u ∧
      ∀ j, v j ≠ 0 → i.val ⊆ j.val := by
  classical
  let v : A.V → ℝ := fun j => (if j = i then 1-a else 0) + a*u j
  have nz (j) (hv : v j ≠ 0) : j = i ∨ u j ≠ 0 := by
    by_cases he : j = i
    · exact Or.inl he
    exact Or.inr (fun h => hv (by simp [v,he,h]))
  have vs (j) (h : v j ≠ 0) : i.val ⊆ j.val := by
    rcases nz _ h with rfl|e
    · exact Subset.rfl
    exact sub _ e
  refine ⟨v,⟨fun j => ?_,?_,?_⟩,?_,vs⟩
  · refine add_nonneg ?_ (mul_nonneg ha (hu.1 j))
    split
    · exact sub_nonneg.mpr ha'
    exact le_rfl
  · simp only [v,Finset.sum_add_distrib,Fintype.sum_ite_eq',← Finset.mul_sum,hu.2.1,
      mul_one,sub_add_cancel]
  · intro j k hj hk
    rcases nz _ hj with rfl|h
    · exact .inl (vs _ hk)
    rcases nz _ hk with rfl|e
    · exact .inr (vs _ hj)
    exact hu.2.2 j k h e
  simp only [point,v,add_smul,mul_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Finset.smul_sum]

/-- Every point of the arrangement has coordinates supported on a
chain of labels, each of which contains the point's own sign label. -/
theorem surj (x : E) (hx : x ∈ A.region) :
    ∃ u : A.V → ℝ, A.Coords u ∧ A.point u = x ∧ ∀ j, u j ≠ 0 → A.label x ⊆ j.val := by
  classical
  generalize eq : A.label x = n
  induction n using WellFoundedGT.induction generalizing x with
  | _ n ih =>
    subst n
    let i : A.V := ⟨A.label x,x,hx,rfl⟩
    by_cases e : x = A.center i
    · refine ⟨_,A.vertex_coords i,?_,?_⟩
      · simpa only [point,Tower.Complex.vertex,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq']
          using e.symm
      intro j hj
      rw [show j = i from by_contra (fun he => hj (ite_eq_right he))]
    have hc : A.label x = A.label (A.center i) := (A.center_label i).symm
    obtain ⟨y,hy,hlt,a,ha,ha',mix⟩ := A.larger_label hx e hc
    obtain ⟨u,hu,p,s⟩ := ih _ hlt y hy rfl
    obtain ⟨v,hv,g,t⟩ := A.join_center i hu
      (fun j h => hlt.1.trans (s j h)) ha.le ha'
    rw [p,mix] at g
    exact ⟨v,hv,g,t⟩

/-! ## Face dimensions -/

/-- Directions parallel to all the planes containing the face. -/
def tangent (i : A.V) : Submodule ℝ E :=
  ⨅ k : {k : J // (A.test k).eval (A.center i) = 0}, (A.test k.val).L.ker

theorem mem_tangent {i : A.V} {x : E} :
    x ∈ A.tangent i ↔ ∀ k, (A.test k).eval (A.center i) = 0 → (A.test k).L x = 0 := by
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

theorem active_mono {i j : A.V} (h : i.val ⊆ j.val) (k : J)
    (e : (A.test k).eval (A.center i) = 0) : (A.test k).eval (A.center j) = 0 := by
  rw [← A.center_label i,← A.center_label j] at h
  obtain ⟨pos,neg⟩ := A.sub_iff.mp h
  exact (neg k e.le).antisymm (pos k e.ge)

theorem tangent_le {i j : A.V} (h : i.val ⊆ j.val) : A.tangent j ≤ A.tangent i :=
  fun _ hv => A.mem_tangent.mpr fun k e => A.mem_tangent.mp hv k (A.active_mono h k e)

theorem center_sub_mem {i j : A.V} (h : i.val ⊆ j.val) :
    A.center i - A.center j ∈ A.tangent i := by
  apply A.mem_tangent.mpr
  intro k e
  rw [map_sub,sub_eq_zero]
  exact (sub_eq_zero.mp e).trans (sub_eq_zero.mp (A.active_mono h k e)).symm

theorem tangent_lt {i j : A.V} (h : i.val ⊂ j.val) : A.tangent j < A.tangent i := by
  refine lt_of_le_not_ge (A.tangent_le h.1) fun bad => ?_
  apply h.2
  rw [← A.center_label j,← A.center_label i]
  apply A.reverse_of_active (by rw [A.center_label,A.center_label]; exact h.1)
  intro k ej
  have e := A.mem_tangent.mp (bad (A.center_sub_mem h.1)) k ej
  rw [map_sub,sub_eq_zero] at e
  exact sub_eq_zero.mpr (e.trans (sub_eq_zero.mp ej))

def rank (i : A.V) := Module.finrank ℝ (A.tangent i)

theorem rank_drop {i j : A.V} (h : i.val ⊂ j.val) : A.rank j < A.rank i :=
  Submodule.finrank_lt_finrank_of_lt (A.tangent_lt h)

theorem rank_inj {i j : A.V} (h : i.val ⊆ j.val ∨ j.val ⊆ i.val)
    (e : A.rank i = A.rank j) : i = j := by
  by_contra ne
  have nv : i.val ≠ j.val := fun v => ne (Subtype.ext v)
  rcases h with l|r
  · exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨l,nv⟩)).ne e.symm
  exact (A.rank_drop (ssubset_iff_subset_ne.mpr ⟨r,nv.symm⟩)).ne e

/-! ## Realization as an embedded complex -/

def realize : ↥A.K.points → E := A.point ∘ Subtype.val

theorem realize_embedding : IsEmbedding A.realize := by
  let : CompactSpace ↥A.K.points := isCompact_iff_compactSpace.mp A.K.compact
  have c : Continuous A.realize := A.point_continuous.comp continuous_subtype_val
  exact (c.isClosedEmbedding (fun x y h => Subtype.ext (A.inj x.property y.property h))).isEmbedding

theorem realize_range : range A.realize = A.region := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact A.point_in_region x.property
  intro y hy
  obtain ⟨p,hp,eq,_⟩ := A.surj y hy
  exact ⟨⟨p,hp⟩,eq⟩

end FiniteCells
end
end WeakSakuma
end
end

/-! ## PlaneTest -/
section

/-!
# Oriented affine planes and finite point avoidance
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section

structure PlaneTest extends AffineTest R3 where
  ne : L ≠ 0

namespace PlaneTest
theorem dense (p : PlaneTest) : Dense {x : R3 | p.eval x ≠ 0} := by
  have op := p.L.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr p.ne)
  exact ((dense_compl_singleton p.c).preimage op).mono fun _ h => sub_ne_zero.mpr h

theorem avoid {S : Set PlaneTest} (h : S.Finite) :
    Dense {x : R3 | ∀ p ∈ S, p.eval x ≠ 0} := by
  have all := dense_biInter_of_isOpen (f := fun p : PlaneTest => {x : R3 | p.eval x ≠ 0})
    (fun p _ => isOpen_ne_fun (f := p.eval) p.eval_cont (continuous_const (y := 0))) h.countable (fun p _ => p.dense)
  exact all.mono fun _ m => mem_iInter₂.mp m

end PlaneTest
end
end WeakSakuma
end
end

/-! ## FlatCover -/
section

/-!
# Containment in finitely many affine subspaces

The definition refers only to the image. No linear parametrization,
face structure or triangulation is required.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FiniteHulls (M : Set E) (k : ℕ) : Prop :=
  ∃ S : Set (Set E), S.Finite ∧ (∀ s ∈ S, s.Finite ∧ s.ncard ≤ k) ∧
    M = ⋃ s ∈ S, convexHull ℝ s

def FlatCover (S : Set E) (n : ℕ) : Prop :=
  ∃ A : Set (AffineSubspace ℝ E), A.Finite ∧
    (∀ a ∈ A, Module.finrank ℝ a.direction ≤ n) ∧ ∀ x ∈ S, ∃ a ∈ A, x ∈ a

theorem FiniteHulls.flat_cover {S : Set E} {n : ℕ} (h : FiniteHulls S (n+1)) :
    FlatCover S n := by
  obtain ⟨A,fin,bound,rfl⟩ := h
  let Z := {s ∈ A | s.Nonempty}
  refine ⟨affineSpan ℝ '' Z,(fin.subset (show Z ⊆ A from fun _ p => p.1)).image _,?_,?_⟩
  · rintro _ ⟨s,⟨hs,ne⟩,rfl⟩
    obtain ⟨f,le⟩ := bound _ hs
    let := f.fintype
    let := ne.to_subtype
    have k := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : s → E)
    rw [Subtype.range_val,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at k
    rw [direction_affineSpan]
    exact Nat.le_of_succ_le_succ (k.trans le)
  intro x hx
  obtain ⟨s,hs,m⟩ := mem_iUnion₂.mp hx
  exact ⟨_,⟨s,⟨hs,convexHull_nonempty_iff.mp ⟨_,m⟩⟩,rfl⟩,convexHull_subset_affineSpan _ m⟩

/-- A finite choice of affine maps carries a flat cover to one
of the same dimension bound, even in a larger target space. -/
theorem FlatCover.select_affine [FiniteDimensional ℝ E] {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : X → E} {v : X → Y} {S : Set X} {n : ℕ} (flat : FlatCover (u '' S) n)
    (w : Tame.Poly.Writes S u v) : FlatCover (v '' S) n := by
  obtain ⟨T,fin,dim,cover⟩ := flat
  obtain ⟨A,fa,sel⟩ := w
  let M (a : E →ᵃ[ℝ] Y) (s : AffineSubspace ℝ E) := s.map a
  refine ⟨image2 M A T,fa.image2 M fin,?_,?_⟩
  · rintro _ ⟨a,_,s,hs,rfl⟩
    unfold M
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (dim s hs)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨s,hs,m⟩ := cover _ (mem_image_of_mem u hp)
  obtain ⟨a,ha,e⟩ := sel p hp
  exact ⟨M a s,⟨a,ha,s,hs,rfl⟩,AffineSubspace.mem_map.mpr ⟨u p,m,e.symm⟩⟩

/-- Away from the finitely many frontiers, membership in every
closed set of the family persists locally. -/
theorem dense_stable {X I : Type} [TopologicalSpace X] [BaireSpace X] [Finite I] {T : I → Set X}
    (closed : ∀ i, IsClosed (T i)) :
    Dense {x | ∀ i, x ∈ T i → T i ∈ 𝓝 x} := by
  have d : Dense (⋂ i, (frontier (T i))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (closed i)))
  refine d.mono fun x hx i h => mem_interior_iff_mem_nhds.mp ?_
  exact by_contra fun n => mem_iInter.mp hx i ⟨subset_closure h,n⟩

/-- If a finite union of flats covers an affine patch, one preimage
contains an open set. Its affine span is then the full domain. -/
theorem FlatCover.rank [FiniteDimensional ℝ E] {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : Set E} {k : ℕ} (poly : FlatCover M k) (x : E)
    (L : U →ₗ[ℝ] E) (inj : Injective L)
    (near : ∀ᶠ y in 𝓝 (0 : U), x + L y ∈ M) : Module.finrank ℝ U ≤ k := by
  obtain ⟨S,fin,bound,cover⟩ := poly
  let := fin.fintype
  let := FiniteDimensional.of_injective L inj
  let f : U →ᵃ[ℝ] E := ⟨fun y => x + L y,L,fun _ _ => by
    simp only [vadd_eq_add,map_add]; abel⟩
  let T := fun s : S => f ⁻¹' (s.val : Set E)
  have closed (s : S) : IsClosed (T s) :=
    s.val.isClosed_of_finiteDimensional.preimage f.continuous_of_finiteDimensional
  obtain ⟨y,hy,good⟩ := (dense_stable closed).inter_nhds_nonempty near
  obtain ⟨s,hs,mem⟩ := cover _ good
  have op := mem_interior_iff_mem_nhds.mpr (hy ⟨s,hs⟩ mem)
  have eq : s.comap f = ⊤ := by
    apply top_unique
    rw [← isOpen_interior.affineSpan_eq_top ⟨_,op⟩]
    exact affineSpan_le.mpr interior_subset
  have dir := AffineSubspace.direction_comap_le f s
  rw [eq,AffineSubspace.direction_top] at dir
  have h := Submodule.finrank_mono (LinearMap.range_le_iff_comap.mpr
    (top_unique dir : s.direction.comap L = ⊤))
  rw [LinearMap.finrank_range_of_inj inj] at h
  exact h.trans (bound _ hs)

end
end WeakSakuma
end
end

/-! ## CellDimension -/
section

/-!
# Dimension bounds for unions of convex hulls in an affine arrangement

A neighborhood in the tangent space belongs to any marked region
containing the face. Apply the rank bound for a finite cover by flats,
then count distinct ranks along the supporting chain.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace FiniteCells
variable [FiniteDimensional ℝ E] {J : Type} [Fintype J] (A : FiniteCells E J)

theorem point_marked_iff {M : Set E}
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) :
    A.point u ∈ M ↔ ∀ i, u i ≠ 0 → A.center i ∈ M := by
  obtain ⟨i,hi,h,s⟩ := A.point_label hu
  constructor
  · intro p j hj
    exact sat _ p _ (by rw [h,A.center_label]; exact s j hj)
  exact fun c => sat _ (c i hi) _ (by rw [h,A.center_label])

theorem tangent_signs (i : A.V) :
    ∀ᶠ v in 𝓝 (0 : A.tangent i), A.label (A.center i) ⊆ A.label (A.center i + v.val) := by
  let g := fun v : A.tangent i => A.center i + v.val
  have z : g 0 = A.center i := by simp [g]
  change ∀ᶠ v in 𝓝 (0 : A.tangent i), A.label (A.center i) ⊆ A.label (g v)
  rw [← z]
  apply A.signs_near (g := g) (continuous_const.add continuous_subtype_val)
  intro j e v
  rw [z] at e
  unfold g AffineTest.eval
  rw [map_add,A.mem_tangent.mp v.property j e,add_zero]
  exact e

theorem rank_dim {k : ℕ} {u : A.V → ℝ} (hu : A.Coords u)
    (bound : ∀ i, u i ≠ 0 → A.rank i < k) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ k := by
  have inj : InjOn A.rank {i | u i ≠ 0} := fun i hi j hj => A.rank_inj (hu.2.2 i j hi hj)
  have sub (i) (hi : u i ≠ 0) : A.rank i ∈ (↑(Finset.range k) : Set ℕ) :=
    Finset.mem_range.mpr (bound i hi)
  exact (Set.ncard_le_ncard_of_injOn A.rank sub inj).trans_eq (by rw [Set.ncard_coe_finset,Finset.card_range])

theorem cover_dim {M : Set E} {k : ℕ} (poly : FlatCover M k)
    (sat : ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M)
    {u : A.V → ℝ} (hu : A.Coords u) (p : A.point u ∈ M) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ k + 1 := by
  apply A.rank_dim hu
  intro i hi
  exact Nat.lt_succ_of_le (poly.rank (A.center i) (A.tangent i).subtype Subtype.val_injective
    ((A.tangent_signs i).mono fun _ h => sat _ ((A.point_marked_iff sat hu).mp p i hi) _ h))

theorem flat_dim {k : ℕ} (h : FlatCover A.region k) (x : A.V → ℝ)
    (hx : x ∈ A.K.points) : ({i | x i ≠ 0} : Set A.V).ncard ≤ k + 1 := by
  have sat : ∀ y ∈ A.region, ∀ z, A.label y ⊆ A.label z → z ∈ A.region :=
    fun y hy z s => A.saturated y hy z (A.sub_iff.mp s).1 (A.sub_iff.mp s).2
  exact A.cover_dim h sat hx (A.point_in_region hx)

end FiniteCells
end
end WeakSakuma
end
end

/-! ## Arrangement -/
section

/-! # The sign-face triangulation in three-space -/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

theorem dim (u : A.V → ℝ) (hu : u ∈ A.K.points) :
    ({i | u i ≠ 0} : Set A.V).ncard ≤ 4 := by
  apply A.rank_dim hu
  intro i _
  have n : Module.finrank ℝ R3 = 3 := by norm_num [R3]
  exact Nat.lt_succ_of_le ((A.tangent i).finrank_le.trans_eq n)

end
end WeakSakuma.FiniteCells
end
end

/-! ## ArrFrontier -/
section

/-!
# The boundary is a full subcomplex of the sign-face triangulation

The directions from an interior point y toward points x satisfying
label x ⊆ label y retain the signs of x until they reach y. Thus the
entire open star of the face of y lies in the region. This proves
downward closure of the frontier and identifies it by its vertices.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Function Filter
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

theorem interior_star {x y : R3} (inside : y ∈ interior A.region)
    (sub : A.label x ⊆ A.label y) : x ∈ A.region := by
  let f := fun t : ℝ => (1-t) • y + t • x
  have c : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ A.region :=
    c.continuousWithinAt (mem_interior_iff_mem_nhds.mp (by simpa [f] using inside))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,h,lo,hi⟩ := (near.and (pos.and small)).exists
  have ge := A.sub_iff.mp sub
  have eq (j) : (A.test j).eval (f t) =
      (1-t)*(A.test j).eval y + t*(A.test j).eval x :=
    (A.test j).eval_mix _ _ (by ring)
  apply A.saturated _ h
  · intro j p
    rw [eq] at p
    by_contra! n
    have q := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) (ge.2 j n.le)
    exact (add_neg_of_nonpos_of_neg q (mul_neg_of_pos_of_neg lo n)).not_ge p
  intro j p
  rw [eq] at p
  by_contra! n
  have q := mul_nonneg (sub_nonneg.mpr hi.le) (ge.1 j n.le)
  exact (add_pos_of_nonneg_of_pos q (mul_pos lo n)).not_ge p

theorem interior_of_sub {x y : R3} (inside : y ∈ interior A.region)
    (sub : A.label x ⊆ A.label y) : x ∈ interior A.region :=
  mem_interior_iff_mem_nhds.mpr ((A.labels_near x).mono
    (fun _ h => A.interior_star inside (h.trans sub)))

theorem boundary_faces (x y : ↥A.K.points)
    (hx : A.point x.val ∉ interior A.region)
    (sub : ∀ i, x.val i = 0 → y.val i = 0) :
    A.point y.val ∉ interior A.region := by
  have sat : ∀ x ∈ (interior A.region)ᶜ, ∀ y, A.label x ⊆ A.label y → y ∈ (interior A.region)ᶜ :=
    fun _ n _ h b => n (A.interior_of_sub b h)
  exact (A.point_marked_iff sat y.property).mpr fun j hj =>
    (A.point_marked_iff sat x.property).mp hx j (mt (sub j) hj)

end
end WeakSakuma.FiniteCells
end
end

/-! ## EdgeView -/
section

/-!
# Looking along an edge of the affine arrangement
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

def vec (i w : A.V) := A.center w - A.center i
def mid (i w : A.V) := (1/2:ℝ) • (A.center i + A.center w)
def dir (i : A.V) (q : R3 →ₗ[ℝ] Plane) (p : A.V → ℝ) :=
  q (A.point p - (∑ j, p j) • A.center i)

end
end WeakSakuma.FiniteCells
end
end

/-! ## ArrRayInj -/
section

/-!
# Transverse projection of an edge link

A point of the cone over the link gives a ray near the midpoint of the edge.
If two rays project to the same transverse vector, sliding one along the edge
makes them coincide. Uniqueness of barycentric coordinates then identifies
the two cone points.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Function Filter Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

theorem restore_point [DecidableEq A.V] (i w : A.V) (a : ℝ) (p : A.V → ℝ) :
    A.point (restore w i a p) =
      A.center i + a • A.vec i w + (A.point p - (∑ j, p j) • A.center i) := by
  simp only [point,restore,vec,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  module

theorem restore_formula [DecidableEq A.V] (i w : A.V) (s t : ℝ) (p : A.V → ℝ) :
    A.point (restore w i (1/2+t*s) (t • p)) =
      A.mid i w + t • (s • A.vec i w + (A.point p - (∑ j, p j) • A.center i)) := by
  have T : A.point (t • p) = t • A.point p := by simp [point,Finset.smul_sum,mul_smul]
  have S : ∑ j, (t • p) j = t * (∑ j, p j) := by simp [Finset.mul_sum]
  rw [A.restore_point,T,S,mid]
  unfold vec
  module

private theorem swap_cone {i w : A.V} {p : A.V → ℝ} (hp : p ∈ cone A.K i w) :
    p ∈ cone A.K w i := by
  obtain ⟨e,f,n,y,h⟩ := hp
  exact ⟨f,e,n,y,fun v => (h v).trans (by tauto)⟩

theorem restore_near [DecidableEq A.V] {i w : A.V} (ne : i ≠ w) {p : A.V → ℝ}
    (hp : p ∈ cone A.K i w) (s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, restore w i (1/2+t*s) (t • p) ∈ A.K.points ∧
      showsFace i w p (restore w i (1/2+t*s) (t • p)) := by
  have c : Continuous (fun t : ℝ => 1/2+t*s) := by fun_prop
  have d : Continuous (fun t : ℝ => 1-(1/2+t*s)-t*∑ j,p j) := by fun_prop
  have good : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1/2+t*s ∧ 0 < 1-(1/2+t*s)-t*∑ j,p j :=
    (continuousAt_const.eventually_lt c.continuousAt (by norm_num)).and
      (continuousAt_const.eventually_lt d.continuousAt (by norm_num))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,good.filter_mono nhdsWithin_le_nhds] with t ht g
  have hw : 0 < restore w i (1/2+t*s) (t • p) w := by
    simpa [restore,ne.symm,hp.2.1] using g.1
  have hi : 0 < restore w i (1/2+t*s) (t • p) i := by
    simpa [restore,ne,hp.1,Finset.mul_sum] using g.2
  refine ⟨restore_mem w i _ (⟨t • p,cone_smul _ (A.swap_cone hp) t ht⟩ :
    ↥(cone A.K w i)) hw hi, ?_⟩
  intro z
  by_cases u : z = i
  · subst z
    exact iff_of_false hi.ne' (by simp)
  by_cases v : z = w
  · subst z
    exact iff_of_false hw.ne' (by simp)
  simp [restore,u,v,ht.ne']

theorem dir_inj {i w : A.V} {q : R3 →ₗ[ℝ] Plane} (ne : i ≠ w)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) :
    Set.InjOn (A.dir i q) (cone A.K i w) := by
  classical
  intro p hp r hr e
  unfold dir at e
  obtain ⟨s,hs⟩ := (ker (_ - _)).mp ((map_sub q _ _).trans (sub_eq_zero.mpr e))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,⟨ep,_⟩,⟨er,_⟩⟩ :=
    (pos.and ((A.restore_near ne hp 0).and (A.restore_near ne hr s))).exists
  have same := A.inj ep er (by
    rw [A.restore_formula,A.restore_formula,zero_smul,zero_add,sub_eq_iff_eq_add.mp hs])
  have h₁ := forget_restore w i (1/2+t*0) (⟨t • p,cone_smul _ (A.swap_cone hp) t ht⟩ :
    ↥(cone A.K w i))
  have h₂ := forget_restore w i (1/2+t*s) (⟨t • r,cone_smul _ (A.swap_cone hr) t ht⟩ :
    ↥(cone A.K w i))
  exact smul_right_injective (A.V → ℝ) ht.ne'
    (h₁.symm.trans ((congrArg (forget w i) same).trans h₂))

end
end WeakSakuma.FiniteCells
end
end

/-! ## NormalDir -/
section

/-!
# Compactness of the normalized link and projection to transverse rays

Joining the normalized point to both ends of the edge with equal
weights gives a closed membership test. A homogeneous injection on
the cone is injective after radial normalization on this compact link.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Function Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

open scoped Classical in
def edgeThird (i w : A.V) (p : A.V → ℝ) (j : A.V) : ℝ :=
  p j / 3 + (if j = i then 1 / 3 else 0) + (if j = w then 1 / 3 else 0)

theorem edgeThird_cont (i w : A.V) : Continuous (A.edgeThird i w) := by
  refine continuous_pi fun j => ?_
  unfold edgeThird
  fun_prop

variable {i w : A.V} {p : A.V → ℝ}

theorem edgeThird_support (hp : p ∈ A.K.points) : showsFace i w p (A.edgeThird i w p) := by
  classical
  intro j
  have pos := A.K.nonneg _ hp j
  by_cases hi : j = i
  · subst j
    simp [edgeThird]
    split <;> linarith
  by_cases hw : j = w
  · subst j
    simp [edgeThird,hi]
    linarith
  simp [edgeThird,hi,hw]

theorem normalized_mem (hp : p ∈ Frontier.normalized A.K i w) : p ∈ A.K.points := by
  obtain ⟨y,hy⟩ := hp.1.2.2.2
  exact A.K.face _ y.property _ hp.1.2.2.1 hp.2 (fun j h => ((hy j).mp h).2.2)

theorem edgeThird_mem (hp : p ∈ Frontier.normalized A.K i w) : A.edgeThird i w p ∈ A.K.points := by
  classical
  obtain ⟨y,hy⟩ := hp.1.2.2.2
  apply A.K.face _ y.property
  · intro j
    have pos := hp.1.2.2.1 j
    unfold edgeThird
    split <;> split <;> linarith
  · simp [edgeThird,Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,hp.2]
    norm_num
  · exact fun j hj => (A.edgeThird_support (A.normalized_mem hp) j).mpr ((hy j).mp hj)

theorem normalized_iff :
    p ∈ Frontier.normalized A.K i w ↔ p ∈ A.K.points ∧ p i = 0 ∧ p w = 0 ∧ A.edgeThird i w p ∈ A.K.points := by
  constructor
  · exact fun h => ⟨A.normalized_mem h,h.1.1,h.1.2.1,A.edgeThird_mem h⟩
  rintro ⟨hp,hi,hw,h⟩
  exact ⟨⟨hi,hw,A.K.nonneg _ hp,⟨_,h⟩,A.edgeThird_support hp⟩,A.K.total _ hp⟩

theorem normalized_compact : IsCompact (Frontier.normalized A.K i w) := by
  have eq : Frontier.normalized A.K i w = A.K.points ∩
      ({p | p i = 0} ∩ ({p | p w = 0} ∩ A.edgeThird i w ⁻¹' A.K.points)) :=
    Set.ext fun _ => A.normalized_iff
  rw [eq]
  exact A.K.compact.inter_right ((isClosed_eq (continuous_apply i) continuous_const).inter
    ((isClosed_eq (continuous_apply w) continuous_const).inter
      (A.K.compact.isClosed.preimage (A.edgeThird_cont i w))))

def ray (i : A.V) (q : R3 →ₗ[ℝ] Plane) (p : A.V → ℝ) : Plane :=
  ‖A.dir i q p‖⁻¹ • A.dir i q p

theorem dir_scale (i : A.V) (q : R3 →ₗ[ℝ] Plane) (c : ℝ) (p : A.V → ℝ) :
    A.dir i q (c • p) = c • A.dir i q p := by
  simp only [dir,point,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_smul,
    ← Finset.smul_sum,← smul_sub,map_smul]

theorem dir_cont (i : A.V) (q : R3 →ₗ[ℝ] Plane) : Continuous (A.dir i q) :=
  q.continuous_of_finiteDimensional.comp
    (A.point_continuous.sub ((continuous_finsetSum _ (fun j _ => continuous_apply j)).smul
      continuous_const))

variable {q : R3 →ₗ[ℝ] Plane} (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (inj : Set.InjOn (A.dir i q) (cone A.K i w))
include ne h inj

theorem dir_norm_pos (hp : p ∈ Frontier.normalized A.K i w) : 0 < ‖A.dir i q p‖ := by
  apply norm_pos_iff.mpr
  intro eq
  have z : A.dir i q (0 : A.V → ℝ) = 0 := by simp [dir,point]
  have e := inj hp.1 (cone_zero ne h) (eq.trans z.symm)
  have total := hp.2
  simp [e] at total

theorem ray_norm (hp : p ∈ Frontier.normalized A.K i w) : ‖A.ray i q p‖ = 1 := by
  have pos := A.dir_norm_pos ne h inj hp
  rw [ray,norm_smul_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel₀ pos.ne']

theorem ray_inj : Set.InjOn (A.ray i q) (Frontier.normalized A.K i w) := by
  intro p hp r hr eq
  have pp := A.dir_norm_pos ne h inj hp
  have pr := A.dir_norm_pos ne h inj hr
  have scaled : ‖A.dir i q p‖⁻¹ • p = ‖A.dir i q r‖⁻¹ • r := by
    apply inj (cone_smul p hp.1 _ (inv_pos.mpr pp)) (cone_smul r hr.1 _ (inv_pos.mpr pr))
    rw [A.dir_scale,A.dir_scale]
    exact eq
  have e : ‖A.dir i q p‖⁻¹ = ‖A.dir i q r‖⁻¹ := by
    have sum := congrArg (fun u : A.V → ℝ => ∑ j, u j) scaled
    simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hp.2,hr.2,mul_one] using sum
  rw [← e] at scaled
  exact smul_right_injective (A.V → ℝ) (inv_pos.mpr pp).ne' scaled

theorem ray_emb :
    IsClosedEmbedding (fun p : ↥(Frontier.normalized A.K i w) => A.ray i q p.val) := by
  letI : CompactSpace ↥(Frontier.normalized A.K i w) := isCompact_iff_compactSpace.mp A.normalized_compact
  have cd : Continuous (fun p : ↥(Frontier.normalized A.K i w) => A.dir i q p.val) :=
    (A.dir_cont i q).comp continuous_subtype_val
  exact ((cd.norm.inv₀ (fun p => (A.dir_norm_pos ne h inj p.property).ne')).smul cd).isClosedEmbedding
    (fun p r e => Subtype.ext (A.ray_inj ne h inj p.property r.property e))

end
end WeakSakuma.FiniteCells
end
end

/-! ## MidWitness -/
section

/-!
# The support of the midpoint and the boundary of a link

Any representative of a face of the link detects whether it lies on
the boundary. An interior midpoint excludes both ends of its edge
from appearing together in the support of a boundary point.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

def bound : Set ↥A.K.points := {x | A.point x.val ∉ interior A.region}

variable {i w : A.V}

theorem bound_iff {p : ↥(cone A.K i w)} {y : ↥A.K.points} (hy : showsFace i w p.val y.val) :
    p ∈ coneBoundary A.bound i w ↔ y ∈ A.bound := by
  constructor
  · rintro ⟨x,hx,showx⟩
    exact A.boundary_faces x y hx (fun j h => (hy j).mpr ((showx j).mp h))
  exact fun h => ⟨y,h,hy⟩

theorem mid_rep (ne : i ≠ w) (h : (cone A.K i w).Nonempty) :
    ∃ u : ↥A.K.points, A.point u.val = A.mid i w ∧ showsFace i w 0 u.val := by
  classical
  obtain ⟨t,mem,f⟩ := (A.restore_near ne (cone_zero ne h) 0).exists
  refine ⟨⟨_,mem⟩,?_,f⟩
  exact (A.restore_formula i w 0 t 0).trans (by simp [point])

theorem mid_interior (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (hi : A.mid i w ∈ interior A.region) :
    ∀ y ∈ A.bound, y.val i = 0 ∨ y.val w = 0 := by
  obtain ⟨u,eq,f⟩ := A.mid_rep ne h
  intro y hy
  by_contra! a
  apply A.boundary_faces y u hy _ (eq.symm ▸ hi)
  intro j hj
  exact (f j).mpr ⟨fun e => a.1 (e ▸ hj),fun e => a.2 (e ▸ hj),rfl⟩

end
end WeakSakuma.FiniteCells
end
end

/-! ## Sector -/
section

/-!
# Connected sets of normal directions at a boundary point

An ambient interior cap in a half-space chart is connected. The zero
normal direction is excluded from its projection by openness. All
directions in the local sector are limits of directions on that cap.
-/
@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Function Filter Metric
noncomputable section

def sector (S : Set Plane) : Set ↥fullPlane.unit := {s | s.val ∈ S}

namespace Sector

def cap (x : HalfSpace3) (r : ℝ) : Set HalfSpace3 :=
  ball x r ∩ {y | 0 < y.val.2}

theorem cap_preconnected (x : HalfSpace3) (r : ℝ) : IsPreconnected (cap x r) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have eq : Subtype.val '' cap x r =
      ball x.val r ∩ {y : Plane × ℝ | 0 < y.2} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz.1,hz.2⟩
    intro h
    exact ⟨⟨y,le_of_lt (show 0 < y.2 from h.2)⟩,⟨h.1,h.2⟩,rfl⟩
  rw [eq]
  exact ((convex_ball _ _).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ Plane ℝ).isLinear 0)).isPreconnected

theorem closure_cap (x : HalfSpace3) (r : ℝ) : ball x r ⊆ closure (cap x r) := by
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ε (r - dist y x) / 2
  have pos : 0 < min ε (r - dist y x) := lt_min hε (sub_pos.mpr (mem_ball.mp hy))
  have ht : 0 < t := half_pos pos
  have lt : t < min ε (r - dist y x) := half_lt_self pos
  let z : HalfSpace3 := ⟨(y.val.1,y.val.2+t),add_nonneg y.property ht.le⟩
  have d : dist y z = t := by
    rw [Subtype.dist_eq,Prod.dist_eq]
    change max (dist y.val.1 y.val.1) (dist y.val.2 (y.val.2+t)) = t
    rw [dist_self,Real.dist_eq,sub_add_cancel_left,abs_neg,abs_of_pos ht,max_eq_right ht.le]
  have hr : dist z x < r := by
    apply lt_of_le_of_lt (dist_triangle z y x)
    rw [dist_comm z y,d]
    exact (lt_sub_iff_add_lt.mp (lt.trans_le (min_le_right _ _)))
  exact ⟨z,⟨mem_ball.mpr hr,add_pos_of_nonneg_of_pos y.property ht⟩,
    d.trans_lt (lt.trans_le (min_le_left _ _))⟩

variable {E : Set R3} {m : R3}

/-- Near the marked point there is a preconnected set in the ambient
interior, arbitrarily small, whose closure contains a relative neighborhood. -/
theorem chart_cap (hm : m ∈ E)
    (chart : BoundaryChartAt ((Subtype.val : ↥E → R3) ⁻¹' (interior E)ᶜ) ⟨m,hm⟩)
    {G : Set R3} (g : G ∈ 𝓝 m) :
    ∃ C : Set R3, C.Nonempty ∧ IsPreconnected C ∧ C ⊆ interior E ∩ G ∧
      ∀ᶠ z in 𝓝 m, z ∈ E → z ∈ closure C := by
  let a : ↥E := ⟨m,hm⟩
  obtain ⟨e,src,base⟩ := chart
  let v := (Subtype.val : ↥E → R3) ∘ e.symm
  have cv (z) (h : z ∈ e.target) : ContinuousAt v z :=
    continuousAt_subtype_val.comp (e.continuousAt_symm h)
  have same : v (e a) = m := congrArg Subtype.val (e.left_inv src)
  have tgt := e.map_source src
  have g' : v ⁻¹' G ∈ 𝓝 (e a) := cv _ tgt (show G ∈ 𝓝 (v (e a)) from same.symm ▸ g)
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds tgt) g')
  let D := cap (e a) r
  have dne : D.Nonempty := Set.Nonempty.of_closure ⟨e a,closure_cap _ _ (mem_ball_self pos)⟩
  refine ⟨v '' D,dne.image v,(cap_preconnected _ _).image v
    (fun z hz => (cv _ (sub hz.1).1).continuousWithinAt),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨ht,hg⟩ := sub hz.1
    refine ⟨?_,hg⟩
    by_contra no
    have eq := (base _ (e.map_target ht)).mp no
    rw [e.right_inv ht] at eq
    exact (show 0 < z.val.2 from hz.2).ne' eq
  have near : e.source ∩ e ⁻¹' ball (e a) r ∈ 𝓝 a :=
    inter_mem (e.open_source.mem_nhds src) (e.continuousAt src (ball_mem_nhds _ pos))
  obtain ⟨δ,hδ,mem⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds m hδ] with z hz h
  let b := (⟨z,h⟩ : ↥E)
  have bh : b ∈ ball a δ := hz
  obtain ⟨s,t⟩ := mem bh
  have zc : v (e b) ∈ closure (v '' D) :=
    mem_closure_image (cv _ (e.map_source s)) (closure_cap _ _ t)
  have eq : v (e b) = z := congrArg Subtype.val (e.left_inv s)
  rwa [eq] at zc

variable {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem interior_normal (op : IsOpenMap q)
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ x in 𝓝 m, x ∈ interior E → q (x-m) ∈ interior S := by
  filter_upwards [near.eventually_nhds] with x hx h
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset ((op.comp (isOpenMap_sub_right m)).image_mem_nhds
    (inter_mem (mem_interior_iff_mem_nhds.mp h) hx))
  rintro _ ⟨z,⟨h₁,h₂⟩,rfl⟩
  exact h₂.mp h₁

theorem zero_not_interior (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    (bd : m ∉ interior E) : (0 : Plane) ∉ interior S := by
  intro inS
  have c : Continuous (fun z => q (z-m)) :=
    q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have g : (fun z => q (z-m)) ⁻¹' S ∈ 𝓝 m :=
    c.continuousAt (show S ∈ 𝓝 (q (m-m)) by simpa using mem_interior_iff_mem_nhds.mp inS)
  apply bd
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [near,g] with z hz h using hz.mpr h

def unitDir (p : Plane) := ‖p‖⁻¹ • p

theorem cont_unitDir {p : Plane} (h : p ≠ 0) : ContinuousAt unitDir p :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id

theorem unitDir_norm {p : Plane} (h : p ≠ 0) : ‖unitDir p‖ = 1 := by
  rw [unitDir,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unitDir_mem
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) (hp : p ∈ interior S) :
    ∃ v ∈ interior (sector S), v.val = unitDir p := by
  let v : ↥fullPlane.unit := ⟨unitDir p,mem_univ _,unitDir_norm h⟩
  have pos := norm_pos_iff.mpr h
  let f := fun w : ↥fullPlane.unit => ‖p‖ • w.val
  have cf : Continuous f := (continuous_const_smul ‖p‖).comp continuous_subtype_val
  have eq : f v = p := smul_inv_smul₀ pos.ne' p
  have sub : f ⁻¹' interior S ⊆ sector S := fun w hw =>
    (hom _ _ pos).mp (interior_subset hw)
  exact ⟨v,interior_maximal sub (isOpen_interior.preimage cf)
    (show f v ∈ interior S by rwa [eq]),rfl⟩

theorem dir_limit (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    {C : Set R3} (cl : ∀ᶠ z in 𝓝 m, z ∈ E → z ∈ closure C) :
    Subtype.val '' sector S ⊆ closure ((fun x => unitDir (q (x-m))) '' C) := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨w,hw⟩ := onto v.val
  have lim : Tendsto (fun t : ℝ => m+t • w) (𝓝[>] 0) (𝓝 m) := by
    have c : Continuous (fun t : ℝ => m+t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ct : Tendsto (fun t : ℝ => m+t • w) (𝓝[>] 0) (𝓝 (m+(0:ℝ) • w)) :=
      c.continuousWithinAt
    rwa [zero_smul,add_zero] at ct
  obtain ⟨t,ht,a,b⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t > 0 from self_mem_nhdsWithin).and
    (lim.eventually (near.and cl)) |>.exists
  have eq : q (m+t • w-m) = t • v.val := by rw [add_sub_cancel_left,map_smul,hw]
  have mem : m + t • w ∈ closure C := b (a.mpr (eq.symm ▸ (hom _ _ ht).mpr hv))
  have n : ‖v.val‖ = 1 := v.property.2
  have sz : ‖q (m+t • w-m)‖ = t := by rw [eq,norm_smul_of_nonneg ht.le,n,mul_one]
  have nonzero := norm_pos_iff.mp (sz.symm ▸ ht : 0 < ‖q (m+t • w-m)‖)
  have ct : ContinuousAt (fun x => unitDir (q (x-m))) (m+t • w) :=
    (cont_unitDir nonzero).comp (f := fun x => q (x-m))
      (q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).continuousAt
  have c := mem_closure_image ct mem
  have res : unitDir (q (m+t • w-m)) = v.val := by
    rw [unitDir,sz,eq,inv_smul_smul₀ ht.ne']
  exact res ▸ c

end Sector

open Sector

/-- A cone model at a half-space boundary point has connected angular
section and contains a nonempty relatively open arc. -/
theorem sector_connected {E : Set R3} {m : R3} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}
    (op : IsOpenMap q) (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    (hm : m ∈ E) (bd : m ∉ interior E)
    (chart : BoundaryChartAt ((Subtype.val : ↥E → R3) ⁻¹' (interior E)ᶜ) ⟨m,hm⟩) :
    IsPreconnected (sector S) ∧ (interior (sector S)).Nonempty := by
  obtain ⟨C,ne,pc,sub,cl⟩ := chart_cap hm chart
    (G := {x | x ∈ interior E → q (x-m) ∈ interior S}) (interior_normal op near)
  have inS (x) (h : x ∈ C) : q (x-m) ∈ interior S := (sub h).2 (sub h).1
  have nz (x) (h : x ∈ C) : q (x-m) ≠ 0 :=
    fun e => zero_not_interior near bd (e ▸ inS x h)
  let u := fun x => unitDir (q (x-m))
  have c : ContinuousOn u C := fun x hx =>
    ((cont_unitDir (nz x hx)).comp (f := fun x => q (x-m))
      (q.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).continuousAt).continuousWithinAt
  constructor
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    refine (pc.image u c).subset_closure ?_ (dir_limit onto hom near cl)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,e⟩ := unitDir_mem hom (nz x hx) (inS x hx)
    exact ⟨v,interior_subset hv,e⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨v,hv,_⟩ := unitDir_mem hom (nz x hx) (inS x hx)
  exact ⟨v,hv⟩

end
end WeakSakuma.Frontier
end
end

/-! ## SectorInterior -/
section

/-!
# Relative interior of the normal section

The angular interior detects the ambient interior away from the axis.
On the axis the criterion is that the entire circle occurs.
-/
@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Function Filter Metric
noncomputable section
variable {E : Set R3} {m : R3} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

namespace Sector

theorem mem_unitDir (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) : unitDir p ∈ S ↔ p ∈ S :=
  hom p _ (inv_pos.mpr (norm_pos_iff.mpr h))

theorem interior_of_direction
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) {s : ↥fullPlane.unit} (hs : s ∈ interior (sector S))
    (e : unitDir p = s.val) : p ∈ interior S := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  apply mem_interior_iff_mem_nhds.mpr
  have away : ∀ᶠ z in 𝓝 p, z ≠ 0 := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h
  filter_upwards [away,cont_unitDir h (ball_mem_nhds (unitDir p) hδ)] with z nz hz
  apply (mem_unitDir hom nz).mp
  let t : ↥fullPlane.unit := ⟨unitDir z,mem_univ _,unitDir_norm nz⟩
  apply sub (a := t)
  rw [mem_ball,Subtype.dist_eq]
  change dist (unitDir z) s.val < δ
  rw [← e]
  exact hz

theorem interior_scale_iff
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (s : ↥fullPlane.unit) {t : ℝ} (ht : 0 < t) :
    t • s.val ∈ interior S ↔ s ∈ interior (sector S) := by
  have sz : ‖t • s.val‖ = t := by
    have norm : ‖s.val‖ = 1 := s.property.2
    rw [norm_smul_of_nonneg ht.le,norm,mul_one]
  have nz : t • s.val ≠ 0 := norm_pos_iff.mp (sz.symm ▸ ht)
  have eq : unitDir (t • s.val) = s.val := by
    rw [unitDir,sz,inv_smul_smul₀ ht.ne']
  constructor
  · intro h
    obtain ⟨w,hw,ew⟩ := unitDir_mem hom nz h
    exact (show w = s from Subtype.ext (ew.trans eq)) ▸ hw
  exact fun h => interior_of_direction hom nz h eq

theorem interior_test (op : IsOpenMap q)
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ z in 𝓝 m, z ∈ interior E ↔ q (z-m) ∈ interior S := by
  have c : Continuous (fun z => q (z-m)) :=
    q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  filter_upwards [interior_normal op near,near.eventually_nhds] with z h loc
  refine ⟨h,fun hz => mem_interior_iff_mem_nhds.mpr ?_⟩
  have hp : (fun x => q (x-m)) ⁻¹' S ∈ 𝓝 z :=
    c.continuousAt (mem_interior_iff_mem_nhds.mp hz)
  filter_upwards [loc,hp] with x hx hxs using hx.mpr hxs

end Sector
open Sector

theorem sector_test (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ z in 𝓝 m, ∀ s : ↥fullPlane.unit, ∀ t : ℝ, 0 < t → q (z-m) = t • s.val →
      (z ∈ interior E ↔ s ∈ interior (sector S)) := by
  filter_upwards [interior_test op near] with z hz s t ht e
  rw [hz,e,interior_scale_iff hom s ht]

theorem sector_all (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) (hm : m ∈ E) :
    sector S = univ ↔ m ∈ interior E := by
  have test := (interior_test op near).self_of_nhds
  rw [sub_self,map_zero] at test
  rw [test]
  constructor
  · intro all
    have z := near.self_of_nhds.mp hm
    rw [sub_self,map_zero] at z
    have whole : S = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases h : p = 0
      · exact h.symm ▸ z
      apply (mem_unitDir hom h).mp
      exact show (⟨unitDir p,mem_univ _,unitDir_norm h⟩ : ↥fullPlane.unit) ∈ sector S by
        rw [all]
        exact mem_univ _
    rw [whole,interior_univ]
    exact mem_univ _
  intro z
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp z)
  apply eq_univ_of_forall
  intro v
  apply (hom v.val _ (half_pos hδ)).mp
  apply sub
  have n : ‖v.val‖ = 1 := v.property.2
  rw [mem_ball,dist_zero_right,norm_smul_of_nonneg (half_pos hδ).le,n,mul_one]
  exact half_lt_self hδ

end
end WeakSakuma.Frontier
end
end

/-! ## ViewMap -/
section

/-!
# How a triangular link meets the boundary

At a point of the normalized link, move a little way from the midpoint
towards the point. The resulting barycentric coordinates detect the
full support of the corresponding simplex. The same test point lies on
a positive multiple of the projected ray in the normal plane.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Filter Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)
variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem ray_test (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (inj : InjOn (A.dir i q) (cone A.K i w)) (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S)
    (p : ↥(Frontier.normalized A.K i w)) (r : ↥fullPlane.unit)
    (hr : r.val = A.ray i q p.val) :
    r ∈ sector S ∧ ((⟨p.val,p.property.1⟩ : ↥(cone A.K i w)) ∈ coneBoundary A.bound i w ↔
        r ∉ interior (sector S)) := by
  classical
  let v := A.point p.val - (∑ j, p.val j) • A.center i
  let z := fun t : ℝ => A.mid i w + t • v
  have ct : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have lim : Tendsto z (𝓝[>] 0) (𝓝 (A.mid i w)) := by
    simpa [z] using ct.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ)) |>.tendsto
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨⟨ht,hy,face⟩,hz⟩,bd⟩ :=
    (((ht'.and (A.restore_near ne p.property.1 0)).and (lim.eventually near)).and
       (lim.eventually (sector_test op hom near))).exists
  let y : ↥A.K.points := ⟨_,hy⟩
  have eq : A.point y.val = z t := (A.restore_formula i w 0 t p.val).trans (by simp [z,v])
  have pos := A.dir_norm_pos ne h inj p.property
  have plus := mul_pos ht pos
  have e : q (z t - A.mid i w) = (t * ‖A.dir i q p.val‖) • r.val := by
    rw [hr,ray,mul_smul,smul_inv_smul₀ pos.ne']
    simp [z, v, dir]
  have inR : z t ∈ A.region := eq ▸ A.point_in_region y.property
  refine ⟨(hom _ _ plus).mp (e ▸ hz.mp inR),?_⟩
  rw [A.bound_iff (p := ⟨p.val,p.property.1⟩) (y := y) face]
  change A.point y.val ∉ interior A.region ↔ _
  rw [eq,bd r _ plus e]

end
end WeakSakuma.FiniteCells
end
end

/-! ## RayOnto -/
section

/-!
# Every allowed transverse direction occurs on the normalized edge link

Lift a short transverse ray to the arrangement. Compactness of the faces
opposite the edge vertices ensures both edge coordinates stay positive.
Deleting those two coordinates and normalizing then gives a point of the link.
-/

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Filter Function Frontier
noncomputable section

variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

/-- A nonzero coordinate at a point stays positive on all nearby realizations. -/
theorem coord_persists {x : R3} {u : ↥A.K.points} {i : A.V}
    (rep : A.point u.val = x) (nz : u.val i ≠ 0) :
    ∀ᶠ z in 𝓝 x, ∀ y : ↥A.K.points, A.point y.val = z → 0 < y.val i := by
  let B := A.K.points ∩ {v : A.V → ℝ | v i = 0}
  have c : IsCompact B := A.K.compact.inter_right
    (isClosed_eq (continuous_apply i) continuous_const)
  have avoid : x ∈ (A.point '' B)ᶜ := by
    rintro ⟨v,⟨hv,e⟩,p⟩
    have same := A.inj u.property hv (rep.trans p.symm)
    exact nz (by rw [same]; exact e)
  apply Eventually.mono ((c.image A.point_continuous).isClosed.isOpen_compl.mem_nhds avoid)
  intro z hz y hy
  exact lt_of_le_of_ne (A.K.nonneg _ y.property i)
    (fun e => hz ⟨y.val,⟨y.property,e.symm⟩,hy⟩)

variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

/-- Omitting both endpoint masses projects away exactly the edge direction. -/
theorem dir_forget [DecidableEq A.V] (ne : i ≠ w)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w)
    (y : ↥A.K.points) :
    A.dir i q (forget i w y.val) = q (A.point y.val - A.mid i w) := by
  have e : forget w i y.val = forget i w y.val := by
    ext v
    simp only [forget,or_comm]
  have rep := A.restore_point i w (y.val w) (forget w i y.val)
  rw [restore_forget w i _ ne.symm y.val rfl (A.K.total _ y.property),e] at rep
  have va : q (A.vec i w) = 0 := (ker _).mpr ⟨1,(one_smul ℝ _).symm⟩
  have mm : A.mid i w = A.center i + (1/2:ℝ) • A.vec i w := by
    unfold mid vec
    module
  rw [rep,mm,map_sub,map_add,map_add,map_add,map_smul,map_smul,va,smul_zero,
    smul_zero,add_zero,add_sub_cancel_left,dir]

/-- Normalize a nonzero transverse displacement without changing its unit direction. -/
theorem ray_of_displacement (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    {p : A.V → ℝ} (hp : p ∈ cone A.K i w) {s : Plane} (sn : ‖s‖ = 1)
    {t : ℝ} (ht : 0 < t) (eq : A.dir i q p = t • s) :
    ∃ r : ↥(Frontier.normalized A.K i w), A.ray i q r.val = s := by
  have nz : p ≠ 0 := by
    intro bad
    have n := congrArg norm eq
    rw [bad, norm_smul_of_nonneg ht.le,sn,mul_one] at n
    exact ht.ne (by simpa [dir,point] using n)
  have pos : 0 < ∑ j, p j := (coneRadius ne h).pos ⟨p,hp⟩ nz
  let c := (∑ j, p j)⁻¹
  have hc : 0 < c := inv_pos.mpr pos
  have sum : ∑ j, (c • p) j = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  refine ⟨⟨c • p,cone_smul _ hp c hc,sum⟩,?_⟩
  change A.ray i q (c • p) = s
  rw [ray,A.dir_scale,eq,smul_smul c t s,norm_smul_of_nonneg (mul_pos hc ht).le,
    sn,mul_one,inv_smul_smul₀ (mul_pos hc ht).ne']

/-- Surjectivity onto all unit directions in the local transverse cone. -/
theorem ray_onto (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w)
    (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S)
    (midrep : ∃ u : ↥A.K.points, A.point u.val = A.mid i w ∧ showsFace i w 0 u.val)
    {s : Plane} (sn : ‖s‖ = 1) (hs : s ∈ S) :
    ∃ p : ↥(Frontier.normalized A.K i w), A.ray i q p.val = s := by
  classical
  obtain ⟨u,rep,f⟩ := midrep
  have fi : u.val i ≠ 0 := fun a => ((f i).mp a).1 rfl
  have fw : u.val w ≠ 0 := fun a => ((f w).mp a).2.1 rfl
  obtain ⟨v,hv⟩ := onto s
  let g := fun t : ℝ => A.mid i w + t • v
  have tend : Tendsto g (𝓝[>] 0) (𝓝 (A.mid i w)) := by
    have cg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [ContinuousWithinAt,g,zero_smul,add_zero] using
      (cg.continuousWithinAt (x := (0:ℝ)) (s := Ioi (0:ℝ)))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,reg,ci,cw⟩ := (pos.and (tend.eventually (near.and
    ((A.coord_persists rep fi).and (A.coord_persists rep fw))))).exists
  have eq : q (g t - A.mid i w) = t • s := by
    unfold g
    rw [add_sub_cancel_left,map_smul,hv]
  have mem : g t ∈ A.region := reg.mpr (eq.symm ▸ (hom _ _ ht).mpr hs)
  obtain ⟨y,hy,py,_⟩ := A.surj _ mem
  let Y : ↥A.K.points := ⟨y,hy⟩
  refine A.ray_of_displacement ne h (forget_mem i w Y (ci Y py) (cw Y py)) sn ht ?_
  rw [A.dir_forget ne ker Y,show A.point Y.val = g t from py,eq]

end
end WeakSakuma.FiniteCells
end
end

/-! ## ArrPresentation -/
section

/-!
# Realizing the compact exterior by its sign-face complex

The affine barycentric map is an embedding by compactness. Its image
is the given region. The exterior boundary charts therefore use the
same boundary as the one determined by the region's ambient interior.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Function Topology Radial Metric
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

variable {F : Domain → R3} {R : ℝ}

def presentation (eq : A.region = exterior F R) : Presentation F R where
  V := A.V
  K := A.K
  dim := A.dim
  e := A.realize
  emb := A.realize_embedding
  image := A.realize_range.trans eq

theorem chart_region (eq : A.region = exterior F R) (cf : Continuous F)
    (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (bound : F '' Tube ⊆ ball (0 : R3) R)
    {m : R3} (hm : m ∈ A.region) (bd : m ∉ interior A.region) :
    BoundaryChartAt ((Subtype.val : ↥A.region → R3) ⁻¹' (interior A.region)ᶜ) ⟨m,hm⟩ := by
  let e := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr A.realize_range)
  have same (p : ↥A.region) : p.val ∉ interior A.region ↔
      e.symm p ∈ (A.presentation eq).openPartᶜ := by
    change p.val ∉ interior A.region ↔ (e (e.symm p)).val ∉ inside F R
    rw [e.apply_symm_apply,← interior_exterior cf,← eq]
  exact BoundaryChartAt.pullback (e := e.symm.toOpenPartialHomeomorph)
    (D := (A.presentation eq).openPartᶜ) (mem_univ _) (fun p _ => same p)
    ((A.presentation eq).boundary_charts cf hi ho bound _ ((same ⟨m,hm⟩).mp bd))

end
end WeakSakuma.FiniteCells
end
end

/-! ## MidCone -/
section

/-!
# A conical neighborhood transverse to an arrangement edge

At the midpoint the active affine tests vanish on the whole edge.
The remaining tests have fixed strict signs nearby. Consequently membership
near the midpoint is determined by a cone in the quotient by the edge line.
-/

@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Filter Function
noncomputable section

/-- Project along a given nonzero direction by identifying the quotient with the plane. -/
theorem project_along {v : R3} (ne : v ≠ 0) :
    ∃ q : R3 →ₗ[ℝ] Plane, (∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • v) ∧ Surjective q := by
  let W := Submodule.span ℝ ({v} : Set R3)
  have d : Module.finrank ℝ (R3 ⧸ W) = Module.finrank ℝ Plane := by
    have d₁ : Module.finrank ℝ W = 1 := finrank_span_singleton ne
    have d₂ : Module.finrank ℝ R3 = 3 := by norm_num [R3]
    have d₃ : Module.finrank ℝ Plane = 2 := by norm_num [Plane]
    have d := W.finrank_quotient_add_finrank
    omega
  let e : (R3 ⧸ W) ≃ₗ[ℝ] Plane := LinearEquiv.ofFinrankEq _ _ d
  refine ⟨e.toLinearMap.comp W.mkQ,?_,e.surjective.comp W.mkQ_surjective⟩
  intro x
  change e (W.mkQ x) = 0 ↔ _
  rw [e.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  simp only [W,Submodule.mem_span_singleton,eq_comm]

variable {J : Type} [Fintype J] (A : FiniteCells R3 J)

/-- For comparable faces no test can have opposite strict signs at the two centers. -/
theorem active_mid {i w : A.V} (h : (Frontier.cone A.K i w).Nonempty)
    (k : J) (hk : (A.test k).eval (A.mid i w) = 0) : (A.test k).L (A.vec i w) = 0 := by
  obtain ⟨p,_,_,_,y,f⟩ := h
  have comp := y.property.2.2 i w
    (fun a => ((f i).mp a).1 rfl) (fun a => ((f w).mp a).2.1 rfl)
  rw [← A.center_label i,← A.center_label w] at comp
  have mix : (A.test k).eval (A.center i) + (A.test k).eval (A.center w) = 0 := by
    rw [mid,smul_add,AffineTest.eval_mix _ _ _ (by norm_num)] at hk
    linarith
  have eq : (A.test k).eval (A.center w) = (A.test k).eval (A.center i) := by
    rcases comp with le|ge
    · obtain ⟨pos,neg⟩ := A.sub_iff.mp le
      rcases le_total 0 ((A.test k).eval (A.center i)) with b|b
      · linarith [pos k b]
      linarith [neg k b]
    obtain ⟨pos,neg⟩ := A.sub_iff.mp ge
    rcases le_total 0 ((A.test k).eval (A.center w)) with b|b
    · linarith [pos k b]
    linarith [neg k b]
  rw [vec,map_sub,sub_eq_zero]
  unfold AffineTest.eval at eq
  linarith only [eq]

/-- For points near m a positive rescaling modulo the edge line preserves
all signs. Only the active tests require the actual factor. -/
theorem label_rescale {m x y : R3} (hx : A.label x ⊆ A.label m)
    (hy : A.label y ⊆ A.label m) {t : ℝ} (ht : 0 < t)
    (active : ∀ k, (A.test k).eval m = 0 → (A.test k).eval y = t * (A.test k).eval x) :
    A.label x ⊆ A.label y := by
  obtain ⟨xp,xn⟩ := A.sub_iff.mp hx
  obtain ⟨yp,yn⟩ := A.sub_iff.mp hy
  apply A.sub_iff.mpr
  constructor
  · intro k pos
    by_contra! neg
    exact neg.not_ge ((active k ((yn k neg.le).antisymm (xp k pos))).symm ▸
      mul_nonneg ht.le pos)
  intro k neg
  by_contra! pos
  exact pos.not_ge ((active k ((xn k neg).antisymm (yp k pos.le))).symm ▸
    mul_nonpos_of_nonneg_of_nonpos ht.le neg)

/-- The region is locally the inverse image of a plane cone under
projection along the edge direction. -/
theorem local_cone {i w : A.V} (ne : i ≠ w) (h : (Frontier.cone A.K i w).Nonempty) :
    ∃ q : R3 →ₗ[ℝ] Plane, (∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) ∧
      Surjective q ∧ ∃ S : Set Plane,
      (∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S)) ∧
      ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S := by
  have nz : A.vec i w ≠ 0 := by
    intro e
    apply ne
    apply Subtype.ext
    rw [← A.center_label i,← A.center_label w,sub_eq_zero.mp e]
  obtain ⟨q,ker,sur⟩ := project_along nz
  let m := A.mid i w
  let S := {v : Plane | ∃ x ∈ A.region, A.label x ⊆ A.label m ∧
    ∃ t : ℝ, 0 < t ∧ v = t • q (x - m)}
  have scale (v : Plane) (r : ℝ) (hr : 0 < r) (hv : v ∈ S) : r • v ∈ S := by
    obtain ⟨x,hx,sub,t,ht,rfl⟩ := hv
    exact ⟨x,hx,sub,r*t,mul_pos hr ht,(mul_smul _ _ _).symm⟩
  refine ⟨q,ker,sur,S,fun v r hr => ⟨?_,scale v r hr⟩,?_⟩
  · intro hv
    simpa only [inv_smul_smul₀ hr.ne'] using scale _ _ (inv_pos.mpr hr) hv
  apply (A.labels_near m).mono
  intro z hz
  constructor
  · intro reg
    exact ⟨z,reg,hz,1,one_pos,(one_smul ℝ _).symm⟩
  rintro ⟨x,hx,sub,t,ht,eq⟩
  have diff : q ((z-m) - t • (x-m)) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    exact eq
  obtain ⟨s,es⟩ := (ker _).mp diff
  have incl : A.label x ⊆ A.label z := by
    apply A.label_rescale sub hz ht
    intro k hk
    have line := A.active_mid h k hk
    have ev := congrArg (A.test k).L es
    rw [map_sub,map_sub,map_smul,map_sub,map_smul,line,smul_zero,smul_eq_mul,
      sub_eq_zero,sub_eq_zero.mp hk] at ev
    exact ev
  exact A.saturated _ hx _ (A.sub_iff.mp incl).1 (A.sub_iff.mp incl).2

end
end WeakSakuma.FiniteCells
end
end

/-! ## ArcClass -/
section

/-!
# Classification of proper connected sets of directions

A point missing from the directions provides a global angular coordinate
on the set. Compactness and connectedness make the lifted set a closed
interval. The coordinate is open, so its two endpoints are precisely the
directions outside the relative interior on the square.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Function Topology unitInterval
noncomputable section

private def arcHomeo : I ≃ₜ ↥upperPlane.unit := by
  have h : Injective arc := by
    intro x y h
    simpa only [loopEq, Bool.false_eq_true, false_and, or_false] using (arc_eq x y).mp h
  have c : Continuous arc := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous fun t : I =>
      (max (-1 : ℝ) (min 1 (4*t.val-2)),min 1 (2-|4*t.val-2|))
    fun_prop
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective arc ⟨h,arc_surj⟩) c

private theorem square_cut {S : Set ↥fullPlane.unit} (proper : S ≠ univ) :
    ∃ h : OpenPartialHomeomorph ↥fullPlane.unit ℝ, S ⊆ h.source := by
  obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem S).mp proper
  have eq : fullPlane.unit = Metric.sphere (0 : ℝ × ℝ) 1 := by
    ext p
    change p ∈ (univ : Set (ℝ × ℝ)) ∧ ‖p‖ = 1 ↔ _
    simp
  let s := (Homeomorph.setCongr eq).trans square.symm
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (s x)
  refine ⟨s.transOpenPartialHomeomorph (AddCircle.openPartialHomeomorphCoe (1:ℝ) t).symm, ?_⟩
  rw [Homeomorph.transOpenPartialHomeomorph_source]
  intro y hy
  change s y ≠ (t : AddCircle (1:ℝ))
  exact fun k => hx ((s.injective (k.trans ht)) ▸ hy)

private theorem coord_interior {X : Type} [TopologicalSpace X] (h : OpenPartialHomeomorph X ℝ)
    {S : Set X} (sub : S ⊆ h.source) {x : X} (hx : x ∈ S) :
    x ∈ interior S ↔ h x ∈ interior (h '' S) := by
  constructor
  · intro xi
    have o := h.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans sub)
    exact interior_maximal (image_mono interior_subset) o (mem_image_of_mem _ xi)
  intro xi
  have inc : h '' S ⊆ h.symm.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact h.map_source (sub hz)
  have o := h.symm.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans inc)
  have back : h.symm '' interior (h '' S) ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,rfl⟩ := interior_subset hu
    rwa [h.left_inv (sub hv)]
  exact interior_maximal back o ⟨_,xi,h.left_inv (sub hx)⟩

theorem arc_class {S : Set ↥fullPlane.unit} (closed : IsCompact S) (conn : IsPreconnected S)
    (proper : S ≠ univ) (op : (interior S).Nonempty) :
    ∃ e : ↥S ≃ₜ ↥upperPlane.unit, ∀ s : ↥S, s.val ∉ interior S ↔ (e s).val.2 = 0 := by
  obtain ⟨h,sub⟩ := square_cut proper
  have c := h.continuousOn.mono sub
  have compact := closed.image_of_continuousOn c
  have ne := (op.mono interior_subset).image h
  obtain ⟨a,lo⟩ := compact.exists_isLeast ne
  obtain ⟨b,hi⟩ := compact.exists_isGreatest ne
  have interval : h '' S = Icc a b :=
    Subset.antisymm (fun _ hy => ⟨lo.2 hy,hi.2 hy⟩)
      ((conn.image _ c).ordConnected.out lo.1 hi.1)
  have inner (s : ↥S) : s.val ∈ interior S ↔ h s.val ∈ Ioo a b := by
    rw [coord_interior h sub s.property, interval, interior_Icc]
  obtain ⟨u,hu⟩ := op
  have v := (inner ⟨u,interior_subset hu⟩).mp hu
  have lt := v.1.trans v.2
  let f : ↥S → ↥(Icc a b) := fun s => ⟨h s.val,by rw [← interval]; exact mem_image_of_mem _ s.property⟩
  have bij : Bijective f := by
    constructor
    · exact fun x y e => Subtype.ext (h.injOn (sub x.property) (sub y.property) (congrArg Subtype.val e))
    intro y
    obtain ⟨x,hx,eq⟩ := (show y.val ∈ h '' S by rw [interval]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp closed
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij)
    (show Continuous f from c.restrict.subtype_mk _)
  refine ⟨(e.trans (iccHomeoI a b lt)).trans arcHomeo, fun s => ?_⟩
  change s.val ∉ interior S ↔ (arc (iccHomeoI a b lt (f s))).val.2 = 0
  rw [arc_end,inner s]
  have coe : ∀ t : I, t = 0 ↔ t.val = 0 := fun _ => Subtype.ext_iff
  have coe' : ∀ t : I, t = 1 ↔ t.val = 1 := fun _ => Subtype.ext_iff
  rw [coe,coe',iccHomeoI_apply_coe,div_eq_zero_iff,div_eq_one_iff_eq (sub_pos.mpr lt).ne']
  have mem := (f s).property
  change h s.val ∈ Icc a b at mem
  change h s.val ∉ Ioo a b ↔ (h s.val - a = 0 ∨ b - a = 0) ∨ h s.val - a = b - a
  simp only [mem_Icc,mem_Ioo] at *
  grind

end
end WeakSakuma.Frontier
end
end

/-! ## ArrLinks -/
section

/-!
# Edge links of an exterior cut out by finitely many planes

The quotient along an edge sends its normalized link homeomorphically
onto a sector of the unit circle. At an interior midpoint the sector
is the circle. At a boundary midpoint its two ends are precisely the
directions belonging to the boundary subcomplex.
-/
@[expose] public section
namespace WeakSakuma.FiniteCells
open Set Topology Function Filter Frontier Radial
noncomputable section
variable {J : Type} [Fintype J] (A : FiniteCells R3 J)
variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem view (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (ker : ∀ x, q x = 0 ↔ ∃ t : ℝ, x = t • A.vec i w) (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S) :
    IsCompact (sector S) ∧
    ∃ e : ↥(Frontier.normalized A.K i w) ≃ₜ ↥(sector S), ∀ p,
      (⟨p.val,p.property.1⟩ : ↥(cone A.K i w)) ∈ coneBoundary A.bound i w ↔
        (e p).val ∉ interior (sector S) := by
  have inj := A.dir_inj ne ker
  let N := Frontier.normalized A.K i w
  letI : CompactSpace ↥N := isCompact_iff_compactSpace.mp A.normalized_compact
  let r : ↥N → ↥fullPlane.unit := fun p =>
    ⟨A.ray i q p.val,mem_univ _,A.ray_norm ne h inj p.property⟩
  have test (p : ↥N) := A.ray_test ne h inj (q.isOpenMap_of_finiteDimensional onto)
    hom near p (r p) rfl
  have cr : Continuous r := (A.ray_emb ne h inj).continuous.subtype_mk _
  have ir : Injective r := fun _ _ e => (A.ray_emb ne h inj).injective (congrArg Subtype.val e)
  have eq : range r = sector S := by
    refine Subset.antisymm (range_subset_iff.mpr (fun p => (test p).1)) ?_
    intro b hb
    obtain ⟨p,hp⟩ := A.ray_onto ne h ker onto hom near (A.mid_rep ne h) (s := b.val)
      b.property.2 hb
    exact ⟨p,Subtype.ext hp⟩
  have compact := isCompact_range cr
  rw [eq] at compact
  let e := (cr.isClosedEmbedding ir).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr eq)
  exact ⟨compact,e,fun p => (test p).2⟩

theorem edge_links (localCharts : ∀ {m : R3} (hm : m ∈ A.region), m ∉ interior A.region →
    BoundaryChartAt ((Subtype.val : ↥A.region → R3) ⁻¹' (interior A.region)ᶜ) ⟨m,hm⟩) :
    EdgeLinks A.K A.bound := by
  refine ⟨A.boundary_faces,?_⟩
  intro i w ne h
  obtain ⟨q,ker,onto,S,hom,near⟩ := A.local_cone ne h
  obtain ⟨compact,e,mark⟩ := A.view ne h ker onto hom near
  have op := q.isOpenMap_of_finiteDimensional onto
  obtain ⟨z,hz,_⟩ := A.mid_rep ne h
  have hm : A.mid i w ∈ A.region := hz ▸ A.point_in_region z.property
  have all := sector_all op hom near hm
  by_cases inside : A.mid i w ∈ interior A.region
  · exact .inl ⟨A.mid_interior ne h inside,
      ⟨e.trans ((Homeomorph.setCongr (all.mpr inside)).trans (Homeomorph.Set.univ _))⟩⟩
  obtain ⟨conn,nonempty⟩ := sector_connected op onto hom near hm inside (localCharts hm inside)
  obtain ⟨a,ends⟩ := arc_class compact conn (mt all.mp inside) nonempty
  exact .inr ⟨e.trans a,fun p => (mark p).trans (ends (e p))⟩

theorem exterior_links {F : Radial.Domain → R3} {R : ℝ} (eq : A.region = exterior F R)
    (cf : Continuous F) (hi : InjOn F DoubleTube) (ho : IsOpen (F '' OpenDouble))
    (big : F '' Tube ⊆ Metric.ball (0:R3) R) :
    EdgeLinks (A.presentation eq).K (A.presentation eq).openPartᶜ := by
  have bd : (A.presentation eq).openPartᶜ = A.bound := by
    ext x
    change A.point x.val ∉ inside F R ↔ A.point x.val ∉ interior A.region
    rw [eq,interior_exterior cf]
  rw [bd]
  exact A.edge_links (A.chart_region eq cf hi ho big)

end
end WeakSakuma.FiniteCells
end
end

/-! ## PlaneCover -/
section

/-!
# The PL tube boundary lies in a finite collection of affine planes

Use two real angle parameters for the wall. Each affine formula in
these parameters has image contained in a plane, even when degenerate.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Radial Tame.Poly
noncomputable section

theorem PlaneTest.contains (c a b : R3) :
    ∃ p : PlaneTest, ∀ u v : ℝ, p.eval (c + u • a + v • b) = 0 := by
  let d : Bool → R3 := fun i => if i then a else b
  let V := Submodule.span ℝ (range d)
  have proper : V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have h := finrank_le_of_span_eq_top (R := ℝ) (v := d) eq
    rw [Fintype.card_bool] at h
    have dim := r3_dim
    omega
  obtain ⟨L,ne,ker⟩ := V.exists_le_ker_of_lt_top proper
  have la : L a = 0 := ker (Submodule.subset_span (show a ∈ range d from ⟨true,rfl⟩))
  have lb : L b = 0 := ker (Submodule.subset_span (show b ∈ range d from ⟨false,rfl⟩))
  refine ⟨⟨⟨L,L c⟩,ne⟩,fun u v => ?_⟩
  simp [AffineTest.eval,la,lb]

theorem rim_planes {F : Domain → R3} (pl : Tame.Subdivision.WrapPL F) :
    ∃ S : Set PlaneTest, S.Finite ∧ ∀ s : T, ∀ y : Plane, ‖y‖ = 1 →
      ∃ p ∈ S, p.eval (F (s,y)) = 0 := by
  let D := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have z := Writes.ident D id
  obtain ⟨A,fin,w⟩ := pl.angle z.fst z.snd (isCompact_Icc.prod isCompact_Icc)
  let := fin.fintype
  choose p h using fun a : A =>
    PlaneTest.contains (a.val 0) (a.val.linear (1,0)) (a.val.linear (0,1))
  refine ⟨range p,finite_range _,fun s y hy => ?_⟩
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico s
  obtain ⟨a,i,e⟩ := w (t,squareRead y) ⟨⟨ht.1,ht.2.le⟩,(squareRead_right hy).1⟩
  change F ((t : T),rim (modOne (squareRead y))) = a (t,squareRead y) at e
  rw [squareRead_rim hy] at e
  refine ⟨_,mem_range_self (f := p) ⟨a,i⟩,?_⟩
  rw [e,plane_formula]
  exact h ⟨a,i⟩ _ _

end
end WeakSakuma
end
end

/-! ## RegularPoint -/
section

/-! # A regular point of a disk carried by finitely many affine planes -/
@[expose] public section
namespace WeakSakuma
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def PlaneRegular (P L : Set (AffineSubspace ℝ E)) (x : E) (p : AffineSubspace ℝ E) : Prop :=
  p ∈ P ∧ x ∈ p ∧ (∀ q ∈ P, x ∈ q → q = p) ∧ ∀ l ∈ L, x ∉ l

end WeakSakuma
end
end

/-! ## Saturate -/
section

/-!
# Propagating membership through an affine sign face

From a regular point, the segment to any point obeying the same weak
inequalities stays in the same unique plane and off the marked lines
until its far endpoint. Relative openness and closedness propagate
membership along the segment. A nearby regular point can be chosen
without changing any strict signs, which handles all remaining points.
-/
@[expose] public section
namespace WeakSakuma
open Set Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {P L : Set (AffineSubspace ℝ E)} {J : Type} {test : J → AffineTest E}

private theorem zero_on_half_segment {u v t : ℝ} (lo : 0 ≤ t) (hi : t < 1)
    (pos : 0 ≤ u → 0 ≤ v) (neg : u ≤ 0 → v ≤ 0) :
    (1-t)*u + t*v = 0 ↔ u = 0 := by
  rcases lt_trichotomy u 0 with h|h|h
  · have n := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hi) h)
      (mul_nonpos_of_nonneg_of_nonpos lo (neg h.le))
    exact iff_of_false n.ne h.ne
  · have z := le_antisymm (neg h.le) (pos h.ge)
    simp [z,h]
  · have p := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) h)
      (mul_nonneg lo (pos h.le))
    exact iff_of_false p.ne' h.ne'

/-- On the half-open segment the vanishing tests stay exactly the same.
A dense supply of points where this implies relative openness therefore
suffices for specialization of weak signs throughout the closed set. -/
theorem saturated_of_zero_sets [FiniteDimensional ℝ E] [Finite J] {U : Set E}
    (closed : IsClosed S) (dense : S ⊆ closure (S ∩ U))
    (op : ∀ z ∈ U, ∃ D : Set E, ∀ w,
      (∀ j, (test j).eval w = 0 ↔ (test j).eval z = 0) →
      w ∈ D ∧ (w ∈ S → S ∈ 𝓝[D] w))
    (x : E) (hx : x ∈ S) (y : E)
    (pos : ∀ j, 0 ≤ (test j).eval x → 0 ≤ (test j).eval y)
    (neg : ∀ j, (test j).eval x ≤ 0 → (test j).eval y ≤ 0) : y ∈ S := by
  obtain ⟨z,hz,mem,u⟩ :=
    mem_closure_iff_nhds.mp (dense hx) _ (AffineTest.weak_near test x)
  obtain ⟨D,h⟩ := op z u
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z y
  have cf : Continuous f := AffineMap.lineMap_continuous
  have path (t : ℝ) (ht : t ∈ Ico 0 1) : f t ∈ D ∧ (f t ∈ S → S ∈ 𝓝[D] (f t)) := by
    apply h
    intro j
    rw [show f t = _ from AffineMap.lineMap_apply_module _ _ t,
      AffineTest.eval_mix _ _ _ (sub_add_cancel _ _)]
    exact zero_on_half_segment ht.1 ht.2 ((pos j) ∘ (hz j).1) ((neg j) ∘ (hz j).2)
  have sub : Icc (0:ℝ) 1 ⊆ f ⁻¹' S := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((closed.preimage cf).inter isClosed_Icc) (by simpa [f] using mem)
    rintro t ⟨m,ht⟩
    have near : ∀ᶠ s in 𝓝[>] t, s ∈ Ico (0:ℝ) 1 :=
      ((show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin).and ((gt_mem_nhds ht.2).filter_mono nhdsWithin_le_nhds)).mono
        fun _ h => ⟨ht.1.trans h.1.le,h.2⟩
    have ct : Tendsto f (𝓝[>] t) (𝓝[D] (f t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cf.continuousWithinAt,near.mono fun _ hs => (path _ hs).1⟩
    exact ct ((path t ht).2 m)
  simpa [f] using sub (right_mem_Icc.mpr zero_le_one)

theorem saturated_of_regular [FiniteDimensional ℝ E] [Fintype J]
    (closed : IsClosed S) (dense : S ⊆ closure {x ∈ S | ∃ p, PlaneRegular P L x p})
    (op : ∀ x ∈ S, ∀ p, PlaneRegular P L x p → S ∈ 𝓝[↑p] x)
    (tests : ∀ a ∈ P ∪ L, ∃ U : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ U, (test j).eval x = 0) :
    ∀ x ∈ S, ∀ y : E,
      (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
      (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ S := by
  intro x hx y pos neg
  refine saturated_of_zero_sets (test := test) (U := {z | ∃ p, PlaneRegular P L z p})
    closed dense ?_ x hx y pos neg
  rintro z ⟨p,hp,hz,uniq,off⟩
  refine ⟨p,fun w zero => ?_⟩
  have same (a) (ha : a ∈ P ∪ L) : w ∈ a ↔ z ∈ a := by
    obtain ⟨U,eq⟩ := tests a ha
    rw [eq,eq]
    exact forall_congr' fun j => forall_congr' fun _ => zero j
  have hw := (same p (.inl hp)).mpr hz
  exact ⟨hw,fun m => op _ m p ⟨hp,hw,
    fun q hq h => uniq q hq ((same q (.inl hq)).mp h),
    fun l hl h => off l hl ((same l (.inr hl)).mp h)⟩⟩

end
end WeakSakuma
end
end

/-! ## ExteriorCells -/
section

/-!
# The compact exterior as a union of closed cells

Points of the open exterior avoiding the wall planes are dense
in the closed exterior. For such a point the entire stratum with
the same vanishing tests misses the boundary. The same continuous
induction as for a flat disk now applies.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial
noncomputable section

variable {F : Domain → R3} {S : Set PlaneTest} {x y : R3} {R : ℝ}

theorem outer_tube_closure (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) :
    closure (F '' Tube)ᶜ = (F '' OpenTube)ᶜ := by
  have sub : F '' OpenTube ⊆ F '' Tube :=
    image_mono (fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  refine Subset.antisymm (closure_minimal (compl_subset_compl.mpr sub)
    (unit_open F cf hi ho).isClosed_compl) ?_
  intro x hx
  obtain ⟨_,_,_,H,c,z,out⟩ := radial_motion F cf hi ho
  let u : Radial.exterior F := ⟨x,hx⟩
  let path : I → R3 := fun t => H (t,u)
  have cont : Continuous path := c.comp (continuous_id.prodMk continuous_const)
  have good : path '' Ioc 0 1 ⊆ (F '' Tube)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact out t ht.1 u
  apply closure_mono good
  apply image_closure_subset_closure_image cont
  refine ⟨0,?_,z u⟩
  rw [closure_Ioc zero_ne_one]
  exact ⟨le_rfl,zero_le_one⟩

theorem exterior_cells (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (hs : S.Finite)
    (cover : ∀ z ∈ F '' Tube, z ∉ F '' OpenTube → ∃ p ∈ S, p.eval z = 0)
    (hx : x ∈ exterior F R) (hy : y ∈ Metric.closedBall (0:R3) R)
    (pos : ∀ p ∈ S, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ S, p.eval x ≤ 0 → p.eval y ≤ 0) :
    y ∈ exterior F R := by
  let := hs.fintype
  have o := (compact_tube.image cf).isClosed.isOpen_compl
  have sub : (F '' Tube)ᶜ ⊆ (F '' OpenTube)ᶜ :=
    compl_subset_compl.mpr (image_mono fun _ h => (show ‖_‖ < (1:ℝ) from h).le)
  refine ⟨hy,saturated_of_zero_sets (test := fun p : S => p.val.toAffineTest)
    (S := (F '' OpenTube)ᶜ) (U := {z | ∀ p ∈ S, p.eval z ≠ 0})
    (unit_open F cf hi ho).isClosed_compl ?_ ?_ x hx.2 y
    (fun p => pos _ p.property) (fun p => neg _ p.property)⟩
  · rw [← outer_tube_closure cf hi ho]
    exact closure_minimal (((PlaneTest.avoid hs).open_subset_closure_inter o).trans
      (closure_mono (inter_subset_inter_left _ subset_closure))) isClosed_closure
  intro z hz
  refine ⟨univ,fun w same => ⟨mem_univ _,fun m => ?_⟩⟩
  have away : w ∉ F '' Tube := by
    intro h
    obtain ⟨p,hp,e⟩ := cover _ h m
    exact hz p hp ((same ⟨p,hp⟩).mp e)
  exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (o.mem_nhds away) sub)

end
end WeakSakuma
end
end

/-! ## HullTests -/
section

/-!
# Finite halfspace tests for a finite convex hull

Lift a point x to (x,1). Adding one ray to a cone eliminates one
nonnegative coefficient. The new inequalities are the original
zero-slope inequalities, the upper bounds against zero and the
comparisons of each lower bound with each upper bound. The proof
also handles hulls of empty sets and hulls of deficient dimension.
-/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section

namespace HullTest

variable {F : Type} [AddCommGroup F] [Module ℝ F] {I : Type} [Finite I]

/-- Eliminate a nonnegative coefficient of v by taking the largest
lower bound, allowing zero as a bound. -/
theorem add_ray (p : I → F →ₗ[ℝ] ℝ) (v : F) :
    ∃ (J : Type) (_ : Finite J) (q : J → F →ₗ[ℝ] ℝ), ∀ y : F,
      (∀ j, 0 ≤ q j y) ↔ ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 0 ≤ p i (y - t • v) := by
  let A := {i : I // 0 ≤ p i v}
  let B := {i : I // p i v < 0}
  let q : A ⊕ (A × B) → F →ₗ[ℝ] ℝ :=
    Sum.elim (fun i => p i.val) (fun z =>
      (p z.1.val v) • p z.2.val - (p z.2.val v) • p z.1.val)
  refine ⟨_,inferInstance,q,fun y => ?_⟩
  simp only [map_sub,map_smul,smul_eq_mul,sub_nonneg]
  constructor
  · intro good
    let bound : Option B → ℝ
      | none => 0
      | some j => p j.val y / p j.val v
    obtain ⟨k,best⟩ := Finite.exists_max bound
    refine ⟨bound k,best none,fun i => ?_⟩
    rcases lt_or_ge (p i v) 0 with n|a
    · exact (div_le_iff_of_neg n).mp (best (some ⟨i,n⟩))
    have pos : 0 ≤ p i y := good (.inl ⟨i,a⟩)
    cases k with
    | none =>
      change 0 * _ ≤ _
      rwa [zero_mul]
    | some j =>
      have cmp := good (.inr (⟨i,a⟩,j))
      change 0 ≤ p i v * p j.val y - p j.val v * p i y at cmp
      change (p j.val y / p j.val v) * p i v ≤ p i y
      rw [div_mul_eq_mul_div,div_le_iff_of_neg j.property]
      linarith
  rintro ⟨t,ht,h⟩ (i | ⟨i,j⟩)
  · exact (mul_nonneg ht i.property).trans (h i.val)
  change 0 ≤ p i.val v * p j.val y - p j.val v * p i.val y
  have h₁ := mul_le_mul_of_nonneg_left (h j.val) i.property
  have h₂ := mul_le_mul_of_nonpos_left (h i.val) j.property.le
  linarith

theorem origin [FiniteDimensional ℝ F] :
    ∃ (J : Type) (_ : Finite J) (p : J → F →ₗ[ℝ] ℝ), ∀ y : F, (∀ i, 0 ≤ p i y) ↔ y = 0 := by
  let b := Module.finBasis ℝ F
  let p : Bool × Fin (Module.finrank ℝ F) → F →ₗ[ℝ] ℝ :=
    fun z => if z.1 then b.coord z.2 else - b.coord z.2
  refine ⟨_,inferInstance,p,fun y => ⟨fun h => ?_,?_⟩⟩
  · apply b.ext_elem
    intro i
    have u : 0 ≤ b.coord i y := h (true,i)
    have v : 0 ≤ -(b.coord i y) := h (false,i)
    rw [map_zero]
    exact le_antisymm (neg_nonneg.mp v) u
  rintro rfl i
  rw [map_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneous form of the hull. -/
def Fits (s : Set E) (y : E × ℝ) :=
  y = 0 ∨ ∃ (x : E) (r : ℝ), x ∈ convexHull ℝ s ∧ 0 < r ∧ y = r • (x,(1:ℝ))

theorem fits_insert {s : Set E} {z : E × ℝ} (hz : Fits s z) (v : E)
    {t : ℝ} (ht : 0 ≤ t) : Fits (insert v s) (z + t • (v,1)) := by
  have m : v ∈ convexHull ℝ (insert v s) := subset_convexHull ℝ _ (mem_insert _ _)
  rcases hz with rfl|⟨x,r,hx,hr,rfl⟩
  · rw [zero_add]
    rcases ht.eq_or_lt with e|p
    · exact .inl (by rw [← e,zero_smul])
    exact .inr ⟨v,t,m,p,rfl⟩
  have h : 0 < r + t := add_pos_of_pos_of_nonneg hr ht
  have a : x ∈ convexHull ℝ (insert v s) := convexHull_mono (subset_insert _ _) hx
  have eq : r / (r+t) + t / (r+t) = 1 := by rw [← add_div,div_self h.ne']
  have mem := (convex_convexHull ℝ (insert v s)) a m (div_nonneg hr.le h.le)
    (div_nonneg ht h.le) eq
  refine .inr ⟨_,r+t,mem,h,Prod.ext ?_ ?_⟩
  · change r • x + t • v = (r+t) • ((r/(r+t)) • x + (t/(r+t)) • v)
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
  · change r*1+t*1 = (r+t)*1
    simp

variable [FiniteDimensional ℝ E]

theorem homogeneous (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Finite J) (p : J → (E × ℝ) →ₗ[ℝ] ℝ),
      (∀ x ∈ s, ∀ i, 0 ≤ p i (x,1)) ∧ (∀ y, (∀ i, 0 ≤ p i y) → Fits s y) := by
  induction s,fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨J,fin,p,h⟩ := origin (F := E × ℝ)
    exact ⟨J,fin,p,by simp,fun y a => .inl ((h y).mp a)⟩
  | @insert v s _ _ ih =>
    obtain ⟨I,fin,p,base,suff⟩ := ih
    obtain ⟨J,fin',q,hq⟩ := add_ray p (v,(1:ℝ))
    refine ⟨J,fin',q,?_,fun y e => ?_⟩
    · rintro x (rfl|m)
      · exact (hq _).mpr ⟨1,zero_le_one,by simp⟩
      exact (hq _).mpr ⟨0,le_rfl,by simpa using base x m⟩
    obtain ⟨t,ht,good⟩ := (hq _).mp e
    simpa only [sub_add_cancel] using fits_insert (suff _ good) v ht

theorem criterion (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Finite J) (p : J → (E × ℝ) →ₗ[ℝ] ℝ),
      ∀ x, x ∈ convexHull ℝ s ↔ ∀ i, 0 ≤ p i (x,1) := by
  obtain ⟨J,fin',p,accept,inside⟩ := homogeneous s fin
  refine ⟨J,fin',p,fun x => ⟨fun hx i => ?_,fun h => ?_⟩⟩
  · have conv : Convex ℝ {y : E | 0 ≤ p i (y,1)} := by
      intro y hy z hz a b ha hb ab
      change 0 ≤ p i (a • y + b • z,1)
      have eq : (a • y + b • z,(1:ℝ)) = a • (y,(1:ℝ)) + b • (z,(1:ℝ)) :=
        Prod.ext rfl (by simp [ab])
      rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
    exact convexHull_min (fun y h => accept y h i) conv hx
  rcases inside _ h with bad|⟨v,t,hv,_,eq⟩
  · exact False.elim (one_ne_zero (congrArg Prod.snd bad))
  have e : 1 = t := by simpa using congrArg Prod.snd eq
  have xv : x = v := by simpa [← e] using congrArg Prod.fst eq
  exact xv.symm ▸ hv

end HullTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Closed affine halfspaces describing the hull exactly, in the
original ambient space. No auxiliary coordinates remain. -/
theorem hull_halfspaces (s : Set E) (fin : s.Finite) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest E),
      ∀ x, x ∈ convexHull ℝ s ↔ ∀ i, 0 ≤ (p i).eval x := by
  obtain ⟨J,_,w,cut⟩ := HullTest.criterion s fin
  let p (i : J) : AffineTest E :=
    ⟨(w i).comp (LinearMap.inl ℝ E ℝ),- w i (0,1)⟩
  have eq (i) (x : E) : (p i).eval x = w i (x,1) := by
    change w i (x,0) - -w i (0,1) = w i (x,1)
    rw [sub_neg_eq_add,← map_add]
    simp
  refine ⟨J,Fintype.ofFinite J,p,fun x => ?_⟩
  simp only [eq,cut]

end
end WeakSakuma
end
end

/-! ## CommonCells -/
section

/-!
# Common sign cells for two finite unions of convex hulls

Concatenate the halfspace descriptions of all pieces. Keeping the weak
signs of a point then keeps every piece containing it. The same holds
after appending an arbitrary finite list of further affine tests.
-/
@[expose] public section
namespace WeakSakuma
open Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One family of tests suffices for an entire finite union. -/
theorem union_tests {M : Set E} {k : ℕ} (m : FiniteHulls M k) :
    ∃ (J : Type) (_ : Fintype J) (p : J → AffineTest E),
      ∀ x ∈ M, ∀ y : E, (∀ i, 0 ≤ (p i).eval x → 0 ≤ (p i).eval y) → y ∈ M := by
  classical
  obtain ⟨S,fin,small,rfl⟩ := m
  letI : Fintype S := fin.fintype
  choose J inst p hp using fun s : S => hull_halfspaces s.val (small _ s.property).1
  letI : ∀ s, Fintype (J s) := inst
  refine ⟨Σ s, J s,inferInstance,fun z => p z.1 z.2,?_⟩
  intro x hx y pos
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hx
  let a : S := ⟨s,hs⟩
  exact mem_iUnion₂.mpr ⟨s,hs,(hp a y).mpr (fun j => pos ⟨a,j⟩ ((hp a x).mp h j))⟩

/-- Include any additional tests, for example those separating a collar. -/
theorem hull_cells {M : Set E} {k : ℕ} (cm : IsCompact M) (m : FiniteHulls M k)
    {K : Type} [Fintype K] (extra : K → AffineTest E) :
    ∃ (J : Type) (_ : Fintype J) (A : FiniteCells E J), A.region = M ∧ ∀ k, extra k ∈ range A.test := by
  obtain ⟨I,_,p,hp⟩ := union_tests m
  exact ⟨I ⊕ K,inferInstance,⟨Sum.elim p extra,M,cm,
    fun x hx y pos _ => hp x hx y (fun i => pos (.inl i))⟩,rfl,fun k => ⟨.inr k,rfl⟩⟩

/-- Mark a finite union of hulls on any region already described by sign tests. -/
theorem FiniteCells.mark_hulls {I : Type} [Fintype I] (A : FiniteCells E I)
    {N : Set E} {k : ℕ} (n : FiniteHulls N k) :
    ∃ (J : Type) (_ : Fintype J) (B : FiniteCells E J), B.region = A.region ∧
      (∀ x ∈ N, ∀ y, B.label x ⊆ B.label y → y ∈ N) ∧ range A.test ⊆ range B.test := by
  obtain ⟨L,_,q,hq⟩ := union_tests n
  let B : FiniteCells E (I ⊕ L) := ⟨Sum.elim A.test q,A.region,A.compact,
    fun x hx y p m => A.saturated x hx y (fun i => p (.inl i)) (fun i => m (.inl i))⟩
  refine ⟨_,inferInstance,B,rfl,fun x hx y h => hq x hx y fun i => (B.sub_iff.mp h).1 (.inr i),?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

theorem FiniteCells.parametrization {J X : Type} [Fintype J] [TopologicalSpace X]
    (A : FiniteCells E J) {d : X → E} (ed : Topology.IsEmbedding d) (reg : A.region = range d) :
    ∃ e : ↥A.K.points ≃ₜ X, ∀ x, d (e x) = A.point x.val := by
  let u := A.realize_embedding.toHomeomorph.trans (Homeomorph.setCongr (A.realize_range.trans reg))
  exact ⟨u.trans ed.toHomeomorph.symm,fun x =>
    congrArg Subtype.val (ed.toHomeomorph.apply_symm_apply (u x))⟩

end
end WeakSakuma
end
end

/-! ## ArrBox -/
section

/-!
# A finite plane arrangement for the box exterior

Add the six coordinate planes defining the closed box. Passage to a
subface preserves membership of the closed box and also preserves its
boundary. The corresponding statements for the tube use the affine
planes through the pieces of its rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Metric
noncomputable section

namespace BoxPlanes

def xFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₁,r⟩
def yFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₂,r⟩
def zFace (r : ℝ) : AffineTest R3 := ⟨Ambient.p₃,r⟩

def faces (r : ℝ) : Set (AffineTest R3) :=
  {xFace r,xFace (-r),yFace r,yFace (-r),zFace r,zFace (-r)}

theorem finite (r : ℝ) : (faces r).Finite := by simp [faces]

theorem transfer {x y : R3} {r : ℝ}
    (pos : ∀ p ∈ faces r, 0 ≤ p.eval x → 0 ≤ p.eval y)
    (neg : ∀ p ∈ faces r, p.eval x ≤ 0 → p.eval y ≤ 0) :
    x ∈ closedBall (0:R3) r → y ∈ closedBall (0:R3) r := by
  have bounds {a b : ℝ} (lo : 0 ≤ a-(-r) → 0 ≤ b-(-r))
      (hi : a-r ≤ 0 → b-r ≤ 0) : |a| ≤ r → |b| ≤ r := by
    simp only [abs_le,sub_nonneg,sub_nonpos] at *
    exact fun h => ⟨lo h.1,hi h.2⟩
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  intro h
  exact ⟨bounds (pos (xFace (-r)) (by simp [faces])) (neg (xFace r) (by simp [faces])) h.1,
    bounds (pos (yFace (-r)) (by simp [faces])) (neg (yFace r) (by simp [faces])) h.2.1,
    bounds (pos (zFace (-r)) (by simp [faces])) (neg (zFace r) (by simp [faces])) h.2.2⟩

end BoxPlanes
open BoxPlanes

variable {F : Domain → R3}

/-- Include the halfspaces of each marked hull alongside the planes
of the wall and the box. The hulls then remain closed under taking faces. -/
theorem exterior_arrangement_from_boundary (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (wall : ∃ S : Set PlaneTest, S.Finite ∧
      ∀ x ∈ F '' Tube, x ∉ F '' OpenTube → ∃ p ∈ S, p.eval x = 0) (R : ℝ)
    {M : Set R3} {k : ℕ} (poly : FiniteHulls M k) :
    ∃ (J : Type) (_ : Fintype J) (A : FiniteCells R3 J), A.region = exterior F R ∧
      ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M := by
  obtain ⟨S,hs,cover⟩ := wall
  let := hs.fintype
  let := (finite R).fintype
  let A : FiniteCells R3 (↥S ⊕ ↥(faces R)) := {
    test := Sum.elim (fun s => s.val.toAffineTest) Subtype.val
    region := exterior F R
    compact := (isCompact_closedBall _ _).diff (unit_open F cf hi ho)
    saturated := by
      intro x hx y pos neg
      have box := transfer (x := x) (y := y) (r := R)
        (fun q m => pos (.inr ⟨q,m⟩)) (fun q m => neg (.inr ⟨q,m⟩))
      exact exterior_cells cf hi ho hs cover hx (box hx.1)
        (fun q m => pos (.inl ⟨q,m⟩)) (fun q m => neg (.inl ⟨q,m⟩)) }
  obtain ⟨J,fj,B,reg,mark,_⟩ := A.mark_hulls poly
  exact ⟨J,fj,B,reg,mark⟩

end
end WeakSakuma
end
end

/-! ## Polygonal -/
section

/-! Finite unions of closed line segments in three-space. -/

@[expose] public section
namespace WeakSakuma
open Set

def Polygonal (S : Set R3) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a b : ι → R3), S = ⋃ i, segment ℝ (a i) (b i)

theorem Polygonal.segment (a b : R3) : Polygonal (_root_.segment ℝ a b) :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => b, (iUnion_const _).symm⟩

theorem Polygonal.union {S T : Set R3} (h : Polygonal S) (g : Polygonal T) :
    Polygonal (S ∪ T) := by
  obtain ⟨ι,_,a,b,rfl⟩ := h
  obtain ⟨κ,_,u,v,rfl⟩ := g
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim a u,Sum.elim b v,?_⟩
  rw [iUnion_sum]
  rfl

theorem Polygonal.empty : Polygonal ∅ :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp⟩

end WeakSakuma
end
end

/-! ## Intrexagon.PolyBranch -/
section

/-! # Active affine formulas
At any point only the formulas correct there can occur sufficiently near
that point. Inside any open patch a single formula holds on an open patch. -/
@[expose] public section
namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {U D : Set X} {f : X → Y} {x : X} {A : Set (X →ᵃ[ℝ] Y)}

theorem active [FiniteDimensional ℝ X] (c : ContinuousOn f U) (i : x ∈ U) (fin : A.Finite) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ A, y ∈ U → f y = a y → f x = a x := by
  apply fin.eventually_all.mpr
  intro a _
  by_cases n : f x = a x
  · exact Eventually.of_forall fun _ _ _ => n
  have t : ∀ᶠ y in 𝓝[U] x, f y ≠ a y :=
    ((c x i).sub a.continuous_of_finiteDimensional.continuousWithinAt).eventually_ne
      (sub_ne_zero.mpr n) |>.mono fun _ h => sub_ne_zero.mp h
  exact (eventually_nhdsWithin_iff.mp t).mono fun _ h m e => (h m e).elim

theorem branch_of_finite [FiniteDimensional ℝ X] (c : ContinuousOn f D)
    (o : IsOpen D) (m : D.Nonempty) (fin : A.Finite)
    (w : ∀ y ∈ D, ∃ a ∈ A, f y = a y) :
    ∃ a ∈ A, ∃ B ⊆ D, IsOpen B ∧ B.Nonempty ∧ EqOn f a B := by
  -- Choose a point where the set of applicable formulas is minimal.
  -- Nearby there can be no new formula, hence none can disappear.
  let S (x : X) := {a ∈ A | f x = a x}
  have h : (S '' D).Finite := fin.powerset.subset (image_subset_iff.mpr fun _ _ => sep_subset ..)
  obtain ⟨x,hx,least⟩ := h.exists_minimalFor' S D m
  obtain ⟨a,ha,e⟩ := w x hx
  obtain ⟨B,p,q,r⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds hx) (active c hx fin))
  refine ⟨a,ha,B,p.trans inter_subset_left,q,⟨x,r⟩,?_⟩
  intro y hy
  obtain ⟨u,v⟩ := p hy
  have j : S y ⊆ S x := fun b hb => ⟨hb.1,v b hb.1 u hb.2⟩
  exact (show a ∈ S y from least u j (show a ∈ S x from ⟨ha,e⟩)).2

theorem Form.branch [FiniteDimensional ℝ X] (p : Form U f) (c : ContinuousOn f U)
    (o : IsOpen D) (m : D.Nonempty) (s : D ⊆ U) :
    ∃ a : X →ᵃ[ℝ] Y, ∃ B ⊆ D, IsOpen B ∧ B.Nonempty ∧ EqOn f a B := by
  obtain ⟨A,t,w⟩ := p
  obtain ⟨a,_,h⟩ := branch_of_finite (c.mono s) o m t fun x l => w x (s l)
  exact ⟨a,h⟩

theorem affine_inj {a : X →ᵃ[ℝ] Y} (i : InjOn a D) (m : D ∈ 𝓝 x) : Injective a := by
  intro u v e
  have t (y : X) : ∀ᶠ s : ℝ in 𝓝 0, AffineMap.lineMap x y s ∈ D :=
    (AffineMap.lineMap_continuous.tendsto' 0 x (AffineMap.lineMap_apply_zero x y)).eventually m
  obtain ⟨s,h,k,l⟩ := ((t u).and (t v)).exists_gt
  have eq := i k l (by rw [a.apply_lineMap,a.apply_lineMap,e])
  exact AffineMap.homothety_injective x h.ne' eq

end
end Tame.Poly
end
end

/-! ## PolyImage -/
section

/-!
# A continuous affine selection on an interval has polygonal image

Two distinct affine maps from the line agree at most once. Cut at
these finitely many possible changes. On an open interval between cuts,
the closed equality sets are disjoint, so one covers it. Continuity
supplies both endpoints.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tame.Poly
noncomputable section

theorem Polygonal.iUnion {ι : Type} [Finite ι] (S : ι → Set R3)
    (h : ∀ i, Polygonal (S i)) : Polygonal (⋃ i, S i) := by
  have aux (s : Set ι) (fin : s.Finite) : Polygonal (⋃ i ∈ s, S i) := by
    induction s,fin using Set.Finite.induction_on with
    | empty => simpa using Polygonal.empty
    | @insert i s _ _ ih =>
      rw [biUnion_insert]
      exact (h i).union ih
  simpa using aux univ finite_univ

theorem affine_line_ext {f g : ℝ →ᵃ[ℝ] R3} {x y : ℝ} (hx : f x = g x) (hy : f y = g y)
    (n : x ≠ y) : f = g := by
  ext z : 1
  have e : AffineMap.lineMap x y ((z-x)/(y-x)) = z := by
    rw [AffineMap.lineMap_apply_module',smul_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr n.symm),
      sub_add_cancel]
  rw [← e,f.apply_lineMap,g.apply_lineMap,hx,hy]

theorem polygonal_interval {f : ℝ → R3} (p : Form (Icc 0 1) f) (c : Continuous f) :
    Polygonal (f '' Icc 0 1) := by
  obtain ⟨A,fin,w⟩ := p
  let C := ⋃ a ∈ A, ⋃ b ∈ A, {t | a t = b t ∧ a ≠ b}
  have fc : C.Finite := by
    refine fin.biUnion fun a _ => fin.biUnion fun b _ => Set.Subsingleton.finite ?_
    exact fun x hx y hy => by_contra fun n => hx.2 (affine_line_ext hx.1 hy.1 n)
  suffices cut : ∀ B : Set ℝ, B.Finite → ∀ s u : ℝ, s < u → Icc s u ⊆ Icc (0:ℝ) 1 →
      (∀ t ∈ Ioo s u, t ∈ C → t ∈ B) → Polygonal (f '' Icc s u) from
    cut C fc 0 1 zero_lt_one Subset.rfl fun _ _ h => h
  intro B h
  induction B,h using Set.Finite.induction_on with
  | @insert x B _ _ ih =>
    intro s u su sub h
    by_cases m : x ∈ Ioo s u
    · rw [← Icc_union_Icc_eq_Icc m.1.le m.2.le,image_union]
      exact (ih s x m.1 ((Icc_subset_Icc_right m.2.le).trans sub) fun t ht e =>
        (h t ⟨ht.1,ht.2.trans m.2⟩ e).resolve_left ht.2.ne).union
        (ih x u m.2 ((Icc_subset_Icc_left m.1.le).trans sub) fun t ht e =>
          (h t ⟨m.1.trans ht.1,ht.2⟩ e).resolve_left ht.1.ne')
    exact ih s u su sub fun t ht e => (h t ht e).resolve_left (ne_of_mem_of_not_mem ht m)
  | empty =>
    intro s u su sub h
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr su
    obtain ⟨a,ma,e⟩ := w x (sub (Ioo_subset_Icc_self hx))
    let E (b : ℝ →ᵃ[ℝ] R3) := {t | f t = b t}
    have cl (b) : IsClosed (E b) := isClosed_eq c b.continuous_of_finiteDimensional
    let V := ⋃ b ∈ A \ {a}, E b
    have all : Ioo s u ⊆ E a := by
      have cover : Ioo s u ⊆ E a ∪ V := by
        intro t ht
        obtain ⟨b,k,r⟩ := w t (sub (Ioo_subset_Icc_self ht))
        by_cases d : b = a
        · exact Or.inl (d ▸ r)
        exact Or.inr (mem_biUnion ⟨k,d⟩ r)
      intro y hy
      by_contra no
      obtain ⟨t,ht,l,r⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo (E a) V
        (cl a) ((fin.sdiff).isClosed_biUnion fun b _ => cl b) cover
        ⟨x,hx,e⟩ ⟨y,hy,(cover hy).resolve_left no⟩
      obtain ⟨b,mb,hb⟩ := mem_iUnion₂.mp r
      exact h t ht (mem_biUnion mb.1 (mem_biUnion ma ⟨hb.symm.trans l,mb.2⟩))
    have eq := closure_minimal all (cl a)
    rw [closure_Ioo su.ne] at eq
    rw [image_congr (show EqOn f a (Icc s u) from fun _ t => eq t),
      ← segment_eq_Icc su.le,image_segment]
    exact Polygonal.segment _ _

end
end WeakSakuma
end
end

/-! ## MarkedExterior -/
section

/-! Unwrapping one circuit of a polygonal rim. -/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tame.Poly
noncomputable section

theorem rim_polygon {d : Plane → R3} (p : Form (range rim) d) (c : Continuous (d ∘ rim)) :
    Polygonal (range (d ∘ rim)) := by
  have e : (d ∘ rim ∘ modOne) '' Icc (0:ℝ) 1 = range (d ∘ rim) := by
    refine subset_antisymm ((image_subset_range _ _).trans (range_comp_subset_range modOne (d ∘ rim))) ?_
    rintro _ ⟨s,rfl⟩
    obtain ⟨t,h,rfl⟩ := AddCircle.eq_coe_Ico s
    exact ⟨t,⟨h.1,h.2.le⟩,rfl⟩
  rw [← e]
  exact polygonal_interval (p.comp rim_unit fun _ _ => mem_range_self _) (c.comp modOne_cont)

end
end WeakSakuma
end
end

/-! ## MarkedComplex -/
section

/-! # Cover a polygonal mark by two-point convex hulls. -/
@[expose] public section
namespace WeakSakuma
open Set Function
noncomputable section

theorem Polygonal.hulls {M : Set R3} (poly : Polygonal M) : FiniteHulls M 2 := by
  obtain ⟨ι,inst,a,b,rfl⟩ := poly
  refine ⟨range (fun i => ({a i,b i} : Set R3)),finite_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨by simp,by simpa using ncard_insert_le (a i) {b i}⟩
  simp only [biUnion_range,convexHull_pair]

end
end WeakSakuma
end
end

/-! ## MarkedTower -/
section

/-!
# An exterior triangulation containing the prescribed slope

The order complex of sign faces realizes the entire exterior. The
slope is a full subcomplex of dimension at most one. No triangulation,
choice of edge links or boundary atlas is required as input.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R}

structure Presentation.Adapted (P : Presentation F R) (m : ℤ) : Prop where
  affine : ∃ v : P.V → R3, ∀ x, P.e x = ∑ i, x.val i • v i
  links : Frontier.EdgeLinks P.K P.openPartᶜ
  graph : ∃ W : Set P.V, ∀ x, P.e x ∈ range (slope F m) ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  small : ∀ x, P.e x ∈ range (slope F m) → ({i | x.val i ≠ 0} : Set P.V).ncard ≤ 2

theorem Presentation.Adapted.faces (ad : P.Adapted m) (x y : ↥P.K.points)
    (p : P.e x ∈ range (slope F m)) (sub : ∀ v, x.val v = 0 → y.val v = 0) :
    P.e y ∈ range (slope F m) := by
  obtain ⟨_,g⟩ := ad.graph
  exact (g y).mpr (fun v hv => (g x).mp p v (mt (sub v) hv))

namespace Presentation.Rise
variable (H : P.Rise f)

theorem atlas (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (big : F '' Tube ⊆ Metric.ball (0:R3) R)
    (ad : P.Adapted m) : HasBoundaryCharts H.interiorSetᶜ :=
  H.L.boundary_charts H.last.full H.last.tracks H.r
    (StarGraph.large_coordinate H.L.pos (by norm_num) P.dim)
    (P.boundary_charts cf hi ho big) ad.links.charts

end Presentation.Rise

end
end WeakSakuma
end
end

/-! ## MarkConnected -/
section

/-!
# The distinguished lift of the slope

Lift the projection of a connected set along the embedded slope.
It agrees with the inclusion at one point, hence everywhere by local
injectivity of the tower projection.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Function Filter Radial
noncomputable section

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem connected_mark (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    {S : Set H.B.X} (conn : IsPreconnected S) (meets : (S ∩ range H.curve).Nonempty)
    (maps : MapsTo (P.e ∘ H.r.q) S (range (slope F m))) : S ⊆ range H.curve := by
  let q := P.e ∘ H.r.q
  have rim (t) : q (H.curve t) = slope F m t := (H.down_disk _).trans (h.boundary t)
  choose g hg using fun x : S => maps x.property
  have eq : slope F m ∘ g = q ∘ Subtype.val := funext hg
  have cg : Continuous g := em.isEmbedding.continuous_iff.mpr
    (eq.symm ▸ (P.emb.continuous.comp H.r.cont).comp continuous_subtype_val)
  obtain ⟨_,hx,t,rfl⟩ := meets
  let x : S := ⟨H.curve t,hx⟩
  have atx : g x = t := em.injective ((hg x).trans (rim t))
  let _ := isPreconnected_iff_preconnectedSpace.mp conn
  have inj := (H.L.locally_injective H.last.full H.last.tracks H.r).comp_left P.emb.injective
  have same : H.curve ∘ g = Subtype.val :=
    (T2Space.isSeparatedMap q).eq_of_comp_eq inj ((H.embedded h em).continuous.comp cg)
      continuous_subtype_val (funext fun y => (rim (g y)).trans (hg y)) x (congrArg H.curve atx)
  exact fun y hy => ⟨g ⟨y,hy⟩,congrFun same ⟨y,hy⟩⟩

end
end WeakSakuma.Presentation.Rise
end
end

/-! ## LiftedMark -/
section

/-!
# The marked terminal curve is polygonal

On a lifted patch take the support of a marked point, then truncate
that face by the patch inequality. Every point of this cell projects
into the marked subcomplex. The cell is connected and meets the chosen
lift, so it lies wholly in that lift.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower Radial StarGraph
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_hulls {ι : Type} {s : ι → Set E} {C : Set ι} {k : ℕ} {M : Set E}
    (f : C.Finite) (b : ∀ i ∈ C, (s i).Finite ∧ (s i).ncard ≤ k)
    (e : M = ⋃ i ∈ C, convexHull ℝ (s i)) : FiniteHulls M k := by
  refine ⟨s '' C,f.image s,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact b i hi
  rw [e,biUnion_image]

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

abbrev Space := (P.V → ℝ) × (Fin H.n → ℝ)
abbrev embed : H.B.X → H.Space := H.L.coordinates H.r

theorem embed_closed : IsClosedEmbedding H.embed :=
  H.L.coordinates_embedding H.last.full H.last.tracks H.r (by norm_num) P.dim

/-- Use the same truncated face at a point of the tower and at a point
on the lifted slope. For the slope the face stays in the chosen lift by
connectedness, since its projection uses only vertices of the old face. -/
theorem cell_hulls {Z : Set H.B.X} {k : ℕ}
    (dim : ∀ z ∈ Z, ({v | (H.r.q z).val v ≠ 0} : Set P.V).ncard ≤ k)
    (whole : ∀ z ∈ Z, ∀ S, IsPreconnected S → z ∈ S →
      (∀ y ∈ S, ∀ v, (H.r.q z).val v = 0 → (H.r.q y).val v = 0) → S ⊆ Z) :
    FiniteHulls (H.embed '' Z) k := by
  classical
  have small : (1/8:ℝ) < 1/4 := by norm_num
  let F := H.L.linearCopy H.B
  let verts (p : Fin H.n × Set P.V) := (F p.1 ∘ corner (H.L.v p.1) (1/8)) '' p.2
  let C := {p : Fin H.n × Set P.V | p.2.ncard ≤ k ∧ convexHull ℝ (verts p) ⊆ H.embed '' Z}
  refine finite_hulls (C := C) (s := verts) (toFinite C)
    (fun p hp => ⟨(toFinite _).image _,(ncard_image_le (toFinite _)).trans hp.1⟩) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,hj⟩ := H.L.piece_cover H.last.full z
    let x := H.r.q z
    let s := {v | x.val v ≠ 0}
    let U := truncated (H.L.v j) (1/8) s
    have eq : convexHull ℝ (verts (j,s)) = F j '' U := by
      rw [show U = _ from truncated_hull _ _ _ H.L.pos.le (by norm_num)
        (show H.L.v j ∈ s from (H.L.piece_sub H.r j hj).1.ne'),
        LinearMap.image_convexHull,image_image]
      rfl
    have mem : H.embed z ∈ F j '' U :=
      ⟨x.val,⟨P.K.nonneg _ x.property,P.K.total _ x.property,fun _ h => not_not.mp h,
        H.L.projected H.r hj⟩,(H.L.linear_on_piece H.last.tracks H.r small P.dim hj).symm⟩
    refine mem_iUnion₂.mpr ⟨(j,s),⟨dim z hz,?_⟩,eq.symm ▸ mem⟩
    rw [eq]
    have sub : F j '' U ⊆ range H.embed := by
      rintro _ ⟨u,⟨un,ut,us,uv⟩,rfl⟩
      have hu := P.K.face _ x.property u un ut (fun v hv => us v (fun h => h hv))
      have patch : (⟨u,hu⟩ : P.K.points) ∈ H.L.patch j := uv
      rw [← H.L.piece_target H.r j] at patch
      obtain ⟨q,hq,e⟩ := patch
      exact ⟨q,(H.L.linear_on_piece H.last.tracks H.r small P.dim hq).trans
        (congrArg (F j) (congrArg Subtype.val e))⟩
    let S := H.embed ⁻¹' (F j '' U)
    have im : H.embed '' S = F j '' U := image_preimage_eq_of_subset sub
    have conn : IsPreconnected S := H.embed_closed.isEmbedding.isInducing.isPreconnected_image.mp
      (by rw [im]; exact ((convex_truncated _ _ _).linear_image (F j)).isPreconnected)
    rw [← im]
    apply image_mono (whole z hz S conn mem ?_)
    rintro y ⟨u,hu,e⟩ v hv
    have e' : u = (H.r.q y).val := congrArg Prod.fst e
    rw [← e']
    exact hu.2.2.1 v (fun n => n hv)
  intro y hy
  obtain ⟨p,hp,e⟩ := mem_iUnion₂.mp hy
  exact hp.2 e

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## TerminalBoundary -/
section

/-!
# Boundary of the terminal space in the lifted coordinates

The first coordinates detect the original boundary. The second
coordinates detect the new boundary where every lifted patch through
the point has its label exactly at the truncation threshold.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Radial
noncomputable section

namespace StarGraph
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n : ℕ} (L : StarGraph K f a n) {B : Stage ↥L.block}

theorem coordinate_strict (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) (i : Fin n) :
    a < (L.coordinates r x).2 i ↔ x ∈ L.piece B i ∧ a < (r.q x).val (L.v i) := by
  classical
  by_cases h : x ∈ L.enlarged r i
  · simp only [coordinates,if_pos h]
    obtain ⟨j,hj⟩ := L.piece_cover full x
    exact ⟨fun lt => ⟨L.mem_piece_of_meet tr r (h.2 j hj) hj lt.le,lt⟩,And.right⟩
  have hx : x ∉ L.piece B i := fun hi => h (L.piece_sub r i hi)
  simp [coordinates,h,hx,L.pos.not_gt]

end StarGraph

namespace Presentation.Rise
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    (H : P.Rise f)

theorem terminal_boundary (x : H.B.X) :
    x ∈ H.interiorSetᶜ ↔ H.r.q x ∈ P.openPartᶜ ∨ ∀ i, (H.L.coordinates H.r x).2 i ≤ 1/8 := by
  have reg := H.L.regular_iff H.last.full H.last.tracks H.r
    (StarGraph.large_coordinate H.L.pos (by norm_num) P.dim) x
  have strict := H.L.coordinate_strict H.last.full H.last.tracks H.r x
  have interior_iff : x ∈ H.interiorSet ↔ H.r.q x ∈ P.openPart ∧
      ∃ i, 1/8 < (H.L.coordinates H.r x).2 i :=
    and_congr Iff.rfl (reg.trans (exists_congr (fun i => (strict i).symm)))
  rw [mem_compl_iff,interior_iff,not_and_or]
  simp only [mem_compl_iff,not_exists,not_lt]
  rfl

theorem terminal_boundary_mono
    (face : ∀ x y : ↥P.K.points, x ∈ P.openPartᶜ →
      (∀ i, x.val i = 0 → y.val i = 0) → y ∈ P.openPartᶜ)
    (x y : H.B.X) (bd : x ∈ H.interiorSetᶜ)
    (base : ∀ i, (H.L.coordinates H.r x).1 i = 0 → (H.L.coordinates H.r y).1 i = 0)
    (tie : ∀ i, (H.L.coordinates H.r x).2 i ≤ 1/8 → (H.L.coordinates H.r y).2 i ≤ 1/8) :
    y ∈ H.interiorSetᶜ := by
  apply (H.terminal_boundary y).mpr
  rcases (H.terminal_boundary x).mp bd with old|new
  · exact Or.inl (face _ _ old base)
  exact Or.inr (fun i => tie i (new i))

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## TerminalCells -/
section

/-!
# Compatible coordinates for the last level, boundary and lifted curve

The second block of coordinates distinguishes sheets of the projection.
On the new boundary no entry of this block exceeds the truncation value.
Adding those tests and the zero coordinates of the first block therefore
ensures the boundary is a union of closed sign faces.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Radial
noncomputable section

namespace Presentation.Rise
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem region_hulls : FiniteHulls (range H.embed) 4 := by
  rw [← image_univ]
  exact H.cell_hulls (fun z _ => P.dim _ (H.r.q z).property) (fun _ _ _ _ _ _ => subset_univ _)

theorem curve_hulls (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    (ad : P.Adapted m) : FiniteHulls (H.embed '' range H.curve) 2 := by
  have marked (z) (hz : z ∈ range H.curve) : P.e (H.r.q z) ∈ range (slope F m) := by
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t,((H.down_disk (diskBoundary t)).trans (h.boundary t)).symm⟩
  exact H.cell_hulls (fun z hz => ad.small _ (marked z hz)) fun z hz _ conn mem sub =>
    H.connected_mark h em conn ⟨z,mem,hz⟩ (fun _ hy => ad.faces _ _ (marked z hz) (sub _ hy))

def supplementary : P.V ⊕ Fin H.n → AffineTest H.Space
  | .inl i => ⟨(LinearMap.proj i).comp (LinearMap.fst ℝ _ _),0⟩
  | .inr j => ⟨(LinearMap.proj j).comp (LinearMap.snd ℝ _ _),1/8⟩

theorem boundary_closed_faces (ad : P.Adapted m) {J : Type} [Fintype J]
    (A : FiniteCells H.Space J) (reg : A.region = range H.embed)
    (extra : ∀ k, H.supplementary k ∈ range A.test) :
    ∀ x ∈ H.embed '' H.interiorSetᶜ, ∀ y, A.label x ⊆ A.label y →
      y ∈ H.embed '' H.interiorSetᶜ := by
  rintro _ ⟨x,hx,rfl⟩ y sub
  obtain ⟨pos,neg⟩ := A.sub_iff.mp sub
  have hy := A.saturated _ (show H.embed x ∈ A.region by rw [reg]; exact mem_range_self x) y pos neg
  rw [reg] at hy
  obtain ⟨z,rfl⟩ := hy
  have le (k) : (H.supplementary k).eval (H.embed x) ≤ 0 →
      (H.supplementary k).eval (H.embed z) ≤ 0 := by
    obtain ⟨j,e⟩ := extra k
    rw [← e]
    exact neg j
  refine ⟨z,H.terminal_boundary_mono ad.links.closedFace x z hx ?_ ?_,rfl⟩
  · intro i eq
    have zero : (H.embed x).1 i - 0 ≤ 0 := (sub_nonpos.mpr eq.le)
    exact (sub_nonpos.mp (le (.inl i) zero)).antisymm (P.K.nonneg _ (H.r.q z).property i)
  · intro j t
    exact sub_nonpos.mp (le (.inr j) (sub_nonpos.mpr t))

/-- A simultaneous triangulation in the coordinates of the finite tower.
The two marked subsets are full subcomplexes. Every vertex occurs. -/
structure Triangulation where
  V : Type
  [finite : Fintype V]
  K : Tower.Complex V
  e : ↥K.points ≃ₜ H.B.X
  vertices : ∀ i, ∃ x : ↥K.points, 0 < x.val i
  project_cells : ∃ v : V → R3, ∀ x, P.e (H.r.q (e x)) = ∑ i, x.val i • v i
  dim : ∀ x : ↥K.points, ({i | x.val i ≠ 0} : Set V).ncard ≤ 4
  boundary : ∃ W : Set V, ∀ x, e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  marked : ∃ W : Set V, ∀ x, e x ∈ range H.curve ↔ ∀ i, x.val i ≠ 0 → i ∈ W
  mdim : ∀ x, e x ∈ range H.curve → ({i | x.val i ≠ 0} : Set V).ncard ≤ 2

attribute [instance] Triangulation.finite

end Presentation.Rise
end
end WeakSakuma
end
end

/-! ## CycleRealize -/
section

/-!
# Polygonal realizations of the oriented walks

Keep one direction of each walk. Its list of edges gives both the
embedded circle and its finite segment description. The selected edges
are closed under continuation and contain no reversed pair.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Segments (B : Set E) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a b : J → E), B = ⋃ j, segment ℝ (a j) (b j)

open scoped Classical

theorem Segments.hulls
    {B : Set E} (h : Segments B) : FiniteHulls B 2 := by
  obtain ⟨J,inst,a,b,rfl⟩ := h
  refine finite_hulls (s := fun j => {a j,b j}) (toFinite univ) ?_ (by simp [convexHull_pair])
  intro j _
  refine ⟨by simp,?_⟩
  by_cases h : a j = b j
  · simp [h]
  exact (ncard_pair h).le

theorem SegmentCycle.realize [Finite D] (r s : D → D)
    (ri : Involutive r) (si : Involutive s) (rn : ∀ x, r x ≠ x) (sn : ∀ x, s x ≠ x)
    (a b : D → E) (next : ∀ x, a (s (r x)) = b x)
    (only : ∀ x y, a x = a y → x = y ∨ x = s y) (ne : ∀ x, a x ≠ b x)
    (meet : ∀ i j, i ≠ j → i ≠ r j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i) :
    ∃ (P : Set D) (L : Type) (_ : Fintype L) (γ : L → T → E),
      (∀ x, x ∈ P ∨ r x ∈ P) ∧ (∀ x ∈ P, r x ∉ P) ∧
      (∀ x ∈ P, s x ∉ P) ∧ MapsTo (s ∘ r) P P ∧
      (∀ i, IsEmbedding (γ i)) ∧ (∀ i, Segments (range (γ i))) ∧
      (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ d ∈ P, segment ℝ (a d) (b d)) = ⋃ i, range (γ i) := by
  obtain ⟨L,fin,n,nz,e,inj,dis,cov,rev,step⟩ := cycle_graph r s ri si rn sn
  let : ∀ l, NeZero (n l) := nz
  let P := ⋃ i, range (e i)
  have advance (l i) : a (e l (i+1)) = b (e l i) := by rw [step,next]
  have vertex (l i m j) (h : a (e l i) = a (e m j)) : e l i = e m j := by
    refine (only _ _ h).resolve_right fun eq => rev m j l (i-1) ?_
    apply si.injective
    rw [← step,sub_add_cancel,eq]
  have one (l) : ∃ γ : T → E, IsEmbedding γ ∧
      range γ = ⋃ i, segment ℝ (a (e l i)) (b (e l i)) := by
    simp_rw [← advance]
    refine circle (fun i => a (e l i)) (fun i => by rw [advance]; exact ne _)
      (fun i j h => inj _ (vertex _ _ _ _ h)) ?_
    simp only [advance]
    exact fun i j d => meet _ _ ((inj l).ne d) (rev l i l j)
  choose γ emb im using one
  refine ⟨P,L,fin,γ,?_,?_,?_,?_,emb,fun l => ⟨_,inferInstance,a ∘ e l,b ∘ e l,im l⟩,?_,?_⟩
  · intro x
    obtain ⟨l,i,h|h⟩ := cov x
    · exact .inl (mem_iUnion.mpr ⟨l,i,h⟩)
    exact .inr (mem_iUnion.mpr ⟨l,i,h⟩)
  · intro x hx hy
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨m,j,h⟩ := mem_iUnion.mp hy
    exact rev m j l i h
  · intro x hx hy
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨m,j,h⟩ := mem_iUnion.mp hy
    apply rev m j l (i-1)
    rw [h,← sub_add_cancel i 1,step,si,sub_add_cancel]
  · intro x hx
    obtain ⟨l,i,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨l,i+1,step l i⟩
  · intro l m d
    rw [im,im]
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have diff (u v) : e l u ≠ e m v := fun eq =>
      disjoint_left.mp (dis l m d) ⟨u,eq⟩ (mem_range_self v)
    have endpoint (k r) (h : x = a (e k r) ∨ x = b (e k r)) :
        ∃ t, x = a (e k t) := by
      rw [← advance] at h
      exact h.elim (fun e => ⟨r,e⟩) (fun e => ⟨r+1,e⟩)
    obtain ⟨u,hu⟩ := endpoint _ _ (meet _ _ (diff i j) (rev _ _ _ _) _ hi hj)
    obtain ⟨v,hv⟩ := endpoint _ _ (meet _ _ (diff i j).symm (rev _ _ _ _) _ hj hi)
    exact diff u v (vertex _ _ _ _ (hu.symm.trans hv))
  simp only [im,P,biUnion_iUnion,biUnion_range]

end
end WeakSakuma
end
end

/-! ## ProjectedCircles -/
section

/-!
# Embedded projections from an orientation of the segments

Choose the positive order directly on each segment. This gives another
decomposition of the same double set with the same labels.
Swapping the preimages reverses an oriented segment. It has no fixed
vertex, and distinct disjoint faces cannot form a fixed edge. The same cyclic ordering as for ordinary polygons now chooses
one entire lift of each projected component.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower
noncomputable section

variable {V X : Type} [Fintype V] {K : Tower.Complex V} {g : StandardDisk → X}
  (e : StandardDisk ≃ₜ ↥K.points)

theorem double_off (g : StandardDisk → X) : ∀ x ∈ doubleCoords e g, x.1 ≠ x.2 := by
  rintro _ ⟨z,hz,rfl⟩ eq
  exact hz.1 (e.injective (Subtype.ext eq))

theorem projected_circles {u : Orientation V} {v : V → R3} {W : Set V}
    (F : Decomposition K v W (doubleCoords e g)) (inj : u.Coherent K)
    (nonzero : ∀ i, F.sign u i (F.a i) (F.b i) ≠ 0) :
    ∃ (L : Type) (_ : Fintype L) (γ : L → T → (V → ℝ) × (V → ℝ)),
      (∀ i, IsEmbedding (γ i)) ∧ (∀ i, Segments (range (γ i))) ∧
      (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ i, range (γ i)) ⊆ doubleCoords e g ∧
      (∀ x ∈ doubleCoords e g, x ∈ ⋃ i, range (γ i) ∨ x.swap ∈ ⋃ i, range (γ i)) ∧
      (∀ x ∈ ⋃ i, range (γ i), x.swap ∉ ⋃ i, range (γ i)) := by
  let J := Pieces K (doubleCoords e g)
  have orient (i : J) : ∃ x y, facePair K v i.val.1 i.val.2 = segment ℝ x y ∧
      0 < F.sign u i x y := by
    rcases lt_or_gt_of_ne (nonzero i) with h|h
    · exact ⟨F.b i,F.a i,(F.seg i).trans (segment_symm ..),by
        rw [Decomposition.sign,pairSign_neg]; exact neg_pos.mpr h⟩
    exact ⟨F.a i,F.b i,F.seg i,h⟩
  choose a b seg pos using orient
  let D : Decomposition K v W (doubleCoords e g) := ⟨F.data,a,b,seg⟩
  have ia : Injective a := by
    intro i j eq
    by_contra ne
    have lt := (D.adjacent inj i j ne (a i) (b i) (b j) (.inl ⟨rfl,rfl⟩) (.inl ⟨eq,rfl⟩)).2
    exact (mul_pos (pos i) (show 0 < F.sign u j (a i) (b j) by rw [eq]; exact pos j)).not_ge lt.le
  let r := D.other
  have ri : Involutive r := fun _ => Subtype.ext rfl
  have ra (i) : (a i).swap = b (r i) := by
    apply (D.ends_swap i (a i) (.inl rfl)).resolve_left
    intro h
    have k : (b i).swap = b (r i) := (D.ends_swap i (b i) (.inr rfl)).resolve_left
      (fun e => D.ne i (Prod.swap_injective (h.trans e.symm)))
    have lt := neg_neg_of_pos (pos i)
    have rev : F.sign u (r i) (a i).swap (b i).swap = - F.sign u i (a i) (b i) :=
      pairSign_swap u v _ _ _ _ (D.left i).2.2 (D.right i).2.2
    rw [← rev,show (a i).swap = a (r i) from h,k] at lt
    exact (pos (r i)).not_ge lt.le
  have rb (i) : (b i).swap = a (r i) := by rw [← ri i,← ra (r i),ri]; rfl
  have join (i : J) : ∃ j, (a i).swap = a j := by
    obtain ⟨k,ne,ends,_⟩ := D.neighbor i (a i) (.inl rfl)
    have e := ends.resolve_left fun h => ne (ia h.symm)
    exact ⟨r k,(congrArg Prod.swap e).trans (rb k)⟩
  choose s flip using join
  have cover : doubleCoords e g = ⋃ j, segment ℝ (a j) (b j) := D.cover
  have meet := D.meet
  have si : Involutive s := fun i => ia ((flip (s i)).symm.trans (by rw [← flip]; rfl))
  have next (i) : a (s (r i)) = b i := (flip (r i)).symm.trans (congrArg Prod.swap (rb i).symm)
  have off (i) (x) (hx : x ∈ segment ℝ (a i) (b i)) : x.1 ≠ x.2 :=
    double_off e g _ (by rw [cover]; exact mem_iUnion.mpr ⟨i,hx⟩)
  have sn (i) : s i ≠ i := by
    intro h
    exact off i _ (left_mem_segment ..) (congrArg Prod.snd ((flip i).trans (congrArg a h)))
  have rn (i) : r i ≠ i := by
    intro h
    obtain ⟨ok,s,_,_⟩ := D.data.info i
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < i.val.1.card by rw [s]; decide)
    exact Finset.disjoint_left.mp ok.2.2.2.2 hw (show w ∈ (r i).val.1 by rw [h]; exact hw)
  obtain ⟨P,L,fin,γ,pick,avoid,avoid',closed,emb,segments,dis,im⟩ := SegmentCycle.realize r s ri si rn sn
    a b next (fun _ _ h => .inl (ia h)) D.ne (fun i j n _ => meet i j n)
  have swap (i x) (h : x ∈ segment ℝ (a i) (b i)) :
      x.swap ∈ segment ℝ (a (r i)) (b (r i)) := by
    rw [← seg] at h ⊢
    exact flip_pair h
  refine ⟨L,fin,γ,emb,segments,dis,?_⟩
  rw [← im]
  refine ⟨iUnion₂_subset (fun i _ => (subset_iUnion (fun j => segment ℝ (a j) (b j)) i).trans cover.ge),?_,?_⟩
  · intro x hx
    obtain ⟨i,h⟩ := mem_iUnion.mp (cover.subset hx)
    rcases pick i with p|p
    · exact .inl (mem_iUnion₂.mpr ⟨i,p,h⟩)
    exact .inr (mem_iUnion₂.mpr ⟨_,p,swap i x h⟩)
  have start {x : Coords V} (hx : x ∈ ⋃ i ∈ P, segment ℝ (a i) (b i))
      (hy : x.swap ∈ ⋃ i ∈ P, segment ℝ (a i) (b i)) :
      ∃ i ∈ P, x = a i := by
    obtain ⟨i,p,hi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,q,hj⟩ := mem_iUnion₂.mp hy
    have diff : i ≠ r j := fun h => avoid j q (h ▸ p)
    exact (meet i (r j) diff x hi (swap j _ hj)).elim
      (fun h => ⟨i,p,h⟩) (fun h => ⟨_,closed p,h.trans (next i).symm⟩)
  intro x hx hy
  obtain ⟨i,p,rfl⟩ := start hx hy
  obtain ⟨j,q,e⟩ := start hy hx
  exact avoid' i p (ia (e.symm.trans (flip i)) ▸ q)

end
end WeakSakuma.Position
end
end

/-! ## SimplexHulls -/
section

/-!
# The convex hulls of a finite barycentric complex

Each realized support contributes a single convex hull of coordinate
vertices. Face closure recovers every point in the hull, including the
ones where a barycentric coordinate is zero.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set StarGraph
noncomputable section

theorem hulls {V : Type} [Fintype V] (K : Tower.Complex V) {k : ℕ}
    (dim : ∀ x ∈ K.points, ({i | x i ≠ 0} : Set V).ncard ≤ k) :
    FiniteHulls K.points k := by
  classical
  let supports := (fun x : V → ℝ => {i | x i ≠ 0}) '' K.points
  refine finite_hulls (C := supports) (s := fun s => vertex '' s) (toFinite _) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(toFinite _).image vertex,(ncard_image_le (toFinite _)).trans (dim x hx)⟩
  have hull (x : V → ℝ) (hx : x ∈ K.points) :
      ∃ v, convexHull ℝ (vertex '' {i | x i ≠ 0}) = truncated v 0 {i | x i ≠ 0} := by
    obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((K.total _ hx).trans_ne one_ne_zero)
    have eq : corner v 0 = vertex := by funext i j; simp [vertex,corner]
    exact ⟨v,by rw [truncated_hull _ _ _ le_rfl zero_lt_one hv,eq]⟩
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨v,e⟩ := hull x hx
    refine mem_iUnion₂.mpr ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [e]
    exact ⟨K.nonneg x hx,K.total x hx,fun _ h => not_not.mp h,K.nonneg x hx v⟩
  intro y hy
  obtain ⟨_,⟨x,hx,rfl⟩,mem⟩ := mem_iUnion₂.mp hy
  obtain ⟨v,e⟩ := hull x hx
  rw [e] at mem
  exact K.face x hx y mem.1 mem.2.1 fun j h => mem.2.2.1 j fun n => n h

end
end WeakSakuma.Tower.Complex
end
end

/-! ## StarSkeleton -/
section

/-!
# The two-skeleton of a finite family of sets

The edges and triangles are indexed by unordered sets of two and three
labels with nonempty common intersection. The incidence relation between
these two lists is inclusion of the underlying sets of labels.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {X V : Type}

abbrev Overlap (U : V → Set X) (n : ℕ) :=
  {s : Finset V // s.card = n ∧ ∃ x, ∀ v ∈ s, x ∈ U v}

namespace Overlap
variable {U : V → Set X} {n m : ℕ} [DecidableEq V]

private theorem edge (E : Fin m ≃ Overlap U 2) {u v : V} (ne : u ≠ v)
    (meet : (U u ∩ U v).Nonempty) : ∃ a, (E a).val = {u,v} := by
  obtain ⟨x,hu,hv⟩ := meet
  let t : Overlap U 2 := ⟨{u,v},Finset.card_pair ne,x,by
    simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro hu hv⟩
  exact ⟨E.symm t,congrArg Subtype.val (E.apply_symm_apply t)⟩

private theorem edges (E : Fin m ≃ Overlap U 2) {u v w : V}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    ∃ a b c, (E a).val = {u,v} ∧ (E b).val = {v,w} ∧ (E c).val = {w,u} := by
  obtain ⟨x,⟨hu,hv⟩,hw⟩ := meet
  obtain ⟨a,ha⟩ := edge E uv ⟨x,hu,hv⟩
  obtain ⟨b,hb⟩ := edge E vw ⟨x,hv,hw⟩
  obtain ⟨c,hc⟩ := edge E uw.symm ⟨x,hw,hu⟩
  exact ⟨a,b,c,ha,hb,hc⟩

private theorem face (T : Fin n ≃ Overlap U 3) {u v w : V}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    ∃ t, (T t).val = {u,v,w} := by
  obtain ⟨x,⟨hu,hv⟩,hw⟩ := meet
  let s : Overlap U 3 := ⟨{u,v,w},Finset.card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩,x,by
    simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro hu (And.intro hv hw)⟩
  exact ⟨T.symm s,congrArg Subtype.val (T.apply_symm_apply s)⟩

private theorem sides (E : Fin m ≃ Overlap U 2) {u v w : V} {a b c : Fin m}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ha : (E a).val = {u,v}) (hb : (E b).val = {v,w}) (hc : (E c).val = {w,u}) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ d, d = a ∨ d = b ∨ d = c ↔ (E d).val ⊆ ({u,v,w} : Finset V) := by
  have ab : a ≠ b := by
    rintro rfl
    have h : u ∈ (E a).val := by simp [ha]
    simp [hb,uv,uw] at h
  have ac : a ≠ c := by
    rintro rfl
    have h : v ∈ (E a).val := by simp [ha]
    simp [hc,uv.symm,vw] at h
  have bc : b ≠ c := by
    rintro rfl
    have h : v ∈ (E b).val := by simp [hb]
    simp [hc,uv.symm,vw] at h
  have pair : Finset.powersetCard 2 ({v,w} : Finset V) = {{v,w}} := by
    simpa only [Finset.card_pair vw] using Finset.powersetCard_self ({v,w} : Finset V)
  have all : ({u,v,w} : Finset V).powersetCard 2 = {{u,v},{v,w},{w,u}} := by
    rw [Finset.powersetCard_succ_insert (by simp [uv,uw]) 1,pair,Finset.powersetCard_one]
    simp [Finset.pair_comm u w]
  refine ⟨ab,ac,bc,fun d => ?_⟩
  have h : (E d).val ∈ ({u,v,w} : Finset V).powersetCard 2 ↔ (E d).val ⊆ {u,v,w} :=
    Finset.mem_powersetCard.trans (and_iff_left (E d).property.1)
  rw [← h,all,← ha,← hb,← hc]
  simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.val_inj,E.injective.eq_iff]

private theorem ends {S : Skeleton} (e : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2)
    (el : ∀ a, (E a).val = {e (S.left a),e (S.right a)})
    (a : Fin S.e) (u v : Fin S.v) : S.Ends a u v ↔ (E a).val = {e u,e v} := by
  rw [el,← Finset.coe_inj,Finset.coe_insert,Finset.coe_insert,Finset.coe_singleton,
    Finset.coe_singleton,Set.pair_eq_pair_iff]
  simp only [Skeleton.Ends,e.injective.eq_iff]

end Overlap

structure Numbered {V X : Type} (U : V → Set X) where
  sk : Skeleton
  v : Fin sk.v ≃ V
  E : Fin sk.e ≃ Overlap U 2
  T : Fin sk.f ≃ Overlap U 3
  nerve : sk.Nerve (U ∘ v)
  tri : sk.Triangles
  dis : sk.Distinct
  ends : ∀ a i, i ∈ (E a).val ↔ i = v (sk.left a) ∨ i = v (sk.right a)
  sides : ∀ a t, a ∈ sk.sidesOf t ↔ (E a).val ⊆ (T t).val

/-- Enumerating the unordered overlaps gives the precise two-skeleton
of the nerve, including every incidence of an edge in a triangle. -/
theorem numbered [Fintype V] (U : V → Set X) (ne : ∀ v, (U v).Nonempty) :
    Nonempty (Numbered U) := by
  classical
  let e := (Fintype.equivFin V).symm
  let E := (Finite.equivFin (Overlap U 2)).symm
  let T := (Finite.equivFin (Overlap U 3)).symm
  have ends (a) : ∃ u v : Fin (Fintype.card V), (E a).val = {e u,e v} := by
    obtain ⟨u,v,_,eq⟩ := Finset.card_eq_two.mp (E a).property.1
    exact ⟨e.symm u,e.symm v,by simp [eq]⟩
  choose left right el using ends
  -- Choose the vertices of each triangular overlap first, then read
  -- the three edges in this same order for all the incidence laws.
  choose u v w uv uw vw labels using fun t => Finset.card_eq_three.mp (T t).property.1
  have meet (t) : (U (u t) ∩ U (v t) ∩ U (w t)).Nonempty := by
    obtain ⟨x,hx⟩ := (T t).property.2
    rw [labels t] at hx
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at hx
    exact ⟨x,⟨hx.1,hx.2.1⟩,hx.2.2⟩
  choose i j k ei ej ek using fun t => Overlap.edges E (uv t) (uw t) (vw t) (meet t)
  let S : Skeleton := ⟨_,_,_,left,right,i,j,k⟩
  have raw (t) : i t ≠ j t ∧ i t ≠ k t ∧ j t ≠ k t ∧
      ∀ a, a = i t ∨ a = j t ∨ a = k t ↔ (E a).val ⊆ (T t).val := by
    rw [labels t]
    exact Overlap.sides E (uv t) (uw t) (vw t) (ei t) (ej t) (ek t)
  have dis : S.Distinct := fun t => ⟨(raw t).1,(raw t).2.1,(raw t).2.2.1⟩
  have el (a) : (E a).val = {e (S.left a),e (S.right a)} := el a
  have end_iff := Overlap.ends (S := S) e E el
  refine ⟨⟨S,e,E,T,?_,?_,dis,fun a z => by simp [el],fun a t => ?_⟩⟩
  · constructor
    · intro a eq
      have c := (E a).property.1
      simp [el,eq] at c
    · intro a b u v ha hb
      exact E.injective (Subtype.ext (((end_iff a u v).mp ha).trans ((end_iff b u v).mp hb).symm))
    · intro u v
      change (U (e u) ∩ U (e v)).Nonempty ↔ _
      constructor
      · intro meet
        by_cases h : u = v
        · exact Or.inl h
        obtain ⟨a,ha⟩ := Overlap.edge E (e.injective.ne h) meet
        exact Or.inr ⟨a,(end_iff a u v).mpr ha⟩
      rintro (rfl|⟨a,ha⟩)
      · simpa using ne (e u)
      obtain ⟨x,hx⟩ := (E a).property.2
      rw [(end_iff a u v).mp ha] at hx
      exact ⟨x,hx _ (by simp),hx _ (by simp)⟩
    intro u v w uv vw uw meet
    have p := e.injective.ne uv
    have q := e.injective.ne uw
    have r := e.injective.ne vw
    obtain ⟨a,b,c,ha,hb,hc⟩ := Overlap.edges E p q r meet
    obtain ⟨t,ht⟩ := Overlap.face T p q r meet
    obtain ⟨ab,ac,bc,sub⟩ := Overlap.sides E p q r ha hb hc
    refine ⟨a,b,c,t,(end_iff _ _ _).mpr ha,(end_iff _ _ _).mpr hb,
      ((end_iff _ _ _).mpr hc).symm,?_⟩
    obtain ⟨ij,ik,jk⟩ := dis t
    apply (List.perm_ext_iff_of_nodup (by simp [ab,ac,bc]) (by simp [ij,ik,jk])).mpr
    intro d
    have sub' := (raw t).2.2.2 d
    rw [ht] at sub'
    simpa using (sub d).trans sub'.symm
  · intro t
    refine ⟨e.symm (u t),e.symm (v t),e.symm (w t),?_,?_,?_⟩ <;>
      rw [end_iff,e.apply_symm_apply,e.apply_symm_apply]
    · exact ei t
    · exact ej t
    exact ek t
  simpa only [Skeleton.sidesOf,Finset.mem_insert,Finset.mem_singleton] using (raw t).2.2.2 a

end
end WeakSakuma.Terminal
end
end

/-! ## EdgeCycle -/
section

/-!
# Explicit mod-two fillings of edge cycles

The support of a dual functional records its nonzero coordinates.
Testing on a single edge recovers the parity of the incidence count.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Module
noncomputable section

/-- Over the two-element field a chain is the sum of the coordinate
functionals on its support. -/
theorem dual_support {I : Type} [Fintype I] [DecidableEq I] (φ : Dual Bit (Bits I)) :
    ∃ B : Finset I, φ = ∑ t ∈ B, readBit t := by
  let B := Finset.univ.filter (fun t => φ (atom t) ≠ 0)
  refine ⟨B,?_⟩
  apply (Pi.basisFun Bit I).ext
  intro t
  rw [LinearMap.sum_apply]
  change φ (atom t) = ∑ j ∈ B, atom t j
  have ev : (∑ j ∈ B, atom t j) = if t ∈ B then 1 else 0 := by
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  rw [ev]
  have one : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
  by_cases h : φ (atom t) = 0
  · simp [B,h]
  simp [B,one _ h]

variable (S : Skeleton)

/-- The edge lies on the boundary precisely when it occurs in an odd
number of the chosen triangles. -/
theorem fill_parity (distinct : S.Distinct) {A : Finset (Fin S.e)} {B : Finset (Fin S.f)}
    (fill : ∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) (i : Fin S.e) :
    Odd (B.filter (fun t => i ∈ S.sidesOf t)).card ↔ i ∈ A := by
  have h := fill (atom i)
  have eval : (∑ j ∈ A, atom i j) = if i ∈ A then 1 else 0 := by
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  simp only [eval,side_bit distinct,Finset.sum_boole] at h
  rw [Nat.odd_iff,← ZMod.val_natCast,h]
  split <;> simp_all only [ZMod.val_one,ZMod.val_zero,zero_ne_one]

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## FaceBoundary -/
section

/-!
# Face boundaries have even degree

The boundary of a selection of triangles consists of exactly the edges
incident to an odd number of selected triangles. Its degree at a vertex
is even because the composite coboundary vanishes on the vertex atom.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
noncomputable section
variable (S : Skeleton)

/-- Select the boundary edges by counting the incident faces modulo two. -/
def faceBoundary (B : Finset (Fin S.f)) : Finset (Fin S.e) :=
  Finset.univ.filter fun i => Odd (B.filter fun t => i ∈ S.sidesOf t).card

theorem boundary_sum (distinct : S.Distinct) (B : Finset (Fin S.f)) (x : Vec S.e) :
    (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ S.faceBoundary B, x i := by
  obtain ⟨A,eq⟩ := dual_support (S.d₁.dualMap (∑ t ∈ B, readBit t))
  have fill (y : Vec S.e) : (∑ t ∈ B, S.d₁ y t) = ∑ i ∈ A, y i := by
    have h := DFunLike.congr_fun eq y
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at h
    exact h
  have edges : S.faceBoundary B = A := by
    ext i
    simp only [faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and]
    exact S.fill_parity distinct fill i
  rw [edges,fill]

/-- A mod-two edge sum vanishes on coboundaries exactly when all degrees are even. -/
theorem cycle_iff (ends : ∀ i, S.left i ≠ S.right i) (C : Finset (Fin S.e)) :
    (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) ↔
      ∀ v, Even (C.filter fun i => S.left i = v ∨ S.right i = v).card := by
  let g := S.d₀.dualMap (∑ i ∈ C, readBit i)
  have eval (z) : g z = ∑ i ∈ C, S.d₀ z i := by
    unfold g
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply]
    rfl
  have test : (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) ↔ ∀ v, g (atom v) = 0 := by
    refine ⟨fun p v => (eval _).trans (p _),fun h z => ?_⟩
    have e : g = 0 := (Pi.basisFun Bit (Fin S.v)).ext h
    rw [← eval,e]
    rfl
  rw [test]
  refine forall_congr' fun v => ?_
  have inc (i : Fin S.e) : S.d₀ (atom v) i =
      if S.left i = v ∨ S.right i = v then 1 else 0 := by
    change atom v (S.left i) + atom v (S.right i) = _
    by_cases h : S.left i = v
    · have ne : S.right i ≠ v := fun e => ends i (h.trans e.symm)
      simp [atom,Pi.basisFun_apply,h,ne]
    simp [atom,Pi.basisFun_apply,Pi.single_apply,h]
  rw [eval,Nat.even_iff,← ZMod.val_natCast]
  simp only [inc,Finset.sum_boole]
  exact (ZMod.val_eq_zero _).symm

/-- The boundary edges have even degree at every vertex. -/
theorem boundary_even (tri : S.Triangles) (distinct : S.Distinct)
    (dis : ∀ i, S.left i ≠ S.right i) (B : Finset (Fin S.f)) :
    ∃ A : Finset (Fin S.e), (∀ x : Vec S.e, (∑ t ∈ B, S.d₁ x t) = ∑ i ∈ A, x i) ∧
      ∀ v, Even (A.filter (fun i => S.left i = v ∨ S.right i = v)).card := by
  refine ⟨S.faceBoundary B,S.boundary_sum distinct B,(S.cycle_iff dis _).mp ?_⟩
  intro z
  have zero := LinearMap.mem_ker.mp (S.complex tri ⟨z,rfl⟩)
  simp only [← S.boundary_sum distinct,zero,Pi.zero_apply,Finset.sum_const_zero]

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## Piece -/
section
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
open scoped Classical
noncomputable section
variable (S : Skeleton) (A : Finset (Fin S.f))

def usedEdges := A.biUnion S.sidesOf
def usedVertices := (S.usedEdges A).biUnion fun e => {S.left e, S.right e}
/-- Cochains closed on the specified faces come from vertex labels on the given edges. -/
def ExactOn (E : Finset (Fin S.e)) : Prop :=
  ∀ x : Vec S.e, (∀ t ∈ A, S.d₁ x t = 0) → ∃ z, ∀ i ∈ E, S.d₀ z i = x i
def dualConnected : Prop := A.Nonempty ∧ ∀ C : Finset (Fin S.f), C.Nonempty → C ⊂ A →
    ∃ i t, t ∈ C ∧ ∃ u ∈ A \ C, i ∈ S.sidesOf t ∧ i ∈ S.sidesOf u
def thin : Prop := ∀ i : Fin S.e, (A.filter fun t => i ∈ S.sidesOf t).card ≤ 2
def free : Prop := ∃ i : Fin S.e, (A.filter fun t => i ∈ S.sidesOf t).card = 1
end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## PieceFill -/
section

/-!
# Gluing cochains on two sets of triangles

A closed edge assignment on one part extends if its sum is zero around
each cycle in the common edges. Find vertex labels on those common edges
and use their differences throughout the other part.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
noncomputable section
variable (S : Skeleton) {L R : Finset (Fin S.f)}

theorem shared_once (dis : Disjoint L R)
    (thin : S.thin (L ∪ R)) {i} (hi : i ∈ S.usedEdges L ∩ S.usedEdges R) :
    (L.filter fun t => i ∈ S.sidesOf t).card = 1 ∧
    (R.filter fun t => i ∈ S.sidesOf t).card = 1 := by
  obtain ⟨l,r⟩ := Finset.mem_inter.mp hi
  obtain ⟨a,ha,al⟩ := Finset.mem_biUnion.mp l
  obtain ⟨b,hb,br⟩ := Finset.mem_biUnion.mp r
  have left : 0 < (L.filter fun t => i ∈ S.sidesOf t).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,al⟩⟩
  have right : 0 < (R.filter fun t => i ∈ S.sidesOf t).card :=
    Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,br⟩⟩
  have bound := thin i
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis)] at bound
  omega

/-- Test solvability on a given set of edges against cycles on those same edges. -/
private theorem potential (E : Finset (Fin S.e)) (x : Vec S.e)
    (vanish : ∀ C ⊆ E, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) → ∑ i ∈ C, x i = 0) :
    ∃ z, ∀ i ∈ E, S.d₀ z i = x i := by
  let d : Vec S.v →ₗ[Bit] Bits E := LinearMap.pi fun i => (readBit i.val).comp S.d₀
  suffices (fun i : ↥E => x i.val) ∈ LinearMap.range d by
    obtain ⟨z,h⟩ := this
    exact ⟨z,fun i hi => congrFun h ⟨i,hi⟩⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨C,rfl⟩ := dual_support φ
  let e := Embedding.subtype (fun i => i ∈ E)
  have sub : C.map e ⊆ E := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  have h := vanish _ sub
  simp only [Finset.sum_map] at h
  rw [LinearMap.sum_apply]
  apply h
  intro z
  rw [Submodule.mem_dualAnnihilator] at hφ
  have hz := hφ _ (LinearMap.mem_range_self d z)
  rw [LinearMap.sum_apply] at hz
  exact hz

theorem glue_labels (dis : S.Distinct)
    (u : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R))) {x y : Vec S.e}
    (a : ∀ t ∈ L, S.d₁ x t = 0) (b : ∀ t ∈ R, S.d₁ y t = 0)
    (agree : ∀ i ∈ S.usedEdges L ∩ S.usedEdges R, x i = y i) :
    ∃ z, (∀ i ∈ S.usedEdges L, S.d₀ z i = x i) ∧ ∀ i ∈ S.usedEdges R, S.d₀ z i = y i := by
  let w (i) := if i ∈ S.usedEdges L then x i else y i
  have l (i) (hi : i ∈ S.usedEdges L) : w i = x i := ite_eq_left hi
  have r (i) (hi : i ∈ S.usedEdges R) : w i = y i := by
    unfold w
    split
    · exact agree i (Finset.mem_inter.mpr ⟨by assumption,hi⟩)
    rfl
  have closed (D : Finset (Fin S.f)) (f : Vec S.e) (h : ∀ i ∈ S.usedEdges D, w i = f i)
      (p : ∀ t ∈ D, S.d₁ f t = 0) (t) (ht : t ∈ D) : S.d₁ w t = 0 := by
    rw [← p t ht,S.by_sides dis,S.by_sides dis]
    exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩)
  obtain ⟨z,h⟩ := u w (fun t ht =>
    (Finset.mem_union.mp ht).elim (closed _ _ l a t) (closed _ _ r b t))
  rw [usedEdges,Finset.union_biUnion] at h
  exact ⟨z,fun i m => (h i (Finset.mem_union_left _ m)).trans (l i m),
    fun i m => (h i (Finset.mem_union_right _ m)).trans (r i m)⟩

theorem exact_left (tri : S.Triangles) (dis : S.Distinct)
    (u : S.ExactOn (L ∪ R) (S.usedEdges (L ∪ R)))
    (vanish : ∀ C ⊆ S.usedEdges L ∩ S.usedEdges R, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∀ x, (∀ t ∈ L, S.d₁ x t = 0) → ∑ i ∈ C, x i = 0) :
    S.ExactOn L (S.usedEdges L) := by
  intro x hx
  obtain ⟨z,hz⟩ := S.potential _ x (fun C sub cyc => vanish C sub cyc x hx)
  have zero : S.d₁ (S.d₀ z) = 0 := LinearMap.mem_ker.mp (S.complex tri ⟨z,rfl⟩)
  obtain ⟨y,hy,_⟩ := S.glue_labels dis u hx (fun t _ => congrFun zero t)
    (fun i hi => (hz i hi).symm)
  exact ⟨y,hy⟩

end
end WeakSakuma.Terminal.Skeleton
end
end

/-! ## SimpleCap -/
section

/-!
# A simple cycle in an exact complex of edge multiplicity at most two

A minimal filling is connected across edges, and the cycle itself
provides a free edge. The only possible interface cycle is that same boundary, so exactness
restricts to the selected triangles.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function
noncomputable section

variable (S : Skeleton)

/-- Closed cochains on the allowed triangles vanish on the desired
cycle. The dual range criterion gives a filling by those triangles. -/
theorem fill_by {L : Finset (Fin S.f)} {P : Finset (Fin S.e)}
    (ex : S.ExactOn L (S.usedEdges L ∪ P))
    (cycle : ∀ z : Vec S.v, ∑ i ∈ P, S.d₀ z i = 0) :
    ∃ A ⊆ L, ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ P, x i := by
  let d : Vec S.e →ₗ[Bit] Bits L := LinearMap.pi fun t => (readBit t.val).comp S.d₁
  have bound : (∑ i ∈ P, readBit i) ∈ LinearMap.range d.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨z,hz⟩ := ex x (fun t ht => congrFun (LinearMap.mem_ker.mp hx) ⟨t,ht⟩)
    rw [LinearMap.sum_apply,← cycle z]
    exact Finset.sum_congr rfl fun i hi => (hz i (Finset.mem_union_right _ hi)).symm
  obtain ⟨φ,hφ⟩ := bound
  obtain ⟨A,rfl⟩ := dual_support φ
  refine ⟨A.map (Embedding.subtype _),?_,fun x => ?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  have eq := DFunLike.congr_fun hφ x
  rw [LinearMap.dualMap_apply,LinearMap.sum_apply,LinearMap.sum_apply] at eq
  rw [Finset.sum_map]
  exact eq

/-- Only the triangles in L are available. This covers both an entire
triangulated disk and the boundary of a triangulated three-manifold. -/
theorem simple_cap (tri : S.Triangles) (dis : S.Distinct) (ends : ∀ i, S.left i ≠ S.right i)
    {L : Finset (Fin S.f)} (thin : S.thin L) (P : Finset (Fin S.e)) (ne : P.Nonempty)
    (deg : ∀ v, (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 0 ∨
      (P.filter (fun i => S.left i = v ∨ S.right i = v)).card = 2)
    (simple : ∀ C ⊆ P, (∀ v, Even (C.filter fun i => S.left i = v ∨ S.right i = v).card) →
      C = ∅ ∨ C = P)
    (ex : S.ExactOn L (S.usedEdges L ∪ P)) :
    ∃ A ⊆ L, S.faceBoundary A = P ∧ S.dualConnected A ∧ S.free A ∧ S.thin A ∧ S.ExactOn A (S.usedEdges A) := by
  have cycle := (S.cycle_iff ends P).mpr fun v => by
    rcases deg v with h|h <;> rw [h] <;> decide
  obtain ⟨A,⟨sub,fill⟩,least⟩ := wellFounded_lt.has_min
    {A | A ⊆ L ∧ ∀ x : Vec S.e, (∑ t ∈ A, S.d₁ x t) = ∑ i ∈ P, x i}
    (S.fill_by ex cycle)
  have parity := S.fill_parity dis fill
  have narrow : S.thin A := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (thin i)
  obtain ⟨i,hi⟩ := ne
  have odd := (parity i).mpr hi
  have free : S.free A := by
    refine ⟨i,?_⟩
    have h := Nat.odd_iff.mp odd
    have k := narrow i
    omega
  have con : S.dualConnected A := by
    refine ⟨(Finset.card_pos.mp odd.pos).mono (Finset.filter_subset _ _),?_⟩
    intro C pos lt
    obtain ⟨Q,eq,ev⟩ := S.boundary_even tri dis ends C
    by_contra no
    have outside : Q ⊆ P := by
      intro j hj
      obtain ⟨t,ht⟩ := Finset.card_pos.mp ((S.fill_parity dis eq j).mpr hj).pos
      obtain ⟨tc,ti⟩ := Finset.mem_filter.mp ht
      have same : (A.filter fun t => j ∈ S.sidesOf t) = C.filter fun t => j ∈ S.sidesOf t := by
        refine Finset.Subset.antisymm ?_ (Finset.filter_subset_filter _ lt.1)
        intro u hu
        obtain ⟨ua,ui⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Classical.byContradiction (fun h =>
          no ⟨j,t,tc,u,Finset.mem_sdiff.mpr ⟨ua,h⟩,ti,ui⟩),ui⟩
      rw [← parity,same]
      exact (S.fill_parity dis eq j).mpr hj
    rcases simple Q outside ev with zero|all
    · apply least (A \ C) ⟨Finset.sdiff_subset.trans sub,?_⟩ (Finset.sdiff_ssubset lt.1 pos)
      intro x
      rw [← fill x,← Finset.sum_sdiff lt.1,eq x,zero,Finset.sum_empty,add_zero]
    exact least C ⟨lt.1.trans sub,fun x => (eq x).trans (by rw [all])⟩ lt
  refine ⟨A,sub,?_,con,free,narrow,?_⟩
  · ext j
    simp only [faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,parity]
  apply S.exact_left (R := L \ A) tri dis
  · rw [Finset.union_sdiff_of_subset sub]
    intro x hx
    obtain ⟨z,hz⟩ := ex x hx
    exact ⟨z,fun i hi => hz i (Finset.mem_union_left _ hi)⟩
  intro C shared cycle x hx
  have inP : C ⊆ P := by
    have th : S.thin (A ∪ (L \ A)) := by rw [Finset.union_sdiff_of_subset sub]; exact thin
    intro j hj
    apply (parity j).mp
    rw [(S.shared_once Finset.disjoint_sdiff th (shared hj)).1]
    exact odd_one
  rcases simple C inP ((S.cycle_iff ends _).mp cycle) with h|h
  · rw [h,Finset.sum_empty]
  rw [h,← fill]
  exact Finset.sum_eq_zero hx

end
end WeakSakuma.Terminal.Skeleton
end
end

end
