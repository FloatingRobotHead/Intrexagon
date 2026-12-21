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
public import Intrexagon.Foundations.Part03

@[expose] public section

/-! ## ThinBand -/
section

/-!
# Capping a thinner subannulus

Choose the direction in which all levels below the center miss the disk.
Compress the annulus into its middle half. A second reparametrization of
the original annulus moves the disk rim from the center to the new upper
edge. The new band pulls back into the exterior half and its center rim.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

namespace ThinBand

open unitInterval

/-- The increasing map 1 − (1 − t)² fixes both ends and sends 1/2 to 3/4. -/
def stretch (t : I) : I := σ (σ t * σ t)

theorem stretch_mono : StrictMono stretch := by
  intro a b h
  apply strictAnti_symm
  exact mul_self_lt_mul_self (σ b).property.1
    (show (σ b).val < (σ a).val from strictAnti_symm h)

theorem stretch_cont : Continuous stretch :=
  continuous_symm.comp (continuous_symm.mul continuous_symm)

abbrev mid := squeeze halfLevel

theorem half_pos : (0:I) < halfLevel := by change (0:ℝ) < 1/2; norm_num

theorem mid_emb : IsEmbedding mid := squeeze_emb half_pos

theorem mid_center : mid halfLevel = halfLevel := squeeze_center _

theorem stretch_top : stretch halfLevel = mid 1 := by
  apply Subtype.ext
  norm_num [mid,squeeze,stretch,halfLevel,coe_symm_eq]

theorem from_lower (t : I) : ∃ a : I, a ≤ halfLevel ∧ stretch a = mid t := by
  obtain ⟨a,i,e⟩ := intermediate_value_Icc half_pos.le stretch_cont.continuousOn
    (show mid t ∈ Icc (stretch 0) (stretch halfLevel) from
      ⟨by simp [stretch],stretch_top.symm ▸ (squeeze_strict half_pos).monotone
        (show t ≤ (1:I) from le_top)⟩)
  exact ⟨a,i.2,e⟩

variable {γ : T → StandardDisk} {b : T × I → StandardDisk}
    {d : StandardDisk → StandardDisk}

theorem directed (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (ed : IsEmbedding d) (bd : ∀ s, d (diskBoundary s) = γ s)
    (off : ∀ s t, t < halfLevel → b (s,t) ∉ range d) :
    ∃ B : OneBand γ, ∀ s t, B.band (s,t) = b (s,mid t) := by
  have front (p : T × I) (m : b p ∉ interior (range b)) : Prod.map id stretch p = p := by
    refine Prod.ext rfl (show stretch p.2 = p.2 from ?_)
    by_cases z : p.2 = 0
    · simp [z,stretch]
    by_cases o : p.2 = 1
    · simp [o,stretch]
    exact (m (interior_maximal (image_subset_range b _) (band_open eb)
      ⟨p,⟨unitInterval.pos_iff_ne_zero.mpr z,unitInterval.lt_one_iff_ne_one.mpr o⟩,rfl⟩)).elim
  obtain ⟨G,eG,onBand,_⟩ := BoundaryPush.extend_box eb (continuous_id.prodMap stretch_cont)
    (Injective.prodMap injective_id stretch_mono.injective) front
  have move (s t) : G (b (s,t)) = b (s,stretch t) := onBand (s,t)
  let A : T × I → StandardDisk := b ∘ Prod.map id mid
  have eA : IsEmbedding A := eb.comp (IsEmbedding.id.prodMap mid_emb)
  have cA : range (fun s => A (s,halfLevel)) = range γ := by
    change range (fun s => b (s,mid halfLevel)) = _
    rw [mid_center,center]
  have seam : range (fun s => A (s,1)) = range ((G ∘ d) ∘ diskBoundary) := by
    have eq : (fun s => A (s,1)) = G ∘ (fun s => b (s,halfLevel)) := by
      funext s
      change b (s,mid 1) = G (b (s,halfLevel))
      rw [move,stretch_top]
    rw [eq,range_comp,center,comp_assoc,range_comp,show d ∘ diskBoundary = γ from funext bd]
  have clean (z : StandardDisk) (hz : ‖z.val‖ < 1) : (G ∘ d) z ∉ range A := by
    rintro ⟨⟨s,t⟩,he⟩
    obtain ⟨a,le,ha⟩ := from_lower t
    have eq : b (s,a) = d z := by
      apply eG.injective
      rw [move,ha]
      exact he
    rcases le.eq_or_lt with rfl|lt
    · have h : d z ∈ range γ := center ▸ (show d z ∈ range (fun s => b (s,halfLevel)) from ⟨s,eq⟩)
      obtain ⟨u,hu⟩ := h
      exact no_edge hz u (ed.injective ((bd u).trans hu))
    exact off s a lt ⟨z,eq.symm⟩
  have outer (s : T) : diskBoundary s ∉ range (fun t => A (t,0)) := by
    rintro ⟨u,h⟩
    have pos : 0 < mid 0 := by
      rw [← Subtype.coe_lt_coe]
      norm_num [mid,squeeze,halfLevel]
    exact band_inside eb u pos (squeeze_strict half_pos zero_lt_one |>.trans_le le_top) s h
  exact ⟨OneBand.attach A eA cA (G ∘ d) (eG.isEmbedding.comp ed) seam clean outer,fun _ _ => rfl⟩

end ThinBand

end
end WeakSakuma
end
end

/-! ## PatchAvoid -/
section

/-!
# Excluding other parts of the source from a crossing chart

The open parts of the two source bands contain both preimages of each
central point. The image of their compact complement can therefore be
removed from the target without losing any point of the middle curve.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology

theorem CappedPair.clear_axes {X : Type} [TopologicalSpace X] [T2Space X]
    {f : StandardDisk → X} {γ η : T → StandardDisk} {U : Set X}
    (P : CappedPair f U γ η) (c : Continuous f) (two : AtMostTwo f)
    {J : T × I × I → X} (ej : IsEmbedding J)
    {A B : T × I → StandardDisk} (ea : IsEmbedding A) (eb : IsEmbedding B)
    (ca : ∀ s, A (s,halfLevel) = γ s) (cb : ∀ s, B (s,halfLevel) = η s)
    (hor : ∀ s u, J (s,u,halfLevel) = f (A (s,u)))
    (vert : ∀ s v, J (s,halfLevel,v) = f (B (s,v))) :
    ∃ V : Set X, IsOpen V ∧ range (f ∘ γ) ⊆ V ∧
      ∀ s u v, J (s,u,v) ∈ V → J (s,u,v) ∈ range f → u = halfLevel ∨ v = halfLevel := by
  let D := {p : T × I | 0 < p.2 ∧ p.2 < 1}
  let Z := A '' D ∪ B '' D
  have op : IsOpen Z := (band_open ea).union (band_open eb)
  have closed : IsClosed (f '' Zᶜ) := (op.isClosed_compl.isCompact.image c).isClosed
  refine ⟨(f '' Zᶜ)ᶜ,closed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨s,rfl⟩ ⟨z,hz,eq⟩
    have mid : (s,halfLevel) ∈ D := by
      change (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1
      norm_num
    have ne : γ s ≠ η s := fun e => disjoint_left.mp P.dis (mem_range_self s) ⟨s,e.symm⟩
    apply hz
    by_cases a : γ s = z
    · exact Or.inl ⟨_,mid,(ca s).trans a⟩
    have b := two _ _ _ ne a (P.agree s).symm eq.symm
    exact Or.inr ⟨_,mid,(cb s).trans b⟩
  · rintro s u v h ⟨z,eq⟩
    have hz : z ∈ Z := by_contra fun bad => h ⟨z,bad,eq⟩
    rcases hz with ⟨⟨t,w⟩,_,rfl⟩ | ⟨⟨t,w⟩,_,rfl⟩
    · exact Or.inr (congrArg (fun x => x.2.2) (ej.injective (eq.symm.trans (hor t w).symm)))
    exact Or.inl (congrArg (fun x => x.2.1) (ej.injective (eq.symm.trans (vert t w).symm)))

end WeakSakuma
end
end

/-! ## FlatLocal -/
section


/-!
# Affine transverse coordinates through the local construction

The annular reparametrization used for the cap may be nonlinear.
The restriction used for each annulus itself is affine, with either
orientation. This preserves the plane covers of both joining strips.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
    {γ η : T → StandardDisk} {U : Set X}

/-- On each axis a single marked point determines the lift. The lifted
axis is embedded, so the strip parametrizing it is embedded as well. -/
private theorem lift_axis (loc : IsLocallyInjective q) (cf : Continuous f)
    {b : T × I → StandardDisk} (cb : Continuous b)
    {a : T × I → X} (ea : IsEmbedding a)
    (agree : a (0,halfLevel) = f (b (0,halfLevel)))
    (proj : ∀ s t, q (a (s,t)) = q (f (b (s,t)))) :
    IsEmbedding b ∧ ∀ s t, a (s,t) = f (b (s,t)) := by
  have e : a = f ∘ b := (T2Space.isSeparatedMap q).eq_of_comp_eq loc
    ea.continuous (cf.comp cb) (funext fun z => proj z.1 z.2) _ agree
  have inj : Injective b := fun x y h => ea.injective (by rw [e,comp_apply,comp_apply,h])
  exact ⟨(cb.isClosedEmbedding inj).isEmbedding,fun s t => congrFun e (s,t)⟩

open ThinBand in
private theorem thin_affine {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s) :
    ∃ (B : OneBand γ) (r : I → I), IsEmbedding r ∧ r halfLevel = halfLevel ∧
      AffineLevel r ∧ (∀ s t, B.band (s,t) = b (s,r t)) := by
  obtain ⟨d,ed,bd⟩ := cap
  have seam : range (fun s => b (s,halfLevel)) = range (d ∘ diskBoundary) := by
    rw [show d ∘ diskBoundary = γ from funext bd,center]
  rcases band_side eb ed.isEmbedding seam with left|right
  · obtain ⟨B,h⟩ := ThinBand.directed eb center ed.isEmbedding bd left
    exact ⟨B,mid,mid_emb,mid_center,squeeze_affine _,h⟩
  let a : T × I → StandardDisk := b ∘ Prod.map id unitInterval.symm
  have flip : IsEmbedding unitInterval.symm := unitInterval.symmHomeomorph.isEmbedding
  have ea : IsEmbedding a := eb.comp (IsEmbedding.id.prodMap flip)
  have fix : unitInterval.symm halfLevel = halfLevel := by
    ext
    norm_num [unitInterval.coe_symm_eq,halfLevel]
  have ca : range (fun s => a (s,halfLevel)) = range γ := by
    change range (fun s => b (s,unitInterval.symm halfLevel)) = _
    rw [fix,center]
  have off (s : T) (t : I) (h : t < halfLevel) : a (s,t) ∉ range d := by
    have lt := unitInterval.strictAnti_symm h
    rw [fix] at lt
    exact right _ _ lt
  obtain ⟨B,h⟩ := ThinBand.directed ea ca ed.isEmbedding bd off
  refine ⟨B,unitInterval.symm ∘ mid,flip.comp mid_emb,?_,?_,h⟩
  · rw [comp_apply,mid_center,fix]
  have a : AffineLevel unitInterval.symm :=
    ⟨1,-1,fun t => by simp [unitInterval.coe_symm_eq,sub_eq_add_neg]⟩
  exact a.comp (squeeze_affine _)

private theorem thin_axis {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s)
    {r : I → I} (er : IsEmbedding r) (fix : r halfLevel = halfLevel) :
    ∃ (B : OneBand γ) (p : I → I), IsEmbedding p ∧ AffineLevel p ∧ p halfLevel = halfLevel ∧
      ∀ s t, B.band (s,t) = b (s,r (p t)) := by
  have e : IsEmbedding (b ∘ Prod.map id r) := eb.comp (IsEmbedding.id.prodMap er)
  have c : range (fun s => (b ∘ Prod.map id r) (s,halfLevel)) = range γ := by
    change range (fun s => b (s,r halfLevel)) = _
    rw [fix,center]
  obtain ⟨B,p,ep,hp,ap,eq⟩ := thin_affine e c cap
  exact ⟨B,p,ep,ap,hp,eq⟩

theorem ProjectedGerm.flat_local (G : ProjectedGerm q f γ η) (flat : FlatAxes G.k)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U) (loc : IsLocallyInjective q)
    (cf : Continuous f) (two : AtMostTwo f) (pair : CappedPair f U γ η)
    (W : Set X) (ow : IsOpen W) (sw : range (f ∘ γ) ⊆ W) :
    ∃ g : LocalCrossing f U γ η, range g.chart ⊆ W ∧
      ∀ b : Bool, FlatCover (range (fun p : T × I =>
        q (g.box b (p.1,Crossing.lo p.2,Crossing.hi p.2)))) 2 := by
  obtain ⟨w,J,ew,aw,wh,ej,mid,proj⟩ := G.affine_lift home op pair.projected pair.inside
  let A := G.A ∘ Prod.map (id : T → T) w
  let B := G.B ∘ Prod.map (id : T → T) w
  have ca (s) : A (s,halfLevel) = γ s := by
    change G.A (s,w halfLevel) = _
    rw [wh,G.start]
  have cb (s) : B (s,halfLevel) = η s := by
    change G.B (s,w halfLevel) = _
    rw [wh,G.other]
  have cw := continuous_id (X:=T) |>.prodMap ew.continuous
  obtain ⟨ea,hor⟩ := lift_axis loc cf (b:=A) (G.ca.comp cw)
    (ej.comp (IsEmbedding.id.prodMap (isEmbedding_prodMkLeft halfLevel)))
    ((mid 0).trans (congrArg f (ca 0).symm))
    (fun s u => by change q (J (s,u,halfLevel)) = _; rw [proj,wh,G.hor]; rfl)
  obtain ⟨eb,vert⟩ := lift_axis loc cf (b:=B) (G.cb.comp cw)
    (ej.comp (IsEmbedding.id.prodMap (isEmbedding_prodMkRight halfLevel)))
    ((mid 0).trans ((pair.agree 0).symm.trans (congrArg f (cb 0).symm)))
    (fun s v => by change q (J (s,halfLevel,v)) = _; rw [proj,wh,G.vert]; rfl)
  obtain ⟨V,ov,sv,axes⟩ := pair.clear_axes cf two ej ea eb ca cb hor vert
  have center (s) : (s,halfLevel,halfLevel) ∈ J ⁻¹' (V ∩ U ∩ W) := by
    have m : J (s,halfLevel,halfLevel) ∈ range (f ∘ γ) := ⟨s,(mid s).symm⟩
    exact ⟨⟨sv m,pair.inside m⟩,sw m⟩
  obtain ⟨r,er,ar,fix,small⟩ := shrink_affine (((ov.inter op).inter ow).preimage ej.continuous) center
  obtain ⟨L,p,ep,ap,hp,l⟩ := thin_axis ea (congrArg range (funext ca)) pair.cap er fix
  obtain ⟨R,d,ed,ad,hd,k⟩ := thin_axis eb (congrArg range (funext cb)) pair.other er fix
  let j := J ∘ Prod.map id (Prod.map (r ∘ p) (r ∘ d))
  have emb : IsEmbedding j := ej.comp (IsEmbedding.id.prodMap ((er.comp ep).prodMap (er.comp ed)))
  have h (s u) : j (s,u,halfLevel) = f (L.band (s,u)) := by
    change J (s,r (p u),r (d halfLevel)) = _
    rw [hd,fix,l]
    exact hor s _
  have v (s t) : j (s,halfLevel,t) = f (R.band (s,t)) := by
    change J (s,r (p halfLevel),r (d t)) = _
    rw [hp,fix,k]
    exact vert s _
  have sub (s u v) : j (s,u,v) ∈ V ∩ U ∩ W := small s (p u) (d v)
  have axis (s u v) (h : j (s,u,v) ∈ range f) : u = halfLevel ∨ v = halfLevel := by
    rcases axes s (r (p u)) (r (d v)) (sub s u v).1.1 h with x|y
    · exact Or.inl (ep.injective (er.injective (by rw [x,hp,fix])))
    exact Or.inr (ed.injective (er.injective (by rw [y,hd,fix])))
  let g : LocalCrossing f U γ η := ⟨L,R,j,emb,h,v,fun s u v _ _ _ _ => axis s u v,
    range_subset_iff.mpr fun z => (sub z.1 z.2.1 z.2.2).1.2⟩
  refine ⟨g,range_subset_iff.mpr (fun z => (sub z.1 z.2.1 z.2.2).2),FlatAxes.strips g ?_⟩
  have eq : q ∘ g.chart = fun z : T × I × I =>
      G.k (z.1,w (r (p z.2.1)),w (r (d z.2.2))) := funext fun z => proj z.1 _ _
  rw [eq]
  exact flat.restrict (aw.comp (ar.comp ap)) (aw.comp (ar.comp ad))

end
end WeakSakuma
end
end

/-! ## FieldExist -/
section

/-!
# Compatible transverse frames at the vertices

Choose a single frame at each common endpoint of the two incident
segments. No extension to the interiors of those segments is needed.
-/
@[expose] public section
namespace WeakSakuma.Position.Decomposition
open Set Topology Function Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}
    (D : Decomposition K v W Z)

private theorem endpoint_frame (inj : u.Coherent K) (x : Coords V) :
    ∃ F : Coords V, ∀ i, x = D.a i ∨ x = D.b i → Frame u v i.val.1 i.val.2 x F := by
  by_cases endp : ∃ i, x = D.a i ∨ x = D.b i
  · obtain ⟨i,hi⟩ := endp
    obtain ⟨j,ne,hj,inc⟩ := D.neighbor i x hi
    have next (k) (e : x = D.a k ∨ x = D.b k) :
        ∃ y, x = D.a k ∧ y = D.b k ∨ x = D.b k ∧ y = D.a k :=
      e.elim (fun a => ⟨_,.inl ⟨a,rfl⟩⟩) (fun b => ⟨_,.inr ⟨b,rfl⟩⟩)
    obtain ⟨y,ey⟩ := next i hi
    obtain ⟨z,ez⟩ := next j hj
    obtain ⟨F,fi,fj⟩ := (D.adjacent inj i j ne.symm x y z ey ez).1
    refine ⟨F,fun k hk => ?_⟩
    rcases inc k hk with rfl|rfl
    · exact fi
    · exact fj
  exact ⟨0,fun i hi => (endp ⟨i,hi⟩).elim⟩

theorem field_exists (inj : u.Coherent K) : ∃ G, D.Field u G := by
  choose G good using D.endpoint_frame inj
  exact ⟨G,good⟩

end
end WeakSakuma.Position.Decomposition
end
end

/-! ## BlendGerm -/
section

/-!
# Projected crossing germs with finite-plane joining strips
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower Filter
noncomputable section
variable {V X : Type} [Fintype V] [TopologicalSpace X] [T2Space X] {K : Tower.Complex V}
  {U : Set X} {q : X → R3} {f : StandardDisk → X} {v : V → R3}
  {e : StandardDisk ≃ₜ ↥K.points} {W : Set V} {u : Orientation V}
  {D : Decomposition K v W (doubleCoords e f)} {G : Coords V → Coords V}

omit [T2Space X] in
theorem Decomposition.Field.flat_germ (h : D.Field u G) (inj : u.Coherent K)
    (lin : ∀ z, q (f z) = affine v (e z))
    {γ η : T → StandardDisk} (C : CappedPair f U γ η) :
    ∃ g : ProjectedGerm q f γ η, FlatAxes g.k := by
  letI : Fintype (Pieces K (doubleCoords e f)) := Fintype.ofFinite _
  obtain ⟨L,cL,zero,paste⟩ := paste_blend D.a D.b D.cover D.ne D.meet G
  have law : D.Blended G L := paste
  obtain ⟨δ,small,near⟩ := ((h.shift law).and (blend_local D.a D.b D.cover D.meet
    (fun x => combine v x.1) (fun x => combine v (G x).1) (fun x => combine v (G x).2)
    h.mixed (h.turn inj))).exists
  have local' := near (clippedTube v δ L) (law.form δ)
  let r := signedLevel
  have cr : Continuous r := continuous_subtype_val.sub continuous_const
  have ir : Injective r := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  have rh : r halfLevel = 0 := sub_self _
  let x (s) := pairCoords e (γ s,η s)
  have cx : Continuous x := (e.continuous.comp C.emb.continuous).subtype_val.prodMk
    (e.continuous.comp C.cont).subtype_val
  have ix : Injective x := fun s t h =>
    C.emb.injective (e.injective (Subtype.ext (congrArg Prod.fst h)))
  have mem (s) : x s ∈ doubleCoords e f :=
    ⟨(γ s,η s),⟨fun h => disjoint_left.mp C.dis (mem_range_self s) ⟨s,h.symm⟩,(C.agree s).symm⟩,rfl⟩
  have cg : Continuous (L ∘ Prod.map x r) :=
    cL.comp_continuous (cx.prodMap cr) (fun p => ⟨mem p.1,signedLevel_mem p.2⟩)
  let A (p : T × I) : ↥K.points :=
    ⟨(x p.1).1 + δ • (L (x p.1,r p.2)).1,(small _ (mem p.1) _ (signedLevel_mem p.2)).1⟩
  let B (p : T × I) : ↥K.points :=
    ⟨(x p.1).2 + δ • (L (x p.1,r p.2)).2,(small _ (mem p.1) _ (signedLevel_mem p.2)).2⟩
  have ca : Continuous A := ((cx.fst.comp continuous_fst).add
    ((continuous_const_smul δ).comp cg.fst)).subtype_mk _
  have cb : Continuous B := ((cx.snd.comp continuous_fst).add
    ((continuous_const_smul δ).comp cg.snd)).subtype_mk _
  have left (s) : (e.symm ∘ A) (s,halfLevel) = γ s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [A,rh,zero _ (mem s),Prod.fst_zero,smul_zero,add_zero]; rfl)
  have right (s) : (e.symm ∘ B) (s,halfLevel) = η s := by
    apply e.injective
    rw [comp_apply,e.apply_symm_apply]
    exact Subtype.ext (by simp only [B,rh,zero _ (mem s),Prod.snd_zero,smul_zero,add_zero]; rfl)
  let w := Prod.map x (Prod.map r r)
  have cw : Continuous w := cx.prodMap (cr.prodMap cr)
  have iw : Injective w := ix.prodMap (ir.prodMap ir)
  have cv : Continuous (combine v) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have ck : Continuous (clippedTube v δ L ∘ w) :=
    ((cv.comp (cx.fst.comp continuous_fst)).add
      ((continuous_const_smul δ).comp (cv.comp (cg.fst.comp (continuous_fst.prodMk continuous_snd.fst))))).add
      ((continuous_const_smul δ).comp (cv.comp (cg.snd.comp (continuous_fst.prodMk continuous_snd.snd))))
  have cz : combine v (0 : V → ℝ) = 0 := by simp [combine]
  refine ⟨⟨e.symm ∘ A,e.symm ∘ B,e.symm.continuous.comp ca,e.symm.continuous.comp cb,
    left,right,
    clippedTube v δ L ∘ w,ck,?_,?_,?_⟩,law.flat_axes δ x mem⟩
  · intro s t
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + δ • combine v (L (x s,r t)).1 + δ •
      combine v (L (x s,r halfLevel)).2 = combine v ((x s).1 + δ • (L (x s,r t)).1)
    rw [rh,zero _ (mem s),Prod.snd_zero,cz,smul_zero,add_zero,motion_combine]
  · intro s t
    have eq : combine v (x s).1 = combine v (x s).2 :=
      (lin (γ s)).symm.trans ((congrArg q (C.agree s).symm).trans (lin (η s)))
    simp only [comp_apply,lin,e.apply_symm_apply]
    change combine v (x s).1 + δ • combine v (L (x s,r halfLevel)).1 + δ •
      combine v (L (x s,r t)).2 = combine v ((x s).2 + δ • (L (x s,r t)).2)
    rw [rh,zero _ (mem s),Prod.fst_zero,cz,smul_zero,add_zero,eq,motion_combine]
  intro s
  obtain ⟨O,ho,inj⟩ := local' _ (mem s)
  have hh : w (s,halfLevel,halfLevel) = (x s,0,0) := by
    change (x s,r halfLevel,r halfLevel) = _
    rw [rh]
  rw [← hh] at ho
  refine ⟨w ⁻¹' O,cw.continuousAt.preimage_mem_nhds ho,?_⟩
  exact fun a ha b hb h => iw (inj (show w a ∈ _ from ⟨ha,mem a.1⟩)
    (show w b ∈ _ from ⟨hb,mem b.1⟩) h)

end
end WeakSakuma.Position
end
end

/-! ## InducedVertex -/
section

/-!
# Extending vertex cochains from an induced nerve

The edge coboundary is a sum over the two endpoint labels. Extending
a vertex assignment by zero on the omitted labels therefore recovers
its coboundary on every included edge, with no ordering requirement.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {V X : Type} (U : V → Set X)

theorem sum_endpoints (S : Skeleton) (v : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (f : V → Bit) (a : Fin S.e) :
    S.d₀ (f ∘ v) a = ∑ i ∈ (E a).val, f i := by
  classical
  have eq : (E a).val = {v (S.left a),v (S.right a)} := by
    ext i
    simp [ends]
  have ne : v (S.left a) ≠ v (S.right a) := by
    intro h
    have count := (E a).property.1
    simp [eq,h] at count
  change f (v (S.left a)) + f (v (S.right a)) = _
  simp [eq,ne]

theorem induced_vertex (W : Set V) (S B : Skeleton) (v : Fin S.v ≃ V) (v' : Fin B.v ≃ ↥W)
    (E : Fin S.e ≃ Overlap U 2) (E' : Fin B.e ≃ Overlap (induced U W) 2)
    (ends : ∀ a i, i ∈ (E a).val ↔ i = v (S.left a) ∨ i = v (S.right a))
    (ends' : ∀ a i, i ∈ (E' a).val ↔ i = v' (B.left a) ∨ i = v' (B.right a))
    (y : Vec B.v) : ∃ z : Vec S.v, S.d₀ z ∘ indexMap U W E E' = B.d₀ y := by
  classical
  let f (i : V) : Bit := if h : i ∈ W then y (v'.symm ⟨i,h⟩) else 0
  let g (i : ↥W) : Bit := f i.val
  have eq : g ∘ v' = y := by
    funext a
    simp [g,f]
  refine ⟨f ∘ v,?_⟩
  funext a
  rw [Function.comp_apply,sum_endpoints U S v E ends,index_apply]
  change (∑ i ∈ (E' a).val.map (Embedding.subtype (· ∈ W)), f i) = _
  rw [Finset.sum_map]
  exact (sum_endpoints (induced U W) B v' E' ends' g a).symm.trans (by rw [eq])

end
end WeakSakuma.Terminal
end
end

/-! ## BoundaryDiskChain -/
section

/-!
# The boundary surface at the terminal level

Every cycle on this boundary bounds there. At every boundary edge
there are two faces. The marked curve can therefore be filled
using only boundary triangles.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal Module
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

/-- Use the cycle-filling hypothesis for a marked source disk.
Only edges of boundary triangles and marked edges are needed. -/
theorem surface_data (N : Numbered D.star) (cf : Continuous F)
    (out : range H.curve ⊆ H.interiorSetᶜ) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∃ L, N.sk.thin L ∧
      N.sk.ExactOn L (N.sk.usedEdges L ∪ D.asLoop.curveEdges N.sk N.v) := by
  obtain ⟨W,bd⟩ := D.boundary
  obtain ⟨B⟩ := numbered (induced D.star W) (fun i => D.asLoop.star_nonempty i.val)
  obtain ⟨cov,faces⟩ := overlap_full_cover _ B.sk B.v B.E B.T B.ends B.sides
    (fun i => D.asLoop.star_nonempty i.val) (D.boundary_cofaces charts bd)
  have tet := D.vertex_cofaces cf charts
  obtain ⟨i,_⟩ := D.K.star_exists D.e (H.curve 0)
  have : Nonempty (Overlap D.star 4) := ⟨(tet i).choose⟩
  have pair := D.coface_pair cf charts bd
  obtain ⟨ex,two⟩ := N.sharp B pair (D.tetra_connected cf charts)
    (N.nerve.exact_of_equiv N.v D.star_exact) ⟨N.v.symm i⟩ (D.link_exact cf charts) tet cov faces
  let e : Fin B.sk.e ↪ Fin N.sk.e := N.edges B
  let b : Fin B.sk.f ↪ Fin N.sk.f := N.faces B
  let L := Finset.univ.map b
  have sides (t) : N.sk.sidesOf (b t) = (B.sk.sidesOf t).map e :=
    index_sides_eq D.star W N.sk B.sk N.E N.T B.E B.T N.sides B.sides t
  have side (a t) (ha : a ∈ N.sk.sidesOf (b t)) : a ∈ range e := by
    rw [sides] at ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨i,rfl⟩
  refine ⟨L,?_,?_⟩
  · intro a
    change ((Finset.univ.map b).filter fun t => a ∈ N.sk.sidesOf t).card ≤ 2
    rw [Finset.filter_map,Finset.card_map]
    by_cases ha : a ∈ range e
    · obtain ⟨u,rfl⟩ := ha
      simpa [sides] using (two u).le
    simp [fun t => mt (side a t) ha]
  intro x h
  have hx : N.sk.d₁ x ∘ b = 0 := funext fun t => h _ (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩)
  rw [N.restrict_chain B x] at hx
  obtain ⟨y,hy⟩ := B.sk.allExact_iff.mp ex (LinearMap.mem_ker.mpr hx)
  obtain ⟨z,hz⟩ := induced_vertex D.star W N.sk B.sk N.v B.v N.E B.E N.ends B.ends y
  refine ⟨z,?_⟩
  intro a ha
  suffices a ∈ range e by
    obtain ⟨u,rfl⟩ := this
    exact congrFun (hz.trans hy) u
  rcases Finset.mem_union.mp ha with ht|hc
  · obtain ⟨t,ht,hs⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ht
    exact side a u hs
  obtain ⟨_,⟨s,rfl⟩,hl,hr⟩ := (D.asLoop.mem_curveEdges N.sk N.v a).mp hc
  have inc := (D.mark_bd bd _).mp (out (mem_range_self s))
  apply (index_range D.star W N.E B.E a).mpr
  intro j hj
  rcases (N.ends a j).mp hj with rfl|rfl
  · exact inc hl
  · exact inc hr

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## Brackets -/
section


/-!
# Generic slopes and contacts on a parameter interval

At a nonexceptional value of a real function, every relative neighborhood of
every occurrence contains values strictly above and strictly below it. The
exceptional set is countable even for discontinuous functions. Applying this
to a ratio requires continuity only to keep the denominator of constant sign.

A bracket may contain a whole interval of zeros. Its two endpoint signs
therefore give separate accessible zeros, which need not agree.
-/
@[expose] public section
namespace Tame.Directions
open Set Topology TopologicalSpace

/-- The endpoints are ordered by the signs of `h`, with either parameter order. -/
def Bracket (I : Set ℝ) (g h : ℝ → ℝ) : Prop :=
  ∃ u ∈ I, ∃ v ∈ I, (∀ t ∈ uIcc u v, 0 < g t) ∧ h u < 0 ∧ 0 < h v

/-- All relative local extremum values are among the suprema and infima
of the images of the traces of a countable basis. -/
theorem two_sided_except (I : Set ℝ) (f : ℝ → ℝ) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ I, f t = m →
      ∀ U ∈ 𝓝 t, (∃ u ∈ U ∩ I, f u < m) ∧ (∃ v ∈ U ∩ I, m < f v) := by
  let low := fun U : Set ℝ => sInf (f '' (U ∩ I))
  let high := fun U : Set ℝ => sSup (f '' (U ∩ I))
  have c := countable_countableBasis ℝ
  refine ⟨_, (c.image low).union (c.image high), ?_⟩
  intro m hm t ht he U hU
  obtain ⟨V, hV, htV, hVU⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp hU
  have hmV : m ∈ f '' (V ∩ I) := ⟨t, ⟨htV, ht⟩, he⟩
  constructor
  · by_contra no
    have least : IsLeast (f '' (V ∩ I)) m := by
      refine ⟨hmV, ?_⟩
      rintro _ ⟨u, ⟨hu, huI⟩, rfl⟩
      exact le_of_not_gt fun lt => no ⟨u, ⟨hVU hu, huI⟩, lt⟩
    exact hm (.inl ⟨V, hV, least.csInf_eq⟩)
  · by_contra no
    have greatest : IsGreatest (f '' (V ∩ I)) m := by
      refine ⟨hmV, ?_⟩
      rintro _ ⟨v, ⟨hv, hvI⟩, rfl⟩
      exact le_of_not_gt fun lt => no ⟨v, ⟨hVU hv, hvI⟩, lt⟩
    exact hm (.inr ⟨V, hV, greatest.csSup_eq⟩)

/-- The witnesses can be chosen so the entire intervening interval lies
in any prescribed relative neighborhood of the contact. -/
theorem segments_except {a b : ℝ} (f : ℝ → ℝ) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ Icc a b, f t = m →
      ∀ W ∈ 𝓝[Icc a b] t, ∃ u ∈ Icc a b, ∃ v ∈ Icc a b,
        uIcc u v ⊆ W ∧ f u < m ∧ m < f v := by
  obtain ⟨Bad, hc, H⟩ := two_sided_except (Icc a b) f
  refine ⟨Bad, hc, ?_⟩
  intro m hm t ht he W hW
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp hW
  obtain ⟨⟨u, ⟨hu, huI⟩, lu⟩, ⟨v, ⟨hv, hvI⟩, lv⟩⟩ :=
    H m hm t ht he _ (Metric.ball_mem_nhds t hr)
  rw [Real.ball_eq_Ioo] at hu hv hs
  refine ⟨u, huI, v, hvI, ?_, lu, lv⟩
  exact (subset_inter (ordConnected_Ioo.uIcc_subset hu hv) (uIcc_subset_Icc huI hvI)).trans hs

/-- For every nonexceptional slope, each nonzero contact admits a bracket
on the same half-ray side of the origin. -/
theorem bracket_except {a b : ℝ} {x y : ℝ → ℝ}
    (_cx : ContinuousOn x (Icc a b)) (cy : ContinuousOn y (Icc a b)) :
    ∃ Bad : Set ℝ, Bad.Countable ∧ ∀ m ∉ Bad, ∀ t ∈ Icc a b, x t = m*y t →
      (0 < y t → Bracket (Icc a b) y (fun s => x s - m*y s)) ∧
      (y t < 0 → Bracket (Icc a b) (fun s => -y s) (fun s => x s - m*y s)) := by
  obtain ⟨Bad, hc, H⟩ := segments_except (a := a) (b := b) (fun s => x s / y s)
  refine ⟨Bad, hc, ?_⟩
  intro m hm t ht he
  constructor
  · intro hy
    obtain ⟨u, hu, v, hv, hsgn, lu, lv⟩ :=
      H m hm t ht ((div_eq_iff hy.ne').mpr he) _
        ((cy t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds hy))
    refine ⟨u, hu, v, hv, fun _ hs => hsgn hs, ?_, ?_⟩
    · exact sub_neg.mpr ((div_lt_iff₀ (hsgn left_mem_uIcc)).mp lu)
    · exact sub_pos.mpr ((lt_div_iff₀ (hsgn right_mem_uIcc)).mp lv)
  · intro hy
    obtain ⟨u, hu, v, hv, hsgn, lu, lv⟩ :=
      H m hm t ht ((div_eq_iff hy.ne).mpr he) _
        ((cy t ht).preimage_mem_nhdsWithin (Iio_mem_nhds hy))
    refine ⟨v, hv, u, hu, ?_, ?_, ?_⟩
    · rw [uIcc_comm]
      exact fun _ hs => neg_pos.mpr (hsgn hs)
    · exact sub_neg.mpr ((lt_div_iff_of_neg (hsgn right_mem_uIcc)).mp lv)
    · exact sub_pos.mpr ((div_lt_iff_of_neg (hsgn left_mem_uIcc)).mp lu)

/-- Reverse the sign convention and exchange the endpoints. -/
theorem Bracket.neg {I : Set ℝ} {g h : ℝ → ℝ} (br : Bracket I g h) :
    Bracket I g (fun s => -h s) := by
  obtain ⟨u, hu, v, hv, hg, lu, lv⟩ := br
  exact ⟨v, hv, u, hu, uIcc_comm u v ▸ hg, neg_neg_of_pos lv, neg_pos.mpr lu⟩

/-- The closure of the negative part meets the nonnegative part inside
the bracket. Continuity forces equality at their intersection. -/
theorem Bracket.zero_neg {a b : ℝ} {g h : ℝ → ℝ}
    (br : Bracket (Icc a b) g h) (ch : ContinuousOn h (Icc a b)) :
    ∃ t ∈ Icc a b, 0 < g t ∧ h t = 0 ∧
      t ∈ closure {s | s ∈ Icc a b ∧ 0 < g s ∧ h s < 0} := by
  obtain ⟨u, hu, v, hv, hg, lu, lv⟩ := br
  let N := {s | s ∈ Icc a b ∧ 0 < g s ∧ h s < 0}
  have sub := uIcc_subset_Icc hu hv
  have cover : uIcc u v ⊆ closure N ∪ (Icc a b ∩ h ⁻¹' Ici 0) := by
    intro s hs
    rcases lt_or_ge (h s) 0 with lt | ge
    · exact .inl (subset_closure ⟨sub hs, hg s hs, lt⟩)
    · exact .inr ⟨sub hs, ge⟩
  obtain ⟨t, ht, htN, _, ge⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_uIcc _ _
      isClosed_closure (ch.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      cover ⟨u, left_mem_uIcc, subset_closure ⟨hu, hg u left_mem_uIcc, lu⟩⟩
      ⟨v, right_mem_uIcc, hv, lv.le⟩
  have nonpos : closure N ⊆ Icc a b ∩ h ⁻¹' Iic 0 :=
    closure_minimal (fun _ hs => ⟨hs.1, hs.2.2.le⟩)
      (ch.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  exact ⟨t, sub ht, hg t ht, le_antisymm (nonpos htN).2 ge, htN⟩

/-- The positive part may approach a different zero of the same bracket. -/
theorem Bracket.zero_pos {a b : ℝ} {g h : ℝ → ℝ}
    (br : Bracket (Icc a b) g h) (ch : ContinuousOn h (Icc a b)) :
    ∃ t ∈ Icc a b, 0 < g t ∧ h t = 0 ∧
      t ∈ closure {s | s ∈ Icc a b ∧ 0 < g s ∧ 0 < h s} := by
  simpa only [neg_eq_zero, neg_neg_iff_pos] using br.neg.zero_neg ch.neg

end Tame.Directions
end
end

/-! ## Pyramid -/
section

/-! # Coordinates for a cone on a square -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Terminal HalfSquare
noncomputable section

def pyramid : Set R3 := {p | ‖p.2‖ ≤ p.1 ∧ p.1 ≤ 1}

abbrev Peak := ↥pyramid

def conePoint (b : Box) (t : I) : Peak :=
  ⟨(t.val,t.val • b.val),by
    refine ⟨?_,t.property.2⟩
    change ‖t.val • b.val‖ ≤ t.val
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_right t.property.1 (show ‖b.val‖ ≤ 1 by simpa only [Metric.mem_closedBall,dist_zero_right] using b.property)⟩

abbrev Finite3 (f : Peak → R3) : Prop := Tame.Poly.Writes univ Subtype.val f

end
end WeakSakuma
end
end

/-! ## PeakModel -/
section

/-! # The cone on the square as a compact quotient -/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Terminal HalfSquare
noncomputable section

theorem cone_surj (p : Peak) : ∃ x t, conePoint x t = p := by
  have h : ‖p.val.2‖ ≤ p.val.1 := p.property.1
  have n : 0 ≤ p.val.1 := (norm_nonneg _).trans h
  let t : I := ⟨p.val.1,n,p.property.2⟩
  rcases n.eq_or_lt with e|pos
  · have eq : p.val.2 = 0 := norm_le_zero_iff.mp (h.trans_eq e.symm)
    refine ⟨⟨0,by simp⟩,t,Subtype.ext (Prod.ext rfl ?_)⟩
    change t.val • (0 : Plane) = p.val.2
    rw [smul_zero,eq]
  have ok : p.val.1⁻¹ • p.val.2 ∈ Metric.closedBall (0:Plane) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
    exact h
  refine ⟨⟨_,ok⟩,t,Subtype.ext (Prod.ext rfl ?_)⟩
  exact smul_inv_smul₀ pos.ne' _

theorem cone_eq (x y : Box) (t s : I) :
    conePoint x t = conePoint y s ↔ t = s ∧ (t ≠ 0 → x = y) := by
  constructor
  · intro h
    have e : t = s := Subtype.ext (congrArg (fun z : Peak => z.val.1) h)
    subst s
    refine ⟨rfl,fun nz => Subtype.ext ?_⟩
    have ne : t.val ≠ 0 := fun eq => nz (Subtype.ext eq)
    have k : t.val • x.val = t.val • y.val := congrArg (fun z : Peak => z.val.2) h
    rw [← inv_smul_smul₀ ne x.val,k,inv_smul_smul₀ ne]
  rintro ⟨rfl,imp⟩
  by_cases e : t = 0
  · apply Subtype.ext
    rw [e]
    simp [conePoint]
  rw [imp e]

theorem cone_quotient : IsQuotientMap (fun p : Box × I => conePoint p.1 p.2) := by
  have c : Continuous (fun p : Box × I => conePoint p.1 p.2) :=
    (continuous_snd.subtype_val.prodMk
      (continuous_snd.subtype_val.smul continuous_fst.subtype_val)).subtype_mk _
  refine c.isClosedMap.isQuotientMap c (fun p => ?_)
  obtain ⟨x,t,e⟩ := cone_surj p
  exact ⟨(x,t),e⟩

instance peakCompact : CompactSpace Peak :=
  isCompact_univ_iff.mp (cone_quotient.surjective.range_eq ▸ isCompact_range cone_quotient.continuous)

/-- Homogenize each affine chart of the base on the corresponding cone. -/
theorem cone_form (q : R3) (g : Box → R3) (form : BoxForm g)
    (k : Peak → R3) (ray : ∀ x t, k (conePoint x t) = (1 - t.val) • q + t.val • g x) : Finite3 k := by
  obtain ⟨d,⟨C,hC,h⟩,eq⟩ := form
  have := hC.fintype
  have u := Tame.Poly.Writes.ident (univ : Set Peak) Subtype.val
  apply Tame.Poly.Writes.select
    (fun (a : C) p => (1 - p.val.1) • q + (a.val.linear p.val.2 + p.val.1 • a.val 0))
    (fun a => (((Tame.Poly.Writes.const _ _ 1).sub u.fst).act q).add
      ((u.snd.post a.val.linear.toAffineMap).add (u.fst.act _)))
  intro p _
  obtain ⟨x,t,rfl⟩ := cone_surj p
  have hx : x.val ∈ slab := by
    simpa only [slab,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right] using x.property
  obtain ⟨a,ha,val⟩ := h _ hx
  refine ⟨⟨a,ha⟩,?_⟩
  rw [ray,← eq,val,id_eq,show a x.val = a.linear x.val + a 0 from congrFun a.decomp x.val]
  simp only [conePoint,map_smul,smul_add]

end
end WeakSakuma
end
end

/-! ## FlatSpan -/
section
@[expose] public section
namespace WeakSakuma
open Set Topology
noncomputable section
variable {X : Type} [TopologicalSpace X]
def FlatSpan (q : X → R3) (a : T → X) (U : Set X) : Prop :=
  ∃ e : StandardDisk → X, IsClosedEmbedding e ∧ (∀ s, e (diskBoundary s) = a s) ∧
    (∀ z : StandardDisk, ‖z.val‖ < 1 → e z ∈ U) ∧ FlatCover (range (q ∘ e)) 2

end
end WeakSakuma
end
end

/-! ## FlatCleared -/
section

/-!
# Composing local pushes while keeping finite plane covers

Once pushed off the boundary a point stays off it. Every point still on
the boundary stays fixed throughout the preceding moves.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {q : X → R3} {B C U V : Set X}

def KeepsPlanes (q : X → R3) (g : X → X) : Prop :=
  ∀ S : Set X, FlatCover (q '' S) 2 → FlatCover (q '' (g '' S)) 2

def FlatCleared (q : X → R3) (B C U : Set X) : Prop :=
  ∃ g : X → X, IsClosedEmbedding g ∧ KeepsPlanes q g ∧ EqOn g id C ∧
    ∀ x, g x ∈ B → g x = x ∧ (x ∈ U → x ∈ C)

theorem FlatCleared.mono (h : FlatCleared q B C V) (le : U \ C ⊆ V) : FlatCleared q B C U := by
  obtain ⟨f,e,p,fix,ok⟩ := h
  exact ⟨f,e,p,fix,fun x hx => ⟨(ok x hx).1,fun a => by_contra fun n => n ((ok x hx).2 (le ⟨a,n⟩))⟩⟩

theorem FlatCleared.union (l : FlatCleared q B C U) (r : FlatCleared q B C V) :
    FlatCleared q B C (U ∪ V) := by
  obtain ⟨f,ef,pf,fixf,hf⟩ := l
  obtain ⟨g,eg,pg,fixg,hg⟩ := r
  refine ⟨g ∘ f,eg.comp ef,?_,?_,?_⟩
  · intro S h
    rw [image_comp]
    exact pg _ (pf _ h)
  · intro x hx
    change g (f x) = x
    rw [show f x = x from fixf hx]
    exact fixg hx
  intro x h
  obtain ⟨eq,hr⟩ := hg (f x) h
  have h' : f x ∈ B := eq ▸ (show g (f x) ∈ B from h)
  obtain ⟨same,hl⟩ := hf x h'
  rw [same] at hr
  exact ⟨eq.trans same,fun a => a.elim hl hr⟩

theorem FlatCleared.cover {J : Type} {s : Set J} {A : J → Set X} (fin : s.Finite)
    (part : ∀ j ∈ s, FlatCleared q B C (A j)) : FlatCleared q B C (⋃ j ∈ s, A j) := by
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact ⟨id,.id,fun S h => by simpa using h,fun _ _ => rfl,fun _ _ => ⟨rfl,False.elim⟩⟩
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact (part i (mem_insert i s)).union (ih fun j hj => part j (mem_insert_of_mem i hj))

theorem FlatCleared.push {a : T → X} {f : StandardDisk → X}
    (h : FlatCleared q Uᶜ (range a) Uᶜ)
    (ef : IsClosedEmbedding f) (edge : ∀ s, f (diskBoundary s) = a s)
    (planes : FlatCover (range (q ∘ f)) 2) : FlatSpan q a U := by
  obtain ⟨g,eg,keep,fix,out⟩ := h
  refine ⟨g ∘ f,eg.comp ef,?_,?_,?_⟩
  · intro s
    rw [comp_apply,edge]
    exact fix (mem_range_self s)
  · intro z hz
    by_contra he
    obtain ⟨eq,s⟩ := out (f z) he
    obtain ⟨t,et⟩ := s (eq ▸ (show g (f z) ∈ Uᶜ from he))
    have e : diskBoundary t = z := ef.injective ((edge t).trans et)
    rw [← e,diskBoundary,diskPoint_norm] at hz
    simp at hz
  rw [range_comp,range_comp]
  rw [range_comp] at planes
  exact keep _ planes

end
end WeakSakuma
end
end

/-! ## FlatDescent -/
section

/-!
# Descent preserving finite plane covers

We can triangulate the projection anew at every level. The replacement
bands satisfy the same plane condition as the unmodified part.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Position Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U}

namespace Position
theorem Mesh.descend_flat (M : Mesh q D) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U) :
    FlatSpan q a U := by
  obtain ⟨E,protect,v,gen,lin⟩ := M.position two cq loc home op
  obtain ⟨u,inj⟩ := disk_orientation M.coord
  have data := Mesh.collision_data inj protect loc gen lin
  have t := AtMostTwo.proj two E.emb.injective
  obtain ⟨a,b,seg⟩ := data.pieces_exist
  let R : Decomposition M.K v M.W (doubleCoords M.coord E.shadow) := ⟨data,a,b,seg⟩
  obtain ⟨G,field⟩ := R.field_exists inj
  obtain ⟨L,inst,γ,η,pair,sep,locus⟩ := R.capped inj field protect t
  refine flat_resolve pair sep locus ?_ E.continuous E.edge E.inside
    (affine_planes v M.coord lin fun z => M.dim _ (M.coord z).property)
  intro i
  obtain ⟨g,flat⟩ := field.flat_germ inj lin (pair i)
  exact g.flat_local flat home op loc E.continuous t (pair i)

end Position

theorem flat_step (D : Upstairs p a U) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (ia : Injective a) (out : ∀ s, a s ∉ U) (lines : FlatCover (range (q ∘ a)) 1)
    (planes : FlatCover (range (q ∘ D.shadow)) 2) : FlatSpan q a U := by
  have edge : (q ∘ D.shadow) ∘ diskBoundary = q ∘ a := funext fun s => congrArg q (D.edge s)
  obtain ⟨T⟩ := Position.flat_disk (cq.comp D.continuous) (local_comp D.continuous D.locally loc)
    planes (by rw [edge]; exact lines)
  obtain ⟨M⟩ := TriangleMap.mesh (q:=q) (D:=D) T two ia out
  exact M.descend_flat two cq loc home op

end
end WeakSakuma
end
end

/-! ## PLLoose -/
section

/-!
# From a marked PL face to an exterior square

The parametrization of the face gives a square with the required rim
as a set. Its open square misses that rim by injectivity.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function HalfSquare Metric
noncomputable section

theorem PLFace.loose {X : Type} [TopologicalSpace X] {q : X → R3} {U B W : Set X}
    (h : PLFace q U B) (sub : U \ B ⊆ W) : LooseDisk q B W := by
  classical
  obtain ⟨f,ef,rf,bf,d,fd,ed⟩ := h
  let box (x : ↥slab) : Box := ⟨x.val,by
    rw [mem_closedBall,dist_zero_right]
    exact x.property⟩
  let g (x : Plane) := if hx : x ∈ slab then f (box ⟨x,hx⟩) else f (edge (square 0))
  have eq (x : Plane) (hx : x ∈ slab) : g x = f (box ⟨x,hx⟩) := dif_pos hx
  have proj (x : Plane) (hx : x ∈ slab) : d x = q (g x) := by
    rw [eq x hx]
    exact ed (box ⟨x,hx⟩)
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_restrict,
      show slab.domRestrict g = f ∘ box from funext fun x => eq _ x.property]
    exact ef.continuous.comp (continuous_subtype_val.subtype_mk _)
  · intro x hx y hy e
    rw [eq x hx,eq y hy] at e
    exact congrArg (fun z : Box => z.val) (ef.injective e)
  · exact fd.congr (fun x hx => proj x hx)
  · have rim_eq : g ∘ rim = (f ∘ edge) ∘ square :=
      funext fun s => eq _ (rim_norm s).le
    rw [rim_eq,square.surjective.range_comp,bf]
  intro x hx
  rw [eq x hx.le]
  apply sub
  rw [← rf,← bf]
  refine ⟨mem_range_self _,?_⟩
  rintro ⟨r,er⟩
  have e : r.val = x := congrArg (fun z : Box => z.val) (ef.injective er)
  have unit : ‖r.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using r.property
  exact hx.ne ((congrArg norm e).symm.trans unit)

end
end WeakSakuma.Terminal
end
end

/-! ## FlatLoose -/
section

/-!
# Realizing a spanning disk in finitely many planes

Mark the original polygonal boundary in an affine triangulation of the
disk. The face bounded by this cycle admits a PL square parametrization.
Composing it with the original embedding retains the exterior constraint.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial Terminal
noncomputable section

theorem loose_of_marked {γ : T → StandardDisk} {f : StandardDisk → R3} {a : T → R3} {U : Set R3}
    (ef : IsClosedEmbedding f) (em : IsClosedEmbedding γ) (planes : FlatCover (range f) 2)
    (bd : FlatCover (range (f ∘ diskBoundary)) 1) (rimEq : f ∘ γ = a)
    (inside : ∀ z, z ∉ range γ → f z ∈ U) (lines : FiniteHulls (range a) 2) :
    LooseDisk id (range a) U := by
  obtain ⟨D,v,lin⟩ := disk_marked (γ := γ) ef.isEmbedding planes bd (by rw [rimEq]; exact lines)
  obtain ⟨N⟩ := numbered D.star D.star_nonempty
  obtain ⟨A,h⟩ := D.disk_piece N em (.inl ef.injective) lin
  let S := D.mark ⁻¹' N.cells A
  have sub : S \ range γ ⊆ f ⁻¹' U := fun z hz => inside z hz.2
  obtain ⟨g,cg,ig,form,bd,allow⟩ := h.loose sub
  refine ⟨f ∘ g,ef.continuous.comp_continuousOn cg,ef.injective.injOn.comp ig (mapsTo_univ _ _),
    form,?_,allow⟩
  rw [comp_assoc,range_comp,bd,← range_comp,rimEq]

theorem FlatSpan.loose {a : T → R3} {U : Set R3} (H : FlatSpan id a U)
    (lines : FiniteHulls (range a) 2) : LooseDisk id (range a) U := by
  obtain ⟨f,ef,edge,inside,planes⟩ := H
  have rimEq : f ∘ diskBoundary = a := funext edge
  refine loose_of_marked ef (boundary_emb.continuous.isClosedEmbedding boundary_emb.injective)
    planes (by rw [rimEq]; exact lines.flat_cover) rimEq ?_ lines
  intro z hz
  obtain ⟨⟨s,t⟩,rfl⟩ := diskPoint_surjective z
  have pos : 0 < t.val := t.property.1.lt_of_ne fun eq =>
    hz ⟨s,by rw [show t = 0 from Subtype.ext eq.symm]; rfl⟩
  exact inside _ (by rw [diskPoint_norm]; exact sub_lt_self _ pos)

end
end WeakSakuma
end
end

/-! ## FlatTerminal -/
section

/-!
# A single spanning disk on the terminal boundary

Minimize one filling in the boundary triangles. Affineness on the tower
simplices puts its projection in finitely many planes, independently of
the parametrization of the disk.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

include D in
theorem flat_boundary (cf : Continuous F)
    (em : IsClosedEmbedding H.curve) (sub : range H.curve ⊆ H.interiorSetᶜ)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∃ g : StandardDisk → H.B.X, IsClosedEmbedding g ∧
      (∀ s, g (diskBoundary s) = H.curve s) ∧
      FlatCover (range ((P.e ∘ H.r.q) ∘ g)) 2 := by
  obtain ⟨N⟩ := numbered D.star D.asLoop.star_nonempty
  obtain ⟨L,thin,fill⟩ := D.surface_data N cf sub charts
  obtain ⟨A,h⟩ := D.asLoop.pl_piece N em thin fill (q := 0) (w := 0) (.inr rfl) (by simp)
  obtain ⟨g,eg,rg,bg⟩ := FlatLoop.prescribe em h
  refine ⟨g,eg,bg,?_⟩
  obtain ⟨v,hv⟩ := D.project_cells
  refine affine_planes v (fun z => D.e.symm (g z)) (fun z => ?_) (fun z => ?_)
  · have h := hv (D.e.symm (g z))
    rw [Homeomorph.apply_symm_apply] at h
    exact h
  have h := mem_range_self (f := g) z
  rw [rg] at h
  obtain ⟨_,t,_,k⟩ := h
  apply le_trans _ (le_of_eq ((ncard_coe_finset _).trans (N.T t).property.1))
  exact ncard_le_ncard fun i hi => k ((D.in_star_iff (g z) i).mpr hi)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## FlatTower -/
section

/-!
# Disk surgery by induction on surviving patch coincidences

At a full stage with a connected double cover, lift the disk and use
its image as the next stage. The cover breaks at least one surviving
coincidence. Apply the induction hypothesis to that smaller set, then
perform the ordinary flat surgery as the disk comes back down. At a
stage admitting no such cover, use the terminal disk directly.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Radial
noncomputable section

namespace Presentation
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}

set_option maxHeartbeats 2000000 in
theorem flat_tower_of_lines (P : Presentation F R) (cf : Continuous F)
    (poly : FlatCover (range (slope F m)) 1) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (sub : range f ⊆ exterior F R)
    (top : ∀ H : P.Rise f, FlatSpan (P.e ∘ H.r.q) H.curve H.interiorSet) :
    FlatSpan id (slope F m) (F '' Tube)ᶜ := by
  obtain ⟨g,cg,down⟩ := P.coordinates h.cont sub
  obtain ⟨n,⟨L⟩⟩ := StarGraph.exists_of_three (K := P.K) (a := 1/8) cg
    (by norm_num) (by norm_num) P.dim
  let _ : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  let _ : ContractibleSpace ↥L.block := L.contractible cg
  let l := L.graph ∘ diskBoundary
  have base (s) : P.e (L.stage.f (l s)) = slope F m s := (down _).trans (h.boundary s)
  have inj : Injective (L.stage.f ∘ l) := fun {s t} e =>
    em.injective ((base s).symm.trans ((congrArg P.e e).trans (base t)))
  have out (s) : L.stage.f (l s) ∉ P.openPart := by
    intro e
    exact e.2 ((base s).symm ▸ slope_in F m s)
  let C := coincidences (imageStage L.stage) L.cell
  have conn : ∀ i, IsPreconnected (C i) := L.cell_coincidences L.inter_preconnected
  have disk (B : Stage ↥L.block) (full : Full B) (tr : Tracks C B) (r : Projection L.stage B) :
      FlatSpan (P.e ∘ r.q) (B.f ∘ l) (regularPart r.q P.openPart) := by
    induction count : (alive C B).card using Nat.strong_induction_on generalizing B with
    | ind k ih =>
      by_cases next : ∃ p : ConnectedCover B.X, p.Two
      case neg =>
        exact top ⟨g,cg,down,n,L,B,⟨full,fun p two => next ⟨p,two⟩,tr⟩,r⟩
      obtain ⟨p,two⟩ := next
      obtain ⟨w,cw,proj⟩ := contractible_lift p.cov p.onto B.f B.cf
      let W : Stage ↥L.block := { X := p.E, f := w, cf := cw }
      let A := imageStage W
      let rise : Ascent B A :=
        ⟨p,Subtype.val,continuous_subtype_val,Subtype.val_injective,proj,full⟩
      let v : A.X → B.X := p.q ∘ Subtype.val
      have cv : Continuous v := p.cov.continuous.comp continuous_subtype_val
      let s : Projection L.stage A := ⟨r.q ∘ v,r.cont.comp cv,
        fun x => (congrArg r.q (proj x)).trans (r.proj x)⟩
      obtain ⟨d,ed,bd,od,fd⟩ := ih _ ((tr.decrease conn rise).trans_eq count) A
        (imageStage_full W) (tr.up conn rise) s rfl
      have li := L.locally_injective full tr r
      have reg := regularPart_down r.cont li cv P.openPart
      have eu : IsClosedEmbedding (Subtype.val : A.X → p.E) :=
        (isCompact_range cw).isClosed.isClosedEmbedding_subtypeVal
      let up : Upstairs p (B.f ∘ l) (regularPart r.q P.openPart) := {
        d := Subtype.val ∘ d
        emb := eu.comp ed
        edge := fun z => (congrArg v (bd z)).trans (proj _)
        inside := fun z hz => reg (od z hz) }
      obtain ⟨ia,oa⟩ := rim_at_level r l P.openPart inj out
      have rim : (P.e ∘ r.q) ∘ (B.f ∘ l) = slope F m := funext fun z =>
        (congrArg P.e (r.proj (l z))).trans (base z)
      have loc : IsLocalHomeomorphOn (P.e ∘ r.q) (regularPart r.q P.openPart) :=
        (P.euclidean cf).comp (fun _ h => h.2) (fun _ h => h.1)
      exact flat_step (q := P.e ∘ r.q) up two (P.emb.continuous.comp r.cont)
        (li.comp_left P.emb.injective) loc (regularPart_open r.cont (P.op cf)) ia oa
        (by rw [rim]; exact poly) fd
  let r : Projection L.stage (imageStage L.stage) :=
    ⟨Subtype.val,continuous_subtype_val,fun _ => rfl⟩
  obtain ⟨d,ed,bd,od,fd⟩ := disk _ (imageStage_full _) (tracks_initial _ _ L.cell_cover) r
  have eg : IsEmbedding (P.e ∘ r.q) := P.emb.comp IsEmbedding.subtypeVal
  refine ⟨P.e ∘ r.q ∘ d,(eg.comp ed.isEmbedding).continuous.isClosedEmbedding
    (eg.injective.comp ed.injective),?_,fun z hz => (od z hz).1.2,fd⟩
  intro s
  exact (congrArg (P.e ∘ r.q) (bd s)).trans (base s)

end Presentation
end
end WeakSakuma
end
end

/-! ## PeakFlat -/
section

/-!
# Planar covers under finite affine formulas on the pyramid

Use the same finite family argument for a projected graph and for a
map on the pyramid. The affine inverse formulas apply up to the boundary
since the pyramid is the closure of its interior.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Filter
noncomputable section

open Tame.Poly
namespace Finite3
variable {f : Peak → R3}

theorem flat_image (h : Finite3 f) {S : Set Peak}
    (flat : FlatCover (Subtype.val '' S : Set R3) 2) : FlatCover (f '' S) 2 := by
  exact flat.select_affine (h.mono (subset_univ _))

private theorem pyramid_regular : closure (interior pyramid) = pyramid := by
  have cv : Convex ℝ pyramid := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
    constructor
    · change ‖a • x.2 + b • y.2‖ ≤ a * x.1 + b * y.1
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    change a * x.1 + b * y.1 ≤ 1
    exact (add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')).trans
      hab.le
  have ne : (interior pyramid).Nonempty := by
    let U : Set R3 := {p | ‖p.2‖ < p.1 ∧ p.1 < 1}
    have op : IsOpen U := (isOpen_lt continuous_snd.norm continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
    have sub : U ⊆ pyramid := fun _ h => ⟨h.1.le,h.2.le⟩
    exact ⟨(1/2,0),interior_maximal sub op (by norm_num [U])⟩
  have cl : IsClosed pyramid := (isClosed_le continuous_snd.norm continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)
  rw [cv.closure_interior_eq_closure_of_nonempty_interior ne,cl.closure_eq]

theorem flat_preimage (h : Finite3 f) (cf : Continuous f) (inj : Injective f)
    {S : Set Peak} (flat : FlatCover (f '' S) 2) :
    FlatCover (Subtype.val '' S : Set R3) 2 := by
  let g : R3 → R3 := extend Subtype.val f 0
  have eq (p : Peak) : g p.val = f p := Subtype.val_injective.extend_apply _ _ p
  have form := inverse_map (k := g) h (fun p _ => eq p)
  rw [image_univ,Subtype.range_val] at form
  have c : ContinuousOn g pyramid := by
    rw [continuousOn_iff_continuous_domRestrict,show pyramid.domRestrict g = f from funext eq]
    exact cf
  have i : InjOn g pyramid := by
    intro a ha b hb e
    exact congrArg Subtype.val (inj ((eq ⟨a,ha⟩).symm.trans (e.trans (eq ⟨b,hb⟩))))
  obtain ⟨A,fin,w⟩ := Tame.Poly.inverse form c i pyramid_regular.ge
  apply flat.select_affine
  exact ⟨A,fin,fun p _ => by simpa only [eq p,id_eq] using w p.val p.property⟩

end Finite3
end
end WeakSakuma
end
end

/-! ## PeakClear -/
section

/-!
# Clearing one unmarked open star

Moving height halfway to one is affine, leaves the opposite face
fixed and sends every other point into the interior.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section
variable {X : Type} [TopologicalSpace X] {q : X → R3} {B C U : Set X}
  {j : Peak → X} {r : Peak → Peak} {g : X → X}

theorem peak_preserves (fj : Finite3 (q ∘ j)) (cj : Continuous (q ∘ j))
    (ij : Injective (q ∘ j)) (fr : Finite3 (Subtype.val ∘ r))
    (inside : ∀ p, g (j p) = j (r p)) (outside : ∀ x, x ∉ interior (range j) → g x = x) :
    KeepsPlanes q g := by
  intro S h
  have flat : FlatCover ((q ∘ j) '' (j ⁻¹' S)) 2 :=
    h.mono (by rintro _ ⟨p,hp,rfl⟩; exact ⟨j p,hp,rfl⟩)
  have p := fr.flat_image (fj.flat_preimage cj ij flat)
  rw [image_comp] at p
  apply (h.union (fj.flat_image p)).mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  by_cases a : x ∈ range j
  · obtain ⟨u,rfl⟩ := a
    rw [inside]
    exact .inr ⟨r u,⟨u,hx,rfl⟩,rfl⟩
  rw [outside x (fun b => a (interior_subset b))]
  exact .inl ⟨x,hx,rfl⟩

theorem peak_clear [T2Space X] (ej : IsEmbedding j) (fj : Finite3 (q ∘ j))
    (cj : Continuous (q ∘ j)) (ij : Injective (q ∘ j))
    (side : ∀ p, ‖p.val.2‖ < p.val.1 → j p ∉ B)
    (star : ∀ p, j p ∈ U ↔ p.val.1 < 1)
    (int : U ⊆ interior (range j)) (avoid : Disjoint U C) :
    FlatCleared q B C U := by
  let r : Peak → Peak := fun p => ⟨((p.val.1+1)/2,p.val.2),
    p.property.1.trans (by
      rw [le_div_iff₀ zero_lt_two,mul_two]
      exact add_le_add le_rfl p.property.2),by
      rw [div_le_iff₀ zero_lt_two,mul_two]
      exact add_le_add p.property.2 le_rfl⟩
  have cr : Continuous r :=
    ((continuous_subtype_val.fst.add continuous_const).div_const _ |>.prodMk
      continuous_subtype_val.snd).subtype_mk _
  have ir : Injective r := by
    intro p w h
    have t : (p.val.1+1)/2 = (w.val.1+1)/2 := congrArg (fun x : Peak => x.val.1) h
    exact Subtype.ext (Prod.ext (add_right_cancel ((div_left_inj₀ two_ne_zero).mp t)) (congrArg (fun x : Peak => x.val.2) h : (r p).val.2 = (r w).val.2))
  have fr : Finite3 (Subtype.val ∘ r) := by
    have w := Tame.Poly.Writes.ident (univ : Set Peak) Subtype.val
    apply (((w.fst.add (Tame.Poly.Writes.const _ _ 1)).mul (1/2)).prod w.snd).congr
    intro p _
    exact Prod.ext (by change 1/2*(p.val.1+1) = (p.val.1+1)/2; rw [one_div,inv_mul_eq_div]) rfl
  have fixed (p) (h : j p ∉ U) : r p = p := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (p.val.1+1)/2 = p.val.1
    rw [le_antisymm p.property.2 (le_of_not_gt (mt (star p).mpr h)),add_self_div_two]
  obtain ⟨g,eg,inside,outside⟩ := BoundaryPush.extend_box ej cr ir
    (fun p hp => fixed p (fun h => hp (int h)))
  have stays (x) (h : x ∉ U) : g x = x := by
    by_cases a : x ∈ range j
    · obtain ⟨p,rfl⟩ := a
      rw [inside,fixed p h]
    exact outside x (fun hx => a (interior_subset hx))
  refine ⟨g,eg,peak_preserves fj cj ij fr inside outside,
    fun x hx => stays x (fun h => disjoint_left.mp avoid h hx),?_⟩
  intro x hx
  have off : x ∉ U := by
    intro mem
    obtain ⟨p,rfl⟩ := interior_subset (int mem)
    rw [inside] at hx
    exact side (r p) (p.property.1.trans_lt (left_lt_add_div_two.mpr ((star p).mp mem))) hx
  exact ⟨stays x off,fun h => (off h).elim⟩

end
end WeakSakuma
end
end

/-! ## SecureBracket -/
section


/-!
# Persistence of a bracket under a small change of slope

Compactness controls the distance from the origin along the whole parameter
interval. Strict endpoint signs give an independent tolerance for the slope.
-/
@[expose] public section
namespace Tame.Directions
open Set

variable {a b : ℝ} {g h : ℝ → ℝ}

/-- The same two endpoints witness a bracket for all nearby slopes. Only
`g` needs to be continuous, since `h` is tested at those endpoints alone. -/
theorem Bracket.secure (br : Bracket (Icc a b) g h) (cg : ContinuousOn g (Icc a b))
    (_ch : ContinuousOn h (Icc a b)) :
    ∃ δ > 0, ∃ ε > 0, ∀ k : ℝ, |k| < ε →
      Bracket (Icc a b) (fun t => g t - δ) (fun t => h t - k*g t) := by
  obtain ⟨u, hu, v, hv, hg, hn, hp⟩ := br
  obtain ⟨d, hd, hlow⟩ :=
    isCompact_uIcc.exists_forall_le' (cg.mono (uIcc_subset_Icc hu hv)) hg
  obtain ⟨δ, hδ, hδd⟩ := exists_between hd
  have gu := hg u left_mem_uIcc
  have gv := hg v right_mem_uIcc
  have tol : 0 < min (-(h u / g u)) (h v / g v) :=
    lt_min (neg_pos.mpr (div_neg_of_neg_of_pos hn gu)) (div_pos hp gv)
  refine ⟨δ, hδ, _, tol, ?_⟩
  intro k hk
  obtain ⟨ku, kv⟩ := lt_min_iff.mp hk
  refine ⟨u, hu, v, hv, fun t ht => sub_pos.mpr (hδd.trans_le (hlow t ht)), ?_, ?_⟩
  · apply sub_neg.mpr
    apply (div_lt_iff₀ gu).mp
    simpa only [neg_neg] using (abs_lt.mp ku).1
  · exact sub_pos.mpr ((lt_div_iff₀ gv).mp (abs_lt.mp kv).2)

/-- On the opposite half-ray the change of slope is still measured using `g`. -/
theorem Bracket.secure_neg (br : Bracket (Icc a b) (fun t => -g t) h)
    (cg : ContinuousOn g (Icc a b)) (ch : ContinuousOn h (Icc a b)) :
    ∃ δ > 0, ∃ ε > 0, ∀ k : ℝ, |k| < ε →
      Bracket (Icc a b) (fun t => -g t - δ) (fun t => h t - k*g t) := by
  obtain ⟨δ, hδ, ε, hε, H⟩ := br.secure cg.neg ch
  refine ⟨δ, hδ, ε, hε, fun k hk => ?_⟩
  simpa only [neg_mul_neg] using H (-k) (by rwa [abs_neg])

end Tame.Directions
end
end

/-! ## SlopeIntervals -/
section


/-!
In a chart missing the negative horizontal ray, opposite directions have equal
slopes x/y on opposite sides of y = 0.  We use the connected components only
to fill intervals of slopes.  This does not require a continuous angle lift.
-/

@[expose] public section
namespace Tame.Directions

open Set

theorem avoid_countable {a b : ℝ} (h : a < b) {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ r, a < r ∧ r < b ∧ r ∉ Bad := by
  have hd : Dense (⋂ s ∈ Bad, ({s} : Set ℝ)ᶜ) :=
    dense_biInter_of_isOpen (fun _ _ => isClosed_singleton.isOpen_compl)
      bad (fun s _ => dense_compl_singleton s)
  obtain ⟨r, ⟨ha, hb⟩, hr⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr h)
  exact ⟨r, ha, hb, fun hbad => (mem_iInter₂.mp hr r hbad) rfl⟩

variable {X : Type*}

/-- If every line has a point strictly to its left, some upper slope lies
strictly below a lower slope. Otherwise a supremum gives a supporting line. -/
private theorem crossing_slopes (x y : X → ℝ) (pos : ∀ t, y t = 0 → 0 < x t)
    (cross : ∀ r : ℝ, ∃ z, x z - r * y z < 0)
    (neg : ∃ z, y z < 0) (posY : ∃ z, 0 < y z) :
    ∃ u v, 0 < y u ∧ y v < 0 ∧ x u / y u < x v / y v := by
  by_contra h
  let L : Set ℝ := {r | ∃ z, y z < 0 ∧ x z / y z = r}
  have upper (u : X) (hu : 0 < y u) : x u / y u ∈ upperBounds L := by
    rintro _ ⟨z, hz, rfl⟩
    exact le_of_not_gt fun lt => h ⟨u, z, hu, hz, lt⟩
  obtain ⟨v, hv⟩ := neg
  obtain ⟨u, hu⟩ := posY
  have ne : L.Nonempty := ⟨_, v, hv, rfl⟩
  have bd : BddAbove L := ⟨_, upper u hu⟩
  obtain ⟨z, hz⟩ := cross (sSup L)
  apply (sub_lt_zero.mp hz).not_ge
  rcases lt_trichotomy (y z) 0 with hn | he | hp
  · exact (div_le_iff_of_neg hn).mp (le_csSup bd ⟨z, hn, rfl⟩)
  · simpa [he] using (pos z he).le
  · exact (le_div_iff₀ hp).mp (csSup_le ne (upper z hp))

variable [TopologicalSpace X]

/-- Before an upper point can reach the horizontal axis or a larger slope
in its component, every intermediate slope must occur on the upper side. -/
private theorem upper_between (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (pos : ∀ t, y t = 0 → 0 < x t) (t z : X) (conn : z ∈ connectedComponent t)
    (ht : 0 < y t) (r : ℝ) (lt : x t / y t < r) (hz : y z ≤ 0 ∨ r < x z / y z) :
    ∃ w, 0 < y w ∧ x w / y w = r := by
  by_contra h
  let A : Set X := {w | 0 < y w ∧ x w < r * y w}
  let B : Set X := {w | y w < 0 ∨ r * y w < x w}
  have cr : Continuous (fun w => r * y w) := continuous_const.mul cy
  have oa : IsOpen A := (isOpen_lt continuous_const cy).inter (isOpen_lt cx cr)
  have ob : IsOpen B := (isOpen_lt cy continuous_const).union (isOpen_lt cr cx)
  have below (w : X) (hw : y w ≤ 0) : w ∈ B := by
    rcases hw.eq_or_lt with he | hn
    · exact Or.inr (by simpa [he] using pos w he)
    · exact Or.inl hn
  have cover : connectedComponent t ⊆ A ∪ B := by
    intro w _
    rcases le_or_gt (y w) 0 with hn | hp
    · exact Or.inr (below w hn)
    rcases lt_trichotomy (x w) (r * y w) with hl | he | hg
    · exact Or.inl ⟨hp, hl⟩
    · exact (h ⟨w, hp, (div_eq_iff hp.ne').mpr he⟩).elim
    · exact Or.inr (Or.inr hg)
  have bz : z ∈ B := by
    rcases le_or_gt (y z) 0 with hn | hp
    · exact below z hn
    · exact Or.inr ((lt_div_iff₀ hp).mp (hz.resolve_left hp.not_ge))
  obtain ⟨w, _, ⟨hw, hw'⟩, hn | hg⟩ := isPreconnected_connectedComponent A B oa ob cover
    ⟨t, mem_connectedComponent, ht, (div_lt_iff₀ ht).mp lt⟩ ⟨z, conn, bz⟩
  · exact hw.asymm hn
  · exact hw'.asymm hg

/-- Vary an upper slope within a strict bound to avoid a countable set. -/
private theorem upper_avoid (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (pos : ∀ t, y t = 0 → 0 < x t)
    (varies : ∀ t r, ∃ z ∈ connectedComponent t, x z ≠ r * y z)
    (u : X) (hu : 0 < y u) (d : ℝ) (hd : x u / y u < d)
    {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ w, 0 < y w ∧ x w / y w < d ∧ x w / y w ∉ Bad := by
  obtain ⟨z, hz, diff⟩ := varies u (x u / y u)
  suffices ∃ r, r < d ∧ r ∉ Bad ∧ ∃ w, 0 < y w ∧ x w / y w = r by
    obtain ⟨_, hr, good, w, hw, rfl⟩ := this
    exact ⟨w, hw, hr, good⟩
  rcases le_or_gt (y z) 0 with hn | hp
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable hd bad
    exact ⟨r, hr', good, upper_between x y cx cy pos u z hz hu r hr (Or.inl hn)⟩
  have ne : x z / y z ≠ x u / y u := fun h => diff ((div_eq_iff hp.ne').mp h)
  rcases lt_or_gt_of_ne ne with lower | higher
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable lower bad
    have rev := connectedComponent_eq_iff_mem.mp (connectedComponent_eq_iff_mem.mpr hz).symm
    exact ⟨r, hr'.trans hd, good, upper_between x y cx cy pos z u rev hp r hr (Or.inr hr')⟩
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable (lt_min hd higher) bad
    exact ⟨r, (lt_min_iff.mp hr').1, good, upper_between x y cx cy pos u z hz hu r hr
      (Or.inr (lt_min_iff.mp hr').2)⟩

/-- In a horizontal chart with at most two components, a strict crossing of
every line and variation on each component force opposite rays even after
discarding countably many slopes. -/
theorem opposite_slopes (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (e : X) (ey : y e = 0) (pos : ∀ t, y t = 0 → 0 < x t)
    (few : ∀ u v : X, connectedComponent e = connectedComponent u ∨
      connectedComponent e = connectedComponent v ∨ connectedComponent u = connectedComponent v)
    (varies : ∀ t r, ∃ z ∈ connectedComponent t, x z ≠ r * y z)
    (cross : ∀ r : ℝ, ∃ z, x z - r * y z < 0)
    (neg : ∃ z, y z < 0) (posY : ∃ z, 0 < y z) {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ u v : X, 0 < y u ∧ y v < 0 ∧ x u / y u = x v / y v ∧ x u / y u ∉ Bad := by
  have pos' (t : X) (ht : -y t = 0) : 0 < x t := pos t (neg_eq_zero.mp ht)
  have varies' (t : X) (r : ℝ) : ∃ z ∈ connectedComponent t, x z ≠ r * -y z := by
    simpa only [mul_neg, neg_mul] using varies t (-r)
  obtain ⟨a, b, ha, hb, ab⟩ := crossing_slopes x y pos cross neg posY
  obtain ⟨u, hu, ub, goodU⟩ := upper_avoid x y cx cy pos varies a ha _ ab bad
  obtain ⟨v, hv, vu, goodV⟩ := upper_avoid x (fun i => -y i) cx cy.neg pos' varies'
    b (neg_pos.mpr hb) (-(x u / y u)) (by simpa only [div_neg] using neg_lt_neg ub)
    (bad.image (fun s => -s))
  rw [div_neg] at vu
  rcases few u v with eu | ev
  · obtain ⟨w, hw, eq⟩ := upper_between x y cx cy pos u e
      (connectedComponent_eq_iff_mem.mp eu) hu _ (neg_lt_neg_iff.mp vu) (Or.inl ey.le)
    refine ⟨w, v, hw, neg_pos.mp hv, eq, ?_⟩
    rw [eq]
    exact fun h => goodV ⟨_, h, (div_neg _).symm⟩
  · have witness : ∃ z ∈ connectedComponent v, 0 ≤ y z := by
      rcases ev with ev | uv
      · exact ⟨e, connectedComponent_eq_iff_mem.mp ev, ey.ge⟩
      · exact ⟨u, connectedComponent_eq_iff_mem.mp uv, hu.le⟩
    obtain ⟨z, hz, hz'⟩ := witness
    obtain ⟨w, hw, eq⟩ := upper_between x (fun i => -y i) cx cy.neg pos' v z hz hv
      (-(x u / y u)) (by rwa [div_neg]) (Or.inl (neg_nonpos.mpr hz'))
    rw [div_neg, neg_inj] at eq
    exact ⟨u, w, hu, neg_pos.mp hw, eq.symm, goodU⟩

end Tame.Directions
end
end

/-! ## SurroundMargin -/
section


/-!
# Stability of surrounding under displacement of the center

For a fixed set of points, the centers admitting a supporting line form a
closed set. Project the closed incidence relation along the compact space
of unit normals. Neither compactness nor continuity of the family is needed.
-/
@[expose] public section
namespace Tame.Directions
open Set

theorem surround_margin {T : Type*} (g h : T → ℝ)
    (sur : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∃ z, a*g z + b*h z < 0) :
    ∃ ε > 0, ∀ x y : ℝ, |x| < ε → |y| < ε →
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∃ z, a*(g z - x) + b*(h z - y) < 0 := by
  let E := Metric.sphere (0 : ℝ × ℝ) 1
  letI : CompactSpace E := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := (ℝ × ℝ) × ↥E
  let Bad := ⋂ z : T, {p : X | 0 ≤
    p.2.val.1 * (g z - p.1.1) + p.2.val.2 * (h z - p.1.2)}
  have c : Continuous (fun p : X => p.2.val) := continuous_snd.subtype_val
  have closed : IsClosed Bad :=
    isClosed_iInter fun z => isClosed_le continuous_const
      ((c.fst.mul (continuous_const.sub continuous_fst.fst)).add
        (c.snd.mul (continuous_const.sub continuous_fst.snd)))
  have good : (0 : ℝ × ℝ) ∈ (Prod.fst '' Bad)ᶜ := by
    rintro ⟨⟨p,w⟩,hw,hp⟩
    change p = 0 at hp
    subst p
    have ne : w.val.1 ≠ 0 ∨ w.val.2 ≠ 0 := by
      by_contra! h0
      have eq : w.val = 0 := Prod.ext h0.1 h0.2
      have hn : ‖w.val‖ = 1 := by simp [E]
      simp [eq] at hn
    obtain ⟨z,hz⟩ := sur _ _ ne
    have hb := mem_iInter.mp hw z
    change 0 ≤ w.val.1 * (g z - 0) + w.val.2 * (h z - 0) at hb
    exact hz.not_ge (by simpa using hb)
  obtain ⟨ε, hε, ball⟩ := Metric.isOpen_iff.mp
    (isClosedMap_fst_of_compactSpace Bad closed).isOpen_compl 0 good
  refine ⟨ε, hε, ?_⟩
  intro x y hx hy a b hab
  have p : (x,y) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using And.intro hx hy
  have ne : (a,b) ≠ (0 : ℝ × ℝ) :=
    fun eq => hab.elim (fun ha => ha (congrArg Prod.fst eq)) (fun hb => hb (congrArg Prod.snd eq))
  have hp : 0 < ‖(a,b)‖ := norm_pos_iff.mpr ne
  have unit : ‖(a,b)‖⁻¹ • (a,b) ∈ E := by
    change dist (‖(a,b)‖⁻¹ • (a,b)) (0 : ℝ × ℝ) = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  by_contra! no
  apply ball p
  refine ⟨((x,y),⟨_,unit⟩), mem_iInter.mpr (fun z => ?_),rfl⟩
  change 0 ≤ ‖(a,b)‖⁻¹ * a * (g z - x) + ‖(a,b)‖⁻¹ * b * (h z - y)
  simpa only [mul_add, ← mul_assoc] using mul_nonneg (inv_nonneg.mpr hp.le) (no z)

end Tame.Directions
end
end

/-! ## VertexLink -/
section

/-! # The link of a vertex in the terminal triangulation -/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation) (v : D.V)

abbrev Neighbor := LinkVertex D.star v

def linkMark (x : ↥(D.opposite v)) : Set (D.Neighbor v) :=
  {i | x.val ∈ D.star i.val}

abbrev linkProjection (x : ↥(D.opposite v)) : R3 := P.e (H.r.q x.val)

theorem neighbor_of_mem {x : ↥(D.opposite v)} {i : D.V} (h : x.val ∈ D.star i) :
    i ≠ v ∧ (D.star v ∩ D.star i).Nonempty :=
  ⟨fun e => x.property.2 (e ▸ h), x.property.1.imp fun _ hy => ⟨hy.1,hy.2 i h⟩⟩

theorem link_ne (x : ↥(D.opposite v)) : (D.linkMark v x).Nonempty := by
  obtain ⟨i,hi⟩ := D.K.star_exists D.e x.val
  exact ⟨⟨i,D.neighbor_of_mem v (x := x) hi⟩,hi⟩

/-- A support condition on the opposite face can be read on the link. -/
theorem link_support (A : Set (D.Neighbor v)) (B : Set D.V)
    (mem : ∀ i : D.Neighbor v, i ∈ A ↔ i.val ∈ B) (x : ↥(D.opposite v)) :
    D.linkMark v x ⊆ A ↔ {i | x.val ∈ D.star i} ⊆ B := by
  constructor
  · intro h i hi
    exact (mem ⟨i,D.neighbor_of_mem v (x := x) hi⟩).mp (h hi)
  exact fun h i hi => (mem i).mpr (h hi)

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexEuler -/
section

/-!
# The full link of a boundary vertex

Dropping the chosen vertex identifies the triangles through it with link
edges. Their two possible coface counts distinguish the boundary edges.
The link cover already gives exactness on its edges.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
    (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W)
    (hv : v ∈ W) (N : Numbered (linkFamily D.star v))
include cf charts bd hv

omit hv in
theorem vertex_pair (t : {s : Overlap D.star 3 // v ∈ s.val}) :
    (Finset.univ.filter fun a => vertex_edges D.star v N t ∈ N.sk.sidesOf a).card =
      if (↑t.val.val : Set D.V) ⊆ W then 1 else 2 := by
  rw [incident_count,D.coface_pair cf charts bd]

private theorem vertex_free : N.sk.free Finset.univ := by
  obtain ⟨x,hx⟩ := D.asLoop.star_nonempty v
  obtain ⟨t,h,sub⟩ := D.boundary_extend charts bd x (singleton_nonempty v)
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hv)
  refine ⟨vertex_edges D.star v N ⟨t,h (mem_singleton _)⟩,?_⟩
  rw [incident_count,D.coface_pair cf charts bd,if_pos sub]

theorem vertex_exact :
    N.sk.free Finset.univ ∧ N.sk.thin Finset.univ ∧
      N.sk.ExactOn Finset.univ (N.sk.usedEdges Finset.univ) := by
  have free := D.vertex_free cf charts v bd hv N
  refine ⟨free,?_,?_⟩
  · intro i
    obtain ⟨t,rfl⟩ := (vertex_edges D.star v N).surjective i
    rw [D.vertex_pair cf charts v bd N t]
    split <;> decide
  have ex := N.nerve.exact_of_equiv N.v (D.link_exact cf charts v)
  intro x hx
  obtain ⟨y,hy⟩ := ex x (fun t => hx t (Finset.mem_univ _))
  exact ⟨y,fun i _ => hy i⟩

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
end

/-! ## VertexRim -/
section

/-!
# The rim of a boundary vertex link

Each point in the opposite complex lies under a tetrahedron through
the vertex. On the boundary the same argument uses an induced triangle.
The edges obtained by deleting the vertex from those triangles are
exactly the odd-incidence edges of the link.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_rim (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (N : Numbered (linkFamily D.star v)) :
    (D.linkMark v) ⁻¹' N.cells Finset.univ = univ ∧
    (D.linkMark v) ⁻¹' N.border Finset.univ = {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ} := by
  let E := vertex_edges D.star v N
  have rim (t : {s : Overlap D.star 3 // v ∈ s.val}) :
      E t ∈ N.sk.faceBoundary Finset.univ ↔ (↑t.val.val : Set D.V) ⊆ W := by
    simp only [E,Skeleton.faceBoundary,Finset.mem_filter,Finset.mem_univ,true_and,
      D.vertex_pair cf charts v bd N t]
    split_ifs with h
    · exact iff_of_true (by decide) h
    exact iff_of_false (by decide) h
  have edge (t : {s : Overlap D.star 3 // v ∈ s.val}) :=
    D.link_support v (↑(N.E (E t)).val) (↑t.val.val) (fun i => by
      rw [show N.E (E t) = Overlap.dropVertex D.star v t by simp [E,vertex_edges]; rfl]
      exact Finset.mem_subtype)
  constructor
  · apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,sub⟩ := x.property.1
    obtain ⟨s,hs⟩ := D.point_coface cf charts y
    let t : {s : Overlap D.star 4 // v ∈ s.val} := ⟨s,hs v hy⟩
    let i := vertex_faces D.star v N t
    refine ⟨D.link_ne v x,i,Finset.mem_univ _,?_⟩
    exact (D.link_support v (↑(N.T i).val) (↑t.val.val) (fun j => by
      rw [show N.T i = Overlap.dropVertex D.star v t by simp [i,vertex_faces]; rfl]
      exact Finset.mem_subtype) x).mpr
      (fun k hk => hs k (sub k hk))
  ext x
  change _ ↔ x.val ∈ H.interiorSetᶜ
  rw [D.mark_bd bd]
  constructor
  · rintro ⟨_,i,hi,sub⟩
    obtain ⟨t,rfl⟩ := E.surjective i
    exact ((edge t x).mp sub).trans ((rim t).mp hi)
  intro hx
  obtain ⟨y,hy,sub⟩ := x.property.1
  obtain ⟨t,inc,part⟩ := D.boundary_extend charts bd y
    (A := insert v {i | x.val ∈ D.star i}) (insert_nonempty _ _)
    (insert_subset hy (fun i h => sub i h)) (insert_subset hv hx)
  let u : {s : Overlap D.star 3 // v ∈ s.val} := ⟨t,inc (mem_insert _ _)⟩
  exact ⟨D.link_ne v x,E u,(rim u).mpr part,(edge u x).mpr
    (fun _ hi => inc (mem_insert_of_mem v hi))⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexChart -/
section

/-!
# Affine charts on the face opposite a vertex

The three vertices of an overlap in the link lie in a common tetrahedron
with the chosen vertex. Realize their closed triangle by barycentric
coordinates, then restrict its codomain to the opposite face.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_chart
    (v : D.V) [DecidableEq (D.Neighbor v)]
    (t : Overlap (linkFamily D.star v) 3) {a b c : D.Neighbor v}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : t.val = {a,b,c}) :
    ∃ t : Simplicial.Chart (D.linkMark v) a b c, SimplexForm (D.linkProjection v ∘ t.f) := by
  let p : D.Neighbor v → D.V := fun i => i.val
  have pinj : Injective p := Subtype.val_injective
  obtain ⟨x,hx⟩ := t.property.2
  rw [eq] at hx
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at hx
  have nodes : ∀ i ∈ ({p a,p b,p c} : Set D.V), x ∈ D.star i :=
    forall_mem_insert.mpr ⟨hx.1.2,forall_mem_insert.mpr ⟨hx.2.1.2,
      forall_mem_singleton.mpr hx.2.2.2⟩⟩
  obtain ⟨u,lin⟩ := D.project_cells
  obtain ⟨ch,form⟩ := D.K.chart_form D.e (f := P.e ∘ H.r.q) lin
    (pinj.ne ab) (pinj.ne ac) (pinj.ne bc) x nodes
  have opp (w : Simplex) : ch.f w ∈ D.opposite v := by
    refine ⟨⟨x,hx.1.1,fun i hi => nodes i ((ch.mem w).2 hi)⟩,?_⟩
    intro hv
    have h : v ∈ ({p a,p b,p c} : Set D.V) := (ch.mem w).2 hv
    simp only [mem_insert_iff,mem_singleton_iff] at h
    exact h.elim (Ne.symm a.property.1)
      (fun h => h.elim (Ne.symm b.property.1) (Ne.symm c.property.1))
  let g := (D.opposite v).codRestrict ch.f opp
  have emb : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp ch.emb
  have labels (w : Simplex) (i : D.Neighbor v) :
      i ∈ D.linkMark v (g w) ↔
        (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨ (i = b ∧ w.val.1 ≠ 0) ∨
          (i = c ∧ w.val.2 ≠ 0) := by
    simpa only [pinj.eq_iff] using! ch.labels w (p i)
  refine ⟨⟨ab,ac,bc,g,emb,?_,labels⟩,form⟩
  rw [show range g = Subtype.val ⁻¹' range ch.f from range_codRestrict opp,ch.image]
  ext y
  exact and_congr (iff_of_true (D.asLoop.mark_nonempty y.val) (D.link_ne v y))
    (D.link_support v {a,b,c} {p a,p b,p c} (fun i => by
      simp only [mem_insert_iff,mem_singleton_iff,p,Subtype.val_inj]) y).symm

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexDisk -/
section

/-!
# The opposite link at a boundary vertex is a PL disk

The link triangles are precisely the tetrahedra through the vertex.
Their incidence numbers, exactness and dual connectedness allow
disk recognition with the projected affine triangle charts.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
    {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem vertex_disk (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W) :
    PLFace (D.linkProjection v) univ {x : ↥(D.opposite v) | x.val ∈ H.interiorSetᶜ} := by
  obtain ⟨N⟩ := numbered (linkFamily D.star v) (fun i => i.property.2)
  obtain ⟨free,thin,exactOn⟩ := D.vertex_exact cf charts v bd hv N
  have dual : N.sk.dualConnected Finset.univ := by
    let E := vertex_faces D.star v N
    obtain ⟨s,hs⟩ := D.vertex_cofaces cf charts v
    refine ⟨⟨E ⟨s,hs⟩,Finset.mem_univ _⟩,?_⟩
    rintro C ⟨i,hi⟩ sub
    obtain ⟨j,_,hj⟩ := Finset.exists_of_ssubset sub
    by_contra bad
    -- Membership in C is constant across each triangle containing v.
    have same := D.constant_on_stars cf charts {v} (by simp)
      (by simpa using! D.K.star_open D.e v) (by simpa using! D.K.star_preconnected D.e v)
      (fun u h => E ⟨u,h (mem_singleton v)⟩ ∈ C) (by
        intro a u b w t ht ha hb
        have edge := vertex_sides D.star v N ⟨t,ht (mem_singleton v)⟩
        apply propext
        have step {k l} (sk : vertex_edges D.star v N ⟨t,ht (mem_singleton v)⟩ ∈ N.sk.sidesOf k)
            (sl : vertex_edges D.star v N ⟨t,ht (mem_singleton v)⟩ ∈ N.sk.sidesOf l)
            (ck : k ∈ C) : l ∈ C :=
          by_contra fun n => bad ⟨_,k,ck,l,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,n⟩,sk,sl⟩
        have sa := (edge ⟨a,u (mem_singleton v)⟩).mpr ha
        have sb := (edge ⟨b,w (mem_singleton v)⟩).mpr hb
        exact ⟨step sa sb,step sb sa⟩)
    have eq := same _ (singleton_subset_iff.mpr (E.symm i).property)
      _ (singleton_subset_iff.mpr (E.symm j).property)
    change (E (E.symm i) ∈ C) = (E (E.symm j) ∈ C) at eq
    rw [E.apply_symm_apply,E.apply_symm_apply] at eq
    exact hj (eq.mp hi)
  have inj : Injective (D.linkProjection v) :=
    fun x y e => Subtype.ext (D.closedStar_inj v x.property.1 y.property.1 e)
  obtain ⟨all,rim⟩ := D.vertex_rim cf charts v bd hv N
  letI : DecidableEq (D.Neighbor v) := fun a b => Classical.propDecidable (a = b)
  have disk := N.pl_recognize (D.linkMark v) (D.linkProjection v) (.inl inj)
    (fun t => D.vertex_chart v (N.T t)) dual free thin exactOn
  rwa [all,rim] at disk

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## VertexRay -/
section

/-!
# The closed star as a cone

The vertex coordinate determines the radial parameter. Away from the
vertex, normalizing all other coordinates recovers the opposite point.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Radial Tower Terminal unitInterval
open scoped Classical
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation) (v : D.V)

theorem starRay_prod :
    Continuous (fun p : ↥(D.opposite v) × I => D.starRay v p.1.val p.1.property.1 p.2) :=
  D.continuous_starRay v continuous_fst.subtype_val continuous_snd (fun p => p.1.property.1)

theorem starRay_inj (u w : ↥(D.opposite v)) (s t : I)
    (eq : D.starRay v u.val u.property.1 s = D.starRay v w.val w.property.1 t) :
    s = t ∧ (s ≠ 0 → u = w) := by
  have st : s = t := by
    have ht := congrArg (fun x => (D.e.symm x).val v) eq
    simp only [D.starRay_height] at ht
    exact Subtype.ext (sub_right_injective ht)
  refine ⟨st,?_⟩
  subst t
  intro nz
  have pos : s.val ≠ 0 := fun e => nz (Subtype.ext e)
  apply Subtype.ext
  apply D.e.symm.injective
  ext i
  have hi := congrArg (fun x => (D.e.symm x).val i) eq
  simp only [D.starRay_coord,add_right_inj] at hi
  exact mul_left_cancel₀ pos hi

theorem starRay_exists (ne : Nonempty ↥(D.opposite v)) (x : H.B.X) (h : x ∈ D.star v) :
    ∃ (u : ↥(D.opposite v)) (t : I), D.starRay v u.val u.property.1 t = x := by
  let p := D.e.symm x
  by_cases hp : p = D.tip v
  · obtain ⟨u⟩ := ne
    exact ⟨u,0,by rw [starRay_zero,starTip,← hp]; exact D.e.apply_symm_apply _⟩
  have small : p.val v < 1 := by
    have h := (StarGraph.common_le p (D.tip v) v).trans_lt (Position.common_lt hp)
    simpa [tip,Tower.Complex.vertex,min_lt_iff] using h
  let b (i : D.V) := if i = v then p.val v else 0
  have b0 (i) : 0 ≤ b i := ite_nonneg (D.K.nonneg _ p.property v) le_rfl
  have le (i) : b i ≤ p.val i := by
    by_cases h : i = v
    · simp [b,h]
    simpa only [b,ite_eq_right h] using D.K.nonneg _ p.property i
  have mass : ∑ i, b i = p.val v := by simp [b]
  have lt := mass.trans_lt small
  let a := Position.trim p b b0 le lt
  let t : I := ⟨1 - ∑ i, b i,sub_nonneg.mpr lt.le,sub_le_self _ (Finset.sum_nonneg fun i _ => b0 i)⟩
  have off := Position.trim_support b0 le lt
  have oa : D.e a ∈ D.opposite v := by
    refine ⟨⟨x,h,?_⟩,?_⟩
    · intro i hi
      rw [D.in_star_iff,D.e.symm_apply_apply] at hi
      exact (D.in_star_iff x i).mpr (mt (off i) hi)
    rw [D.in_star_iff,D.e.symm_apply_apply]
    simp [a,Position.trim,b]
  refine ⟨⟨D.e a,oa⟩,t,?_⟩
  apply D.e.symm.injective
  ext i
  rw [D.starRay_coord,D.e.symm_apply_apply]
  change (1 - t.val) * (if i = v then 1 else 0) + t.val * ((p.val i - b i) / t.val) = p.val i
  rw [mul_div_cancel₀ _ (show t.val ≠ 0 from (sub_pos.mpr lt).ne')]
  simp [b,t,mass,mul_ite]

end
end WeakSakuma.Presentation.Rise.Triangulation
end
end

/-! ## TerminalFlatPush -/
section

/-!
# Moving the marked boundary disk into the interior

The marked curve is a full subcomplex. Its complement in the
boundary is covered by open stars of unmarked boundary vertices.
Each of these stars can be moved by the same affine push in its cone.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Function Topology Radial Tower Terminal
open scoped Classical
noncomputable section
variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

namespace Triangulation
open HalfSquare
variable (D : H.Triangulation)

theorem clear_vertex (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ)
    (v : D.V) {W : Set D.V}
    (bd : ∀ x, D.e x ∈ H.interiorSetᶜ ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (hv : v ∈ W)
    (avoid : Disjoint (D.star v) (range H.curve)) :
    FlatCleared (P.e ∘ H.r.q) H.interiorSetᶜ (range H.curve) (D.star v) := by
  obtain ⟨b,eb,rb,rim,form⟩ := D.vertex_disk cf charts v bd hv
  -- Parameterize the closed star by its cone, identifying precisely the apex.
  let g : C(Box × I,H.B.X) := ⟨fun p => D.starRay v (b p.1).val (b p.1).property.1 p.2,
    (D.starRay_prod v).comp ((eb.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let r : C(Box × I,Peak) := ⟨fun p => conePoint p.1 p.2,cone_quotient.continuous⟩
  have q : IsQuotientMap r := cone_quotient
  have fact : FactorsThrough g r := by
    rintro ⟨x,t⟩ ⟨y,s⟩ eq
    obtain ⟨rfl,h⟩ := (cone_eq x y t s).mp eq
    by_cases ht : t = 0
    · simp [g,ht]
    rw [h ht]
  let j := q.lift g fact
  have eq (x t) : j (conePoint x t) = D.starRay v (b x).val (b x).property.1 t :=
    DFunLike.congr_fun (q.lift_comp g fact) (x,t)
  have ij : Injective j := by
    intro p q h
    obtain ⟨x,t,rfl⟩ := cone_surj p
    obtain ⟨y,s,rfl⟩ := cone_surj q
    rw [eq,eq] at h
    obtain ⟨ts,hxy⟩ := D.starRay_inj v (b x) (b y) t s h
    exact (cone_eq x y t s).mpr ⟨ts,fun nz => eb.injective (hxy nz)⟩
  have star (p : Peak) : j p ∈ D.star v ↔ p.val.1 < 1 := by
    obtain ⟨x,t,rfl⟩ := cone_surj p
    rw [eq,D.starRay_in_star]
    rfl
  have mem (p : Peak) : j p ∈ D.closedStar v := by
    rcases p.property.2.eq_or_lt with h|h
    · obtain ⟨x,t,rfl⟩ := cone_surj p
      rw [eq,show t = 1 from Subtype.ext h,D.starRay_one]
      exact (b x).property.1
    exact ⟨_,(star p).mpr h,fun _ h => h⟩
  have fj : Finite3 ((P.e ∘ H.r.q) ∘ j) := by
    apply cone_form (P.e (H.r.q (D.starTip v))) _ form
    intro x t
    simp only [comp_apply,eq,linkProjection]
    exact D.starRay_projection _ _ _ _
  have side (p : Peak) (lt : ‖p.val.2‖ < p.val.1) : j p ∉ H.interiorSetᶜ := by
    intro boundary
    obtain ⟨x,t,rfl⟩ := cone_surj p
    change ‖t.val • x.val‖ < t.val at lt
    have ht := (norm_nonneg _).trans_lt lt
    rw [eq,D.mark_bd bd] at boundary
    have base : b x ∈ range (b ∘ edge) := by
      rw [rim]
      apply (D.mark_bd bd _).mpr
      intro i hi
      have ne := (D.neighbor_of_mem v (x := b x) hi).1
      apply boundary
      rw [mem_ofPred_eq,D.in_star_iff,D.starRay_coord,ite_eq_right ne,mul_zero,zero_add]
      exact mul_ne_zero ht.ne' ((D.in_star_iff _ _).mp hi)
    obtain ⟨z,hz⟩ := base
    have h : ‖(edge z).val‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using! z.property
    rw [← show edge z = x from eb.injective hz,norm_smul_of_nonneg ht.le,h,mul_one] at lt
    exact lt_irrefl _ lt
  refine peak_clear (j.continuous.isClosedEmbedding ij).isEmbedding fj
    ((P.emb.continuous.comp H.r.cont).comp j.continuous)
    (fun x y h => ij (D.closedStar_inj v (mem x) (mem y) h)) side star
    (interior_maximal ?_ (D.K.star_open D.e v)) avoid
  intro z hz
  have ne : Nonempty ↥(D.opposite v) := ⟨b ⟨0,by simp⟩⟩
  obtain ⟨u,t,rfl⟩ := D.starRay_exists v ne z hz
  obtain ⟨x,rfl⟩ := (range_eq_univ.mp rb) u
  exact ⟨conePoint x t,eq x t⟩

include D in
theorem clear_boundary (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    FlatCleared (P.e ∘ H.r.q) H.interiorSetᶜ (range H.curve) H.interiorSetᶜ := by
  obtain ⟨W,bd⟩ := D.boundary
  obtain ⟨M,mark⟩ := D.marked
  have covered : H.interiorSetᶜ \ range H.curve ⊆ ⋃ v ∈ W \ M, D.star v := by
    rintro x ⟨hx,off⟩
    obtain ⟨i,hi,ne⟩ := not_subset.mp (mt (D.mark_bd mark x).mpr off)
    exact mem_iUnion₂.mpr ⟨i,⟨(D.mark_bd bd x).mp hx hi,ne⟩,hi⟩
  apply FlatCleared.mono _ covered
  refine FlatCleared.cover (toFinite (W \ M)) (fun v hv =>
    D.clear_vertex cf charts v bd hv.1 (disjoint_left.mpr ?_))
  exact fun x h m => hv.2 ((D.mark_bd mark x).mp m h)

end Triangulation

theorem flat_top (H : P.Rise f) (cf : Continuous F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m)
    (b : range f ⊆ Metric.ball (0 : R3) R) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    FlatSpan (P.e ∘ H.r.q) H.curve H.interiorSet := by
  have mark : range H.curve ⊆ H.interiorSetᶜ := by
    rintro _ ⟨s,rfl⟩
    change ¬ H.disk (diskBoundary s) ∈ H.interiorSet
    rw [H.proper h b]
    simp
  obtain ⟨D⟩ := H.triangulate h em ad
  obtain ⟨g,eg,rim,planes⟩ := D.flat_boundary cf (H.embedded h em) mark charts
  exact (D.clear_boundary cf charts).push eg rim planes

end
end WeakSakuma.Presentation.Rise
end
end

end
