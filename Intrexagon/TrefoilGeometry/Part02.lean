module

import all Mathlib.Basic.Real.Basic

public import Init
public import Intrexagon.Foundations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma
public import Intrexagon.TrefoilGeometry.Part01

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! ## Tame.Identified -/
section

/-!
# The standard polygon belongs to the ordered chamber

In its four-vertex frame the standard polygon already has strictly
ordered columns. The radial identification therefore provides the
reference point for the whole chamber.
-/
namespace Tame.Lift.Chamber
open Model OneHole.Extraction.SideDiagram Diagram Diagram.StandardMatch
noncomputable section

def standardV : Data := (9,10,8,6)
def standardD : Data := (12,15,15,13)

/-- Clear the denominators separately in the two homogeneous rows. -/
theorem standard_totals : 0 < total standardV ∧ 0 < total standardD := by
  norm_num [standardV,standardD,total]

theorem standard_order : Ordered (cols standardV standardD) := by
  apply ordered_between_axes <;> norm_num [cols,standardV,standardD,total]

def chart := frameMap (standardVertices 0) (standardVertices 1)
  (standardVertices 3) (standardVertices 4) 0

private theorem chart_bijective : Function.Bijective chart := by
  apply (frameMap_bijective_iff _ _ _ _ _).mpr
  let v : Fin 3 → Space := ![standardVertices 1 - standardVertices 0,
    standardVertices 3 - standardVertices 0,standardVertices 4 - standardVertices 0]
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have nz : (Matrix.of (e ∘ v)).det ≠ 0 := by
    norm_num [Matrix.det_fin_three,v,e,standardVertices]
  have lin : LinearIndependent ℝ v :=
    LinearIndependent.of_comp e.toLinearMap (Matrix.linearIndependent_rows_of_det_ne_zero nz)
  simpa only [v,Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union] using
    lin.span_eq_top_of_card_eq_finrank (by simp [Space])

private theorem chart_hex : chart ∘ hex standardV standardD = standardVertices := by
  have marks : chart (toSpace (decode standardV)) = standardVertices 2 ∧
      chart (toSpace (decode standardD)) = standardVertices 5 := by
    constructor <;> apply heightChart.injective <;> rw [chart,frameMap_apply] <;>
      norm_num [heightChart,planar,standardV,standardD,decode,total,standardVertices]
  exact funext (frame_image (p := 0) (v := decode standardV) (w := decode standardD)
    standardVertices marks.1 marks.2)

/-- Use the same affine transport for the change of screen coordinates
and the vertex frame. No path of plane motions is needed for the former. -/
def screen : Space →ₗ[ℝ] Space where
  toFun x := liftPoint (alignCentered (planar x)) (x 2)
  map_add' x y := by
    apply heightChart.injective
    refine Prod.ext rfl ?_
    change alignCentered (planar (x+y)) = alignCentered (planar x) + alignCentered (planar y)
    ext <;> simp [alignCentered,planar] <;> ring
  map_smul' t x := by
    apply heightChart.injective
    exact Prod.ext rfl (alignCentered_smul t (planar x))

def alignment : Space ≃ₗ[ℝ] Space :=
  have onto : Function.Surjective screen := by
    intro x
    refine ⟨liftPoint (unalignCentered (planar x)) (x 2), ?_⟩
    change liftPoint (alignCentered (unalignCentered (planar x))) (x 2) = x
    rw [align_unalign]
    exact heightChart.symm_apply_apply x
  LinearEquiv.ofBijective screen ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩

theorem standard_trefoil : TrefoilHexagon (hex standardV standardD) := by
  let e := (AffineEquiv.ofBijective chart_bijective).trans alignment.toAffineEquiv
  obtain ⟨v,d⟩ := standard_totals
  have ord := standard_order
  rw [cols_decode v.ne' d.ne'] at ord
  have emb : Function.Injective (polygonMap (hex standardV standardD)) :=
    ordered_embedded (one_div_ne_zero v.ne') (one_div_ne_zero d.ne') ord
  have base : TrefoilHexagon (e ∘ hex standardV standardD) := by
    have inj : Function.Injective (polygonMap (e ∘ hex standardV standardD)) := by
      rw [polygonMap_affine]
      exact e.injective.comp emb
    obtain ⟨K,range,_⟩ := polygon_knot (n := 3) _ inj
    refine ⟨inj,true,?_⟩
    have eq : Set.range (polygonMap (e ∘ hex standardV standardD)) =
        (fun w : Space => liftPoint (alignCentered (centered w)) (w 2)) '' Set.range (polygonMap standardVertices) := by
      change Set.range (polygonMap (alignment.toAffineEquiv ∘ (chart ∘ hex standardV standardD))) = _
      rw [chart_hex,polygonMap_affine,Set.range_comp]
      rfl
    rw [eq]
    exact aligned_standard_is_mirror_trefoil ⟨K,range.trans eq⟩
  simpa only [Function.comp_def,AffineEquiv.symm_apply_apply] using base.affine e.symm

end
end Tame.Lift.Chamber
end

/-! ## Tame.ColumnCriterion -/
section

/-!
# Trefoil identification throughout the ordered chamber

For the first row take the smaller of the two entries at each
negative sign and the larger at each positive sign. Rescaling both
diagrams to this common row only increases the signed totals. The
remaining interpolation fixes the first row.
-/

namespace Tame.Lift
open Model
noncomputable section
namespace Chamber

/-- Linear interpolation towards positive multiples of the individual
columns preserves the strict signs of all pair determinants. -/
private theorem ordered_rescale {f g : Fin 6 → ℝ × ℝ} (hf : Ordered f)
    (hs : ∀ i, ∃ c : ℝ, 0 < c ∧ (g i).1 = c * (f i).1 ∧ (g i).2 = c * (f i).2)
    (t : Time) : Ordered (blend t f g) := by
  have scale (i) : ∃ c : ℝ, 0 < c ∧ (blend t f g i).1 = c * (f i).1 ∧
      (blend t f g i).2 = c * (f i).2 := by
    obtain ⟨a,ha,hax,hay⟩ := hs i
    refine ⟨_, mix_pos t one_pos ha, ?_, ?_⟩ <;> simp only [blend,mix,hax,hay] <;> ring
  intro i j hij
  obtain ⟨a,ha,hax,hay⟩ := scale i
  obtain ⟨b,hb,hbx,hby⟩ := scale j
  rw [hax, hby, hbx, hay]
  convert mul_pos (mul_pos ha hb) (hf i j hij) using 1
  ring

/-- Interpolation of the second row with the first row fixed is linear
on all pair determinants. -/
private theorem ordered_vertical {f g : Fin 6 → ℝ × ℝ} (hf : Ordered f) (hg : Ordered g)
    (hs : ∀ i, (g i).1 = (f i).1) (t : Time) : Ordered (blend t f g) := by
  have same (i) : (blend t f g i).1 = (f i).1 := by
    simp only [blend, mix, hs]
    ring
  intro i j hij
  rw [same, same]
  convert mix_pos t (hf i j hij) (hg i j hij) using 1
  simp only [blend, mix, hs]
  ring

private theorem positive {u z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) :
    (0 < u.1 ∧ 0 < z.1) ∧ (0 < u.2.1 ∧ 0 < z.2.1) ∧
    (0 < u.2.2.1 ∧ 0 < z.2.2.1) ∧ (0 < u.2.2.2 ∧ 0 < z.2.2.2) := by
  have pos (i : Fin 6) (hi : 0 < i) (hj : i < 5) :
      0 < (cols u z i).1 ∧ 0 < (cols u z i).2 := by
    have x := h i 5 hj
    have y := h 0 i hi
    rw [show cols u z 5 = (0,total z) by simp [cols],zero_mul,sub_zero] at x
    rw [show cols u z 0 = (total u,0) by simp [cols],mul_zero,sub_zero] at y
    exact ⟨pos_of_mul_pos_left x hz.le,pos_of_mul_pos_right y hu.le⟩
  exact ⟨pos 1 (by decide) (by decide),pos 2 (by decide) (by decide),
    pos 3 (by decide) (by decide),pos 4 (by decide) (by decide)⟩

private theorem adjust {u v z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) (a : 0 < v.1) (d : 0 < v.2.2.2)
    (l : v.1 ≤ u.1) (m : u.2.1 ≤ v.2.1) (n : u.2.2.1 ≤ v.2.2.1) (r : v.2.2.2 ≤ u.2.2.2) :
    ∃ w, 0 < total v ∧ 0 < total w ∧ ∀ t, Ordered (blend t (cols u z) (cols v w)) := by
  obtain ⟨i,j,k,s⟩ := positive hu hz h
  let w : Data := (v.1/u.1*z.1,v.2.1/u.2.1*z.2.1,v.2.2.1/u.2.2.1*z.2.2.1,v.2.2.2/u.2.2.2*z.2.2.2)
  have vp : 0 < total v :=
    hu.trans_le (sub_le_sub (add_le_add (add_le_add (neg_le_neg l) m) n) r)
  have wp : 0 < total w := hz.trans_le (sub_le_sub (add_le_add (add_le_add
    (neg_le_neg (mul_le_of_le_one_left i.2.le ((div_le_one i.1).mpr l)))
    (le_mul_of_one_le_left j.2.le ((one_le_div j.1).mpr m)))
    (le_mul_of_one_le_left k.2.le ((one_le_div k.1).mpr n)))
    (mul_le_of_le_one_left s.2.le ((div_le_one s.1).mpr r)))
  refine ⟨w,vp,wp,fun t => ordered_rescale h ?_ t⟩
  intro x
  fin_cases x
  · exact ⟨_,div_pos vp hu,(div_mul_cancel₀ _ hu.ne').symm,(mul_zero _).symm⟩
  · exact ⟨_,div_pos a i.1,(div_mul_cancel₀ _ i.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos (j.1.trans_le m) j.1,(div_mul_cancel₀ _ j.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos (k.1.trans_le n) k.1,(div_mul_cancel₀ _ k.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos d s.1,(div_mul_cancel₀ _ s.1.ne').symm,rfl⟩
  exact ⟨_,div_pos wp hz,(mul_zero _).symm,(div_mul_cancel₀ _ hz.ne').symm⟩

private theorem final_order {f g : Fin 6 → ℝ × ℝ}
    (seg : ∀ t : Time, Ordered (blend t f g)) : Ordered g := by
  have e : blend 1 f g = g := by funext i; simp [blend, mix]
  exact e ▸ seg 1

theorem ordered_hex {u z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) : TrefoilHexagon (hex u z) := by
  obtain ⟨V,D⟩ := standard_totals
  let v : Data := (min u.1 standardV.1,max u.2.1 standardV.2.1,
    max u.2.2.1 standardV.2.2.1,min u.2.2.2 standardV.2.2.2)
  have l := positive hu hz h
  have r := positive V D standard_order
  have a : 0 < v.1 := lt_min l.1.1 r.1.1
  have b : 0 < v.2.2.2 := lt_min l.2.2.2.1 r.2.2.2.1
  obtain ⟨w,p,q,f⟩ := adjust (v := v) hu hz h a b
    (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) (min_le_left _ _)
  obtain ⟨y,_,s,g⟩ := adjust (v := v) V D standard_order a b
    (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) (min_le_right _ _)
  have row (v d e : Data) (i : Fin 6) : (cols v d i).1 = (cols v e i).1 := by
    fin_cases i <;> simp [cols]
  have vertical := ordered_vertical (final_order f) (final_order g) (row _ _ _)
  exact (transfer hu hz p q f).mp ((transfer p q p s vertical).mp
    ((transfer V D p s g).mpr standard_trefoil))

end Chamber

end
end Tame.Lift

/-!
# Column order near a triangle crossing

Use the frame A, U, W, Z and negate the coefficients of U and A. At the
crossing only the first two columns have vanishing determinant. For a
nearby configuration that determinant is exactly the signed U coefficient
of D.
-/
namespace Tame.Triangle
open Filter Topology
noncomputable section

/-- Signed coefficients in the order U, Z, W, A. -/
abbrev Coeff := ℝ × ℝ × ℝ × ℝ

def cols (v d : Coeff) : Fin 6 → ℝ × ℝ :=
  ![(1,0), (v.1,d.1), (v.2.1,d.2.1), (v.2.2.1,d.2.2.1),
    (v.2.2.2,d.2.2.2), (0,1)]

def nomD (a z w : ℝ) : Coeff := (0,z,w,a)

def tailPos (v : Coeff) : Prop :=
  0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2

def markerCore (v d : Coeff) : Prop :=
  tailPos v ∧ tailPos d ∧ v.2.1*d.2.2.1 > v.2.2.1*d.2.1 ∧
    v.2.2.1*d.2.2.2 > v.2.2.2*d.2.2.1

def markerReady (v d : Coeff) : Prop :=
  markerCore v d ∧ 0 < v.1 ∧ v.1*d.2.1 > d.1*v.2.1

theorem core_open : IsOpen {p : Coeff × Coeff | markerCore p.1 p.2} := by
  simp only [markerCore, tailPos, gt_iff_lt, Set.ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop

theorem ready_open : IsOpen {p : Coeff × Coeff | markerReady p.1 p.2} := by
  simp only [markerReady, gt_iff_lt, Set.ofPred_and]
  exact core_open.inter (by
    repeat' first | apply IsOpen.inter | apply isOpen_lt
    all_goals fun_prop)

theorem ready_of_height {v d : Coeff} (core : markerCore v d)
    (pos : 0 < v.1) (zero : d.1 = 0) : markerReady v d := by
  exact ⟨core,pos,by simpa [zero] using mul_pos pos core.2.1.1⟩

/-- In the positive quadrant it suffices to check successive slopes.
The two axis columns require only positivity of the coordinates. -/
theorem direct_order {v d : Coeff} (ready : markerReady v d) (dp : 0 < d.1) :
    Model.Ordered (cols v d) := by
  obtain ⟨⟨⟨vz,vw,va⟩,⟨dz,dw,da⟩,zw,wa⟩,u,uz⟩ := ready
  exact Model.ordered_between_axes one_pos rfl u dp vz dz vw dw va da rfl one_pos
    uz ((mul_comm _ _).trans_lt zw) ((mul_comm _ _).trans_lt wa)

end
end Tame.Triangle

/-!
# From signed coefficients to an affine trefoil

With the frame parameter zero and both row factors one, the two
coefficient rows directly recover the model coordinates. No station
inequalities or uniform bounds on the angles are needed.
-/
namespace Tame.Triangle
open Model Lift
noncomputable section

/-- The two negative coefficients correspond to the split starting points. -/
def point (A U W Z : Space) (r : Coeff) :=
  (-r.1) • U + r.2.1 • Z + r.2.2.1 • W - r.2.2.2 • A

def Normal (r : Coeff) : Prop := -r.1 + r.2.1 + r.2.2.1 - r.2.2.2 = 1

variable {v d : Coeff} {A U V W Z D : Space}

theorem frameMap_coordinates (A U W Z : Space) (hv : Normal v) :
    frameMap A U W Z 0 (toSpace (Chamber.decode v)) = point A U W Z v := by
  have h : Chamber.total v = 1 := hv
  obtain ⟨u,z,w,a⟩ := Chamber.decode_row v (by rw [h]; exact one_ne_zero)
  simp only [h, div_one, mul_one] at u z w a
  have e := frameMap_relative A U W Z 0 (toSpace (Chamber.decode v)) 0
  simp only [sub_zero,zero_mul,zero_add,one_mul] at e
  rw [e]
  simp [toSpace, ← u, ← w, ← a]
  rw [← z,point,neg_smul]

/-- The same affine frame transports the minor signs and the trefoil. -/
theorem coefficient_frame {P : Fin 6 → Space}
    (span : Submodule.span ℝ {P 1-P 0,P 3-P 0,P 4-P 0} = ⊤)
    (hv : Normal v) (hd : Normal d) (order : Model.Ordered (cols v d))
    (red : P 2 = point (P 0) (P 1) (P 3) (P 4) v)
    (blue : P 5 = point (P 0) (P 1) (P 3) (P 4) d) :
    ∃ E : Space ≃ᵃ[ℝ] Space, E ∘ Chamber.hex v d = P ∧
      0 < Chamber.total v ∧ 0 < Chamber.total d ∧ Ordered (Chamber.cols v d) := by
  have a : Chamber.total v = 1 := hv
  have b : Chamber.total d = 1 := hd
  have bij := (frameMap_bijective_iff (P 0) (P 1) (P 3) (P 4) 0).mpr span
  refine ⟨AffineEquiv.ofBijective bij, funext (frame_image P
      ((frameMap_coordinates _ _ _ _ hv).trans red.symm)
      ((frameMap_coordinates _ _ _ _ hd).trans blue.symm)),
    a.symm ▸ one_pos,b.symm ▸ one_pos,?_⟩
  simpa only [Chamber.cols,a,b,cols] using order

theorem coefficient_certificate (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (hv : Normal v) (hd : Normal d) (order : Model.Ordered (cols v d))
    (red : V = point A U W Z v) (blue : D = point A U W Z d) :
    Minor.Certified ![A,U,V,W,Z,D] := by
  obtain ⟨E,eq,vp,dp,ord⟩ := coefficient_frame (P := ![A,U,V,W,Z,D]) span hv hd order red blue
  rw [← eq]
  rw [Chamber.cols_decode vp.ne' dp.ne'] at ord
  exact (ordered_certificate (one_div_pos.mpr vp) (one_div_pos.mpr dp) ord).affine E

end
end Tame.Triangle
end

/-! ## Intrexagon.Projective -/
section

/-! # Recovering the strict signed test from the projective camera -/
namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section

abbrev Hom := (ℝ × Space) →ₗ[ℝ] Row

def recenter (P : Space) : Row →ₗ[ℝ] (ℝ × Space) :=
  (homogenize (AffineEquiv.vaddConst ℝ P).symm).comp decode

theorem recenter_row (P x : Space) : recenter P (affineRow x) = (1,x-P) := by
  rw [recenter,LinearMap.comp_apply,decode_row,homogeneous]
  rfl

/-- Recover the ordinary test directly at the chosen origin, in any slot.
Translation uses the same homogeneous map as affine invariance. -/
theorem Test.projective {R : Rows} {v : Fin 6 → Space} (h : Test R) (P : Space)
    (F : Hom) (w : Fin 6 → ℝ) (pos : ∀ i, 0 < w i)
    (e : ∀ i, R i = F (w i,w i • (v i-P))) : Certified v := by
  refine Or.inl (h.pull (F.comp (recenter P)) w pos ?_)
  intro i
  simp only [e i,ordinary,Function.comp_apply,LinearMap.comp_apply,recenter_row,← map_smul,
    Prod.smul_mk,smul_eq_mul,mul_one]

end
end Tame.Minor
end

/-! ## Intrexagon.Cone -/
section

/-!
# The two affine relations give a trefoil

Use the nonzero minor of A, B, C, D as the frame. Decoding the two
ordinary rows gives the barycentric relations for X and P directly.
-/
namespace Tame.Minor
open Triangle
noncomputable section
variable {v : Fin 6 → Space}

private theorem Test.frame_span (u : Test (ordinary v)) :
    Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0} = ⊤ := by
  let M := Submodule.span ℝ {v 1-v 0,v 3-v 0,v 4-v 0}
  have b : v 1-v 0 ∈ M := Submodule.subset_span (by simp)
  have c : v 3-v 0 ∈ M := Submodule.subset_span (by simp)
  have d : v 4-v 0 ∈ M := Submodule.subset_span (by simp)
  apply top_unique
  intro X _
  let R := ordinary v
  have ne : base ![R 0,R 0,R 0,R 1,R 3,R 4] ≠ 0 := right_ne_zero_of_mul u.L.ne'
  obtain ⟨a,i,j,k,rep⟩ := coords ne (affineRow (X+v 0))
  have img := congrArg (recenter (v 0)) rep
  simp only [map_add,map_smul] at img
  simp [R,ordinary,recenter_row] at img
  rw [img.2]
  exact M.add_mem (M.add_mem (M.smul_mem _ b) (M.smul_mem _ c)) (M.smul_mem _ d)

theorem Test.trefoil (u : Test (ordinary v)) : TrefoilHexagon v := by
  obtain ⟨x,z,w,a,e,f,h,l,rel,px,pz,pw,pa,pe,pf,ph,pl,xz,zw,wa⟩ := u.relations
  have read {i : Fin 6} {x z w a : ℝ}
      (e : ordinary v i = (-x) • ordinary v 1 + z • ordinary v 4 + w • ordinary v 3 - a • ordinary v 0) :
      Normal (x,z,w,a) ∧ v i = point (v 0) (v 1) (v 3) (v 4) (x,z,w,a) := by
    have r := congrArg decode e
    simp only [ordinary,Function.comp_apply,map_add,map_sub,map_smul,decode_row,Prod.smul_mk,
      Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul,mul_one,Prod.mk.injEq] at r
    exact ⟨r.1.symm,r.2⟩
  obtain ⟨hv,red⟩ := read rel.1
  obtain ⟨hd,blue⟩ := read rel.2
  have ord : Model.Ordered (cols (x,z,w,a) (e,f,h,l)) :=
    direct_order ⟨⟨⟨pz,pw,pa⟩,⟨pf,ph,pl⟩,sub_pos.mp zw,sub_pos.mp wa⟩,
      px,(mul_comm e z).trans_lt (sub_pos.mp xz)⟩ pe
  obtain ⟨E,eq,vp,dp,o⟩ := coefficient_frame (P := v) u.frame_span hv hd ord red blue
  rw [← eq]
  exact (Lift.Chamber.ordered_hex vp dp o).affine E

end
end Tame.Minor
end

/-! ## Intrexagon.Grid -/
section

/-!
# Uniform parameter grids

Once any witness exists, every sufficiently fine uniform parameter grid
contains a witness on the curve itself. No parametrization by length is used.
-/
namespace Tame
open Filter Topology Set
noncomputable section
variable {K : Knot} {n : ℕ}

def GridWitness (K : Knot) (n : ℕ) : Prop :=
  ∃ j : Fin 6 → Fin n, StrictMono j ∧
    TrefoilHexagon (fun i => K.curve ((j i).val / (n : ℝ)))

theorem GridWitness.inscribed (h : GridWitness K n) : HasTrefoilHexagon K := by
  obtain ⟨j,s,t⟩ := h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (j 0).pos
  refine ⟨fun i => (j i).val / (n : ℝ),?_,?_,t⟩
  · intro i k hik
    apply (div_lt_div_iff_of_pos_right hn).mpr
    exact_mod_cast Fin.lt_def.mp (s hik)
  · intro i
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_lt_one hn).mpr (by exact_mod_cast (j i).isLt)⟩

/-- Rounding the six parameters preserves every open condition at the
given configuration, including embeddedness with fixed knot type and the
strict signs of the minors. -/
theorem grids_of_stable {P : (Fin 6 → Space) → Prop} {t : Fin 6 → ℝ}
    (s : StrictMono t) (mem : ∀ i, t i ∈ Ico 0 1)
    (stable : ∀ᶠ v in 𝓝 (K.curve ∘ t), P v) :
    ∀ᶠ n : ℕ in atTop, ∃ j : Fin 6 → Fin n, StrictMono j ∧
      P (fun i => K.curve ((j i).val / (n : ℝ))) := by
  let k (n : ℕ) (i : Fin 6) := ⌊t i * (n : ℝ)⌋₊
  let u (n : ℕ) (i : Fin 6) : ℝ := k n i / (n : ℝ)
  have cv (i) : Tendsto (fun n => u n i) atTop (𝓝 (t i)) :=
    (tendsto_nat_floor_mul_div_atTop (mem i).1).comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n => K.curve ∘ u n) atTop (𝓝 (K.curve ∘ t)) :=
    tendsto_pi_nhds.mpr fun i => (K.continuous.tendsto _).comp (cv i)
  have ord : ∀ᶠ n : ℕ in atTop, StrictMono (u n) := by
    simp only [Fin.strictMono_iff_lt_succ]
    exact eventually_all.mpr fun i =>
      (cv i.castSucc).eventually_lt (cv i.succ) (s Fin.castSucc_lt_succ)
  filter_upwards [eventually_gt_atTop (0 : ℕ),ord,lim.eventually stable] with n hn so hit
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have ok (i) : k n i < n :=
    (Nat.floor_lt (mul_nonneg (mem i).1 pn.le)).mpr (by simpa using mul_lt_mul_of_pos_right (mem i).2 pn)
  refine ⟨fun i => ⟨k n i,ok i⟩,?_,hit⟩
  intro i j ij
  apply Fin.lt_def.mpr
  change k n i < k n j
  exact_mod_cast ((div_lt_div_iff_of_pos_right pn).mp (so ij))

theorem HasTrefoilHexagon.grids (h : HasTrefoilHexagon K) :
    ∀ᶠ n : ℕ in atTop, GridWitness K n := by
  obtain ⟨t,s,mem,tre⟩ := h
  exact grids_of_stable s mem tre.stable

theorem HasTrefoilHexagon.dyadic (h : HasTrefoilHexagon K) :
    ∀ᶠ m : ℕ in atTop, GridWitness K (2^m) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually h.grids

end
end Tame
end

/-! ## Intrexagon.Certificate -/
section

/-!
# A finite test for marked points on a knot

The two orders are the original one and the one beginning one vertex
later. Each test uses only signed real determinants. A strictly certified
witness gives strictly certified grid witnesses at all sufficiently fine
resolutions.
-/

namespace Tame.Minor
open Set Filter Topology Matrix
noncomputable section

def CertifiedGrid (K : Knot) (n : ℕ) : Prop :=
  ∃ j : Fin 6 → Fin n, StrictMono j ∧
    Certified (fun i => K.curve ((j i).val / (n : ℝ)))

variable {v : Fin 6 → Space} {K : Knot} {n : ℕ}

theorem rotate (h : TrefoilHexagon v) (k : Fin 6) : TrefoilHexagon (shift v k) := by
  obtain ⟨emb,m,iso⟩ := h
  refine ⟨?_,m,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ e
    have same : polygonMap v (i+k,s) = polygonMap v (j+k,t) := by
      simpa [polygonMap,shift,add_right_comm] using e
    have eq := emb same
    exact Prod.ext (add_right_cancel (show i+k=j+k from congrArg Prod.fst eq))
      (show s=t from congrArg Prod.snd eq)
  · unfold shift
    rwa [polygon_range_rotate]

theorem Certified.trefoil (h : Certified v) : TrefoilHexagon v := by
  rcases h with a|a
  · exact a.trefoil
  have b := Tame.Minor.rotate (a.trefoil) (-1)
  have rev : shift (shift v 1) (-1) = v := by
    funext i
    simp [shift, add_assoc]
  rwa [rev] at b

theorem HasCertificate.inscribed (h : HasCertificate K) : HasTrefoilHexagon K := by
  obtain ⟨t,s,m,c⟩ := h
  exact ⟨t,s,m,c.trefoil⟩

theorem HasCertificate.grids (h : HasCertificate K) :
    ∀ᶠ n : ℕ in atTop, CertifiedGrid K n := by
  obtain ⟨t,s,mem,tre⟩ := h
  exact grids_of_stable s mem tre.stable

theorem HasCertificate.dyadic (h : HasCertificate K) :
    ∀ᶠ m : ℕ in atTop, CertifiedGrid K (2^m) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually h.grids

end
end Tame.Minor
end

end
