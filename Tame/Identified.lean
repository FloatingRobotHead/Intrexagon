module

public import Tame.FrameMap
public import PolygonKnot
public import Tame.Chamber
public import Tame.StandardTorusIdentification

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift.Chamber
open Model OneHole.Extraction.SideDiagram Diagram Diagram.StandardMatch
noncomputable section

def standardV : Data := (9,10,8,6)
def standardD : Data := (12,15,15,13)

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
