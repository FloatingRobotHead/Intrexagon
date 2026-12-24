module

public import Tame.StandardTorusRadial
public import Tame.StandardTorusMatching

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Diagram.StandardMatch
open Set Real Tame.OneHole.Extraction.SideDiagram TwoStrand
noncomputable section

def triangularRadius : C(directions,ℝ) :=
  ⟨fun v => (triangleGauge (unalignCentered v.val))⁻¹,
    ((gauges_continuous.1.comp unalign_continuous).comp continuous_subtype_val).inv₀
      (fun v => (gauges_pos (unalign_nonzero (ray_ne v))).1.ne')⟩

def pentagonalRadius : C(directions,ℝ) :=
  ⟨fun v => (pentagonGauge (unalignCentered v.val))⁻¹,
    ((gauges_continuous.2.comp unalign_continuous).comp continuous_subtype_val).inv₀
      (fun v => (gauges_pos (unalign_nonzero (ray_ne v))).2.ne')⟩

def torusInnerRadius : C(directions,ℝ) :=
  ⟨fun v => 2-radiusGap v.val.1,continuous_const.sub (radiusGap_continuous.comp continuous_subtype_val.fst)⟩

def torusOuterRadius : C(directions,ℝ) :=
  ⟨fun v => 2+radiusGap v.val.1,continuous_const.add (radiusGap_continuous.comp continuous_subtype_val.fst)⟩

theorem gap_le_one {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) : radiusGap x ≤ 1 := by
  have eq := cos_arccos hx.1 hx.2
  let t := arccos x/2
  have angle : 2*t=arccos x := by dsimp [t]; ring
  have range := radiusGap_cos t
  rw [angle,eq] at range
  rw [range]; exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩

theorem radius_profile_properties (v : directions) :
    0<triangularRadius v ∧ 0<pentagonalRadius v ∧ 0<torusInnerRadius v ∧
    torusInnerRadius v≤torusOuterRadius v ∧
    (triangularRadius v=pentagonalRadius v ↔ torusInnerRadius v=torusOuterRadius v) := by
  have pn := unalign_nonzero (ray_ne v)
  have g := gauges_pos pn
  have bounds := (direction_bounds v).1
  have cap := gap_le_one bounds
  have nonneg : 0≤radiusGap v.val.1 := abs_nonneg _
  refine ⟨inv_pos.mpr g.1,inv_pos.mpr g.2,?_,?_,?_⟩
  · exact sub_pos.mpr (cap.trans_lt one_lt_two)
  · exact (sub_le_self _ nonneg).trans (le_add_of_nonneg_right nonneg)
  change (triangleGauge (unalignCentered v.val))⁻¹ = (pentagonGauge (unalignCentered v.val))⁻¹ ↔
    2-radiusGap v.val.1 = 2+radiusGap v.val.1
  rw [inv_inj,(wedge_tests v).2]
  rw [sub_eq_add_neg,add_right_inj,neg_eq_self,radiusGap_vanishes bounds.1]

theorem aligned_radial_match :
    ∃ F : Plane → Plane,
      (∀ S : Set Space, AmbientIsotopic S ((fun p => liftPoint (F (planar p)) (p 2)) '' S)) ∧
      ∀ v : directions,
        F ((min (triangularRadius v) (pentagonalRadius v)) • v.val)=torusInnerRadius v • v.val ∧
        F ((max (triangularRadius v) (pentagonalRadius v)) • v.val)=torusOuterRadius v • v.val := by
  let a : C(directions,ℝ) := ⟨fun v => min (triangularRadius v) (pentagonalRadius v),
    triangularRadius.continuous.min pentagonalRadius.continuous⟩
  let b : C(directions,ℝ) := ⟨fun v => max (triangularRadius v) (pentagonalRadius v),
    triangularRadius.continuous.max pentagonalRadius.continuous⟩
  have pos (v) : 0 < a v := lt_min (radius_profile_properties v).1 (radius_profile_properties v).2.1
  have ab (v) : a v ≤ b v := (min_le_left _ _).trans (le_max_left _ _)
  have e (v) : a v=b v ↔ torusInnerRadius v=torusOuterRadius v :=
    (inf_eq_sup (a := triangularRadius v) (b := pentagonalRadius v)).trans
      (radius_profile_properties v).2.2.2.2
  refine ⟨mapPlane a b torusInnerRadius torusOuterRadius,radial_ambient_motion a b _ _ pos
    (fun v => (radius_profile_properties v).2.2.1) ab
    (fun v => (radius_profile_properties v).2.2.2.1) e,?_⟩
  intro v
  obtain ⟨lo,hi⟩ := rayMap_marks (pos v) (ab v) (e v).mp
  change mapPlane a b _ _ (a v • v.val) = _ ∧ mapPlane a b _ _ (b v • v.val) = _
  rw [mapPlane_ray pos ab v (pos v).le,mapPlane_ray pos ab v ((pos v).le.trans (ab v)),lo,hi]
  exact ⟨rfl,rfl⟩

end
end Tame.Diagram.StandardMatch

end
