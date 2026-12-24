module

public import Intrexagon.SlopeBands

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {z : Plane} {s t : T} {a b : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}

structure ProperDisk (F : Domain → R3) (m : ℤ) (a : ℝ) (d : Plane → R3) : Prop extends Disk d where
  rim_eq : ∀ z ∈ Poly.edge, d z = twistMap F m (a,z)
  out : Disjoint (face d) (F '' Tube)

theorem slope_disk (D : SlopeSquare F m) : ProperDisk F m 0 D.d := by
  refine ⟨⟨D.cont,D.inj,formulas_iff.mp D.form⟩,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    rw [twist_zero,D.edge]
  apply disjoint_left.mpr
  rintro _ ⟨x,i,rfl⟩
  exact D.inside _ (inner_iff.mp i)

theorem ProperDisk.boundary (p : ProperDisk F m a d) : seam d = wallLoop F m a := by
  rw [seam,range_comp]
  exact EqOn.image_eq (show EqOn d (fun z => twistMap F m (a,z)) Poly.edge from fun _ h => p.rim_eq _ h)

theorem wallLoop_skin : wallLoop F m a ⊆ F '' skin :=
  image_subset_iff.mpr fun _ _ => twist_skin _ _ _

theorem wallLoop_band (l : k ∈ Icc a b) : wallLoop F m k ⊆ wallBand F m a b := by
  rintro _ ⟨x,i,rfl⟩
  exact ⟨(k,x),⟨l,i⟩,rfl⟩

theorem wallBand_skin : wallBand F m a b ⊆ F '' skin :=
  image_subset_iff.mpr fun _ _ => twist_skin _ _ _

theorem ProperDisk.touch (p : ProperDisk F m a d) : panel d ∩ F '' Tube = wallLoop F m a := by
  rw [← p.boundary,panel,Disk.split,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp p.out,empty_union]
  exact inter_eq_self_of_subset_left
    (show seam d ⊆ F '' Tube by rw [p.boundary]; exact wallLoop_skin.trans (image_mono skin_tube))

theorem ProperDisk.foreign (p : ProperDisk F m a d) (t : Lining F) :
    Disjoint (F '' OpenTube) (panel d) := by
  apply disjoint_left.mpr
  intro y i j
  exact disjoint_left.mp t.split.miss i
    (wallLoop_skin (p.touch.subset ⟨j,image_mono open_tube i⟩))

theorem Lining.band_away (t : Lining F) (n : b < a+1) (i : a ≤ k) (l : k < b) :
    Disjoint (wallBand F m a k) (wallLoop F m b) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨s,x⟩,⟨⟨h,p⟩,q⟩,rfl⟩ ⟨y,j,e⟩
  have w := t.twist_inj (m:=m) n
    (show (s,x) ∈ band a b from ⟨⟨h,p.trans l.le⟩,q⟩)
    (show (b,y) ∈ band a b from ⟨⟨i.trans l.le,le_rfl⟩,j⟩) e.symm
  exact (lt_of_le_of_lt p l).ne (congrArg Prod.fst w)

end
end Tame.Subdivision

end
