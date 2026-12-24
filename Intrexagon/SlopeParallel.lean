module

public import Intrexagon.SlopeStrip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {u z : Plane} {s t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}

theorem ProperDisk.separate (p : ProperDisk F m 0 d) (t : Lining F)
    (i : 0 ≤ a) (j : a < b) (k : b < 1) :
    Disjoint (panel d ∪ wallBand F m 0 a) (wallLoop F m b) := by
  have h := t.band_away (m:=m) (a:=0) (by simpa using k) i j
  refine disjoint_union_left.mpr ⟨?_,h⟩
  apply disjoint_left.mpr
  intro y r n
  exact disjoint_left.mp h (wallLoop_band (left_mem_Icc.mpr i)
    (p.touch.subset ⟨r,image_mono skin_tube (wallLoop_skin n)⟩)) n

theorem ProperDisk.parallel (p : ProperDisk F m 0 d) (t : Lining F) :
    ∃ e, ProperDisk F m (1/2) e ∧ Disjoint (panel d) (panel e) := by
  obtain ⟨h,H,A,B⟩ := p.attach t (r:=3/4) (by norm_num) (by norm_num)
  obtain ⟨l,L,C,D⟩ := p.attach t (r:=1/2) (by norm_num) (by norm_num)
  have x : seam h = wallLoop F m (3/4) := by
    rw [seam,range_comp]; exact EqOn.image_eq (show EqOn h
      (fun z => twistMap F m (3/4,z)) Poly.edge from fun _ m => B _ m)
  have a : panel l ⊆ face h := by
    rw [C]
    have s : wallBand F m 0 (1/2) ⊆ wallBand F m 0 (3/4) :=
      image_mono (prod_mono (Icc_subset_Icc le_rfl (by norm_num)) Subset.rfl)
    have z := (union_subset_union_right (panel d) s).trans A.symm.subset
    intro y i
    refine ((Disk.split h).subset (z i)).resolve_right ?_
    rw [← show seam h = range (h ∘ rim) from rfl,x]
    exact disjoint_left.mp (p.separate t (by norm_num) (by norm_num) (by norm_num)) i
  have b : IsPreconnected (panel l ∩ closure (F '' OpenTube)) := by
    rw [C,t.closure_eq,union_inter_distrib_right,p.touch,
      inter_eq_self_of_subset_left (wallBand_skin.trans (image_mono skin_tube)),
      union_eq_self_of_subset_left (wallLoop_band (left_mem_Icc.mpr (by norm_num)))]
    exact (band_conn _ _).image _ t.twist_cont
  have c : Disjoint (F '' OpenTube) (panel h) := by
    rw [A]
    exact disjoint_union_right.mpr ⟨p.foreign t,t.split.miss.mono_right wallBand_skin⟩
  obtain ⟨e,q,y,z⟩ := parallel_disk H L a t.split b c
  rw [t.closure_eq] at z
  have j : ProperDisk F m (1/2) e :=
    ⟨q,fun u i => (y i).trans (D _ i),z.mono_right subset_union_right⟩
  refine ⟨e,j,?_⟩
  change Disjoint (panel d) (e '' slab)
  rw [Disk.split,disjoint_union_right]
  refine ⟨z.symm.mono_left ((subset_union_left.trans A.symm.subset).trans subset_union_left),?_⟩
  change Disjoint _ (seam e)
  rw [j.boundary]
  exact (p.separate t (a:=0) (b:=1/2) le_rfl (by norm_num) (by norm_num)).mono_left subset_union_left

end
end Tame.Subdivision

end
