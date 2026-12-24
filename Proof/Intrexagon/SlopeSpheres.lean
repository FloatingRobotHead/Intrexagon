module

public import Intrexagon.SlopeSeam
public import Intrexagon.BankCompact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {X S : Set R3} {x y : R3} {u v z : Plane} {t : T} {a : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {l : ℝ}
variable {f g : R3 → R3}
abbrev up (S : Set R3) := OnePoint.some '' S
abbrev inside (F : Domain → R3) := up (F '' OpenTube)
abbrev beyond (F : Domain → R3) := (up (F '' Tube))ᶜ

theorem Lining.compact_split (t : Lining F) :
    Split (up (F '' skin)) (inside F) (beyond F) := by
  have h := t.split.compactify OnePoint.isOpenEmbedding_coe
    (by rw [t.closure_eq]; exact compact_tube.image_of_continuousOn t.cont)
    (by rw [← angles_range]; exact isConnected_range t.param.continuous)
  rw [t.closure_eq] at h
  exact h

def Caps (f : R3 → R3) (d e : Plane → R3) :=
  ∃ g, Param g (f '' flank ∪ lids d e) ∧ EqOn g f flank ∧
    (∀ z ∈ slab, g (1,z) = d z) ∧ (∀ z ∈ slab, g (-1,z) = e z)

theorem flank_mid : ((0,rim 0):R3) ∈ flank :=
  ⟨box_iff.mpr ⟨by norm_num,(rim_norm _).le⟩,rim_norm _⟩

theorem Lining.mid_exclusive (t : Lining F) (m : ℤ) :
    (front F m \ rear F m).Nonempty ∧ (rear F m \ front F m).Nonempty := by
  refine ⟨⟨_,mem_image_of_mem (firstBand F m) flank_mid,?_⟩,
    ⟨_,mem_image_of_mem (secondBand F m) flank_mid,?_⟩⟩
  · rintro ⟨y,i,h⟩
    have v := (ends_only flank_mid.1 i.1 (t.exchange_inj (m:=m) flank_mid.2 i.2 h.symm)).2
    norm_num at v
  rintro ⟨x,i,h⟩
  obtain ⟨u,v⟩ := ends_only i.1 flank_mid.1 (t.exchange_inj (m:=m) i.2 flank_mid.2 h)
  rw [u] at v
  norm_num at v

theorem front_skin : front F m ⊆ F '' skin := subset_union_left.trans (front_rear F m).subset
theorem rear_skin : rear F m ⊆ F '' skin := subset_union_right.trans (front_rear F m).subset

namespace Parallel
variable (j : Parallel F m d e)
include j

theorem first_caps : Caps (firstBand F m) d e :=
  close_flank j.lining.firstBand_fit j.lining.firstBand_form.1
    j.first.toDisk j.second.toDisk (fun _ i => (j.top i).1) (fun _ i => (j.bottom i).1)
    (j.first.out.symm.mono_left (front_skin.trans (image_mono skin_tube)))
    (j.second.out.symm.mono_left (front_skin.trans (image_mono skin_tube))) j.sep

theorem second_caps : Caps (secondBand F m) d e :=
  close_flank j.lining.secondBand_fit j.lining.secondBand_form.1
    j.first.toDisk j.second.toDisk (fun _ i => (j.top i).2) (fun _ i => (j.bottom i).2)
    (j.first.out.symm.mono_left (rear_skin.trans (image_mono skin_tube)))
    (j.second.out.symm.mono_left (rear_skin.trans (image_mono skin_tube))) j.sep

theorem overlap (v : X ⊆ F '' skin) (l : front F m ∩ rear F m ⊆ X) :
    X ∩ lids d e = front F m ∩ rear F m := by
  have a : lids d e ∩ F '' Tube = front F m ∩ rear F m := by
    rw [lids,union_inter_distrib_right,j.first.touch,j.second.touch,
      j.seams,j.first.boundary,j.second.boundary]
  exact Subset.antisymm (fun _ i => a.subset ⟨i.2,image_mono skin_tube (v i.1)⟩)
    (fun _ i => ⟨l i,(a.symm.subset i).1⟩)

theorem avoids (v : X ⊆ F '' skin) :
    Disjoint (F '' OpenTube) (X ∪ lids d e) :=
  disjoint_union_right.mpr ⟨j.lining.split.miss.mono_right v,disjoint_union_right.mpr
    ⟨j.first.foreign j.lining,j.second.foreign j.lining⟩⟩

end Parallel
end
end Tame.Subdivision

end
