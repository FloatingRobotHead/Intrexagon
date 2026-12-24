module

public import Intrexagon.SlopeBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {u z : Plane} {s t : T} {a b : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k : ℝ}
variable {f : R3 → R3}

abbrev front (F : Domain → R3) (m : ℤ) := firstBand F m '' flank
abbrev rear (F : Domain → R3) (m : ℤ) := secondBand F m '' flank
abbrev lids (d e : Plane → R3) := panel d ∪ panel e

theorem front_rear (F m) : front F m ∪ rear F m = F '' skin := by
  rw [front,rear,firstBand,secondBand,image_comp,image_comp,← image_union,← sides,exchange_full]

structure Parallel (F : Domain → R3) (m : ℤ) (d e : Plane → R3) : Prop where
  lining : Lining F
  first : ProperDisk F m 0 d
  second : ProperDisk F m (1/2) e
  sep : Disjoint (panel d) (panel e)

namespace Parallel
variable (j : Parallel F m d e)
include j

theorem top (i : z ∈ Poly.edge) :
    firstBand F m (1,z) = d z ∧ secondBand F m (1,z) = d z := by
  have a : firstBand F m (1,z) = d z := by
    rw [j.first.rim_eq _ i]
    change twistMap F m ((1-1)/4,z) = _
    norm_num
  exact ⟨a,(congrArg (exchange F m) (shared abs_one z).symm).trans a⟩

theorem bottom (i : z ∈ Poly.edge) :
    firstBand F m (-1,z) = e z ∧ secondBand F m (-1,z) = e z := by
  have a : firstBand F m (-1,z) = e z := by
    rw [j.second.rim_eq _ i]
    change twistMap F m ((1- -1)/4,z) = _
    norm_num
  exact ⟨a,(congrArg (exchange F m) (shared (by norm_num : |(-1:ℝ)| = 1) z).symm).trans a⟩

theorem seams : front F m ∩ rear F m = seam d ∪ seam e := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,i,rfl⟩,⟨y,h,k⟩⟩
    obtain ⟨_,t⟩ := ends_only i.1 h.1 (j.lining.exchange_inj i.2 h.2 k.symm)
    obtain ⟨z,m,rfl|rfl⟩ := box_ends i.1 t
    · have u := edge_iff.mpr (show ‖z‖ = 1 from i.2)
      rw [(j.top u).1]
      exact Or.inl (by rw [seam,range_comp]; exact mem_image_of_mem _ u)
    have u := edge_iff.mpr (show ‖z‖ = 1 from i.2)
    rw [(j.bottom u).1]
    exact Or.inr (by rw [seam,range_comp]; exact mem_image_of_mem _ u)
  rintro _ (⟨s,rfl⟩|⟨s,rfl⟩)
  · have h := flank_mem abs_one (mem_range_self (f:=rim) s)
    obtain ⟨a,b⟩ := j.top (mem_range_self s)
    exact ⟨⟨_,h,a⟩,⟨_,h,b⟩⟩
  have h := flank_mem (by norm_num : |(-1:ℝ)| = 1) (mem_range_self (f:=rim) s)
  obtain ⟨a,b⟩ := j.bottom (mem_range_self s)
  exact ⟨⟨_,h,a⟩,⟨_,h,b⟩⟩

end Parallel
end
end Tame.Subdivision

end
