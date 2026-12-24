module

public import Intrexagon.DiskOutward

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Topology Filter Metric WeakSakuma Sides Poly Banks Subdivision
noncomputable section
variable {x y : R3} {D V : Set R3} {f g : R3 → ℝ} {d e : Plane → R3}

theorem local_level (p : Disk d) (i : x ∈ face d) (n : Nearby (panel d) f x) :
    LevelAt (panel d) f x := by
  obtain ⟨z,m,rfl⟩ := i
  exact level_of_chart n (local_disk p m)

theorem face_closed (p : Disk d) (q : Disk e) (j : panel e ⊆ panel d) :
    IsClosed (panel d \ face e) := by
  have g := (Fit.inclusion p.cont p.inj).inverse slab_compact
  have s : Surface (panel d) := fun _ _ => ⟨_,_,self_mem_nhdsWithin,g.cont,g.inj⟩
  apply isClosed_of_closure_subset
  intro y h
  refine ⟨closure_minimal sdiff_subset p.compact.isClosed h,?_⟩
  intro n
  obtain ⟨V,a,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (s.disk q j y n)
  obtain ⟨_,i,k,t⟩ := mem_closure_iff_nhds.mp h V a
  exact t (b ⟨i,k⟩)

end
end Tame.Cut

end
