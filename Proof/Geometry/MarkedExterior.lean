module
public import ArrBox
public import PolyImage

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
