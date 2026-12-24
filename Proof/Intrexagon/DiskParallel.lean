module

public import Intrexagon.DiskWeight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Topology Filter Metric WeakSakuma Sides Poly Banks Subdivision
noncomputable section
variable {x y : R3} {U V W : Set R3} {f g : R3 → ℝ} {d e : Plane → R3}

theorem parallel_disk (p : Disk d) (q : Disk e) (j : panel e ⊆ face d)
    (t : Split W U V) (c : IsPreconnected (panel e ∩ closure U))
    (m : Disjoint U (panel d)) :
    ∃ h, Disk h ∧ EqOn h e Poly.edge ∧ Disjoint (face h) (panel d ∪ closure U) := by
  have a := j.trans (face_sub d)
  obtain ⟨f,r⟩ := coherent_disk p q j
  obtain ⟨g,b,l⟩ := outward r t c m a
  obtain ⟨w,k⟩ := face_weight q a (face_closed p q a)
  let O := {x | ∀ᶠ y in 𝓝 x, 0 < g y → y ∉ panel d ∪ closure U}
  have o : IsOpen O := isOpen_setOfPred_eventually_nhds
  have i : panel e ⊆ O := fun x n => l x n
  obtain ⟨G,v,z,u⟩ := k.raise_region sdiff_subset
    (fun x n => local_level p (j n) (b x n)) q.compact a o i
  have y : Form (panel e) G := v.pl.1 _ q.compact
  refine ⟨G ∘ e,⟨G.continuous.comp_continuousOn q.cont,
    fun _ h _ k eq => q.inj h k (G.injective eq), y.comp q.pl (mapsTo_image _ _)⟩,?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    exact z ⟨a (seam_sub _ (mem_range_self s)),disjoint_right.mp q.exclude (mem_range_self _)⟩
  apply disjoint_left.mpr
  rintro _ ⟨x,h,rfl⟩
  have n := face_sub e (mem_image_of_mem e h)
  have B := stays v.off (i n)
  exact Filter.Eventually.self_of_nhds B (u _ n fun y => y.2 (mem_image_of_mem e h))

end
end Tame.Cut

end
