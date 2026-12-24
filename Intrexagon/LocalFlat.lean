module

public import Intrexagon.TubeWall

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {E : Sphere ≃ₜ World} {S : Set R3} {x y : R3} {u v z : Plane} {t : T} {a b r : ℝ}
open Tame.Cut
variable {D : Set Plane} {d : Plane → R3}

theorem flat_patch (p : Form D d) (c : ContinuousOn d D) (i : InjOn d D) (k : IsCompact D)
    (j : D ∈ 𝓝 0) (l : d '' D ⊆ S) (r : d '' D ∈ 𝓝[S] x) (e : d 0 = x) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E x = 0 ∧ Sides.LocalPlane S E x := by
  have A := (Fit.inclusion c i).inverse k
  have surf : Surface (d '' D) :=
    fun _ _ => ⟨_,_,self_mem_nhdsWithin,A.cont,A.inj⟩
  obtain ⟨E,b,z,t⟩ := surf.pl_chart p c i j (fun _ h => mem_image_of_mem _ h) e
  refine ⟨E,b,z,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp r,t] with y h a
  exact (Iff.intro h (@l y)).trans a

theorem local_disk (p : Disk d) (v : u ∈ Poly.inner) :
    ∃ E : R3 ≃ₜ R3, PL.Both E ∧ E (d u) = 0 ∧ Sides.LocalPlane (panel d) E (d u) := by
  let D := (fun x => x+u) ⁻¹' slab
  have m : MapsTo (fun x => x+u) D slab := fun _ h => h
  have k : IsCompact D := (Homeomorph.addRight u).isCompact_preimage.mpr slab_compact
  apply flat_patch (d := fun x => d (x+u)) (p.pl.comp ((Writes.ident D id).add (Writes.const D id _)) m)
    (p.cont.comp (continuous_id.add continuous_const).continuousOn m)
    (p.inj.comp (fun _ _ _ _ e => add_right_cancel e) m) k _ _ _ (by simp)
  · exact (Homeomorph.addRight u).continuous.continuousAt.preimage_mem_nhds
      (by simpa using slab_nhds v)
  · exact image_subset_iff.mpr fun _ i => mem_image_of_mem _ (m i)
  apply mem_of_superset self_mem_nhdsWithin
  rintro _ ⟨y,h,rfl⟩
  exact ⟨y-u,show y-u+u ∈ slab by simpa,by simp⟩

end
end Tame.Subdivision

end
