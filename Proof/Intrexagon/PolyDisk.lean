module

public import Intrexagon.PolyCube

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

theorem polygon_edge {f : Plane → R3} (p : Form edge f) (c : ContinuousOn f edge) :
    Polygonal (range (f ∘ rim)) :=
  rim_polygon p (c.comp_continuous rim_cont (fun _ => mem_range_self _))

structure Disk (d : Plane → R3) : Prop where
  cont : ContinuousOn d slab
  inj : InjOn d slab
  pl : Form slab d

variable {d : Plane → R3}

theorem Disk.inverse (m : Disk d) : Writes slab d id := square_inverse m.pl m.cont m.inj

theorem Disk.poly (m : Disk d) : Polygonal (range (d ∘ rim)) :=
  polygon_edge (m.pl.mono rim_subset_slab) (m.cont.mono rim_subset_slab)

theorem Disk.trace (m : Disk d) : IsClosedEmbedding (d ∘ rim) :=
  (m.cont.comp_continuous rim_cont (fun s => (rim_norm s).le)).isClosedEmbedding
    (fun s t h => rim_inj (m.inj (rim_norm s).le (rim_norm t).le h))

theorem Disk.planes (m : Disk d) : FlatCover (d '' slab) 2 :=
  FlatCover.of_form m.pl

theorem Disk.compact (m : Disk d) : IsCompact (d '' slab) := slab_compact.image_of_continuousOn m.cont

theorem Disk.split (d : Plane → R3) : d '' slab = d '' inner ∪ range (d ∘ rim) := by
  rw [range_comp,← image_union,show inner ∪ range rim = slab from
    Subset.antisymm (union_subset inner_slab rim_subset_slab) (fun _ h => slab_cases h)]

theorem Disk.exclude (m : Disk d) : Disjoint (d '' inner) (range (d ∘ rim)) := by
  rw [range_comp]
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,h,rfl⟩ ⟨y,k,e⟩
  obtain rfl := m.inj (rim_subset_slab k) (inner_slab h) e
  exact (inner_iff.mp h).ne (edge_iff.mp k)

theorem Disk.full (m : Disk d) : closure (d '' inner) = d '' slab := by
  refine Subset.antisymm (closure_minimal (image_mono inner_slab) m.compact.isClosed) ?_
  have a : closure inner = slab := by rw [inner,closure_ball _ one_ne_zero,slab_closedBall]
  exact image_subset_iff.mpr fun x h => ((m.cont x h).mono inner_slab).mem_closure_image
    (show x ∈ closure inner by rwa [a])

end
end Tame.Poly

end
