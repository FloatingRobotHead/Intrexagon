module

public import Intrexagon.PolyCap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown
noncomputable section

variable {a : T → R3} {S L : Set R3} {d g f : Plane → R3}

def Loop (L : Set R3) : Prop := (∃ a : T → R3, IsClosedEmbedding a ∧ range a = L) ∧ FiniteHulls L 2

theorem Disk.loop (p : Disk d) : Loop (range (d ∘ rim)) := ⟨⟨_,p.trace,rfl⟩,p.poly.hulls⟩

theorem disk_subset (d : Plane → R3) (s : range (d ∘ rim) ⊆ S)
    (m : ∀ x, ‖x‖ < 1 → d x ∈ S) : d '' slab ⊆ S := by
  rw [Disk.split]
  exact union_subset (image_subset_iff.mpr fun _ k => m _ (inner_iff.mp k)) s

theorem Round.cap (p : Round S) (j : Loop L) (m : L ⊆ S) :
    ∃ d, Disk d ∧ range (d ∘ rim) = L ∧ d '' slab ⊆ S := by
  obtain ⟨⟨a,h,rfl⟩,b⟩ := j
  obtain ⟨d,g,k,rfl⟩ := p.pair
  obtain ⟨z,t,n⟩ := k.a.misses h
  obtain ⟨f,c,i,w,e,l⟩ := k.loose h b m t n
  exact ⟨f,⟨c,i,w⟩,e,disk_subset _ (e.symm ▸ m) (fun x q => (l x q).1)⟩

theorem Disk.meet (p : Disk d) (m : d '' slab ⊆ S) {U : Set R3} {x : R3}
    (a : x ∈ d '' slab) (b : U ∈ 𝓝[S] x) : ∃ y ∈ inner, d y ∈ U := by
  rw [← p.full] at a
  obtain ⟨V,v,t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp b
  obtain ⟨_,k,y,h,rfl⟩ := mem_closure_iff_nhds.mp a V v
  exact ⟨y,h,t ⟨k,m ⟨y,inner_slab h,rfl⟩⟩⟩

theorem Pair.choose (p : Pair d g) (j : Disk f) (m : f '' slab ⊆ d '' slab ∪ g '' slab) :
    ∃ x ∈ f '' inner, LooseDisk id (range (f ∘ rim)) ((d '' slab ∪ g '' slab) \ {x}) := by
  have y := (show f 0 ∈ f '' inner from mem_image_of_mem f zero_inner)
  have b := p.round.surface.disk j m (f 0) y
  have t : range (f ∘ rim) ⊆ d '' slab ∪ g '' slab := by
    rw [range_comp]
    exact (image_mono rim_subset_slab).trans m
  rcases m (mem_image_of_mem f (inner_slab zero_inner)) with w|w
  · obtain ⟨u,l,r⟩ := p.a.meet subset_union_left w b
    exact ⟨_,r,p.loose j.trace j.poly.hulls t l (disjoint_left.mp j.exclude r)⟩
  obtain ⟨u,l,r⟩ := p.b.meet subset_union_right w b
  rw [union_comm] at t ⊢
  exact ⟨_,r,p.symm.loose j.trace j.poly.hulls t l (disjoint_left.mp j.exclude r)⟩

theorem Round.other (p : Round S) (j : Disk f) (m : f '' slab ⊆ S) :
    ∃ g, Pair f g ∧ S = f '' slab ∪ g '' slab := by
  obtain ⟨d,k,w,rfl⟩ := p.pair
  obtain ⟨x,l,t⟩ := w.choose j m
  obtain ⟨g,c,i,h,b,u⟩ := t.prescribe j.trace.isEmbedding j.trace.injective
    (j.pl.mono rim_subset_slab) (fun _ => rfl)
  have a : Disk g := ⟨c,i,h⟩
  have e : EqOn f g edge := by
    rintro _ ⟨s,rfl⟩
    exact (b s).symm
  have q : f ∘ rim = g ∘ rim := funext fun s => (b s).symm
  have s : g '' slab ⊆ d '' slab ∪ k '' slab := by
    apply disk_subset g _ (fun y z => (u y z).1)
    rw [← q,range_comp]
    exact (image_mono rim_subset_slab).trans m
  have r : Pair f g := by
    refine ⟨j,a,e,disjoint_left.mpr ?_⟩
    intro y z n
    have v := a.whole p.surface s j.connected ((image_mono inner_slab).trans m)
      (by rw [← q]; exact j.exclude) ⟨y,z,n⟩
    obtain ⟨i,h,rfl⟩ := v l
    exact (u i (inner_iff.mp h)).2 rfl
  exact ⟨g,r,(r.round.eq p (union_subset m s)).symm⟩

theorem Round.jordan (p : Round S) (j : Loop L) (m : L ⊆ S) :
    ∃ d g, Pair d g ∧ S = d '' slab ∪ g '' slab ∧ range (d ∘ rim) = L := by
  obtain ⟨d,k,t,w⟩ := p.cap j m
  obtain ⟨g,a,b⟩ := p.other k w
  exact ⟨d,g,a,b,t⟩

theorem Pair.alternative (p : Pair d g) {D : Set R3} (t : IsPreconnected D)
    (m : D ⊆ d '' slab ∪ g '' slab) (b : Disjoint D (range (d ∘ rim))) :
    D ⊆ d '' inner ∨ D ⊆ g '' inner := by
  rcases (D ∩ d '' inner).eq_empty_or_nonempty with n|n
  · right
    intro x a
    have h := b
    rw [p.same_rim] at h
    rcases m a with w|w
    · rw [Disk.split] at w
      exact (notMem_empty x (n ▸ (show x ∈ D ∩ d '' inner from
        ⟨a,w.resolve_right (disjoint_left.mp b a)⟩))).elim
    rw [Disk.split] at w
    exact w.resolve_right (disjoint_left.mp h a)
  exact Or.inl (p.a.whole p.round.surface subset_union_left t m b n)

end
end Tame.Poly

end
