module

public import Intrexagon.CutLift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S D L : Set R3} {x : R3} {f g : R3 → ℝ} {a b d e : Plane → R3}

abbrev panel (d : Plane → R3) := d '' slab
abbrev face (d : Plane → R3) := d '' inner
abbrev seam (d : Plane → R3) := range (d ∘ rim)

structure Divide (S : Set R3) (d e : Plane → R3) : Prop extends Pair d e where
  union : S = panel d ∪ panel e

theorem Divide.symm (q : Divide S d e) : Divide S e d :=
  ⟨q.toPair.symm,q.union.trans (union_comm _ _)⟩

theorem Divide.round (q : Divide S d e) : Round S := q.union.symm ▸ q.toPair.round

theorem Divide.left (q : Divide S d e) : panel d ⊆ S := q.union.symm ▸ subset_union_left
theorem Divide.right (q : Divide S d e) : panel e ⊆ S := q.symm.left
theorem face_sub (d : Plane → R3) : face d ⊆ panel d := image_mono inner_slab
theorem seam_sub (d : Plane → R3) : seam d ⊆ panel d := by
  rw [seam,range_comp]
  exact image_mono rim_subset_slab

theorem Divide.trace (q : Divide S d e) : seam d = seam e := congrArg range q.same_rim

theorem Divide.in_face (_q : Divide S d e) (m : x ∈ panel d) (n : x ∉ seam d) : x ∈ face d :=
  ((Disk.split d).subset m).resolve_right n

theorem Divide.out (q : Divide S d e) (m : x ∈ S) (n : x ∉ panel e) : x ∈ face d :=
  q.in_face ((q.union.subset m).resolve_right n) fun h => n (seam_sub e (q.trace ▸ h))

theorem Divide.cases (q : Divide S d e) (m : x ∈ S) (n : x ∉ seam d) : x ∈ face d ∨ x ∈ face e :=
  (q.union.subset m).imp (fun k => q.in_face k n) (fun k => q.symm.in_face k (q.trace ▸ n))

theorem Divide.near (q : Divide S d e) (m : x ∈ face d) : SameAt S (panel d) x := by
  rw [q.union]; exact disk_near q.toPair m

theorem Divide.only (q : Divide S d e) (h : IsPreconnected D) (m : D ⊆ S)
    (i : Disjoint D (seam d)) : D ⊆ face d ∨ D ⊆ face e :=
  q.toPair.alternative h (m.trans q.union.subset) i

theorem divide_off (p : Round S) (l : Loop L) (s : L ⊆ S) (i : x ∈ S) (t : x ∉ L) :
    ∃ d e, Divide S d e ∧ seam d = L ∧ x ∈ face e := by
  obtain ⟨d,e,r,u,z⟩ := p.jordan l s
  change seam d = L at z
  have q : Divide S d e := ⟨r,u⟩
  rcases q.cases i (show x ∉ seam d from z.symm ▸ t) with a|a
  · exact ⟨e,d,q.symm,q.trace.symm.trans z,a⟩
  exact ⟨d,e,q,z,a⟩

theorem panel_connected (p : Disk d) : IsPreconnected (panel d) :=
  slab_convex.isPreconnected.image _ p.cont

theorem Divide.smaller (p : Divide S d e) (q : Divide S a b)
    (m : seam a ⊆ face d) (i : x ∈ face e) (j : x ∈ face b) :
    panel a ⊆ face d := by
  have w : Disjoint (panel e) (seam a) := p.miss.symm.mono_right m
  have k := (q.only (panel_connected p.b) p.right w).resolve_left
    (fun u => disjoint_left.mp q.dis (u (face_sub _ i)) j)
  exact fun _ h => p.out (q.left h) (fun t => disjoint_left.mp q.symm.miss (k t) h)

theorem Divide.boundary (q : Divide S d e) : panel d ∩ panel e = seam d := by
  refine Subset.antisymm ?_ (subset_inter (seam_sub d) (q.trace.symm ▸ seam_sub e))
  rintro x ⟨i,j⟩
  exact ((Disk.split d).subset i).resolve_left (fun m => disjoint_left.mp q.miss m j)

theorem Divide.rechart (q : Divide S a b) (p : Disk d) (h : seam d = seam a) :
    ∃ g, panel g = panel a ∧ seam g = seam d ∧ Disk g ∧ EqOn d g Poly.edge := by
  have u : LooseDisk id (range (d ∘ rim)) (face a) :=
    ⟨a,q.a.cont,q.a.inj,q.a.pl,h.symm,fun x t => ⟨x,inner_iff.mpr t,rfl⟩⟩
  obtain ⟨g,c,i,w,k,z⟩ := u.prescribe p.trace.isEmbedding p.trace.injective
    (p.pl.mono rim_subset_slab) (fun _ => rfl)
  have m : Disk g := ⟨c,i,w⟩
  have e : seam g = seam d := congrArg range (funext k)
  have t : face g ⊆ face a := by
    rintro _ ⟨x,f,rfl⟩
    exact z x (inner_iff.mp f)
  have r : panel g ⊆ panel a := by
    rw [panel,← m.full,panel,← q.a.full]
    exact closure_mono t
  have v : face a ⊆ face g := by
    exact m.whole q.round.surface (r.trans q.left) q.a.connected ((face_sub _).trans q.left)
      (show Disjoint (face a) (seam g) by rw [e,h]; exact q.a.exclude)
      ⟨_,t (mem_image_of_mem g zero_inner),mem_image_of_mem g zero_inner⟩
  refine ⟨g,r.antisymm ?_,e,m,?_⟩
  · rw [panel,← q.a.full,panel,← m.full]
    exact closure_mono v
  rintro _ ⟨s,rfl⟩
  exact (k s).symm

end
end Tame.Cut

end
