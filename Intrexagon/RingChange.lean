module

public import Intrexagon.Fit
public import Intrexagon.RingCapped

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cut
open Set Function Filter Topology Metric WeakSakuma Sides Poly Transverse Edges
noncomputable section
variable {S T U V L : Set R3} {x : R3} {F : R3 ≃ₜ R3} {f g : R3 → ℝ} {a b d e : Plane → R3}
variable {a' d' : Plane → R3}
variable {u z w : R3}
variable {W : Set R3}

theorem fit_round (p : Round S) {F : R3 → R3} (q : Fit F S T) (l : Form S F) : Round T := by
  obtain ⟨f,g⟩ := p
  exact ⟨F ∘ f,q.cont.comp g.cont g.sub,q.inj.comp g.inj g.sub,l.comp g.pl g.sub,
    by rw [image_comp,g.eq,q.image]⟩

theorem fit_disk (p : Disk d) : Fit d slab (panel d) := Fit.inclusion p.cont p.inj

theorem form_inverse (p : Disk d) : Form (panel d) (invFunOn d slab) := by
  have i := fit_disk p
  have j := i.inverse slab_compact
  exact (p.inverse.reparam j.maps).move fun _ m => i.right m

theorem disk_match (p : Disk d) (q : Disk a) (s : Round T) (l : panel a ⊆ T)
    (h : seam d = seam a) :
    ∃ F : R3 → R3, Fit F (panel d) (panel a) ∧ Form (panel d) F ∧ EqOn F id (seam d) := by
  obtain ⟨b,q',e⟩ := s.other q l
  obtain ⟨g,w,_,i,j⟩ := (show Divide T a b from ⟨q',e⟩).rechart p h
  have k := (fit_disk p).inverse slab_compact
  have m := (fit_disk i).comp k
  rw [w] at m
  refine ⟨_,m,i.pl.comp (form_inverse p) k.maps,?_⟩
  rintro _ ⟨t,rfl⟩
  change g (invFunOn d slab (d (rim t))) = d (rim t)
  rw [(fit_disk p).left (rim_norm t).le]
  exact (j (mem_range_self _)).symm

theorem Capped.both (p : Capped S W d a) (k : IsClosed W)
    (t : Round T) (m : Disk d') (n : Disk a') (i : panel d' ⊆ T) (j : panel a' ⊆ T)
    (r : seam d' = seam d) (s : seam a' = seam a) (z : Disjoint (panel d') (panel a'))
    (l : Disjoint (face d') W) (h : Disjoint (face a') W) :
    Capped (panel d' ∪ panel a' ∪ W) W d' a' := by
  have first : panel d' ∩ W = seam d' :=
    Subset.antisymm (fun _ a => ((Disk.split _).subset a.1).resolve_left (disjoint_right.mp l a.2))
      (subset_inter (seam_sub _) (r.subset.trans (p.front.symm.subset.trans inter_subset_right)))
  have last : panel a' ∩ W = seam a' :=
    Subset.antisymm (fun _ a => ((Disk.split _).subset a.1).resolve_left (disjoint_right.mp h a.2))
      (subset_inter (seam_sub _) (s.subset.trans (p.rear.symm.subset.trans inter_subset_right)))
  obtain ⟨f,ff,fp,fe⟩ := disk_match p.left m t i r.symm
  obtain ⟨g,gf,gp,ge⟩ := disk_match p.right n t j s.symm
  obtain ⟨L,lf,fa,fb⟩ := ff.glue gf p.left.compact.isClosed p.right.compact.isClosed
    (fun _ a => (disjoint_left.mp p.sep a.1 a.2).elim)
    (fun _ a => (disjoint_left.mp z a.1 a.2).elim)
  have e : EqOn L id ((panel d ∪ panel a) ∩ W) := by
    rintro x ⟨b|b,c⟩
    · exact (fa b).trans (fe (p.front.subset ⟨b,c⟩))
    exact (fb b).trans (ge (p.rear.subset ⟨b,c⟩))
  have u : (panel d' ∪ panel a') ∩ W = (panel d ∪ panel a) ∩ W := by
    rw [union_inter_distrib_right,first,last,r,s,union_inter_distrib_right,p.front,p.rear]
  obtain ⟨M,mf,ma,mb⟩ := lf.glue (Fit.refl W)
    (p.left.compact.isClosed.union p.right.compact.isClosed) k e
      (by rw [e.image_eq,image_id,u])
  have f0 : Form (panel d ∪ panel a) M :=
    ((fp.congr fa.symm).join (gp.congr fb.symm)).congr ma.symm
  refine ⟨fit_round p.round (F := M) ?_ ?_,m,n,z,first,last,rfl⟩
  · rwa [p.union]
  rw [p.union]
  exact f0.join ((Writes.ident _ _).congr mb.symm)

theorem Gap.close (q : Gap S T U V d e a b) (t : Round T)
    (p : Disk d') (g : Disk a') (k : seam d' = seam d) (l : seam a' = seam a)
    (i : panel d' ⊆ U ∩ T) (j : panel a' ⊆ V ∩ T) (n : Disjoint U V) :
    Capped (panel d' ∪ panel a' ∪ belt e b) (belt e b) d' a' := by
  apply q.ends.capped.both (q.left.b.compact.isClosed.inter q.right.b.compact.isClosed)
    t p g (i.trans inter_subset_right) (j.trans inter_subset_right) k l
    (n.mono (i.trans inter_subset_left) (j.trans inter_subset_left))
  · rw [q.ends.sides]
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨k ▸ p.exclude,
      n.mono ((face_sub _).trans (i.trans inter_subset_left)) (q.finish.trans inter_subset_right)⟩,
      q.clear.symm.mono_left ((face_sub _).trans (i.trans inter_subset_right))⟩
  rw [q.ends.sides]
  exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨n.symm.mono
    ((face_sub _).trans (j.trans inter_subset_left)) (q.start.trans inter_subset_right),l ▸ g.exclude⟩,
    q.clear.symm.mono_left ((face_sub _).trans (j.trans inter_subset_right))⟩

end
end Tame.Cut

end
